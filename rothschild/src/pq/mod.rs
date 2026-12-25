//! A PQ round spends WOTS+C -> SLH-DSA -> fresh WOTS+C. Both P2SH scripts
//! also check the new field and hash opcodes. The first and last edges are
//! funded by and returned to the ordinary Rothschild address.
mod field;
mod wots;

use super::{FEE_RATE, refresh_utxos};
use kaspa_addresses::{Address, Prefix};
use kaspa_consensus_core::{
    config::params::{DEVNET_PARAMS, Params, TESTNET14_PARAMS},
    constants::{SOMPI_PER_KASPA, TX_VERSION_TOCCATA},
    hashing::{
        sighash::{SigHashReusedValuesUnsync, calc_schnorr_signature_hash},
        sighash_type::SIG_HASH_ALL,
    },
    mass::{ComputeBudget, MassCalculator},
    network::NetworkId,
    sign::sign,
    subnets::SUBNETWORK_ID_NATIVE,
    tx::{
        MutableTransaction, PopulatedTransaction, ScriptPublicKey, Transaction, TransactionInput, TransactionOutpoint,
        TransactionOutput, UtxoEntry,
    },
};
use kaspa_core::info;
use kaspa_grpc_client::GrpcClient;
use kaspa_rpc_core::api::rpc::RpcApi;
use kaspa_txscript::{
    extract_script_pub_key_address,
    opcodes::codes::{OpFalse, OpSigHash, OpSphincs, OpTrue, OpWotsC},
    pay_to_address_script, pay_to_script_hash_script,
    script_builder::ScriptBuilder,
};
use rand::Rng;
use secp256k1::Keypair;
use slh_dsa::{Sha2_128s, SigningKey, signature::Signer};
use std::{collections::HashMap, time::Duration};
use tokio::time::{Instant, sleep, timeout};
use wots::WotsKey;

type Coin = (TransactionOutpoint, UtxoEntry);

// Testnets share a prefix and RPC port. Check the node's full network ID before funding a round.
fn network_params(network: NetworkId, prefix: Prefix) -> Option<Params> {
    match prefix {
        Prefix::Devnet if network == DEVNET_PARAMS.net => Some(DEVNET_PARAMS),
        Prefix::Testnet if network == TESTNET14_PARAMS.net => Some(TESTNET14_PARAMS),
        _ => None,
    }
}

fn redeem(public_key: &[u8], opcode: u8) -> Vec<u8> {
    let mut script = ScriptBuilder::new();
    script.script_mut().extend(field::prefix());
    // OpTrue selects SIG_HASH_ALL. Tag zero selects w=32 or SHA2-128s.
    script.add_ops(&[OpTrue, OpSigHash]).unwrap().add_data(public_key).unwrap().add_ops(&[OpFalse, opcode]).unwrap().drain()
}

fn witness(signature: &[u8], redeem: &[u8]) -> Vec<u8> {
    ScriptBuilder::new().add_data(signature).unwrap().add_data(redeem).unwrap().drain()
}

// Price the complete fixed-size witness before signing. A WOTS+C key signs only
// once, so fee adjustments must never require a second signature.
fn payment(params: &Params, coin: &Coin, dest: ScriptPublicKey, budget: u16, placeholder: Vec<u8>) -> Transaction {
    let input = TransactionInput {
        previous_outpoint: coin.0,
        signature_script: placeholder,
        sequence: 0,
        compute_commit: ComputeBudget(budget).into(),
    };
    let mut tx = Transaction::new_non_finalized(
        TX_VERSION_TOCCATA,
        vec![input],
        vec![TransactionOutput::new(coin.1.amount, dest)],
        0,
        SUBNETWORK_ID_NATIVE,
        0,
        vec![],
    );
    let masses = MassCalculator::new_with_consensus_params(params).calc_non_contextual_masses(&tx);
    let fee = FEE_RATE * masses.compute_mass.max(masses.normalized_transient(&params.block_mass_limits.cofactors()));
    tx.outputs[0].value = coin.1.amount.checked_sub(fee).expect("PQ round requires more funds");
    tx.inputs[0].signature_script.clear();
    tx
}

enum Key<'a> {
    Wots(Box<WotsKey>),
    Sphincs(&'a SigningKey<Sha2_128s>),
}

impl Key<'_> {
    fn fresh_wots() -> Self {
        Self::Wots(Box::new(WotsKey::new()))
    }

    fn script(&self) -> Vec<u8> {
        match self {
            Self::Wots(k) => redeem(k.public_key(), OpWotsC),
            Self::Sphincs(k) => redeem(&k.as_ref().to_bytes(), OpSphincs),
        }
    }

    fn address_script(&self) -> ScriptPublicKey {
        pay_to_script_hash_script(&self.script())
    }

    fn spend(self, params: &Params, coin: Coin, dest: ScriptPublicKey) -> Transaction {
        let script = self.script();
        // 139k / 661k verification units plus headroom for the prefix and P2SH.
        let (budget, sig_len) = match self {
            Self::Wots(_) => (20, 1728),
            Self::Sphincs(_) => (72, 7856),
        };
        let mut tx = payment(params, &coin, dest, budget, witness(&vec![0; sig_len], &script));
        let populated = PopulatedTransaction::new(&tx, vec![coin.1]);
        let digest = calc_schnorr_signature_hash(&populated, 0, SIG_HASH_ALL, &SigHashReusedValuesUnsync::new());
        let signature = match self {
            Self::Wots(k) => k.sign(&digest.as_bytes()),
            Self::Sphincs(k) => k.sign(digest.as_bytes().as_slice()).to_bytes().to_vec(),
        };
        assert_eq!(signature.len(), sig_len);
        tx.inputs[0].signature_script = witness(&signature, &script);
        tx.finalize();
        tx
    }
}

// A successful submission only means mempool admission. Wait for the exact
// output in virtual, and let it settle before using it as the next input.
async fn submit(client: &GrpcClient, prefix: Prefix, tx: Transaction, kind: &str) -> Coin {
    let dest = &tx.outputs[0];
    let address = extract_script_pub_key_address(&dest.script_public_key, prefix).unwrap();
    let outpoint = TransactionOutpoint::new(tx.id(), 0);
    let id = client.submit_transaction(tx.as_ref().into(), false).await.unwrap();
    assert_eq!(id, tx.id());
    let coin = timeout(Duration::from_secs(45), async {
        loop {
            sleep(Duration::from_millis(250)).await;
            let entries = client.get_utxos_by_addresses(vec![address.clone()]).await.unwrap();
            if let Some(row) = entries.into_iter().find(|row| TransactionOutpoint::from(row.outpoint) == outpoint) {
                let entry = UtxoEntry::from(row.utxo_entry);
                assert_eq!(entry.amount, dest.value);
                assert_eq!(entry.script_public_key, dest.script_public_key);
                if client.get_block_dag_info().await.unwrap().virtual_daa_score > entry.block_daa_score + 4 {
                    break (outpoint, entry);
                }
            }
        }
    })
    .await
    .unwrap_or_else(|_| panic!("timed out waiting for {kind} output {id}"));
    info!("PQ accepted {kind} tx={id} daa={} witness={}", coin.1.block_daa_score, tx.inputs[0].signature_script.len());
    coin
}

fn slh_key() -> SigningKey<Sha2_128s> {
    let seeds: [[u8; 16]; 3] = rand::thread_rng().r#gen();
    SigningKey::<Sha2_128s>::slh_keygen_internal(&seeds[0], &seeds[1], &seeds[2])
}

pub(super) async fn run(client: &GrpcClient, address: Address, funding_key: Keypair, rounds: u32) {
    let network = client.get_block_dag_info().await.unwrap().network;
    let Some(params) = network_params(network, address.prefix) else {
        panic!("--pq-rounds requires a matching devnet or testnet-14 node, got {network} for {}", address.prefix);
    };
    let slh = slh_key();
    let started = Instant::now();
    let mut completed = 0;
    while completed < rounds {
        // Bound the amount spent on fees per funding output and periodically
        // return the remaining balance to the miner.
        let batch = (rounds - completed).min(256);
        let coins = refresh_utxos(client, address.clone(), &mut HashMap::new(), params.coinbase_maturity()).await;
        let Some(source) = coins.into_iter().find(|(_, entry)| entry.amount >= 10 * SOMPI_PER_KASPA) else {
            info!("Waiting for a mature output on {network}");
            sleep(Duration::from_secs(5)).await;
            continue;
        };
        let mut wots = Key::fresh_wots();
        let funding = payment(&params, &source, wots.address_script(), 10, vec![0; 66]);
        let mut signed = sign(MutableTransaction::with_entries(funding, vec![source.1]), funding_key);
        signed.tx.finalize();
        let mut coin = submit(client, address.prefix, signed.tx, "fund").await;
        for i in 0..batch {
            let sphincs = Key::Sphincs(&slh);
            let first = wots.spend(&params, coin, sphincs.address_script());
            let middle = submit(client, address.prefix, first, "WOTS+C").await;
            wots = Key::fresh_wots();
            let dest = if i + 1 == batch { pay_to_address_script(&address) } else { wots.address_script() };
            let second = sphincs.spend(&params, middle, dest);
            coin = submit(client, address.prefix, second, "SLH-DSA").await;
            completed += 1;
            if completed % 10 == 0 || completed == rounds {
                info!(
                    "PQ rounds {completed}/{rounds}, {:.2} verified spends/s",
                    2.0 * f64::from(completed) / started.elapsed().as_secs_f64()
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kaspa_consensus_core::tx::TransactionId;
    use kaspa_txscript::{EngineCtx, EngineFlags, TxScriptEngine, caches::Cache};

    #[test]
    fn pq_requires_the_requested_network_and_testnet_suffix() {
        use kaspa_consensus_core::config::params::TESTNET_PARAMS;

        assert_eq!(network_params(DEVNET_PARAMS.net, Prefix::Devnet).unwrap().net, DEVNET_PARAMS.net);
        assert_eq!(network_params(TESTNET14_PARAMS.net, Prefix::Testnet).unwrap().net, TESTNET14_PARAMS.net);
        assert!(network_params(TESTNET_PARAMS.net, Prefix::Testnet).is_none());
        assert!(network_params(DEVNET_PARAMS.net, Prefix::Testnet).is_none());
        assert!(network_params(TESTNET14_PARAMS.net, Prefix::Devnet).is_none());
    }

    #[test]
    fn pq_spends_bind_the_output_and_run_the_field_checks() {
        for params in [&DEVNET_PARAMS, &TESTNET14_PARAMS] {
            check_pq_spends(params);
        }
    }

    fn check_pq_spends(params: &Params) {
        let slh = slh_key();
        let dest = Key::fresh_wots().address_script();
        for key in [Key::fresh_wots(), Key::Sphincs(&slh)] {
            let entry = UtxoEntry::new(10 * SOMPI_PER_KASPA, key.address_script(), 0, false, None);
            let outpoint = TransactionOutpoint::new(TransactionId::default(), 0);
            let mut tx = key.spend(params, (outpoint, entry.clone()), dest.clone());
            let check = |tx: &Transaction, enabled| {
                let cache = Cache::new(0);
                let reused = SigHashReusedValuesUnsync::new();
                let ctx = EngineCtx::new(&cache).with_reused(&reused).with_pq_opcodes(enabled);
                let populated = PopulatedTransaction::new(tx, vec![entry.clone()]);
                let input = &tx.inputs[0];
                let mut vm = TxScriptEngine::from_transaction_input_with_script_units_limit(
                    &populated,
                    input,
                    0,
                    &entry,
                    ctx,
                    EngineFlags::default(),
                    input.compute_commit.allowed_script_units(),
                );
                vm.execute()
            };
            check(&tx, true).unwrap();
            assert!(check(&tx, false).is_err());
            tx.outputs[0].value -= 1;
            tx.finalize();
            assert!(check(&tx, true).is_err());
        }
    }
}
