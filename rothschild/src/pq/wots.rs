//! One-time WOTS+C keys for devnet transaction generation.

#[path = "../../../crypto/txscript/src/opcodes/wots_c.rs"]
#[allow(dead_code, reason = "Rothschild uses the shared format and validates through the opcode")]
mod format;

use format::{
    CHAINS, COUNTER_SIZE, MAX_DIGIT, PUBLIC_KEY_SIZE, SIGNATURE_SIZE, TARGET_SUM, WORD_SIZE, advance_chain, challenge_digits,
    compress_public_key,
};
use rand::RngCore;

type Word = [u8; WORD_SIZE];

pub(super) struct WotsKey {
    starts: [Word; CHAINS],
    public_seed: Word,
    public_key: [u8; PUBLIC_KEY_SIZE],
}

impl WotsKey {
    pub(super) fn new() -> Self {
        let mut rng = rand::thread_rng();
        let mut starts = [[0; WORD_SIZE]; CHAINS];
        let mut public_seed = [0; WORD_SIZE];
        rng.fill_bytes(starts.as_flattened_mut());
        rng.fill_bytes(&mut public_seed);
        let endpoints: [Word; CHAINS] = std::array::from_fn(|index| advance_chain(&public_seed, starts[index], index, 0..MAX_DIGIT));
        let public_key = compress_public_key(&public_seed, &endpoints);
        Self { starts, public_seed, public_key }
    }

    pub(super) fn public_key(&self) -> &[u8] {
        &self.public_key
    }

    pub(super) fn sign(self, msg_hash: &Word) -> Vec<u8> {
        let mut counter = [0u8; COUNTER_SIZE];
        loop {
            let digits = challenge_digits(&self.public_seed, msg_hash, &counter);
            if digits.clone().sum::<usize>() == TARGET_SUM {
                let mut signature = Vec::with_capacity(SIGNATURE_SIZE);
                signature.extend_from_slice(&self.public_seed);
                for (index, (start, digit)) in self.starts.into_iter().zip(digits).enumerate() {
                    signature.extend_from_slice(&advance_chain(&self.public_seed, start, index, 0..digit));
                }
                signature.extend_from_slice(&counter);
                return signature;
            }
            // The counter is a 32-byte unsigned integer in big-endian order.
            let incremented = counter.iter_mut().rev().any(|byte| {
                *byte = byte.wrapping_add(1);
                *byte != 0
            });
            assert!(incremented, "WOTS+C counter space exhausted");
        }
    }
}
