use kaspa_txscript::{
    opcodes::codes::{
        Op1, Op3, Op4, Op7, Op8, Op9, Op11, Op12, OpBlake2s, OpEqualVerify, OpFalse, OpFieldAdd, OpFieldDefine, OpFieldMul,
        OpFieldSub, OpMerkleFold,
    },
    script_builder::ScriptBuilder,
};

/// Checks the field and hash opcodes while leaving the signature on the stack.
pub(super) fn prefix() -> Vec<u8> {
    let mut script = ScriptBuilder::new();

    // Use the prime field modulo 17 with no extension levels.
    script.add_data(&[17]).and_then(|script| script.add_ops(&[OpFalse, OpFieldDefine])).expect("field definition fits in the script");
    for (left, right, op, expected) in [(Op12, Op9, OpFieldAdd, Op4), (Op3, Op8, OpFieldSub, Op12), (Op7, Op11, OpFieldMul, Op9)] {
        script.add_ops(&[left, right, op, expected, OpEqualVerify]).expect("field check fits in the script");
    }

    // BLAKE2s-256("abc").
    let digest = [
        0x50, 0x8c, 0x5e, 0x8c, 0x32, 0x7c, 0x14, 0xe2, 0xe1, 0xa7, 0x2b, 0xa3, 0x4e, 0xeb, 0x45, 0x2f, 0x37, 0x45, 0x8b, 0x20, 0x9e,
        0xd6, 0x3a, 0x29, 0x4d, 0x99, 0x9b, 0x4c, 0x86, 0x67, 0x59, 0x82,
    ];
    script
        .add_data(b"abc")
        .and_then(|script| script.add_op(OpBlake2s))
        .and_then(|script| script.add_data(&digest))
        .and_then(|script| script.add_op(OpEqualVerify))
        .expect("BLAKE2s check fits in the script");

    // Empty prefix, right-hand leaf, left sibling, index 1, one level, BLAKE2s tag 1.
    // The root is the first 16 bytes of BLAKE2s-256(left sibling || right-hand leaf).
    let root = [0x51, 0x96, 0xe9, 0x87, 0xd2, 0x28, 0xb4, 0x8f, 0xf4, 0x1e, 0x89, 0xce, 0x6b, 0x63, 0xbd, 0xd5];
    script
        .add_op(OpFalse)
        .and_then(|script| script.add_data(&[0x11; 16]))
        .and_then(|script| script.add_data(&[0x22; 16]))
        .and_then(|script| script.add_ops(&[Op1, Op1, Op1, OpMerkleFold]))
        .and_then(|script| script.add_data(&root))
        .and_then(|script| script.add_op(OpEqualVerify))
        .expect("Merkle fold check fits in the script");

    script.drain()
}
