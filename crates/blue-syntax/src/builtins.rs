//! Single source of truth for Blue's built-in intrinsics.
//!
//! The compiler (`blue-hir`), the language server (`blue-lsp`) and the docs read this table,
//! so completions can never advertise a builtin the compiler rejects. `blue-hir` has a test
//! that compiles a call to every entry.

/// Which consensus target a builtin is available on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinAvailability {
    /// Live on Chia mainnet today.
    Mainnet,
    /// Only available when compiling with `--target hf2` (hard fork 2).
    Hf2Only,
}

#[derive(Debug, Clone, Copy)]
pub struct BuiltinSpec {
    pub name: &'static str,
    pub signature: &'static str,
    pub params: &'static [&'static str],
    pub summary: &'static str,
    pub min_args: usize,
    /// `None` means variadic.
    pub max_args: Option<usize>,
    pub availability: BuiltinAvailability,
}

const fn spec(
    name: &'static str,
    signature: &'static str,
    params: &'static [&'static str],
    summary: &'static str,
    min_args: usize,
    max_args: Option<usize>,
) -> BuiltinSpec {
    BuiltinSpec {
        name,
        signature,
        params,
        summary,
        min_args,
        max_args,
        availability: BuiltinAvailability::Mainnet,
    }
}

const fn hf2_only(mut s: BuiltinSpec) -> BuiltinSpec {
    s.availability = BuiltinAvailability::Hf2Only;
    s
}

pub const BUILTINS: &[BuiltinSpec] = &[
    spec(
        "sha256",
        "fn sha256(data: Bytes, ...more: Bytes) -> Bytes32",
        &["data: Bytes", "...more: Bytes"],
        "Variadic CLVM sha256 (opcode 11). Adjacent constant prefixes coalesce at compile time.",
        1,
        None,
    ),
    spec(
        "tree_hash",
        "fn tree_hash(value: Any) -> Bytes32",
        &["value: Any"],
        "Chia sha256tree digest. Unrolled for statically typed structs; native opcode 63 on --target hf2.",
        1,
        Some(1),
    ),
    spec(
        "sha256tree",
        "fn sha256tree(value: Any) -> Bytes32",
        &["value: Any"],
        "Alias of tree_hash.",
        1,
        Some(1),
    ),
    spec(
        "tree_hash_atom",
        "fn tree_hash_atom(value: Bytes | Int | Bool | nil) -> Bytes32",
        &["value: Bytes | Int | Bool | nil"],
        "sha256(1, value): the tree hash of an atom.",
        1,
        Some(1),
    ),
    spec(
        "tree_hash_pair",
        "fn tree_hash_pair(first: Bytes32, rest: Bytes32) -> Bytes32",
        &["first: Bytes32", "rest: Bytes32"],
        "sha256(2, first, rest): the tree hash of a cons pair from its children's hashes.",
        2,
        Some(2),
    ),
    spec(
        "curry_tree_hash",
        "fn curry_tree_hash(mod_hash: Bytes32, curried_hashes: List<Bytes32>) -> Bytes32",
        &["mod_hash: Bytes32", "curried_hashes: List<Bytes32>"],
        "Puzzle hash of a curried module from its mod hash and the tree hashes of its curried arguments.",
        2,
        Some(2),
    ),
    spec(
        "curry",
        "fn curry(module: Any, ...args: Any) -> Any",
        &["module: Any", "...args: Any"],
        "Builds a curried puzzle reveal (a (q . module) (c (q . arg) ... 1)) at runtime.",
        1,
        None,
    ),
    spec(
        "coinid",
        "fn coinid(parent_id: Bytes32, puzzle_hash: Bytes32, amount: Int) -> Bytes32",
        &["parent_id: Bytes32", "puzzle_hash: Bytes32", "amount: Int"],
        "Canonical coin ID (opcode 48). Validates lengths and canonical amount.",
        3,
        Some(3),
    ),
    spec(
        "divmod",
        "fn divmod(numerator: Int, denominator: Int) -> (Int, Int)",
        &["numerator: Int", "denominator: Int"],
        "Floor division returning (quotient . remainder) (opcode 20). Faults on a zero divisor.",
        2,
        Some(2),
    ),
    spec(
        "lognot",
        "fn lognot(value: Int) -> Int",
        &["value: Int"],
        "Bitwise two's-complement NOT (-1 - value) (opcode 27).",
        1,
        Some(1),
    ),
    hf2_only(spec(
        "modpow",
        "fn modpow(base: Int, exponent: Int, modulus: Int) -> Int",
        &["base: Int", "exponent: Int", "modulus: Int"],
        "Modular exponentiation (opcode 60). Disabled in the mempool until hard fork 2.",
        3,
        Some(3),
    )),
    spec(
        "gt_bytes",
        "fn gt_bytes(lhs: Bytes, rhs: Bytes) -> Bool",
        &["lhs: Bytes", "rhs: Bytes"],
        "Unsigned lexicographic byte comparison (>s, opcode 10).",
        2,
        Some(2),
    ),
    spec(
        "deep_equal",
        "fn deep_equal(a: Any, b: Any) -> Bool",
        &["a: Any", "b: Any"],
        "Structural equality by comparing tree hashes.",
        2,
        Some(2),
    ),
    spec(
        "strlen",
        "fn strlen(atom: Bytes) -> Int",
        &["atom: Bytes"],
        "Byte length of an atom (opcode 13). Faults on cons pairs.",
        1,
        Some(1),
    ),
    spec(
        "concat",
        "fn concat(a: Bytes, ...more: Bytes) -> Bytes",
        &["a: Bytes", "...more: Bytes"],
        "Variadic byte concatenation (opcode 14).",
        1,
        None,
    ),
    spec(
        "substr",
        "fn substr(atom: Bytes, start: Int, end?: Int) -> Bytes",
        &["atom: Bytes", "start: Int", "end?: Int"],
        "Byte slice (opcode 12). Faults when indices are out of range.",
        2,
        Some(3),
    ),
    hf2_only(spec(
        "keccak256",
        "fn keccak256(data: Bytes, ...more: Bytes) -> Bytes32",
        &["data: Bytes", "...more: Bytes"],
        "Keccak-256 hash as a value (opcode 62). Needs --target hf2; on mainnet use keccak256_verify, which runs inside the softfork guard.",
        1,
        None,
    )),
    spec(
        "keccak256_verify",
        "fn keccak256_verify(data: Bytes, expected: Bytes32)",
        &["data: Bytes", "expected: Bytes32"],
        "Asserts keccak256(data) == expected inside the softfork guard (direct check on --target hf2).",
        2,
        Some(2),
    ),
    spec(
        "secp256k1_verify",
        "fn secp256k1_verify(public_key: K1PublicKey, message_hash: Bytes32, signature: K1Signature)",
        &["public_key: K1PublicKey", "message_hash: Bytes32", "signature: K1Signature"],
        "secp256k1 ECDSA verification (fixed cost 1,300,000). 1-byte opcode 64 on --target hf2.",
        3,
        Some(3),
    ),
    spec(
        "secp256r1_verify",
        "fn secp256r1_verify(public_key: R1PublicKey, message_hash: Bytes32, signature: R1Signature)",
        &["public_key: R1PublicKey", "message_hash: Bytes32", "signature: R1Signature"],
        "secp256r1 (P-256, passkeys) ECDSA verification (fixed cost 1,850,000). 1-byte opcode 65 on --target hf2.",
        3,
        Some(3),
    ),
    spec(
        "point_add",
        "fn point_add(p: PublicKey, ...more: PublicKey) -> PublicKey",
        &["p: PublicKey", "...more: PublicKey"],
        "BLS12-381 G1 point addition (opcode 29).",
        1,
        None,
    ),
    spec(
        "g1_add",
        "fn g1_add(p: PublicKey, ...more: PublicKey) -> PublicKey",
        &["p: PublicKey", "...more: PublicKey"],
        "Alias of point_add.",
        1,
        None,
    ),
    spec(
        "pubkey_for_exp",
        "fn pubkey_for_exp(exponent: Int) -> PublicKey",
        &["exponent: Int"],
        "G1 generator times a scalar (opcode 30). Used for synthetic keys.",
        1,
        Some(1),
    ),
    spec(
        "g1_subtract",
        "fn g1_subtract(p: PublicKey, ...more: PublicKey) -> PublicKey",
        &["p: PublicKey", "...more: PublicKey"],
        "G1 point subtraction (opcode 49).",
        1,
        None,
    ),
    spec(
        "g1_multiply",
        "fn g1_multiply(p: PublicKey, scalar: Int) -> PublicKey",
        &["p: PublicKey", "scalar: Int"],
        "G1 scalar multiplication (opcode 50).",
        2,
        Some(2),
    ),
    spec(
        "g1_negate",
        "fn g1_negate(p: PublicKey) -> PublicKey",
        &["p: PublicKey"],
        "G1 point negation (opcode 51).",
        1,
        Some(1),
    ),
    spec(
        "g2_add",
        "fn g2_add(p: Signature, ...more: Signature) -> Signature",
        &["p: Signature", "...more: Signature"],
        "G2 point addition (opcode 52).",
        1,
        None,
    ),
    spec(
        "g2_subtract",
        "fn g2_subtract(p: Signature, ...more: Signature) -> Signature",
        &["p: Signature", "...more: Signature"],
        "G2 point subtraction (opcode 53).",
        1,
        None,
    ),
    spec(
        "g2_multiply",
        "fn g2_multiply(p: Signature, scalar: Int) -> Signature",
        &["p: Signature", "scalar: Int"],
        "G2 scalar multiplication (opcode 54).",
        2,
        Some(2),
    ),
    spec(
        "g2_negate",
        "fn g2_negate(p: Signature) -> Signature",
        &["p: Signature"],
        "G2 point negation (opcode 55).",
        1,
        Some(1),
    ),
    spec(
        "g1_map",
        "fn g1_map(data: Bytes, dst?: Bytes) -> PublicKey",
        &["data: Bytes", "dst?: Bytes"],
        "Hash-to-curve onto G1 (opcode 56), with an optional domain separation tag.",
        1,
        Some(2),
    ),
    spec(
        "g2_map",
        "fn g2_map(data: Bytes, dst?: Bytes) -> Signature",
        &["data: Bytes", "dst?: Bytes"],
        "Hash-to-curve onto G2 (opcode 57), with an optional domain separation tag.",
        1,
        Some(2),
    ),
    spec(
        "bls_pairing_identity",
        "fn bls_pairing_identity(g1: PublicKey, g2: Signature, ...more: PublicKey | Signature)",
        &["g1: PublicKey", "g2: Signature", "...more: PublicKey | Signature"],
        "Asserts the product of pairings e(g1, g2) over all (G1, G2) pairs is the identity (opcode 58).",
        2,
        None,
    ),
    spec(
        "bls_verify",
        "fn bls_verify(signature: Signature, public_key: PublicKey, message: Bytes, ...more: PublicKey | Bytes)",
        &["signature: Signature", "public_key: PublicKey", "message: Bytes", "...more: PublicKey | Bytes"],
        "Asserts an aggregate BLS signature over (public_key, message) pairs (opcode 59).",
        3,
        None,
    ),
    hf2_only(spec(
        "clvm_verify",
        "fn clvm_verify(cost: Int, index: Bytes | Int | nil, ...args: Any)",
        &["cost: Int", "index: Bytes | Int | nil", "...args: Any"],
        "CHIP-0068 CLVM leaf verify operator (opcode 37, --target hf2). Charges canonical u64 cost >= 500 and runs check index (returning nil or faulting).",
        2,
        None,
    )),
];

/// Look up a builtin by name.
pub fn lookup_builtin(name: &str) -> Option<&'static BuiltinSpec> {
    BUILTINS.iter().find(|b| b.name == name)
}

/// Whether `name` is a builtin only available on the hard fork 2 target.
/// (`keccak256` as a value and `modpow` are disabled in the mainnet mempool until hard fork 2.)
pub fn is_hf2_only_builtin(name: &str) -> bool {
    lookup_builtin(name).is_some_and(|b| b.availability == BuiltinAvailability::Hf2Only)
}
