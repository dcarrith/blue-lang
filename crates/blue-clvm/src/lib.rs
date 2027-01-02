//! Consensus-exact CLVM IR, path arithmetic, Huffman environment packing,
//! `sha256tree` (`mod_hash`) computation, standard Chia currying, and `clvmr`
//! consensus execution & mempool cost profiler.

pub mod shrincs;

pub use clvmr::chia_dialect::ClvmFlags;
use clvmr::allocator::{Allocator, NodePtr, SExp};
use clvmr::chia_dialect::ChiaDialect;
use clvmr::cost::Cost;
use clvmr::dialect::{Dialect, OperatorSet};
use clvmr::error::EvalErr;
use clvmr::reduction::{Reduction, Response};
use clvmr::run_program::run_program;
use clvmr::serde::{node_from_bytes, node_to_bytes};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Consensus byte cost multiplier on Chia (`12,000` cost per serialized generator/puzzle byte).
pub const COST_PER_BYTE: u64 = 12_000;
/// Maximum Chia block CLVM cost (`11,000,000,000`).
pub const MAX_BLOCK_COST: u64 = 11_000_000_000;

/// Standard CLVM core opcode constants.
pub mod op {
    pub const QUOTE: u8 = 1; // q
    pub const APPLY: u8 = 2; // a
    pub const IF: u8 = 3; // i
    pub const CONS: u8 = 4; // c
    pub const FIRST: u8 = 5; // f
    pub const REST: u8 = 6; // r
    pub const LISTP: u8 = 7; // l
    pub const RAISE: u8 = 8; // x
    pub const EQ: u8 = 9; // =
    pub const GT_BYTES: u8 = 10; // >s
    pub const SHA256: u8 = 11; // sha256
    pub const SUBSTR: u8 = 12; // substr
    pub const STRLEN: u8 = 13; // strlen
    pub const CONCAT: u8 = 14; // concat
    pub const ADD: u8 = 16; // +
    pub const SUB: u8 = 17; // -
    pub const MUL: u8 = 18; // *
    pub const DIV: u8 = 19; // /
    pub const DIVMOD: u8 = 20; // divmod
    pub const GT: u8 = 21; // >
    pub const ASH: u8 = 22; // ash
    pub const LSH: u8 = 23; // lsh
    pub const LOGAND: u8 = 24; // logand
    pub const LOGIOR: u8 = 25; // logior
    pub const LOGXOR: u8 = 26; // logxor
    pub const LOGNOT: u8 = 27; // lognot
    pub const NOT: u8 = 32; // not
    pub const ANY: u8 = 33; // any
    pub const ALL: u8 = 34; // all
    pub const SOFTFORK: u8 = 36; // softfork
    pub const VERIFY: u8 = 37; // verify (CHIP-0068 leaf check operator, hard fork 2)
    pub const VERIFY_MIN_COST: u64 = 500;
    pub const POINT_ADD: u8 = 29; // point_add / g1_add (BLS12-381 G1)
    pub const PUBKEY_FOR_EXP: u8 = 30; // pubkey_for_exp (G1 generator * scalar)
    pub const COINID: u8 = 48; // coinid (CHIP-0011 softfork / standard-cl-26)
    pub const G1_SUBTRACT: u8 = 49; // bls_g1_subtract
    pub const G1_MULTIPLY: u8 = 50; // bls_g1_multiply
    pub const G1_NEGATE: u8 = 51; // bls_g1_negate
    pub const G2_ADD: u8 = 52; // bls_g2_add
    pub const G2_SUBTRACT: u8 = 53; // bls_g2_subtract
    pub const G2_MULTIPLY: u8 = 54; // bls_g2_multiply
    pub const G2_NEGATE: u8 = 55; // bls_g2_negate
    pub const G1_MAP: u8 = 56; // bls_map_to_g1
    pub const G2_MAP: u8 = 57; // bls_map_to_g2
    pub const BLS_PAIRING_IDENTITY: u8 = 58; // bls_pairing_identity
    pub const BLS_VERIFY: u8 = 59; // bls_verify
    pub const MODPOW: u8 = 60; // modpow (mempool: hard fork 2 only)
    pub const MOD: u8 = 61; // % (native modulus)
    pub const KECCAK256: u8 = 62; // keccak256 (CHIP-0036 softfork ext 1 / hardfork 2)
    pub const SHA256TREE: u8 = 63; // sha256tree (hard fork 2)
    pub const SECP256K1_VERIFY_HF2: u8 = 64; // secp256k1_verify short opcode (hard fork 2)
    pub const SECP256R1_VERIFY_HF2: u8 = 65; // secp256r1_verify short opcode (hard fork 2)
    pub const SECP256K1_VERIFY: [u8; 4] = [0x13, 0xd6, 0x1f, 0x00];
    pub const SECP256R1_VERIFY: [u8; 4] = [0x1c, 0x3a, 0x8f, 0x00];
}

/// Consensus rule set a Blue program is compiled and executed against.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum ClvmTarget {
    /// Chia mainnet rules in force today (mempool mode with operand `LIMITS`).
    #[default]
    Mainnet,
    /// Hard fork 2 rules: native `sha256tree`, unguarded `keccak256`, 1-byte secp opcodes,
    /// `modpow`, the revised cost model, and no operand `LIMITS`.
    Hf2,
}

impl ClvmTarget {
    pub fn tag(self) -> &'static str {
        match self {
            Self::Mainnet => "mainnet",
            Self::Hf2 => "hf2",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "mainnet" | "default" => Ok(Self::Mainnet),
            "hf2" | "hard_fork_2" | "hard-fork-2" => Ok(Self::Hf2),
            other => Err(format!("unknown target '{other}' (expected 'mainnet' or 'hf2')")),
        }
    }

    /// `clvmr` dialect flags matching this target's mempool rules.
    pub fn flags(self) -> ClvmFlags {
        let base = clvmr::chia_dialect::MEMPOOL_MODE;
        match self {
            Self::Mainnet => base | ClvmFlags::LIMITS,
            Self::Hf2 => {
                base | ClvmFlags::ENABLE_SHA256_TREE
                    | ClvmFlags::ENABLE_KECCAK_OPS_OUTSIDE_GUARD
                    | ClvmFlags::ENABLE_SECP_OPS
                    | ClvmFlags::NEW_COST_MODEL
                    | ClvmFlags::RELAXED_BLS
            }
        }
    }
}

thread_local! {
    static ACTIVE_TARGET: std::cell::Cell<ClvmTarget> = const { std::cell::Cell::new(ClvmTarget::Mainnet) };
}

/// Select the consensus target used by [`execute_puzzle`] and the Time-Warp tracer on this thread.
pub fn set_active_target(target: ClvmTarget) {
    ACTIVE_TARGET.with(|t| t.set(target));
}

/// Consensus target currently used for execution on this thread.
pub fn active_target() -> ClvmTarget {
    ACTIVE_TARGET.with(|t| t.get())
}

/// Human-readable name of a 1-byte CLVM operator (or `None` for non-operator atoms).
pub fn opcode_name(opcode: u8) -> Option<&'static str> {
    Some(match opcode {
        op::QUOTE => "q",
        op::APPLY => "a",
        op::IF => "i",
        op::CONS => "c",
        op::FIRST => "f",
        op::REST => "r",
        op::LISTP => "l",
        op::RAISE => "x",
        op::EQ => "=",
        op::GT_BYTES => ">s",
        op::SHA256 => "sha256",
        op::SUBSTR => "substr",
        op::STRLEN => "strlen",
        op::CONCAT => "concat",
        op::ADD => "+",
        op::SUB => "-",
        op::MUL => "*",
        op::DIV => "/",
        op::DIVMOD => "divmod",
        op::GT => ">",
        op::ASH => "ash",
        op::LSH => "lsh",
        op::LOGAND => "logand",
        op::LOGIOR => "logior",
        op::LOGXOR => "logxor",
        op::LOGNOT => "lognot",
        op::POINT_ADD => "point_add",
        op::PUBKEY_FOR_EXP => "pubkey_for_exp",
        op::NOT => "not",
        op::ANY => "any",
        op::ALL => "all",
        op::SOFTFORK => "softfork",
        op::VERIFY => "verify",
        op::COINID => "coinid",
        op::G1_SUBTRACT => "g1_subtract",
        op::G1_MULTIPLY => "g1_multiply",
        op::G1_NEGATE => "g1_negate",
        op::G2_ADD => "g2_add",
        op::G2_SUBTRACT => "g2_subtract",
        op::G2_MULTIPLY => "g2_multiply",
        op::G2_NEGATE => "g2_negate",
        op::G1_MAP => "g1_map",
        op::G2_MAP => "g2_map",
        op::BLS_PAIRING_IDENTITY => "bls_pairing_identity",
        op::BLS_VERIFY => "bls_verify",
        op::MODPOW => "modpow",
        op::MOD => "%",
        op::KECCAK256 => "keccak256",
        op::SHA256TREE => "sha256tree",
        op::SECP256K1_VERIFY_HF2 => "secp256k1_verify",
        op::SECP256R1_VERIFY_HF2 => "secp256r1_verify",
        _ => return None,
    })
}

/// Runtime curry: builds the CLVM expression that, when evaluated, produces the curried
/// puzzle `(a (q . MOD) (c (q . ARG1) (c (q . ARG2) ... 1)))` from runtime `arg_exprs`.
/// `mod_expr` must evaluate to the module program.
pub fn runtime_curry_expr(mod_expr: ClvmExpr, arg_exprs: Vec<ClvmExpr>) -> ClvmExpr {
    // Environment program: (c (q . a1) (c (q . a2) ... 1)) built from runtime values.
    let env_prog = arg_exprs.into_iter().rev().fold(
        ClvmExpr::quote(ClvmExpr::int(1)),
        |rest, arg| {
            ClvmExpr::call_op(
                op::CONS,
                [
                    ClvmExpr::quote(ClvmExpr::op(op::CONS)),
                    ClvmExpr::call_op(
                        op::CONS,
                        [
                            ClvmExpr::call_op(
                                op::CONS,
                                [ClvmExpr::quote(ClvmExpr::op(op::QUOTE)), arg],
                            ),
                            ClvmExpr::call_op(op::CONS, [rest, ClvmExpr::nil()]),
                        ],
                    ),
                ],
            )
        },
    );
    // (a (q . MOD) ENV) = (c (q . 2) (c (c (q . 1) MOD) (c ENV ())))
    ClvmExpr::call_op(
        op::CONS,
        [
            ClvmExpr::quote(ClvmExpr::op(op::APPLY)),
            ClvmExpr::call_op(
                op::CONS,
                [
                    ClvmExpr::call_op(
                        op::CONS,
                        [ClvmExpr::quote(ClvmExpr::op(op::QUOTE)), mod_expr],
                    ),
                    ClvmExpr::call_op(op::CONS, [env_prog, ClvmExpr::nil()]),
                ],
            ),
        ],
    )
}


/// Canonical, deterministic CLVM S-Expression AST.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ClvmExpr {
    Atom(Vec<u8>),
    Pair(Box<ClvmExpr>, Box<ClvmExpr>),
}

impl ClvmExpr {
    pub fn nil() -> Self {
        Self::Atom(Vec::new())
    }

    pub fn int(val: i128) -> Self {
        Self::Atom(encode_clvm_int(val))
    }

    pub fn path(path: u128) -> Self {
        assert!(path > 0, "CLVM tree path must be >= 1");
        Self::Atom(encode_clvm_uint(path))
    }

    pub fn op(opcode: u8) -> Self {
        Self::Atom(if opcode == 0 {
            Vec::new()
        } else {
            vec![opcode]
        })
    }

    pub fn pair(first: Self, rest: Self) -> Self {
        Self::Pair(Box::new(first), Box::new(rest))
    }

    /// Proper nil-terminated list `(e0 e1 ... en)`.
    pub fn list(items: impl IntoIterator<Item = Self>) -> Self {
        let vec: Vec<Self> = items.into_iter().collect();
        vec.into_iter()
            .rev()
            .fold(Self::nil(), |acc, item| Self::pair(item, acc))
    }

    /// Improper list `(e0 e1 ... . tail)`.
    pub fn improper_list(items: impl IntoIterator<Item = Self>, tail: Self) -> Self {
        let vec: Vec<Self> = items.into_iter().collect();
        vec.into_iter()
            .rev()
            .fold(tail, |acc, item| Self::pair(item, acc))
    }

    /// Quoted literal `(q . expr)` -> `(1 . expr)`.
    pub fn quote(expr: Self) -> Self {
        // Note: In CLVM, `()` (`nil`) evaluates to itself without quoting!
        if expr.is_nil() {
            Self::nil()
        } else {
            Self::pair(Self::op(op::QUOTE), expr)
        }
    }

    /// Operator call `(opcode arg0 arg1 ...)`.
    pub fn call_op(opcode: u8, args: impl IntoIterator<Item = Self>) -> Self {
        Self::pair(Self::op(opcode), Self::list(args))
    }

    pub fn is_nil(&self) -> bool {
        matches!(self, Self::Atom(bytes) if bytes.is_empty())
    }

    /// Count `(atoms, pairs)` in the tree (matching `chia-dao-v1` benchmark telemetry).
    pub fn count_nodes(&self) -> (usize, usize) {
        match self {
            Self::Atom(_) => (1, 0),
            Self::Pair(l, r) => {
                let (la, lp) = l.count_nodes();
                let (ra, rp) = r.count_nodes();
                (la + ra, 1 + lp + rp)
            }
        }
    }

    /// Compute canonical `sha256tree` Merkle root (`mod_hash`).
    pub fn sha256tree(&self) -> [u8; 32] {
        match self {
            Self::Atom(bytes) => sha256_atom(bytes),
            Self::Pair(left, right) => sha256_pair(&left.sha256tree(), &right.sha256tree()),
        }
    }

    /// Allocate inside `clvmr::Allocator`.
    pub fn to_node_ptr(&self, allocator: &mut Allocator) -> Result<NodePtr, String> {
        match self {
            Self::Atom(bytes) => allocator
                .new_atom(bytes)
                .map_err(|e| format!("clvmr atom alloc error: {e:?}")),
            Self::Pair(left, right) => {
                let l = left.to_node_ptr(allocator)?;
                let r = right.to_node_ptr(allocator)?;
                allocator
                    .new_pair(l, r)
                    .map_err(|e| format!("clvmr pair alloc error: {e:?}"))
            }
        }
    }

    /// Reconstruct `ClvmExpr` from a `clvmr` `NodePtr`.
    pub fn from_node_ptr(allocator: &Allocator, ptr: NodePtr) -> Self {
        match allocator.sexp(ptr) {
            SExp::Atom => Self::Atom(allocator.atom(ptr).as_ref().to_vec()),
            SExp::Pair(l, r) => Self::pair(
                Self::from_node_ptr(allocator, l),
                Self::from_node_ptr(allocator, r),
            ),
        }
    }

    fn ensure_node_ptr_depth_bounded(
        allocator: &Allocator,
        root: NodePtr,
        max_depth: usize,
    ) -> Result<(), String> {
        let mut stack = vec![(root, 0usize)];
        while let Some((ptr, depth)) = stack.pop() {
            if depth > max_depth {
                return Err(format!(
                    "CLVM S-expression nesting depth exceeds limit ({max_depth})"
                ));
            }
            if let SExp::Pair(l, r) = allocator.sexp(ptr) {
                stack.push((r, depth + 1));
                stack.push((l, depth + 1));
            }
        }
        Ok(())
    }

    fn from_node_ptr_bounded(
        allocator: &Allocator,
        ptr: NodePtr,
        depth: usize,
    ) -> Result<Self, String> {
        const MAX_CLVM_DEPTH: usize = 512;
        if depth == 0 {
            Self::ensure_node_ptr_depth_bounded(allocator, ptr, MAX_CLVM_DEPTH)?;
        }
        match allocator.sexp(ptr) {
            SExp::Atom => Ok(Self::Atom(allocator.atom(ptr).as_ref().to_vec())),
            SExp::Pair(l, r) => Ok(Self::pair(
                Self::from_node_ptr_bounded(allocator, l, depth + 1)?,
                Self::from_node_ptr_bounded(allocator, r, depth + 1)?,
            )),
        }
    }

    /// Serialize to canonical Chia consensus binary bytes via `clvmr`.
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let mut allocator = Allocator::new();
        let ptr = self.to_node_ptr(&mut allocator)?;
        node_to_bytes(&allocator, ptr).map_err(|e| format!("clvmr serialize error: {e:?}"))
    }

    pub fn to_hex(&self) -> Result<String, String> {
        Ok(hex::encode(self.to_bytes()?))
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut allocator = Allocator::new();
        let ptr = node_from_bytes(&mut allocator, bytes)
            .map_err(|e| format!("clvmr deserialize error: {e:?}"))?;
        Self::from_node_ptr_bounded(&allocator, ptr, 0)
    }

    pub fn from_hex(hex_str: &str) -> Result<Self, String> {
        let bytes = hex::decode(hex_str.trim()).map_err(|e| format!("invalid hex: {e}"))?;
        Self::from_bytes(&bytes)
    }

    ///Exact serialized byte length without heap-cloning full AST when estimating costs.
    pub fn serialized_len(&self) -> usize {
        match self {
            Self::Atom(b) => serialized_atom_len(b),
            Self::Pair(l, r) => 1 + l.serialized_len() + r.serialized_len(),
        }
    }

    /// Standard Chia currying wrapper: `(a (q . MOD) (c (q . ARG1) (c (q . ARG2) ... 1)))`.
    /// 100% ABI-compatible with `singleton_top_layer_v1_1`, `cat_v2`, and `curry_tree_hash`.
    pub fn curry(&self, args: &[ClvmExpr]) -> Self {
        let env = args.iter().rev().fold(Self::path(1), |rest, arg| {
            Self::call_op(op::CONS, [Self::quote(arg.clone()), rest])
        });
        Self::call_op(op::APPLY, [Self::quote(self.clone()), env])
    }

    /// Readable LISP disassembly for `blue inspect`.
    pub fn disassemble(&self) -> String {
        self.disassemble_pos(false)
    }

    fn disassemble_pos(&self, is_op_head: bool) -> String {
        self.disassemble_ctx(is_op_head, false)
    }

    /// Inside quoted data, opcodes above 36 collide with Chia condition codes
    /// (`CREATE_COIN` 51, announcements 60 to 63), so only core operators get names there.
    fn disassemble_ctx(&self, is_op_head: bool, in_quote: bool) -> String {
        match self {
            Self::Atom(b) if b.is_empty() => "()".to_string(),
            Self::Atom(b)
                if is_op_head
                    && b.len() == 1
                    && opcode_name(b[0]).is_some()
                    && (!in_quote || b[0] <= op::VERIFY) =>
            {
                opcode_name(b[0]).unwrap_or_default().to_string()
            }
            Self::Atom(b) if is_op_head && b.as_slice() == op::SECP256K1_VERIFY => {
                "secp256k1_verify".to_string()
            }
            Self::Atom(b) if is_op_head && b.as_slice() == op::SECP256R1_VERIFY => {
                "secp256r1_verify".to_string()
            }
            Self::Atom(b) => {
                if b.len() <= 8 {
                    format!("{}", decode_clvm_int(b))
                } else {
                    format!("0x{}", hex::encode(b))
                }
            }
            Self::Pair(l, r) => {
                if matches!(l.as_ref(), Self::Atom(b) if b == &[op::QUOTE]) {
                    return format!("(q . {})", r.disassemble_ctx(false, true));
                }
                let mut items = vec![l.disassemble_ctx(true, in_quote)];
                let mut cursor = r.as_ref();
                while let Self::Pair(cl, cr) = cursor {
                    items.push(cl.disassemble_ctx(false, in_quote));
                    cursor = cr.as_ref();
                }
                if cursor.is_nil() {
                    format!("({})", items.join(" "))
                } else {
                    format!(
                        "({} . {})",
                        items.join(" "),
                        cursor.disassemble_ctx(false, in_quote)
                    )
                }
            }
        }
    }
}

/// Exact serialized byte count for a CLVM atom.
pub fn serialized_atom_len(bytes: &[u8]) -> usize {
    if bytes.is_empty() || (bytes.len() == 1 && bytes[0] <= 0x7f) {
        1 // 0x80 or 1-byte inline atom
    } else if bytes.len() < 0x40 {
        1 + bytes.len()
    } else if bytes.len() < 0x2000 {
        2 + bytes.len()
    } else if bytes.len() < 0x10_0000 {
        3 + bytes.len()
    } else {
        4 + bytes.len()
    }
}

/// Domain-separated `sha256tree` atom hash: `SHA256(0x01 || bytes)`.
pub fn sha256_atom(bytes: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update([0x01]);
    hasher.update(bytes);
    hasher.finalize().into()
}

/// Domain-separated `sha256tree` pair hash: `SHA256(0x02 || left || right)`.
pub fn sha256_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update([0x02]);
    hasher.update(left);
    hasher.update(right);
    hasher.finalize().into()
}

/// Compute `curry_tree_hash(mod_hash, arg_tree_hashes)` matching Chia's standard `curry` format.
pub fn curry_tree_hash(mod_hash: &[u8; 32], arg_hashes: &[[u8; 32]]) -> [u8; 32] {
    let h_one = sha256_atom(&[1]);
    let h_two = sha256_atom(&[2]);
    let h_four = sha256_atom(&[4]);
    let h_nil = sha256_atom(&[]);

    let env_hash = arg_hashes.iter().rev().fold(h_one, |rest_hash, arg_h| {
        let quoted_arg = sha256_pair(&h_one, arg_h);
        let cons_args = sha256_pair(&quoted_arg, &sha256_pair(&rest_hash, &h_nil));
        sha256_pair(&h_four, &cons_args)
    });

    let quoted_mod = sha256_pair(&h_one, mod_hash);
    let apply_args = sha256_pair(&quoted_mod, &sha256_pair(&env_hash, &h_nil));
    sha256_pair(&h_two, &apply_args)
}

/// Checked `O(1)` CLVM path composition: navigate `(f node)` at `path`, returning `None` on `u128` overflow.
#[inline]
pub fn checked_path_first(path: u128) -> Option<u128> {
    if path == 0 {
        return None;
    }
    let shift = 127u32.checked_sub(path.leading_zeros())?;
    if shift >= 127 {
        return None;
    }
    let msb = 1u128.checked_shl(shift)?;
    path.checked_add(msb)
}

/// Checked `O(1)` CLVM path composition: navigate `(r node)` at `path`, returning `None` on `u128` overflow.
#[inline]
pub fn checked_path_rest(path: u128) -> Option<u128> {
    if path == 0 {
        return None;
    }
    let shift = 127u32.checked_sub(path.leading_zeros())?;
    let msb2 = 1u128.checked_shl(shift.checked_add(1)?)?;
    path.checked_add(msb2)
}

/// Closed-form `O(1)` CLVM path composition: navigate `(f node)` at `path`.
#[inline]
pub fn path_first(path: u128) -> u128 {
    debug_assert!(path >= 1);
    checked_path_first(path).expect("CLVM tree path depth exceeded 127 bits in path_first")
}

/// Closed-form `O(1)` CLVM path composition: navigate `(r node)` at `path`.
#[inline]
pub fn path_rest(path: u128) -> u128 {
    debug_assert!(path >= 1);
    checked_path_rest(path).expect("CLVM tree path depth exceeded 127 bits in path_rest")
}

/// Encode signed `i128` into minimal big-endian two's-complement CLVM atom bytes.
pub fn encode_clvm_int(val: i128) -> Vec<u8> {
    if val == 0 {
        return Vec::new();
    }
    let bytes = val.to_be_bytes();
    if val > 0 {
        let first_nz = bytes.iter().position(|&b| b != 0).unwrap_or(15);
        if bytes[first_nz] & 0x80 != 0 {
            let mut out = Vec::with_capacity(16 - first_nz + 1);
            out.push(0x00);
            out.extend_from_slice(&bytes[first_nz..]);
            out
        } else {
            bytes[first_nz..].to_vec()
        }
    } else {
        let mut start = 0;
        while start < 15 && bytes[start] == 0xff && (bytes[start + 1] & 0x80 != 0) {
            start += 1;
        }
        bytes[start..].to_vec()
    }
}

/// Encode positive tree path (`u128`) as positive minimal CLVM integer bytes.
pub fn encode_clvm_uint(val: u128) -> Vec<u8> {
    if val == 0 {
        return Vec::new();
    }
    let bytes = val.to_be_bytes();
    let first_nz = bytes.iter().position(|&b| b != 0).unwrap_or(15);
    if bytes[first_nz] & 0x80 != 0 {
        let mut out = Vec::with_capacity(16 - first_nz + 1);
        out.push(0x00);
        out.extend_from_slice(&bytes[first_nz..]);
        out
    } else {
        bytes[first_nz..].to_vec()
    }
}

/// Losslessly decode big-endian two's-complement CLVM bytes to `i128`, returning `None`
/// whenever the value does not fit in signed 128-bit `[-2^127, 2^127 - 1]`.
pub fn try_decode_clvm_int(bytes: &[u8]) -> Option<i128> {
    if bytes.is_empty() {
        return Some(0);
    }
    let is_neg = bytes[0] & 0x80 != 0;
    let sign_ext = if is_neg { 0xff } else { 0x00 };
    // Strip redundant leading sign-extension bytes first so non-minimal encodings decode losslessly
    let mut start = 0usize;
    while start + 1 < bytes.len()
        && bytes[start] == sign_ext
        && ((bytes[start + 1] & 0x80 != 0) == is_neg)
    {
        start += 1;
    }
    let min_slice = &bytes[start..];
    if min_slice.len() > 16 {
        return None;
    }
    let mut buf = [sign_ext; 16];
    buf[16 - min_slice.len()..].copy_from_slice(min_slice);
    Some(i128::from_be_bytes(buf))
}

/// Decode minimal big-endian two's-complement CLVM bytes to `i128`.
pub fn decode_clvm_int(bytes: &[u8]) -> i128 {
    if bytes.is_empty() {
        return 0;
    }
    let sign_ext = if bytes[0] & 0x80 != 0 { 0xff } else { 0x00 };
    let mut buf = [sign_ext; 16];
    let copy_len = bytes.len().min(16);
    buf[16 - copy_len..].copy_from_slice(&bytes[bytes.len() - copy_len..]);
    i128::from_be_bytes(buf)
}

// ============================================================================
// Frequency-Weighted Huffman Binary-Tree Environment Layout (Decision D6)
// ============================================================================

/// Shape of a Huffman binary cons-tree environment for internal function frames.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EnvTreeLayout {
    Empty,
    Leaf(String),
    Branch(Box<EnvTreeLayout>, Box<EnvTreeLayout>),
}

#[derive(Debug, Clone, Eq, PartialEq)]
struct HuffmanNode {
    weight: u64,
    height: usize,
    tie_breaker: String,
    tree: EnvTreeLayout,
}

impl Ord for HuffmanNode {
    fn cmp(&self, other: &Self) -> Ordering {
        // Min-heap by weight, then smaller subtree height (preventing >=128 3-byte path cliff!), then tie-breaker
        other
            .weight
            .cmp(&self.weight)
            .then_with(|| other.height.cmp(&self.height))
            .then_with(|| other.tie_breaker.cmp(&self.tie_breaker))
    }
}

impl PartialOrd for HuffmanNode {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl EnvTreeLayout {
    /// Build a 100% deterministic Huffman binary cons-tree minimizing `sum(freq * path_depth)`.
    /// Keeps up to 64 variables inside 1-byte CLVM path atoms (`path <= 127`) instead of
    /// right-leaning lists that jump to 3-byte paths (`>= 128`) after just 6 variables!
    pub fn build_huffman(var_weights: &BTreeMap<String, u64>) -> Self {
        if var_weights.is_empty() {
            return Self::Empty;
        }
        let enforce_depth_6 = var_weights.len() <= 64;
        let mut nodes: Vec<HuffmanNode> = var_weights
            .iter()
            .map(|(name, &weight)| HuffmanNode {
                weight: weight.max(1),
                height: 0,
                tie_breaker: name.clone(),
                tree: Self::Leaf(name.clone()),
            })
            .collect();

        // Kraft-capacity invariant for Depth-6 Length-Limited CLVM Huffman Trees:
        // Maintaining `sum(2^h_i) <= 64` inductively guarantees all `<= 64` variables
        // land at depth `<= 6` (`path <= 127` -> 1 serialized byte, avoiding the 3-byte `>= 128` cliff!).
        let mut kraft_slots: usize = nodes.len();

        while nodes.len() > 1 {
            // Sort ascending by (weight, height, tie_breaker)
            nodes.sort_by(|a, b| {
                a.weight
                    .cmp(&b.weight)
                    .then_with(|| a.height.cmp(&b.height))
                    .then_with(|| a.tie_breaker.cmp(&b.tie_breaker))
            });

            let mut best_pair = (0usize, 1usize);
            if enforce_depth_6 {
                'outer: for i in 0..nodes.len() {
                    for j in (i + 1)..nodes.len() {
                        let h1 = nodes[i].height;
                        let h2 = nodes[j].height;
                        let h_new = h1.max(h2) + 1;
                        if h_new <= 6 {
                            let new_slots =
                                kraft_slots - (1usize << h1) - (1usize << h2) + (1usize << h_new);
                            if new_slots <= 64 {
                                best_pair = (i, j);
                                break 'outer;
                            }
                        }
                    }
                }
            }

            let (i, j) = best_pair;
            let right = nodes.remove(j);
            let left = nodes.remove(i);
            let h_new = left.height.max(right.height) + 1;
            if enforce_depth_6 {
                kraft_slots = kraft_slots - (1usize << left.height) - (1usize << right.height)
                    + (1usize << h_new);
            }
            let tie = format!("({}:{})", left.tie_breaker, right.tie_breaker);
            nodes.push(HuffmanNode {
                weight: left.weight + right.weight,
                height: h_new,
                tie_breaker: tie,
                tree: Self::Branch(Box::new(left.tree), Box::new(right.tree)),
            });
        }
        nodes.pop().unwrap().tree
    }

    /// Standard Chia right-leaning cons-spine `(v0 . (v1 . ... . ()))` or improper tail.
    pub fn build_chia_spine(vars: &[String], improper_tail: bool) -> Self {
        if vars.is_empty() {
            return Self::Empty;
        }
        if improper_tail && vars.len() == 1 {
            return Self::Leaf(vars[0].clone());
        }
        let mut iter = vars.iter().rev();
        let mut acc = if improper_tail {
            Self::Leaf(iter.next().unwrap().clone())
        } else {
            Self::Empty
        };
        for name in iter {
            acc = Self::Branch(Box::new(Self::Leaf(name.clone())), Box::new(acc));
        }
        acc
    }

    /// Compute exact CLVM tree paths (`u128`) for every variable rooted at `base_path`.
    pub fn assign_paths(&self, base_path: u128, out: &mut BTreeMap<String, u128>) {
        match self {
            Self::Empty => {}
            Self::Leaf(name) => {
                out.insert(name.clone(), base_path);
            }
            Self::Branch(left, right) => {
                left.assign_paths(path_first(base_path), out);
                right.assign_paths(path_rest(base_path), out);
            }
        }
    }

    /// Emit CLVM `(c ...)` constructor expression building this frame from variable expressions.
    pub fn build_frame_expr(&self, bindings: &BTreeMap<String, ClvmExpr>) -> ClvmExpr {
        match self {
            Self::Empty => ClvmExpr::nil(),
            Self::Leaf(name) => bindings.get(name).cloned().unwrap_or_else(ClvmExpr::nil),
            Self::Branch(left, right) => ClvmExpr::call_op(
                op::CONS,
                [
                    left.build_frame_expr(bindings),
                    right.build_frame_expr(bindings),
                ],
            ),
        }
    }
}

// ============================================================================
// Consensus-Exact `clvmr` Execution & Mempool Cost Profiler
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpendMetrics {
    pub puzzle_bytes: usize,
    pub exec_cost: u64,
    pub byte_cost: u64,
    pub total_mempool_cost: u64,
    pub output: ClvmExpr,
}

/// Decode a canonical non-negative `u64` CLVM atom per `CHIP-0068` (`clvm_rs#896`):
/// - Must be an atom (not a pair).
/// - Negative values (`bytes[0] & 0x80 != 0`) fault.
/// - Non-canonical leading zeros (`[0x00]` instead of `[]`, or `[0x00, b, ...]` where `b & 0x80 == 0`) fault.
/// - Magnitude must fit in `<= 8` bytes (`0..=u64::MAX`).
fn decode_chip0068_canonical_u64(
    allocator: &Allocator,
    node: NodePtr,
    op_ptr: NodePtr,
) -> Result<u64, EvalErr> {
    let SExp::Atom = allocator.sexp(node) else {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify cost must be an atom".to_string(),
        ));
    };
    let atom = allocator.atom(node);
    let b = atom.as_ref();
    if b.is_empty() {
        return Ok(0);
    }
    if (b[0] & 0x80) != 0 {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify cost must not be negative".to_string(),
        ));
    }
    if b.len() == 1 && b[0] == 0 {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify cost is not canonical".to_string(),
        ));
    }
    if b.len() >= 2 && b[0] == 0 && (b[1] & 0x80) == 0 {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify cost is not canonical".to_string(),
        ));
    }
    let mag = if b[0] == 0 { &b[1..] } else { b };
    if mag.len() > 8 {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify cost exceeds u64::MAX".to_string(),
        ));
    }
    let mut buf = [0u8; 8];
    buf[8 - mag.len()..].copy_from_slice(mag);
    Ok(u64::from_be_bytes(buf))
}

/// Evaluate `CHIP-0068` `(verify COST INDEX ARG ...)` (`opcode 37`, enabled on `ClvmTarget::Hf2`).
fn eval_chip0068_verify(
    allocator: &mut Allocator,
    op_ptr: NodePtr,
    args: NodePtr,
    max_cost: Cost,
    flags: ClvmFlags,
) -> Response {
    let mut arg_ptrs = Vec::new();
    let mut cursor = args;
    while let SExp::Pair(head, tail) = allocator.sexp(cursor) {
        arg_ptrs.push(head);
        cursor = tail;
    }
    if arg_ptrs.len() < 2 {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify takes at least 2 arguments".to_string(),
        ));
    }

    let cost = decode_chip0068_canonical_u64(allocator, arg_ptrs[0], op_ptr)?;
    if cost < op::VERIFY_MIN_COST {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            format!("verify cost must be >= {}", op::VERIFY_MIN_COST),
        ));
    }
    if cost > max_cost {
        return Err(EvalErr::CostExceeded);
    }

    let SExp::Atom = allocator.sexp(arg_ptrs[1]) else {
        return Err(EvalErr::InvalidOpArg(
            op_ptr,
            "verify index must be an atom".to_string(),
        ));
    };
    let index_bytes = allocator.atom(arg_ptrs[1]).as_ref().to_vec();

    match index_bytes.as_slice() {
        b"sha256" => {
            if arg_ptrs.len() != 4 {
                return Err(EvalErr::InvalidOpArg(
                    op_ptr,
                    "verify 'sha256' expects (verify cost \"sha256\" preimage expected32)"
                        .to_string(),
                ));
            }
            let (SExp::Atom, SExp::Atom) =
                (allocator.sexp(arg_ptrs[2]), allocator.sexp(arg_ptrs[3]))
            else {
                return Err(EvalErr::InvalidOpArg(
                    op_ptr,
                    "verify 'sha256' arguments must be atoms".to_string(),
                ));
            };
            let preimage = allocator.atom(arg_ptrs[2]);
            let expected = allocator.atom(arg_ptrs[3]);
            let digest = Sha256::digest(preimage.as_ref());
            if digest.as_slice() != expected.as_ref() {
                return Err(EvalErr::InvalidOpArg(
                    op_ptr,
                    "verify 'sha256' digest mismatch".to_string(),
                ));
            }
        }
        b"shrincs" => {
            if arg_ptrs.len() != 5 {
                return Err(EvalErr::InvalidOpArg(
                    op_ptr,
                    "verify 'shrincs' expects (verify cost \"shrincs\" pubkey48 msg32 sig)"
                        .to_string(),
                ));
            }
            let (SExp::Atom, SExp::Atom, SExp::Atom) = (
                allocator.sexp(arg_ptrs[2]),
                allocator.sexp(arg_ptrs[3]),
                allocator.sexp(arg_ptrs[4]),
            ) else {
                return Err(EvalErr::InvalidOpArg(
                    op_ptr,
                    "verify 'shrincs' arguments must be atoms".to_string(),
                ));
            };
            let pk = allocator.atom(arg_ptrs[2]).as_ref().to_vec();
            let msg = allocator.atom(arg_ptrs[3]).as_ref().to_vec();
            let sig = allocator.atom(arg_ptrs[4]).as_ref().to_vec();
            if let Err(reason) = shrincs::verify_shrincs_raw(&pk, &msg, &sig) {
                return Err(EvalErr::InvalidOpArg(
                    op_ptr,
                    format!("verify 'shrincs' failed: {reason}"),
                ));
            }
        }
        _ => {
            if flags.contains(ClvmFlags::NO_UNKNOWN_OPS) {
                return Err(EvalErr::Unimplemented(op_ptr));
            }
        }
    }

    Ok(Reduction(cost, allocator.nil()))
}

struct BlueChiaDialect {
    inner: ChiaDialect,
    target: ClvmTarget,
}

impl BlueChiaDialect {
    fn new(target: ClvmTarget, flags: ClvmFlags) -> Self {
        Self {
            inner: ChiaDialect::new(flags),
            target,
        }
    }
}

impl Dialect for BlueChiaDialect {
    fn quote_kw(&self) -> u32 {
        self.inner.quote_kw()
    }

    fn apply_kw(&self) -> u32 {
        self.inner.apply_kw()
    }

    fn softfork_kw(&self) -> u32 {
        self.inner.softfork_kw()
    }

    fn softfork_extension(&self, ext: u32) -> OperatorSet {
        self.inner.softfork_extension(ext)
    }

    fn flags(&self) -> ClvmFlags {
        self.inner.flags()
    }

    fn gc_candidate(&self, allocator: &Allocator, op: NodePtr) -> bool {
        self.inner.gc_candidate(allocator, op)
    }

    fn allow_unknown_ops(&self) -> bool {
        self.inner.allow_unknown_ops()
    }

    fn op(
        &self,
        allocator: &mut Allocator,
        op: NodePtr,
        args: NodePtr,
        max_cost: Cost,
        extensions: OperatorSet,
    ) -> Response {
        if self.target == ClvmTarget::Hf2
            && extensions == OperatorSet::Default
            && matches!(allocator.sexp(op), SExp::Atom)
            && allocator.atom(op).as_ref() == [op::VERIFY]
        {
            return eval_chip0068_verify(allocator, op, args, max_cost, self.inner.flags());
        }
        self.inner.op(allocator, op, args, max_cost, extensions)
    }
}

/// Execute `puzzle` (optionally curried beforehand) against `solution` using Chia's
/// consensus `ChiaDialect` (`clvmr 0.22.0` + `CHIP-0068` on `ClvmTarget::Hf2`) and return exact execution and mempool costs.
pub fn execute_puzzle(
    puzzle: &ClvmExpr,
    solution: &ClvmExpr,
    unroll_base_puzzle_bytes: Option<usize>,
) -> Result<SpendMetrics, String> {
    let target = active_target();
    execute_puzzle_with_target_and_flags(
        puzzle,
        solution,
        unroll_base_puzzle_bytes,
        target,
        target.flags(),
        MAX_BLOCK_COST as Cost,
    )
}

/// Execute `puzzle` against `solution` with explicit `ClvmTarget`, `ClvmFlags`, and `max_cost` budget.
pub fn execute_puzzle_with_target_and_flags(
    puzzle: &ClvmExpr,
    solution: &ClvmExpr,
    unroll_base_puzzle_bytes: Option<usize>,
    target: ClvmTarget,
    flags: ClvmFlags,
    max_cost: Cost,
) -> Result<SpendMetrics, String> {
    let mut allocator = Allocator::new();
    let puzzle_ptr = puzzle.to_node_ptr(&mut allocator)?;
    let sol_ptr = solution.to_node_ptr(&mut allocator)?;

    let dialect = BlueChiaDialect::new(target, flags);
    let reduction = run_program(&mut allocator, &dialect, puzzle_ptr, sol_ptr, max_cost)
        .map_err(|e| format!("CLVM execution raised/failed: {e:?}"))?;

    let puzzle_bytes = unroll_base_puzzle_bytes.unwrap_or_else(|| puzzle.serialized_len());
    let sol_bytes = solution.serialized_len();
    let byte_cost = ((puzzle_bytes + sol_bytes) as u64) * COST_PER_BYTE;
    let exec_cost = reduction.0;
    let output = ClvmExpr::from_node_ptr(&allocator, reduction.1);

    Ok(SpendMetrics {
        puzzle_bytes,
        exec_cost,
        byte_cost,
        total_mempool_cost: exec_cost + byte_cost,
        output,
    })
}

// ============================================================================
// Reverse-Causality CLVM Time-Warp Stepper (`TracingChiaDialect`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct OpcodeCostBucket {
    pub count: usize,
    pub total_cost: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CausalReductionStep {
    pub step_index: usize,
    pub op_name: String,
    pub opcode_hex: String,
    pub args_preview: Vec<String>,
    pub result_preview: String,
    pub step_cost: u64,
    pub cumulative_op_cost: u64,
    pub parent_steps: Vec<usize>,
    pub input_solution_paths: Vec<u128>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub condition_tag: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct EmittedConditionProvenance {
    pub condition_index: usize,
    pub condition_code: i128,
    pub condition_name: String,
    pub condition_sexp: String,
    pub producer_step: Option<usize>,
    pub spine_step: Option<usize>,
    pub reverse_causal_steps: Vec<usize>,
    pub origin_solution_paths: Vec<u128>,
    pub causal_op_cost: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CausalExecutionTrace {
    pub puzzle_bytes: usize,
    pub solution_bytes: usize,
    pub exec_cost: u64,
    pub operator_cost_total: u64,
    pub vm_traversal_cost: u64,
    pub byte_cost: u64,
    pub total_mempool_cost: u64,
    pub total_ops_executed: usize,
    pub truncated: bool,
    pub output_disassembly: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub halted_error: Option<String>,
    pub opcode_histogram: BTreeMap<String, OpcodeCostBucket>,
    pub emitted_conditions: Vec<EmittedConditionProvenance>,
    pub steps: Vec<CausalReductionStep>,
}

pub fn chia_condition_name(code: i128) -> Option<&'static str> {
    match code {
        -113 => Some("MELT_SINGLETON"),
        1 => Some("REMARK"),
        49 => Some("AGG_SIG_UNSAFE"),
        50 => Some("AGG_SIG_ME"),
        51 => Some("CREATE_COIN"),
        52 => Some("RESERVE_FEE"),
        60 => Some("CREATE_COIN_ANNOUNCEMENT"),
        61 => Some("ASSERT_COIN_ANNOUNCEMENT"),
        62 => Some("CREATE_PUZZLE_ANNOUNCEMENT"),
        63 => Some("ASSERT_PUZZLE_ANNOUNCEMENT"),
        64 => Some("ASSERT_CONCURRENT_SPEND"),
        65 => Some("ASSERT_CONCURRENT_PUZZLE"),
        66 => Some("SEND_MESSAGE"),
        67 => Some("RECEIVE_MESSAGE"),
        70 => Some("ASSERT_MY_COIN_ID"),
        71 => Some("ASSERT_MY_PARENT_ID"),
        72 => Some("ASSERT_MY_PUZZLEHASH"),
        73 => Some("ASSERT_MY_AMOUNT"),
        74 => Some("ASSERT_MY_BIRTH_SECONDS"),
        75 => Some("ASSERT_MY_BIRTH_HEIGHT"),
        76 => Some("ASSERT_EPHEMERAL"),
        80 => Some("ASSERT_SECONDS_RELATIVE"),
        81 => Some("ASSERT_SECONDS_ABSOLUTE"),
        82 => Some("ASSERT_HEIGHT_RELATIVE"),
        83 => Some("ASSERT_HEIGHT_ABSOLUTE"),
        84 => Some("ASSERT_BEFORE_SECONDS_RELATIVE"),
        85 => Some("ASSERT_BEFORE_SECONDS_ABSOLUTE"),
        86 => Some("ASSERT_BEFORE_HEIGHT_RELATIVE"),
        87 => Some("ASSERT_BEFORE_HEIGHT_ABSOLUTE"),
        90 => Some("SOFTFORK"),
        _ => None,
    }
}

fn decode_op_label(op_bytes: &[u8]) -> (String, String) {
    let hex_str = if op_bytes.is_empty() {
        "0x00".to_string()
    } else {
        format!("0x{}", hex::encode(op_bytes))
    };
    let name = if op_bytes.len() == 1 {
        match opcode_name(op_bytes[0]) {
            Some(n) => n.to_string(),
            None => return (format!("op_{}", op_bytes[0]), hex_str),
        }
    } else if op_bytes == op::SECP256K1_VERIFY {
        "secp256k1_verify".to_string()
    } else if op_bytes == op::SECP256R1_VERIFY {
        "secp256r1_verify".to_string()
    } else {
        hex_str.clone()
    };
    (name, hex_str)
}

fn preview_node(allocator: &Allocator, ptr: NodePtr, max_chars: usize) -> String {
    fn fmt_rec(allocator: &Allocator, ptr: NodePtr, depth: usize) -> String {
        if depth > 4 {
            return "...".to_string();
        }
        match allocator.sexp(ptr) {
            SExp::Atom => {
                let atom = allocator.atom(ptr);
                let b = atom.as_ref();
                if b.is_empty() {
                    "()".to_string()
                } else if b.len() <= 8 {
                    format!("{}", decode_clvm_int(b))
                } else if b.len() <= 10 {
                    format!("0x{}", hex::encode(b))
                } else {
                    let h = hex::encode(b);
                    format!("0x{}..{}", &h[..10], &h[h.len() - 6..])
                }
            }
            SExp::Pair(l, r) => {
                let mut items = vec![fmt_rec(allocator, l, depth + 1)];
                let mut cur = r;
                let mut count = 0usize;
                while let SExp::Pair(cl, cr) = allocator.sexp(cur) {
                    if count >= 4 {
                        items.push("...".to_string());
                        cur = allocator.nil();
                        break;
                    }
                    items.push(fmt_rec(allocator, cl, depth + 1));
                    cur = cr;
                    count += 1;
                }
                let is_nil = matches!(allocator.sexp(cur), SExp::Atom)
                    && allocator.atom(cur).as_ref().is_empty();
                if is_nil {
                    format!("({})", items.join(" "))
                } else {
                    format!(
                        "({} . {})",
                        items.join(" "),
                        fmt_rec(allocator, cur, depth + 1)
                    )
                }
            }
        }
    }

    let raw = fmt_rec(allocator, ptr, 0);
    if raw.len() <= max_chars {
        raw
    } else {
        format!("{}...", &raw[..max_chars.saturating_sub(3)])
    }
}

fn should_track_node_identity(allocator: &Allocator, ptr: NodePtr) -> bool {
    match allocator.sexp(ptr) {
        SExp::Pair(_, _) => true,
        SExp::Atom => allocator.atom(ptr).as_ref().len() >= 2,
    }
}

fn index_solution_subtrees(
    allocator: &Allocator,
    ptr: NodePtr,
    path: u128,
    depth: usize,
    out: &mut HashMap<NodePtr, u128>,
) {
    if depth > 14 || out.len() >= 2048 {
        return;
    }
    match allocator.sexp(ptr) {
        SExp::Atom => {
            if !allocator.atom(ptr).as_ref().is_empty()
                && (allocator.atom(ptr).as_ref().len() >= 2 || depth <= 4)
            {
                out.entry(ptr).or_insert(path);
            }
        }
        SExp::Pair(l, r) => {
            out.entry(ptr).or_insert(path);
            index_solution_subtrees(allocator, l, path_first(path), depth + 1, out);
            index_solution_subtrees(allocator, r, path_rest(path), depth + 1, out);
        }
    }
}

struct TraceState {
    cumulative_op_cost: u64,
    steps: Vec<CausalReductionStep>,
    producer_by_node: HashMap<NodePtr, usize>,
    solution_paths: HashMap<NodePtr, u128>,
    histogram: BTreeMap<String, OpcodeCostBucket>,
}

struct TracingChiaDialect {
    inner: BlueChiaDialect,
    state: RefCell<TraceState>,
}

impl Dialect for TracingChiaDialect {
    fn quote_kw(&self) -> u32 {
        self.inner.quote_kw()
    }

    fn apply_kw(&self) -> u32 {
        self.inner.apply_kw()
    }

    fn softfork_kw(&self) -> u32 {
        self.inner.softfork_kw()
    }

    fn softfork_extension(&self, ext: u32) -> OperatorSet {
        self.inner.softfork_extension(ext)
    }

    fn flags(&self) -> ClvmFlags {
        self.inner.flags()
    }

    fn gc_candidate(&self, _allocator: &Allocator, _op: NodePtr) -> bool {
        // Keep intermediate NodePtr handles stable for exact causal provenance tracking.
        false
    }

    fn allow_unknown_ops(&self) -> bool {
        self.inner.allow_unknown_ops()
    }

    fn op(
        &self,
        allocator: &mut Allocator,
        op: NodePtr,
        args: NodePtr,
        max_cost: Cost,
        extensions: OperatorSet,
    ) -> Response {
        let op_bytes = match allocator.sexp(op) {
            SExp::Atom => allocator.atom(op).as_ref().to_vec(),
            SExp::Pair(_, _) => Vec::new(),
        };
        let (op_name, opcode_hex) = decode_op_label(&op_bytes);

        let mut args_preview = Vec::new();
        let mut arg_ptrs = Vec::new();
        let mut cursor = args;
        let mut arg_idx = 0usize;
        while let SExp::Pair(head, tail) = allocator.sexp(cursor) {
            arg_ptrs.push(head);
            if arg_idx < 6 {
                args_preview.push(preview_node(allocator, head, 72));
            }
            cursor = tail;
            arg_idx += 1;
            if arg_idx >= 32 {
                break;
            }
        }

        let resp = self.inner.op(allocator, op, args, max_cost, extensions);
        if let Ok(Reduction(step_cost, out_ptr)) = &resp {
            let mut st = self.state.borrow_mut();
            let step_index = st.steps.len();
            st.cumulative_op_cost = st.cumulative_op_cost.saturating_add(*step_cost);
            let cumulative_op_cost = st.cumulative_op_cost;

            let bucket = st
                .histogram
                .entry(op_name.clone())
                .or_insert(OpcodeCostBucket {
                    count: 0,
                    total_cost: 0,
                });
            bucket.count += 1;
            bucket.total_cost = bucket.total_cost.saturating_add(*step_cost);

            let mut parent_steps = Vec::new();
            let mut input_solution_paths = Vec::new();
            for &ap in &arg_ptrs {
                if let Some(&p_step) = st.producer_by_node.get(&ap) {
                    if !parent_steps.contains(&p_step) {
                        parent_steps.push(p_step);
                    }
                } else if let SExp::Pair(al, ar) = allocator.sexp(ap) {
                    for child in [al, ar] {
                        if let Some(&p_step) = st.producer_by_node.get(&child) {
                            if !parent_steps.contains(&p_step) {
                                parent_steps.push(p_step);
                            }
                        }
                    }
                }
                if let Some(&sol_p) = st.solution_paths.get(&ap) {
                    if !input_solution_paths.contains(&sol_p) {
                        input_solution_paths.push(sol_p);
                    }
                }
            }

            if should_track_node_identity(allocator, *out_ptr) {
                st.producer_by_node.insert(*out_ptr, step_index);
            }

            let result_preview = preview_node(allocator, *out_ptr, 96);
            st.steps.push(CausalReductionStep {
                step_index,
                op_name,
                opcode_hex,
                args_preview,
                result_preview,
                step_cost: *step_cost,
                cumulative_op_cost,
                parent_steps,
                input_solution_paths,
                condition_tag: None,
            });
        }
        resp
    }
}

/// Execute `puzzle` against `solution` on `clvmr 0.22.0` while recording full causal
/// operator provenance and reverse-causality chains from every emitted Chia condition.
pub fn trace_puzzle_execution(
    puzzle: &ClvmExpr,
    solution: &ClvmExpr,
    unroll_base_puzzle_bytes: Option<usize>,
    max_returned_steps: usize,
) -> Result<CausalExecutionTrace, String> {
    trace_puzzle_execution_internal(puzzle, solution, unroll_base_puzzle_bytes, max_returned_steps, false)
}

/// Resilient direct-puzzle tracer: executes `puzzle` against `solution` on `clvmr 0.22.0`
/// and preserves all causal reduction steps executed prior to an on-chain `(x)` guard revert
/// or solution structural mismatch instead of discarding the trace.
pub fn trace_puzzle_execution_resilient(
    puzzle: &ClvmExpr,
    solution: &ClvmExpr,
    unroll_base_puzzle_bytes: Option<usize>,
    max_returned_steps: usize,
) -> Result<CausalExecutionTrace, String> {
    trace_puzzle_execution_internal(puzzle, solution, unroll_base_puzzle_bytes, max_returned_steps, true)
}

fn format_friendly_clvm_halt(raw_err: &str, steps_executed: usize) -> String {
    if raw_err.contains("Raise") {
        format!(
            "On-chain assertion guard halted via CLVM (x) raise after {steps_executed} operator steps (sample or custom solution did not satisfy an invariant, signature, or lineage check)."
        )
    } else if raw_err.contains("PathIntoAtom") {
        format!(
            "CLVM PathIntoAtom after {steps_executed} operator steps: solution tree has an atom where a cons pair/tuple was expected."
        )
    } else {
        format!("CLVM execution halted after {steps_executed} operator steps: {raw_err}")
    }
}

fn trace_puzzle_execution_internal(
    puzzle: &ClvmExpr,
    solution: &ClvmExpr,
    unroll_base_puzzle_bytes: Option<usize>,
    max_returned_steps: usize,
    allow_halt: bool,
) -> Result<CausalExecutionTrace, String> {
    let mut allocator = Allocator::new();
    let puzzle_ptr = puzzle.to_node_ptr(&mut allocator)?;
    let sol_ptr = solution.to_node_ptr(&mut allocator)?;

    let mut solution_paths = HashMap::new();
    index_solution_subtrees(&allocator, sol_ptr, 1, 0, &mut solution_paths);

    let target = active_target();
    let tracer = TracingChiaDialect {
        inner: BlueChiaDialect::new(target, target.flags()),
        state: RefCell::new(TraceState {
            cumulative_op_cost: 0,
            steps: Vec::new(),
            producer_by_node: HashMap::new(),
            solution_paths,
            histogram: BTreeMap::new(),
        }),
    };

    let run_res = run_program(
        &mut allocator,
        &tracer,
        puzzle_ptr,
        sol_ptr,
        MAX_BLOCK_COST as Cost,
    );

    let mut st = tracer.state.into_inner();
    let total_ops_executed = st.steps.len();
    let operator_cost_total = st.cumulative_op_cost;

    let (exec_cost, out_ptr_opt, output_disassembly, halted_error) = match run_res {
        Ok(Reduction(cost, ptr)) => {
            let out_expr = ClvmExpr::from_node_ptr(&allocator, ptr);
            (cost, Some(ptr), out_expr.disassemble(), None)
        }
        Err(e) => {
            let raw = format!("{e:?}");
            if !allow_halt {
                return Err(format!("CLVM execution raised/failed: {raw}"));
            }
            let friendly = format_friendly_clvm_halt(&raw, total_ops_executed);
            (
                operator_cost_total,
                None,
                format!(";; HALTED: {friendly}"),
                Some(friendly),
            )
        }
    };

    let vm_traversal_cost = exec_cost.saturating_sub(operator_cost_total);

    // Walk top-level condition spine `(cond_0 cond_1 ...)` and compute Reverse-Causality cones
    let mut emitted_conditions = Vec::new();
    let mut protected_steps = BTreeSet::new();
    let mut spine_cursor = out_ptr_opt.unwrap_or_else(|| allocator.nil());
    let mut cond_idx = 0usize;

    while let SExp::Pair(cond_ptr, next_spine_ptr) = allocator.sexp(spine_cursor) {
        let spine_step = st.producer_by_node.get(&spine_cursor).copied();
        let producer_step = st.producer_by_node.get(&cond_ptr).copied();

        let (condition_code, condition_name) = match allocator.sexp(cond_ptr) {
            SExp::Pair(code_ptr, _) => match allocator.sexp(code_ptr) {
                SExp::Atom => {
                    let code = decode_clvm_int(allocator.atom(code_ptr).as_ref());
                    let label = chia_condition_name(code)
                        .map(|s| s.to_string())
                        .unwrap_or_else(|| format!("CONDITION_{code}"));
                    (code, label)
                }
                SExp::Pair(_, _) => (0, "COMPOUND_OUTPUT".to_string()),
            },
            SExp::Atom => (0, "ATOM_OUTPUT".to_string()),
        };

        if let Some(p_idx) = producer_step {
            if let Some(step) = st.steps.get_mut(p_idx) {
                step.condition_tag = Some(format!("{condition_name} ({condition_code})"));
            }
        }
        if let Some(s_idx) = spine_step {
            if Some(s_idx) != producer_step {
                if let Some(step) = st.steps.get_mut(s_idx) {
                    if step.condition_tag.is_none() {
                        step.condition_tag = Some(format!("SPINE_EMIT -> {condition_name}"));
                    }
                }
            }
        }

        // BFS/DFS backwards from (spine_step, producer_step) to gather full causal cone
        let mut cone = BTreeSet::new();
        let mut stack = Vec::new();
        if let Some(s_idx) = spine_step {
            stack.push(s_idx);
        }
        if let Some(p_idx) = producer_step {
            stack.push(p_idx);
        }
        while let Some(curr) = stack.pop() {
            if cone.insert(curr) {
                if let Some(step_ref) = st.steps.get(curr) {
                    for &parent in &step_ref.parent_steps {
                        if !cone.contains(&parent) {
                            stack.push(parent);
                        }
                    }
                }
            }
        }

        let reverse_causal_steps: Vec<usize> = cone.iter().rev().copied().collect();
        let mut origin_paths_set = BTreeSet::new();
        let mut causal_op_cost = 0u64;
        for &idx in &reverse_causal_steps {
            protected_steps.insert(idx);
            if let Some(step_ref) = st.steps.get(idx) {
                causal_op_cost = causal_op_cost.saturating_add(step_ref.step_cost);
                for &sp in &step_ref.input_solution_paths {
                    origin_paths_set.insert(sp);
                }
            }
        }

        let cond_expr = ClvmExpr::from_node_ptr(&allocator, cond_ptr);
        emitted_conditions.push(EmittedConditionProvenance {
            condition_index: cond_idx,
            condition_code,
            condition_name,
            condition_sexp: cond_expr.disassemble(),
            producer_step,
            spine_step,
            reverse_causal_steps,
            origin_solution_paths: origin_paths_set.into_iter().collect(),
            causal_op_cost,
        });

        spine_cursor = next_spine_ptr;
        cond_idx += 1;
        if cond_idx >= 128 {
            break;
        }
    }

    let cap = max_returned_steps.max(32);
    let (returned_steps, truncated) = if st.steps.len() <= cap {
        (st.steps, false)
    } else {
        let mut keep = protected_steps;
        let stride = (st.steps.len() / cap.max(1)).max(1);
        for idx in (0..st.steps.len()).step_by(stride) {
            if keep.len() >= cap {
                break;
            }
            keep.insert(idx);
        }
        keep.insert(0);
        keep.insert(st.steps.len() - 1);
        let filtered: Vec<CausalReductionStep> = st
            .steps
            .into_iter()
            .filter(|s| keep.contains(&s.step_index))
            .collect();
        (filtered, true)
    };

    let puzzle_bytes = unroll_base_puzzle_bytes.unwrap_or_else(|| puzzle.serialized_len());
    let solution_bytes = solution.serialized_len();
    let byte_cost = ((puzzle_bytes + solution_bytes) as u64) * COST_PER_BYTE;

    Ok(CausalExecutionTrace {
        puzzle_bytes,
        solution_bytes,
        exec_cost,
        operator_cost_total,
        vm_traversal_cost,
        byte_cost,
        total_mempool_cost: exec_cost + byte_cost,
        total_ops_executed,
        truncated,
        output_disassembly,
        halted_error,
        opcode_histogram: st.histogram,
        emitted_conditions,
        steps: returned_steps,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_path_arithmetic_matches_dao_mint_eve_bytecode() {
        // Root = (FUNC . (outputs . (tail_reveal . (tail_solution . ()))))
        assert_eq!(path_first(1), 2); // FUNC
        let args = path_rest(1);
        assert_eq!(args, 3);
        let outputs = path_first(args);
        assert_eq!(outputs, 5);
        let rest1 = path_rest(args);
        assert_eq!(rest1, 7);
        assert_eq!(path_first(rest1), 11); // tail_reveal
        assert_eq!(path_rest(rest1), 15); // (tail_solution . ())
        assert_eq!(path_first(path_rest(rest1)), 23); // 0x17 tail_solution

        let first_item = path_first(outputs);
        assert_eq!(first_item, 9);
        assert_eq!(path_first(first_item), 17); // 0x11 inner_puzzle_hash
        assert_eq!(path_first(path_rest(first_item)), 41); // 0x29 amount
        assert_eq!(path_first(path_rest(path_rest(first_item))), 89); // 0x59 memos
    }

    #[test]
    fn test_clvm_int_encoding_edge_cases() {
        assert_eq!(encode_clvm_int(0), Vec::<u8>::new());
        assert_eq!(encode_clvm_int(51), vec![0x33]);
        assert_eq!(encode_clvm_int(128), vec![0x00, 0x80]);
        assert_eq!(encode_clvm_int(-1), vec![0xff]);
        assert_eq!(encode_clvm_int(-113), vec![0x8f]); // CAT2 TAIL magic
        for v in [0, 1, -1, 51, 127, 128, -113, -128, -129, 1_800_000] {
            assert_eq!(decode_clvm_int(&encode_clvm_int(v)), v);
        }
    }

    #[test]
    fn test_huffman_keeps_20_vars_in_single_byte_paths() {
        let mut weights = BTreeMap::new();
        for i in 0..20 {
            weights.insert(format!("v{i:02}"), (i as u64 + 1) * 10);
        }
        let tree = EnvTreeLayout::build_huffman(&weights);
        let mut paths = BTreeMap::new();
        tree.assign_paths(1, &mut paths);
        assert_eq!(paths.len(), 20);
        for (name, &p) in &paths {
            let encoded = encode_clvm_uint(p);
            assert_eq!(
                serialized_atom_len(&encoded),
                1,
                "var {name} got path {p} exceeding 1-byte atom limit!"
            );
        }
    }

    #[test]
    fn test_trace_puzzle_execution_records_reverse_causality_to_solution_paths() {
        // Simple puzzle: `(c (c (q . 51) (c 2 (c (+ 5 (q . 100)) ()))) ())`
        // Solution: `(0xabababababababababababababababababababababababababababababababab 900)`
        let puzzle = ClvmExpr::call_op(
            op::CONS,
            [
                ClvmExpr::call_op(
                    op::CONS,
                    [
                        ClvmExpr::quote(ClvmExpr::int(51)),
                        ClvmExpr::call_op(
                            op::CONS,
                            [
                                ClvmExpr::path(2),
                                ClvmExpr::call_op(
                                    op::CONS,
                                    [
                                        ClvmExpr::call_op(
                                            op::ADD,
                                            [
                                                ClvmExpr::path(5),
                                                ClvmExpr::quote(ClvmExpr::int(100)),
                                            ],
                                        ),
                                        ClvmExpr::nil(),
                                    ],
                                ),
                            ],
                        ),
                    ],
                ),
                ClvmExpr::nil(),
            ],
        );
        let sol = ClvmExpr::list([ClvmExpr::Atom(vec![0xab; 32]), ClvmExpr::int(900)]);

        let trace = trace_puzzle_execution(&puzzle, &sol, None, 256).unwrap();
        assert_eq!(trace.total_ops_executed, 5);
        assert_eq!(trace.emitted_conditions.len(), 1);
        let cond = &trace.emitted_conditions[0];
        assert_eq!(cond.condition_code, 51);
        assert_eq!(cond.condition_name, "CREATE_COIN");
        assert!(cond.reverse_causal_steps.len() >= 4);
        // Reverse causal chain starts at final spine step and unwinds back to step 0 (`+`)
        assert_eq!(*cond.reverse_causal_steps.last().unwrap(), 0);
        assert!(cond.origin_solution_paths.contains(&2));
        assert!(cond.origin_solution_paths.contains(&5));
    }
}
