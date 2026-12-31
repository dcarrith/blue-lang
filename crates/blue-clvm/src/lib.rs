//! Consensus-exact CLVM IR, path arithmetic, Huffman environment packing,
//! `sha256tree` (`mod_hash`) computation, standard Chia currying, and `clvmr`
//! consensus execution & mempool cost profiler.

use clvmr::allocator::{Allocator, NodePtr, SExp};
use clvmr::chia_dialect::{ChiaDialect, ClvmFlags};
use clvmr::cost::Cost;
use clvmr::run_program::run_program;
use clvmr::serde::{node_from_bytes, node_to_bytes};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cmp::Ordering;
use std::collections::BTreeMap;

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
    pub const COINID: u8 = 48; // coinid (CHIP-0011 softfork / standard-cl-26)
    pub const KECCAK256: u8 = 62; // keccak256 (CHIP-0036 softfork ext 1 / hardfork 2)
    pub const SECP256K1_VERIFY: [u8; 4] = [0x13, 0xd6, 0x1f, 0x00];
    pub const SECP256R1_VERIFY: [u8; 4] = [0x1c, 0x3a, 0x8f, 0x00];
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
        Ok(Self::from_node_ptr(&allocator, ptr))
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
        match self {
            Self::Atom(b) if b.is_empty() => "()".to_string(),
            Self::Atom(b)
                if is_op_head
                    && b.len() == 1
                    && (b[0] <= 36 || b[0] == op::COINID || b[0] == op::KECCAK256) =>
            {
                match b[0] {
                    op::QUOTE => "q".to_string(),
                    op::APPLY => "a".to_string(),
                    op::IF => "i".to_string(),
                    op::CONS => "c".to_string(),
                    op::FIRST => "f".to_string(),
                    op::REST => "r".to_string(),
                    op::LISTP => "l".to_string(),
                    op::RAISE => "x".to_string(),
                    op::EQ => "=".to_string(),
                    op::GT_BYTES => ">s".to_string(),
                    op::SHA256 => "sha256".to_string(),
                    op::SUBSTR => "substr".to_string(),
                    op::STRLEN => "strlen".to_string(),
                    op::CONCAT => "concat".to_string(),
                    op::ADD => "+".to_string(),
                    op::SUB => "-".to_string(),
                    op::MUL => "*".to_string(),
                    op::DIV => "/".to_string(),
                    op::DIVMOD => "divmod".to_string(),
                    op::GT => ">".to_string(),
                    op::ASH => "ash".to_string(),
                    op::LSH => "lsh".to_string(),
                    op::LOGAND => "logand".to_string(),
                    op::LOGIOR => "logior".to_string(),
                    op::LOGXOR => "logxor".to_string(),
                    op::LOGNOT => "lognot".to_string(),
                    op::NOT => "not".to_string(),
                    op::ANY => "any".to_string(),
                    op::ALL => "all".to_string(),
                    op::SOFTFORK => "softfork".to_string(),
                    op::COINID => "coinid".to_string(),
                    op::KECCAK256 => "keccak256".to_string(),
                    v => format!("{v}"),
                }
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
                    return format!("(q . {})", r.disassemble_pos(false));
                }
                let mut items = vec![l.disassemble_pos(true)];
                let mut cursor = r.as_ref();
                while let Self::Pair(cl, cr) = cursor {
                    items.push(cl.disassemble_pos(false));
                    cursor = cr.as_ref();
                }
                if cursor.is_nil() {
                    format!("({})", items.join(" "))
                } else {
                    format!("({} . {})", items.join(" "), cursor.disassemble_pos(false))
                }
            }
        }
    }
}

/// Exact serialized byte count for a CLVM atom.
pub fn serialized_atom_len(bytes: &[u8]) -> usize {
    if bytes.is_empty() {
        1 // 0x80
    } else if bytes.len() == 1 && bytes[0] <= 0x7f {
        1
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

/// Closed-form `O(1)` CLVM path composition: navigate `(f node)` at `path`.
#[inline]
pub fn path_first(path: u128) -> u128 {
    debug_assert!(path >= 1);
    let msb = 1u128 << (127 - path.leading_zeros());
    path + msb
}

/// Closed-form `O(1)` CLVM path composition: navigate `(r node)` at `path`.
#[inline]
pub fn path_rest(path: u128) -> u128 {
    debug_assert!(path >= 1);
    let msb = 1u128 << (127 - path.leading_zeros());
    path + (msb << 1)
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

/// Execute `puzzle` (optionally curried beforehand) against `solution` using Chia's
/// consensus `ChiaDialect` (`clvmr 0.22.0`) and return exact execution and mempool costs.
pub fn execute_puzzle(
    puzzle: &ClvmExpr,
    solution: &ClvmExpr,
    unroll_base_puzzle_bytes: Option<usize>,
) -> Result<SpendMetrics, String> {
    let mut allocator = Allocator::new();
    let puzzle_ptr = puzzle.to_node_ptr(&mut allocator)?;
    let sol_ptr = solution.to_node_ptr(&mut allocator)?;

    let dialect = ChiaDialect::new(ClvmFlags::empty());
    let reduction = run_program(
        &mut allocator,
        &dialect,
        puzzle_ptr,
        sol_ptr,
        MAX_BLOCK_COST as Cost,
    )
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
}
