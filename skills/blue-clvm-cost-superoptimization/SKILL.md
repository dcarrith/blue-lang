---
name: blue-clvm-cost-superoptimization
description: Superoptimize Chia CLVM bytecode size and mempool cost (Exec + 12,000 * Bytes) in Blue using Kraft Depth-6 Huffman frames, type-unrolled tree_hash, unified 76 B Q_CURRY, divmod, batch let frames, and blue profile.
version: 0.8.0
---

# CLVM Bytecode & Mempool Cost Superoptimization in Blue (`blue-clvm-cost-superoptimization`)

On the Chia network (`clvmr 0.22.0`, `MEMPOOL_MODE`), total mempool cost is dominated by serialized generator size:

$$\text{Total Mempool Cost} = \text{CLVM Execution Cost} + 12{,}000 \times \text{Serialized Puzzle Bytes}$$

Saving **100 bytes** saves **1,200,000 cost units** — increasing throughput per 11-billion-cost Chia block. Across the 13-puzzle `chia-dao-v1` suite (`24,161 B` vs. Rue `25,554 B` and Chialisp 26 `31,764 B`), the 36-puzzle / 15-CHIP ecosystem suite (`20,637 B` vs. Rue `22,236 B`, `-7.19%` and Chialisp 26 `27,369 B`, `-24.60%`), and the `pot_potato` Ecosystem dApp covenant (`1,322 B` vs. Rue `1,460 B`, `-9.45%` and Chialisp 26 `2,148 B`, `-38.45%`), all confirmed live on Chia `testnet11`, Blue wins **50 / 50 (`100%`)** benchmarks. Follow these patterns to write maximally optimal Blue contracts.

## 1. Leverage Type-Directed Structural `tree_hash` Unrolling

Always pass typed structs, tuples, or `Int`/`Bytes`/`Bytes32` variables to `tree_hash(...)` instead of casting to `Any`:

```blue
// OPTIMAL: unrolls to direct `(sha256 2 (sha256 1 a) (sha256 1 b))` with ZERO recursive sha256tree closure!
let slot_hash = tree_hash((counter, (left_key, right_key)));
```

When a puzzle hashes several large structures, Blue automatically evaluates both unrolled structural `sha256` and a shared Kraft-6 pooled `sha256tree` helper, emitting whichever minimizes `12,000 * Bytes + Exec`. Reuse shared subtree hashes in a `let` variable when multiple states share identical nested fields (e.g., `old_slot` vs. `new_slot` sharing `neighbors`).

## 2. Group Independent `let` Bindings Together

Blue packs consecutive independent multi-use `let` bindings into **one Kraft Depth-6 Huffman environment frame** `(a (q . REST) (c HUFFMAN_TREE 1))`:
- Shifts outer puzzle parameters by **only 1 bit (`1 -> 3`)** instead of `k` bits across `k` sequential `let` statements, keeping solution parameter paths inside 1-byte (`< 64`) or 2-byte atoms!
- Single-use pure `let` expressions and small pure struct/tuple literals (`<= 16 B`, `<= 4` uses) inline with **zero** frame overhead.
- Keep all independent `let` computations contiguous before dependent `let` bindings so the Huffman batch packer merges them into one frame.

## 3. Arithmetic, Boolean & Branch Idioms

1. **Single-Op Division + Remainder (`divmod`):** When you need both quotient and remainder (e.g., fee + net payout, or epoch time alignment), call `let qr = divmod(amount, divisor);` (`qr.first` = quotient, `qr.rest` = remainder) instead of computing `amount / divisor` and `amount % divisor` separately.
2. **Fused Assertions (`assert A && B && C`):** Combine adjacent assertions or `&&` clauses freely. Blue flattens `assert A && B;` and consecutive `assert` statements into a single variadic `(all A B ...)` guard with one `(x)` branch, and joins non-terminating `if C { assert A; } else { assert B; }` guards without duplicating downstream continuations.
3. **Range & Byte Comparisons:** Write range guards naturally (`len > 2 && !(len > 63)`, `gt_bytes(ch, "/") && gt_bytes(":", ch)`). Once the left comparison proves a variable is a CLVM atom on Layer 1, Blue's `dominated_atoms` totality pass automatically lowers lazy `(a (i ... (q . ...) ()) 1)` to zero-quote `(all ...)` / `(any ...)` / strict `(i C T E)` (`-8..24 B` per branch chain).
4. **Shared Return Prefixes:** When multiple `if/else` action branches return `(new_state, [CommonCond, ...])`, keep shared total conditions at the front of the returned list; Blue's E-Graph automatically factors common `(c H ...)` heads outside the conditional.

## 4. Profile & Enforce Hard Cost Budgets

```bash
# Inspect exact byte size, 12k/B generator cost, block spend capacity, and strict `i` count:
blue profile puzzle.blue --opt mempool

# Inspect raw CLVM disassembly to verify Kraft-6 constant pooling and path depths:
blue inspect puzzle.blue
```

Pin `#[max_cost(N)]` on production `#[puzzle]` entrypoints and inline `test` blocks so CI fails closed on any mempool cost regression.
