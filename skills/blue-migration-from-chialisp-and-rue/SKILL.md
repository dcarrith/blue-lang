---
name: blue-migration-from-chialisp-and-rue
description: Migrate Chialisp (.clsp) and Rue (.rue) smart coins to Blue (.blue) using blue migrate, eliminating unchecked_cast via Z3 crash-subsumption, inferring needs/fails capabilities, and proving clvmr 0.22.0 spend parity.
version: 0.8.0
---

# Migrating Chialisp & Rue Puzzles to Blue (`blue-migration-from-chialisp-and-rue`)

Use this workflow to port existing **Rue (`0.13.x`)** or **Chialisp 26 (`*standard-cl-26*`)** contracts into formally verified, lower-cost **Blue** smart coins with bit-for-bit identical `clvmr 0.22.0` consensus condition outputs.

## 1. Automated `.rue` to `.blue` Migration (`blue migrate`)

Run the AST-to-AST migrator to convert `.rue` syntax, infer transitive `needs` and `fails` capability headers, and replace unsafe casts:

```bash
blue migrate path/to/contract.rue -o path/to/contract.blue
blue fmt path/to/contract.blue
blue lint --deny-warnings path/to/contract.blue
```

Key upgrades performed automatically or during post-migration review:
1. **`unchecked_cast::<T>(x)` Upgrade:** Replaced with checked `assert x is T, MalformedT; let val: T = x as T;`. Blue's Z3 `ClvmVal` fault-equivalence prover automatically elides the redundant runtime check (`0` extra bytes) whenever downstream field projections already fault on non-pairs in CLVM, and keeps the runtime check whenever `x` is not unconditionally projected.
2. **Entrypoint & Currying:** Mark `export fn main(...)` (or a descriptive puzzle name) with `#[puzzle]` and annotate curried puzzle parameters with `#[curried]`. Note that `mod_hash` (`sha256tree` of the uncurried puzzle) changes because Blue emits smaller superoptimized CLVM bytecode, while the curried spend ABI and emitted consensus condition list remain **100% bit-for-bit compatible**.
3. **Explicit `return` & `emit` Spine:** Use `emit Cond { ... };` for sequential condition emission onto Blue's single tail-consed output spine, or `return [CondA { ... }, ...tail];` when returning `(new_state, conditions)` tuples (such as CHIP-0050 Action Layer puzzles).

## 2. Porting Chialisp 26 (`.clsp` / `.clib`) Idioms to Blue

| Chialisp 26 Idiom | Idiomatic Blue Equivalent |
| :--- | :--- |
| `(mod (CURRIED_A sol_b) ...)` | `#[puzzle] export fn my_puz(#[curried] curried_a: Bytes32, sol_b: Int)` |
| `(include condition_codes.clib)` | Built-in typed condition structs (`CreateCoin`, `SendMessage`, `AggSigMe`, ...) |
| `(sha256tree x)` | `tree_hash(x)` (auto-unrolled at compile time when `x` has a static struct/tuple/atom type!) |
| `(curry_hashes MOD_H (sha256 1 a) (sha256 1 b))` | `curry_tree_hash(mod_h, [tree_hash_atom(a), tree_hash_atom(b)])` |
| `(>s a b)` / `(divmod a b)` / `(substr s i j)` | `gt_bytes(a, b)` / `divmod(a, b)` / `s[i..j]` |
| `(if cond (x "err") body)` | `assert !cond, MeaningfulPascalTag;` (1-byte `(x)` on-chain + `CHIP-0043` ABI tag) |
| `(a inner_puzzle inner_solution)` | `inner_puzzle(...inner_solution)` (`fn(...sol: Any) -> List<Condition>`) |

## 3. Proving Consensus Spend Equivalence & Cost Savings

1. Add inline `test` and `#[should_fail] test` blocks in the `.blue` file covering valid spends and boundary fault conditions, then run `blue test path/to/contract.blue`.
2. Add at least one `verify <invariant>(...)` Z3 theorem proving value conservation, timelock monotonicity, or state-transition bounds, then run `blue verify path/to/contract.blue`.
3. Verify bytecode size and mempool cost reduction (`Exec + 12,000 * Bytes`) with `blue profile path/to/contract.blue --opt mempool` and cross-check identical condition lists in `chia_rs` (`MEMPOOL_MODE`) before deploying.
