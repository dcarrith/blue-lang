---
name: blue-migration-from-chialisp-and-rue
description: Migrate native Chialisp (.clsp, .clib, .clinc) and Rue (.rue) smart coins to Blue (.blue) using blue migrate, inferring Chia-domain types, #[curried] parameters, needs/fails capabilities, #![total] Z3 proofs, and proving clvmr 0.22.0 spend parity.
version: 0.16.0
---

# Migrating Native Chialisp & Rue Puzzles to Blue (`blue-migration-from-chialisp-and-rue`)

Use this workflow to port existing **native Chialisp** (classic Chialisp through `*standard-cl-26*`, `.clsp` / `.clib` / `.clinc`) or **Rue (`0.13.x`, `.rue`)** contracts into formally verified, lower-cost **Blue** smart coins with bit-for-bit identical `clvmr 0.22.0` consensus condition outputs.

## 1. Automated Chialisp (`.clsp` / `.clib` / `.clinc`) & Rue (`.rue`) Migration (`blue migrate`)

`blue migrate` auto-detects Chialisp S-expressions vs. Rue syntax, supports single files or batch directories, and verifies Z3 compilation plus differential `clvmr 0.22.0` spend parity:

```bash
# Migrate a single native Chialisp (.clsp / .clib / .clinc) or Rue (.rue) contract
blue migrate path/to/contract.clsp -o path/to/contract.blue --verify-equiv
blue migrate path/to/contract.rue -o path/to/contract.blue --verify-equiv

# Batch-migrate an entire Chialisp directory (resolving ./include/*.clib automatically)
blue migrate path/to/chialisp_dir/ -o path/to/blue_dir/ -I path/to/shared_includes --verify-equiv

# Emit separate `import <lib>;` statements instead of bundling .clib helpers inline
blue migrate path/to/contract.clsp -o path/to/contract.blue --no-bundle-includes
```

What the 4-stage Chialisp-to-Blue compiler pipeline (`blue-migrate`) performs automatically:
1. **Stage 1 (Reader, Stdlib Recognizer & CLVM `defmacro` Expander):** Parses classic Chialisp and Chialisp 26 (`#(...)` balanced binary trees, dotted pairs, `qq` / `` ` `` quasiquote), intercepts canonical stdlib idioms (`sha256tree` -> `tree_hash`, `curry_hashes` / `curry_hashes_inline` -> `curry_tree_hash`, classic reverse-ordered `puzzle-hash-of-curried-function` -> forward-ordered `curry_tree_hash`, `b32` -> `is Bytes32`, `canon_int` -> `is Int`) before macro expansion, resolves `.clib`/`.clinc` includes, and evaluates custom `(defmacro ...)` definitions deterministically on `blue-clvm`.
2. **Stage 2 (HIR Idiom Lifter & Control-Flow Unnester):** Infers `#[curried]` parameters from `UPPER_SNAKE_CASE`, `; Curried:` headers, or `--curried`, lifts nested parameter and `assign`/`let`/`let*` destructuring (`(@ alias pat)`, `#(a b c)`, `&rest`), breaks mutual recursion cycles, unnests right-leaning `(if cond body (x "err"))` pyramids into flat `assert cond, Err;` guards, lifts all **32** Chia consensus condition opcodes (plus `-42` `ReserveCreateCoin` and CAT2 `-113` `RunTailCondition`) into typed Blue structs, converts mainnet EIP-712 `softfork` `keccak256` guards into `keccak256_verify`, and lifts `(lambda ...)` into native Blue closures.
3. **Stage 3 (Chia-Domain Hindley-Milner Type, `decreases`, & `#![total]` Inference):** Infers domain-exact Chia types (`Bytes32`, `PublicKey`, `Signature`, `K1PublicKey`/`R1PublicKey`, `Program`, `List<Condition>`, `T | nil`), inserts zero-cost `as Int`/`as Bytes` coercions where untyped Chialisp puns across atom domains, infers `decreases` termination measures, and promotes proven modules to `#![total]`.
4. **Stage 4 (Rue `unchecked_cast` Elimination & Canonical `blue-fmt`):** For `.rue` inputs, upgrades `unchecked_cast::<T>(x)` into Z3 crash-subsumed `assert x is T;` narrowing, infers transitive `needs`/`fails` capabilities, and formats canonically via `blue-fmt`.

## 2. Chialisp 26 (`.clsp` / `.clib`) to Blue Mapping Reference

| Chialisp Idiom | Idiomatic Blue Equivalent |
| :--- | :--- |
| `(mod (CURRIED_A sol_b) ...)` | `#[puzzle] export fn my_puz(#[curried] curried_a: Bytes32, sol_b: Int)` |
| `(include condition_codes.clib)` | Built-in typed condition structs across all 32 Chia opcodes (`CreateCoin`, `SendMessage`, `AggSigMe`, `Softfork`, ...) |
| `(sha256tree x)` / `(sha256 1 x)` / `(sha256 2 l r)` | `tree_hash(x)` / `tree_hash_atom(x)` / `tree_hash_pair(l, r)` |
| `(curry_hashes MOD_H h1 h2)` / `(puzzle-hash-of-curried-function MOD_H h2 h1)` | `curry_tree_hash(mod_h, [h1, h2])` |
| `(>s a b)` / `(r (divmod a b))` / `(substr s i j)` | `gt_bytes(a, b)` / `a % b` (1-byte opcode) / `substr(s, i, j)` |
| `(if cond body (x "bad spend"))` | `assert cond, BadSpend;` (1-byte `(x)` on-chain + `CHIP-0043` ABI tag) |
| `(a inner_puzzle inner_solution)` | `inner_puzzle(...inner_solution)` |

## 3. Post-Migration Verification & Hardening Checklist

1. Run `blue lint --deny-warnings path/to/contract.blue` to check for `BLUE-V001` (partial functions needing `requires` preconditions to unlock `#![total]`) and `BLUE-S001` (variable-length hash preimages).
2. Add inline `test` and `#[should_fail] test` blocks and at least one `verify <invariant>(...)` Z3 theorem (`ensures { emitted.created_mojos == ... }`), then run `blue test` and `blue verify`.
3. Profile mempool byte and execution savings (`Exec + 12,000 * Bytes`) via `blue profile path/to/contract.blue --opt mempool` (or call the `blue_migrate_contract` MCP 2.0 tool on `https://proven.blue/api/mcp`).
