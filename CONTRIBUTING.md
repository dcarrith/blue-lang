# Contributing to Blue (`blue-lang`)

Thank you for your interest in contributing to **Blue** (**Bl**ood + R**ue**)! Blue compiles capability-typed, formally verified smart contracts into consensus-exact Chia Lisp Virtual Machine (CLVM) bytecode and off-chain SpendBundle drivers, so every contribution prioritizes **consensus determinism**, **soundness**, and **reproducible builds**.

---

## 1. Development Prerequisites

1. **Rust `1.82+`** (stable toolchain via `rustup`).
2. **Z3 SMT Solver (`4.12+`)** available as `z3` on `PATH` (or configured via `Z3_BIN=/path/to/z3`):
   - **macOS:** `brew install z3`
   - **Ubuntu / Debian:** `sudo apt-get update && sudo apt-get install -y z3`

Verify your local setup:

```bash
cargo check --workspace --all-targets
cargo test --workspace
cargo run --release -p blue-cli -- bench
```

---

## 2. Compiler Determinism & Consensus Rules (Mandatory)

Because a single changed bit alters a puzzle's `sha256tree` `mod_hash` on Chia Layer 1, all compiler crates **must** uphold three invariants:

1. **Zero Non-Deterministic Collections in Lowering or Optimization:**
   - Always use `BTreeMap` and `BTreeSet` (never default-seeded `HashMap` or `HashSet`) inside `blue-hir`, `blue-egraph`, `blue-clvm`, `blue-verify`, and `blue-codegen` so AST lowering, Kraft-6 Huffman tree construction, and e-graph extraction produce bit-for-bit identical `.clvm.hex` output across macOS, Linux, Windows, ARM64, and x86-64.
2. **Deterministic Z3 Resource Caps (Never Wall-Clock Timeouts):**
   - All SMT-LIB2 queries emitted by `blue-verify` must set `(set-option :rlimit 500000)` (deterministic solver step budget) rather than `:timeout` milliseconds, preventing slow CI runners from changing guard-erasure decisions.
3. **Adversarial Layer-1 Guard Erasure Soundness (`D4`):**
   - `blue-verify` and `blue-hir` may only erase a runtime type/shape check $G(v)$ when Z3 returns `unsat` on $\neg(\text{NoTrap}_B(v) \implies G(v))$ over the inductive `ClvmVal` S-expression domain. If Z3 returns `sat` or `unknown`, the compiler **must fail closed** by keeping the runtime `(l v)` / trap guard in emitted CLVM bytecode.

---

## 3. Crate Map & Where to Make Changes

- **Syntax & Parser (`crates/blue-syntax`):** Token spans, recursive-descent declarations, Pratt operator precedence, and AST nodes.
- **Types, Effects & Linear Capabilities (`crates/blue-types`):** Static types, transitive `needs` / `fails` checking, and affine/linear single-consumption analysis for `linear struct` values.
- **Z3 Formal Verification (`crates/blue-verify`):** `verify` block obligations and adversarial Layer-1 `ClvmVal` crash-subsumption queries.
- **High-Level IR & Huffman Frame Lowering (`crates/blue-hir`):** Partial `sha256tree` constant folding, single tail-consed `needs` output spine threading, and Kraft-invariant Depth-6 environment tree packing.
- **E-Graph Superoptimizer (`crates/blue-egraph`):** Two-sorted (`Atom` / `Quote` / `OpCall`) rewrite rules and mempool cost extraction (`12,000 * bytes + exec_cost`).
- **CLVM Consensus Primitives (`crates/blue-clvm`):** `O(1)` tree-path arithmetic, minimal signed serialization, `sha256tree`, `curry`, and `clvmr 0.22.0` `ChiaDialect` execution/profiling.
- **Incremental Merkle Cache (`crates/blue-store`):** Domain-separated `SHA-256` compilation & Z3 proof certificate cache.
- **Off-Chain Driver Codegen (`crates/blue-codegen`):** Rust (`*.driver.rs`), zero-dependency TypeScript (`*.driver.ts`), and `SEP-2640` / `CHIP-0043` ABI JSON (`*.abi.json`).
- **Rue Migrator (`crates/blue-migrate`):** Automated `.rue` → `.blue` source translation.
- **CLI (`crates/blue-cli`):** `blue` subcommands (`check`, `verify`, `build`, `inspect`, `profile`, `migrate`, `bench`).

---

## 4. Pull Request Checklist

Before opening a pull request:

- [ ] `cargo fmt --all -- --check` passes cleanly.
- [ ] `cargo test --workspace` passes with 0 failures or warnings.
- [ ] `cargo run -p blue-cli -- profile examples/chia_dao_v1/dao_vault_payout.blue` and `cargo run --release -p blue-cli -- bench` confirm zero consensus parity regressions and zero unintended mempool byte/execution cost regressions.
- [ ] New rewrite rules in `blue-egraph` or guard-erasure rules in `blue-verify` include differential `clvmr 0.22.0` execution tests covering atoms, `nil`, negative integers, and nested cons pairs.
- [ ] No machine-local paths, secrets, or `.env` files are staged.

---

## 5. Dual Licensing (`MIT OR Apache-2.0`)

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Blue by you, as defined in the Apache-2.0 license, shall be dual licensed under `MIT OR Apache-2.0` (see [`LICENSE`](LICENSE), [`LICENSE-MIT`](LICENSE-MIT), and [`LICENSE-APACHE`](LICENSE-APACHE)), without any additional terms or conditions.
