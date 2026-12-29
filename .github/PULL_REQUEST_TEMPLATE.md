## Summary

<!-- Briefly describe what this pull request changes and why. -->

## Affected Crates

- [ ] `blue-syntax` (lexer / parser / AST)
- [ ] `blue-types` (type checker / `needs` & `fails` effects / `linear struct`)
- [ ] `blue-verify` (Z3 `:rlimit 500000` invariant & L1 crash-subsumption prover)
- [ ] `blue-hir` (IR lowering / partial `sha256tree` / Kraft-6 Huffman frame packing)
- [ ] `blue-egraph` (two-sorted e-graph rewrite rules & mempool cost extraction)
- [ ] `blue-clvm` (tree-path arithmetic / `sha256tree` / `curry` / `clvmr 0.22.0` profiler)
- [ ] `blue-store` (content-addressed SHA-256 compilation & proof cache)
- [ ] `blue-codegen` (`*.driver.rs` / `*.driver.ts` / `SEP-2640` & `CHIP-0043` `*.abi.json`)
- [ ] `blue-migrate` (`.rue` -> `.blue` AST migrator)
- [ ] `blue-cli` / docs / CI

## Consensus & Determinism Checklist

- [ ] `cargo fmt --all -- --check` passes cleanly.
- [ ] `cargo test --workspace` passes with 0 failures or warnings.
- [ ] Uses deterministic `BTreeMap` / `BTreeSet` (never default-seeded `HashMap` / `HashSet`) across lowering, e-graph extraction, and codegen paths affecting `sha256tree` `mod_hash`.
- [ ] Any Z3 queries use deterministic `(set-option :rlimit 500000)` budgets (never wall-clock `:timeout` milliseconds) and fail closed on `sat` / `unknown`.
- [ ] `cargo run --release -p blue-cli -- bench` confirms zero consensus parity regressions and documents any mempool byte/execution cost delta.
- [ ] I agree that my contribution is dual-licensed under `MIT OR Apache-2.0` per [`CONTRIBUTING.md`](../CONTRIBUTING.md).
