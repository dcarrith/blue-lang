# Changelog

All notable changes to **Blue** (`blue-lang`) are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.6.0] - 2026-12-30

### Added
- Complete 15-puzzle **Chia DAO Standard (`chia-dao-v1`)** + **Daether (`aether_*`)** reference suite in `examples/chia_dao_v1/` (`18` `.blue` modules including shared `dao_lib.blue`, `lockup_lib.blue`, and post-quantum `shrincs_lib.blue`), passing `140/140` `chia_rs` `MEMPOOL_MODE` consensus & adversarial tests, `31/31` exact condition-set equivalence scenarios, and live SpendBundle execution on Chia `testnet11`.
- Cross-module `import <module>::*;` resolution (`load_module_with_imports`), `inline fn` / `inline const`, spread struct rest fields (`...tail`), hexadecimal integer literals, and `Bytes32 | nil` union narrowing across `blue-syntax`, `blue-types`, `blue-hir`, `blue-codegen`, `blue-migrate`, and `blue-cli`.

### Changed
- Upgraded `blue-egraph` zero-allocation `(CODE . POOL)` pair-slot constant-pool hoisting with open-loop `for ... fold` / `for ... map` pool rebasing (`is_open_loop_trampoline` + `rewrite_open_loop_body_with_pool`), compiling all 13 core `chia-dao-v1` puzzles to **`25,548 B`** total — smaller than both **Rue `0.13.1` (`25,554 B`)** and **Chialisp 26 (`31,764 B`, `-19.57%`)**, with **`34,485,849`** mean total mempool cost across 31 spend scenarios (`-15.82%` vs. Chialisp 26, `-0.28%` vs. Rue `0.13.1`).
- Added entry-point reachability pruning (`prune_unreachable_fns`), straight-line `inline fn` direct expression substitution, and `total_curry_args >= 3` `Q_CURRY` combinator gating in `blue-hir`.

## [0.5.5] - 2026-12-29

### Added
- Open-source dual-licensing under `MIT OR Apache-2.0` (`LICENSE`, `LICENSE-MIT`, `LICENSE-APACHE`), community governance (`CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `SECURITY.md`), and cross-platform GitHub Actions CI (`.github/workflows/ci.yml`).
- Cross-platform `Z3_BIN` environment variable override in `blue-verify` alongside automatic `PATH` and macOS Homebrew `z3` discovery.
- Complete workspace publication metadata (`rust-version = "1.82"`, `authors`, `repository`, `homepage`, `documentation`, `keywords`, `categories`, and per-crate `description`) across all 10 workspace crates.

### Changed
- Standardized lineage attribution across documentation and CLI help text to **Blood and Rue** (`[Bl]ood + R[ue] = Blue`).
- Replaced machine-specific default benchmark path in `blue-cli` with a portable workspace-relative fallback (`../chia-dao-standard/assets/chip-dcarrith-chia-dao-standard`) while preserving standalone reference size comparisons when external fixtures are absent.

## [0.5.0] - 2026-12-29

### Added
- Dedicated `Compiler Concepts` architectural reference covering Intermediate Representation (IR), single tail-consed output spines, Z3 `:rlimit 500000` variable Layer-1 union guard erasure, Equivalence-Class (E-Class) superoptimization bubbles, and span-tracked syntax trees.

## [0.4.0] - 2026-12-29

### Added
- `blue profile` CLI subcommand in `blue-cli`, emitting deterministic JSON and human-readable mempool byte cost (`12,000/B`), per-opcode CLVM execution cost share, Kraft-6 Depth-6 Huffman variable path assignments, and actionable optimization diagnostics.
- Verified `chia-dao-v1` golden-corpus benchmark telemetry (`150.7 ms` cold 3-module compile + Z3 proof vs. `1,407.8 ms` in `rue-cli 0.13.1`; `0.16 ms` incremental Merkle store hit).

## [0.1.0] - 2026-12-28

### Added
- Initial 10-crate Rust workspace implementing the **Blue** (`blue-lang`) compiler toolchain:
  - `blue-syntax`: Span-tracked lexer and recursive-descent + Pratt parser (`needs`, `fails`, `linear struct`, `verify`, `#[puzzle]`, `#[curried]`).
  - `blue-types`: Static type checker, transitive `needs`/`fails` capability checker, and lifetime-free linear UTXO capability verifier (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`).
  - `blue-verify`: Deterministic Z3 (`:rlimit 500000`) SMT-LIB2 invariant prover and Adversarial Layer-1 `ClvmVal` Crash-Subsumption Prover (`0` `unchecked_cast`s).
  - `blue-hir`: High-level IR, partial `sha256tree` constant folder, destination-passing single tail-consed `needs` spine threader, and Kraft Depth-6 Huffman environment tree lowerer.
  - `blue-egraph`: Deterministic `BTreeMap` Two-Sorted Evaluated-AST E-Graph Superoptimizer (`7`-byte `(a 2 1)` identity trampolines, totality-guided strict `i` lowering, negation-branch inversion, and variadic `sha256` fusion).
  - `blue-clvm`: Closed-form `O(1)` tree-path composition, minimal signed integer encoder, `sha256tree` `mod_hash`, standard Chia `curry`, and `clvmr 0.22.0` `ChiaDialect` VM executor.
  - `blue-store`: Domain-separated `SHA-256` content-addressed Merkle compilation & Z3 proof certificate store.
  - `blue-codegen`: Unified dual-target SpendBundle driver generator (`*.driver.rs`, zero-dependency `*.driver.ts`, and `SEP-2640` / `CHIP-0043` `*.abi.json`).
  - `blue-migrate`: Automated `.rue` → `.blue` AST-to-AST source migrator.
  - `blue-cli`: `blue` CLI (`check`, `verify`, `build`, `inspect`, `migrate`, `bench`).
