# Blue (`blue-lang`)

[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)
[![Docs](https://img.shields.io/badge/docs-blue--lang.dev%2Fdocs-2563eb.svg)](https://blue-lang.dev/docs/)
[![Playground](https://img.shields.io/badge/playground-code.blue--lang.dev-7c3aed.svg)](https://code.blue-lang.dev)

> **Etymology:** **Bl**ood ([blood-lang.org](https://blood-lang.org)) + R**ue** ([rue-lang.com](https://rue-lang.com)) = **Blue** (`blue-lang`)

**Blue** is an open-source, formally verified, e-graph superoptimizing smart-transaction and Coin-Set systems language targeting the **Chia Lisp Virtual Machine (CLVM)** and unified off-chain SpendBundle drivers.

Blue fuses **Blood's** core language innovations—explicit typed effects (`needs` / `fails`), lifetime-free linear capabilities (`linear struct`), `SHA-256` content-addressed incremental compilation (`< 1 ms`), and built-in formal verification (`verify`)—with **Rue's** ergonomic Chia puzzle model and a consensus-exact **`clvmr 0.22.0`** + **`Z3`** + **Two-Sorted E-Graph** backend that outperforms both **Chialisp 26** and **Rue `0.13.1`** in compiled bytecode size, runtime CLVM execution cost, total mempool cost, and compilation speed.

- **Website:** [https://blue-lang.dev](https://blue-lang.dev)
- **Language Reference & Compiler Guide:** [https://blue-lang.dev/docs/](https://blue-lang.dev/docs/)
- **Interactive Playground & Real-Time Profiler:** [https://code.blue-lang.dev](https://code.blue-lang.dev)

---

## Verified Benchmark Results (`chia-dao-v1` Golden Corpus, `clvmr 0.22.0`)

Across the complete **13-puzzle Chia DAO Standard (`chia-dao-v1`)** (`140/140` `chia_rs` `MEMPOOL_MODE` consensus & attack suites passing, `31/31` spend scenarios producing byte-identical consensus conditions, and live SpendBundles verified on Chia `testnet11`), **Blue `0.6.0`** compiles to **`25,548 B`** total — outperforming both **Chialisp 26 (`31,764 B`, `-19.57%`)** and **Rue `0.13.1` (`25,554 B`)**, with **`34,485,849`** mean total mempool cost (`-15.82%` vs. Chialisp 26, `-0.28%` vs. Rue `0.13.1`).

| Puzzle Module | Chialisp 26 (`opus`) | Rue `0.13.1` (`rue`) | **Blue `0.6.0`** | Blue vs. Chialisp 26 | Blue vs. Rue `0.13.1` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| [`dao_mint_eve`](examples/chia_dao_v1/dao_mint_eve.blue) | `273 B` | `192 B` | **`166 B`** | **`-39.19%`** | **`-13.54%`** |
| [`dao_vault_payout`](examples/chia_dao_v1/dao_vault_payout.blue) | `417 B` | `288 B` | **`232 B`** | **`-44.36%`** | **`-19.44%`** |
| [`dao_escrow`](examples/chia_dao_v1/dao_escrow.blue) (`0` `unchecked_cast`s) | `2,550 B` | `2,020 B` | **`2,010 B`** | **`-21.18%`** | **`-0.50%`** |
| [`dao_proposal`](examples/chia_dao_v1/dao_proposal.blue) | `4,701 B` | `3,755 B` | **`3,648 B`** | **`-22.40%`** | **`-2.85%`** |
| [`dao_treasury`](examples/chia_dao_v1/dao_treasury.blue) | `6,156 B` | `4,861 B` | **`4,660 B`** | **`-24.30%`** | **`-4.13%`** |
| [`dao_shrincs_member`](examples/chia_dao_v1/dao_shrincs_member.blue) (Post-Quantum) | `4,846 B` | `3,861 B` | **`3,829 B`** | **`-20.99%`** | **`-0.83%`** |
| **All 13 Core `chia-dao-v1` Modules** | `31,764 B` | `25,554 B` | **`25,548 B`** | **`-19.57%`** | **`-0.02%`** |

- **Runtime CLVM & Total Mempool Cost (`Exec + 12,000/Byte`):**
  - `dao_mint_eve` (Single Mint): **`-8.97%` raw CLVM exec cost** (`3,980` → `3,623`), **`-9.63%` total mempool cost** vs. Rue `0.13.1` (`100%` byte-for-byte identical consensus conditions).
  - `dao_vault_payout` (4-Recipient Split + Change): **`-9.53%` raw CLVM exec cost** (`16,711` → `15,118`), **`-10.83%` total mempool cost** vs. Rue `0.13.1`.
  - `dao_escrow` (Tranche Release): **`-8.80%` raw CLVM exec cost** (`95,390` → `86,993`), **`-0.48%` total mempool cost** vs. Rue `0.13.1` — with **`0` `unchecked_cast`s** (Layer-1 union guards formally proven crash-subsumed by Z3).
  - `dao_treasury` (Governance Execute + Quorum Snapshot): **`-11.89%` raw CLVM exec cost** (`285,744` → `251,784`), **`-3.73%` total mempool cost** vs. Rue `0.13.1` (`-22.16%` vs. Chialisp 26).
- **Compiler & Z3 Proof Velocity:**
  - Cold Build + Z3 SMT Verification + E-Graph Saturation (3 modules): **`150.7 ms`** (vs. `1,407.8 ms` in `rue-cli 0.13.1` — **`9.3x` faster** while also proving formal Z3 invariants).
  - Content-Addressed Incremental Store Hit: **`0.16 ms`** across all 3 modules (`< 0.1 ms` per module).

---

## Prerequisites

- **Rust `1.82+`** (`rustup update stable`)
- **Z3 Theorem Prover (`4.12+`)** on `PATH` (or pointed to via `Z3_BIN`):
  - **macOS:** `brew install z3`
  - **Ubuntu / Debian:** `sudo apt-get update && sudo apt-get install -y z3`

---

## Quickstart CLI Commands

```bash
# 1. Run all unit, Z3 proof, and clvmr consensus equivalence tests
cargo test --workspace

# 2. Type, capability-effect (needs/fails), and linear resource check
cargo run -p blue-cli -- check examples/chia_dao_v1/linear_singleton_vault.blue

# 3. Run deterministic Z3 (:rlimit 500000) invariant & L1 crash-subsumption verification
cargo run -p blue-cli -- verify examples/chia_dao_v1/dao_escrow.blue

# 4. Compile puzzle + emit Rust driver, TypeScript driver, CHIP-0043 ABI JSON & mod_hashes.json
cargo run -p blue-cli -- build examples/chia_dao_v1/dao_escrow.blue --out-dir dist

# 5. Profile mempool byte cost, opcode cost share, and Kraft-6 Huffman variable paths
cargo run -p blue-cli -- profile examples/chia_dao_v1/dao_vault_payout.blue

# 6. Inspect CLVM LISP disassembly and superoptimizer telemetry
cargo run -p blue-cli -- inspect examples/chia_dao_v1/dao_vault_payout.blue

# 7. Migrate an existing Rue 0.13.x puzzle into idiomatic Blue
cargo run -p blue-cli -- migrate /path/to/puzzle.rue -o migrated.blue

# 8. Run 3-way consensus benchmark (Chialisp 26 vs. Rue 0.13.1 vs. Blue 0.6.0)
cargo run --release -p blue-cli -- bench
```

---

## Workspace Architecture (`10` Modular Rust Crates)

| Crate | Responsibility |
| :--- | :--- |
| [`crates/blue-syntax`](crates/blue-syntax) | Span-tracked lexer, recursive-descent + Pratt expression parser (`needs`, `fails`, `linear`, `verify`, `#[puzzle]`, `#[curried]`), and AST. |
| [`crates/blue-types`](crates/blue-types) | Static type checker, transitive Blood capability effect checker (`needs` / `fails`), and lifetime-free linear UTXO capability checker (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`). |
| [`crates/blue-verify`](crates/blue-verify) | Deterministic Z3 (`:rlimit 500000`) SMT-LIB2 invariant prover and Adversarial Layer-1 `ClvmVal` Crash-Subsumption Prover (eliminating `unchecked_cast` at `0` on-chain bytes). |
| [`crates/blue-hir`](crates/blue-hir) | High-level IR, compile-time partial `sha256tree` constant folder, single tail-consed `needs` output spine threader, shared `Q_CURRY` combinator, and Kraft Depth-6 Huffman frame lowerer. |
| [`crates/blue-egraph`](crates/blue-egraph) | Deterministic `BTreeMap` Two-Sorted Evaluated-AST E-Graph Superoptimizer (`7`-byte `(a 2 1)` identity trampolines, totality-guided strict `i` lowering, `(i (not C) T E) -> (i C E T)`, `(sha256 (concat A B)) -> (sha256 A B)`, and Kraft-6 Constant Pool hoisting). |
| [`crates/blue-clvm`](crates/blue-clvm) | Closed-form `O(1)` path composition, Kraft-invariant Depth-6 Length-Limited Huffman packer, `sha256tree` `mod_hash`, standard `curry`, and `clvmr 0.22.0` `ChiaDialect` profiler. |
| [`crates/blue-store`](crates/blue-store) | Domain-separated `SHA-256` content-addressed Merkle compilation & Z3 proof certificate store (`.blue-cache/`). |
| [`crates/blue-codegen`](crates/blue-codegen) | Unified Dual-Target Driver & Clear-Signing Codegen: `<name>.driver.rs`, `<name>.driver.ts` (zero-dependency), and `<name>.abi.json` (`SEP-2640` & `CHIP-0043`). |
| [`crates/blue-migrate`](crates/blue-migrate) | Automated `.rue` → `.blue` AST-to-AST source migrator (`blue migrate`), inferring `needs`/`fails`, `#[curried]`, and upgrading `unchecked_cast` to Z3 crash-subsumed guards. |
| [`crates/blue-cli`](crates/blue-cli) | `blue` CLI binary (`check`, `verify`, `build`, `inspect`, `profile`, `migrate`, `bench`). |

---

## Documentation & Community

- [Compiler Internals & Mathematical Proofs Guide](docs/COMPILER_INTERNALS.md)
- [Architecture & Design Decision Ledger (`D1`–`D8`)](docs/ARCHITECTURE_DECISIONS.md)
- [Contributing Guide](CONTRIBUTING.md)
- [Security & Responsible Disclosure Policy](SECURITY.md)
- [Changelog](CHANGELOG.md)
- [Code of Conduct](CODE_OF_CONDUCT.md)

---

## License

Licensed under either of

- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>)
- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT) or <http://opensource.org/licenses/MIT>)

at your option (see [`LICENSE`](LICENSE)).

### Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Blue by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
