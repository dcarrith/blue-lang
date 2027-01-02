# Blue

[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)
[![Learn](https://img.shields.io/badge/learn-learn.proven.blue-2563eb.svg)](https://learn.proven.blue)
[![Verify](https://img.shields.io/badge/verify-verify.proven.blue-7c3aed.svg)](https://verify.proven.blue)
[![Benchmark](https://img.shields.io/badge/benchmark-benchmark.proven.blue-0ea5e9.svg)](https://benchmark.proven.blue)

> **Etymology:** **Bl**ood ([blood-lang.org](https://blood-lang.org)) + R**ue** ([rue-lang.com](https://rue-lang.com)) = **Blue**

**Blue** is an open-source, formally verified, e-graph superoptimizing smart-transaction and Coin-Set systems language targeting the **Chia Lisp Virtual Machine (CLVM)** and unified off-chain SpendBundle drivers.

Blue fuses **Blood's** core language innovations—explicit typed effects (`needs` / `fails`), lifetime-free linear capabilities (`linear struct`), `SHA-256` content-addressed incremental compilation (`< 1 ms`), and built-in formal verification (`verify`)—with **Rue's** ergonomic Chia puzzle model and a consensus-exact **`clvmr 0.22.0`** + **`Z3`** + **Two-Sorted E-Graph** backend that outperforms both **Chialisp 26** and **Rue `0.13.1`** in compiled bytecode size, runtime CLVM execution cost, total mempool cost, and compilation speed.

- **Website:** [https://proven.blue](https://proven.blue)
- **Learn (Language Reference & Compiler Guide):** [https://learn.proven.blue](https://learn.proven.blue)
- **Verify (Formal Verifier, Playground & Real-Time Profiler):** [https://verify.proven.blue](https://verify.proven.blue)
- **Benchmark (Live `testnet11` Runner & Reverse-Causality Time-Warp Studio):** [https://benchmark.proven.blue](https://benchmark.proven.blue)

---

## Verified Benchmark Results (`chia-dao-v1` Golden Corpus, `clvmr 0.22.0`)

Across the complete **13-puzzle Chia DAO Standard (`chia-dao-v1`)** (`140/140` `chia_rs` `MEMPOOL_MODE` consensus & attack suites passing, `31/31` spend scenarios producing byte-identical consensus conditions, `262` Z3 contract & totality obligations proven across all 16 DAO modules, and live SpendBundles verified on Chia `testnet11`), **Blue `0.17.0`** beats **both Chialisp 26 and Rue `0.13.1` on `13 / 13` (`100%`) individual DAO puzzles**, achieves a **`36 / 36` (`100%`) clean sweep** across **15 Chia Ecosystem CHIP standards** (**`20,637 B`** vs. **Rue `0.13.1` `22,236 B`, `-7.19%`** and **Chialisp 26 `27,369 B`, `-24.60%`**, `18,285 B` on `--target hf2`, `36 / 36` `verified_clean` relational Z3 translation proofs, and all **`36 / 36` confirmed live on Chia `testnet11`** at blocks `5,168,498` and `5,168,505`; see [`examples/chips/`](examples/chips/README.md)), and wins the **Ecosystem dApps & Games (`pot_potato` covenant)** benchmark (**`1,322 B`** vs. **Rue `0.13.1` `1,460 B`, `-9.45%`** and **Chialisp 26 `2,148 B`, `-38.45%`**, `14` Z3 obligations proven including zero-byte `ghost` `Bag` invariants, confirmed live across a 16-spend multi-snatch + `10 -> 2` bag-collapse + 2-level keyless royalty fan-out lifecycle at **`testnet11` block `5,168,651`**; see [`examples/dapps/`](examples/dapps/README.md)) for **`50 / 50` undefeated 3-way benchmarks** and **`467` proven Z3 obligations (`0` `BLUE-V001` / `BLUE-S001` lint warnings) across all `55` `#![total]` puzzles** — all interactively executable and inspectable backwards via the **Reverse-Causality Time-Warp** engine at [`https://benchmark.proven.blue`](https://benchmark.proven.blue).

| Puzzle Module | Chialisp 26 (`opus`) | Rue `0.13.1` (`rue`) | **Blue `0.17.0`** | Blue vs. Chialisp 26 | Blue vs. Rue `0.13.1` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| [`dao_mint_eve`](examples/chia_dao_v1/dao_mint_eve.blue) | `273 B` | `192 B` | **`166 B`** | **`-39.19%`** | **`-13.54%`** |
| [`dao_vault_payout`](examples/chia_dao_v1/dao_vault_payout.blue) | `417 B` | `288 B` | **`236 B`** | **`-43.41%`** | **`-18.06%`** |
| [`dao_gov_tail`](examples/chia_dao_v1/dao_gov_tail.blue) | `750 B` | `568 B` | **`528 B`** | **`-29.60%`** | **`-7.04%`** |
| [`p2_dao_vault`](examples/chia_dao_v1/p2_dao_vault.blue) | `1,210 B` | `1,021 B` | **`928 B`** | **`-23.31%`** | **`-9.11%`** |
| [`dao_escrow`](examples/chia_dao_v1/dao_escrow.blue) (`0` `unchecked_cast`s) | `2,550 B` | `2,020 B` | **`1,929 B`** | **`-24.35%`** | **`-4.50%`** |
| [`dao_registry`](examples/chia_dao_v1/dao_registry.blue) (`20` Z3 proofs) | `3,899 B` | `3,237 B` | **`3,053 B`** | **`-21.70%`** | **`-5.68%`** |
| [`dao_proposal`](examples/chia_dao_v1/dao_proposal.blue) | `4,701 B` | `3,755 B` | **`3,494 B`** | **`-25.68%`** | **`-6.95%`** |
| [`dao_treasury`](examples/chia_dao_v1/dao_treasury.blue) | `6,156 B` | `4,861 B` | **`4,437 B`** | **`-27.92%`** | **`-8.72%`** |
| [`dao_shrincs_member`](examples/chia_dao_v1/dao_shrincs_member.blue) (Post-Quantum `Bytes48`, `107` Z3 proofs) | `4,846 B` | `3,861 B` | **`3,573 B`** | **`-26.27%`** | **`-7.46%`** |
| **All 13 Core `chia-dao-v1` Modules (`13/13` Wins)** | `31,764 B` | `25,554 B` | **`23,874 B`** | **`-24.84%`** | **`-6.57%`** |

- **Runtime CLVM & Total Mempool Cost (`Exec + 12,000/Byte`):**
  - `dao_mint_eve` (Single Mint): **`-8.97%` raw CLVM exec cost** (`3,980` → `3,623`), **`-9.63%` total mempool cost** vs. Rue `0.13.1` (`100%` byte-for-byte identical consensus conditions).
  - `dao_vault_payout` (4-Recipient Split + Change): **`-9.53%` raw CLVM exec cost** (`16,711` → `15,118`), **`-10.83%` total mempool cost** vs. Rue `0.13.1`.
  - `dao_escrow` (Tranche Release): **`-8.80%` raw CLVM exec cost** (`95,390` → `86,993`), **`-0.48%` total mempool cost** vs. Rue `0.13.1` — with **`0` `unchecked_cast`s** (Layer-1 union guards formally proven crash-subsumed by Z3).
  - `dao_treasury` (Governance Execute + Quorum Snapshot): **`-11.89%` raw CLVM exec cost** (`285,744` → `251,784`), **`-3.73%` total mempool cost** vs. Rue `0.13.1` (`-22.16%` vs. Chialisp 26).
- **Compiler & Z3 Proof Velocity:**
  - Cold Build + Z3 SMT Verification + E-Graph Saturation (3 modules): **`150.7 ms`** (vs. `1,407.8 ms` in `rue-cli 0.13.1` — **`9.3x` faster** while also proving formal Z3 invariants).
  - Content-Addressed Incremental Store Hit: **`0.16 ms`** across all 3 modules (`< 0.1 ms` per module).

---

## New in `0.17.0`

- **Built-In Post-Quantum `std::pqc` Standard Library, `SHRINCS` Drivers & Quantum-Safe Reference Vault:** Write `import std::pqc::*;` anywhere (`blue-cli`, `blue-lsp`, or in-browser `verify.proven.blue`) to access `#![total]` `shrincs_verify` (stateful `FXMSS/WOTS+C` + stateless `SLH-DSA` pure-`SHA-256` post-quantum signatures) and `precommit_spend_hash`, emit native Rust & zero-dependency TypeScript `SHRINCS` off-chain signers and `.abi.json` `quantum_posture` classifications, and deploy [`examples/pqc/pqc_hybrid_precommit_vault.blue`](examples/pqc/pqc_hybrid_precommit_vault.blue) (`2-of-2` `BLS12-381 + SHRINCS` + 2-phase `SHA-256` precommit timelock).
- **`CHIP-0068` Runtime CLVM `verify` Operator (`opcode 37`, `--target hf2`):** Supports `clvm_verify(cost, index, ...args)` and contextual `verify(cost, index, ...)` inside function bodies (preserving top-level `verify theorem(...) { ... }` for `0`-byte Z3 proofs), Z3 `500 <= cost <= u64::MAX` totality proofs, `#[max_cost(N)]` symbolic bounding, Time-Warp causal provenance, and Chialisp `(verify ...)` migration.
- **Post-Quantum Smart-Coin Hygiene Lints (`blue lint --pqc` & `#![pqc_strict]`):** Flags reusable curried ECC public keys (`BLUE-PQC001`), standalone ~256-bit `P-256`/`secp256k1` (`BLUE-PQC002`), and single-step mempool ECC spends lacking `shrincs_verify` or a `SHA-256` precommit timelock (`BLUE-PQC003`).

## New in `0.16.0`

- **First-Class Native Chialisp (`.clsp` / `.clib` / `.clinc`) to Blue Migration (`blue migrate`):** 4-stage compiler pipeline (`chialisp_reader` -> `chialisp_expand` -> `chialisp_lift` -> `chialisp_typeinfer`) upgrading classic Chialisp and `*standard-cl-26*` contracts (including `.clib`/`.clinc` includes, custom `defmacro`s, `#(...)` balanced trees, `&rest`, `(lambda ...)`, all 32 Chia condition opcodes, `-42` `ReserveCreateCoin`, CAT2 `-113` `RunTailCondition`, EIP-712 `softfork` `keccak256_verify`, and reverse-ordered `puzzle-hash-of-curried-function`) into canonically formatted, capability-typed, Z3-verified `.blue` modules with automatic `#[curried]`, Chia-domain Hindley-Milner type inference, `decreases` termination measures, `#![total]` promotion, directory batch migration, and `--verify-equiv` differential `clvmr 0.22.0` parity verification across `52 / 52` real-world Chialisp contracts.
- **All 32 Built-In Chia Condition Structs & `lognot` Intrinsic:** Added `AggSigParent`..`AggSigParentPuzzle` (`43..48`), `AssertConcurrentSpend` (`64`), `AssertConcurrentPuzzle` (`65`), `Softfork` (`90`), and `lognot(x)` (`opcode 27`).

## New in `0.15.0`

- **19-Vector Cryptographic, Consensus & Soundness Hardening:** Residual nil-tail hashing on unrolled struct `tree_hash` (`TH-01`), L1 `#[puzzle]` `solution` `TrustOrigin::UntrustedSolution` isolation (`V-01`), CLVM floored `/` & `%` across negative divisors + unsigned `>>>` Z3 modeling (`V-02`), canonical `(+ x)` `Int` equality lowering with fixed-point canonical-`Int` dataflow (`V-03`), fail-closed interval/Farkas `verify_algebraic` (`V-04`), structural `IfExpr`/`Block` & havoced `ForFold` VCGen (`V-05`), runtime `is Signature` / `is Bytes48` / `is Int` / `is Bool` (`V-06`), `|shift| <= 65535` totality & exact BLS `#[max_cost]` bounds (`V-07`, `V-08`), airtight linear loop/spread/shadowing/temporary enforcement (`L-01`, `L-02`), arbitrary-precision `clvmr` constant folding (`INT-01`), commutative `Int * G1/G2`, point-at-infinity (`0xc000..00`) rejection & `Bytes48` post-quantum keys (`BLS-01`, `BLS-02`, `PQC-01`), `(PoolRole, ClvmExpr)` code-vs-data constant pool isolation (`E-01`, `E-03`), 5-tier `.driver.ts` CLVM serialization + `"Delegated.ArbitraryConditions"` `CHIP-0043` ABI disclosure (`CG-01`, `CG-02`), `BLUE-S001` hash-preimage lint (`VC-01`), and `0o700` `sha256tree`-verified `.blue-cache` + `__priv_<stem>__` import isolation + parser/CLVM/LSP DoS caps (`T-01`, `MOD-01`, `T-02`, `LSP-01`); documented in the [Soundness Ledger (`v0.15.0`)](docs/SOUNDNESS_LEDGER.md).

## New in `0.14.0`

- **Inline Function Contracts & Ghost State (inspired by [Rattle](https://github.com/anthropics/rattle)):** `requires { ... }`, `ensures { ... }` (`result` return binding), `emitted.{created_mojos,count,has}`, zero-runtime-byte `spec fn` helpers, zero-byte `ghost <name>: { <expr> },` struct refinement fields, and `prove! { <lemma> };` localized Z3 cut assertions. On `#[puzzle]` entrypoints, `#[curried]` preconditions cost `0` on-chain bytes (exported as ABI caller contracts) while untrusted `solution` preconditions automatically lower to fail-closed L1 `(x)` guards.
- **Bidirectional Static Type-Checker & Transitive Linearity:** Full static expression type-checking with flow-sensitive `is` union narrowing and recursive linear containment checks blocking `linear struct` capability laundering through structs, tuples, lists, closures, or casts.
- **Totality (`#![total]` / `#[total]`), Termination (`decreases`) & Symbolic Worst-Case `#[max_cost(N)]`:** Z3 proves absence of runtime arithmetic/slice/projection traps and verifies well-founded `decreases` measures on recursive helpers, paired with `BLUE-V001` lint enforcement and target-aware (`mainnet` vs. `hf2`) symbolic worst-case mempool cost ceilings.
- **Per-Puzzle Z3 Relational Translation Validation & Trust Tiers (inspired by [Rattle & AnTT](https://github.com/anthropics/rattle)):** Every compiled puzzle runs a real per-puzzle SMT proof that `(eval raw_clvm env) == (eval opt_clvm env)` (including exact trap equivalence) across all `55 / 55` benchmark puzzles, classifying proofs into `verified_clean` vs. `verified_with_axioms` (`axioms[]`) and documented in the [Soundness Ledger (`v0.14.0`)](docs/SOUNDNESS_LEDGER.md).

## New in `0.13.0`

- **Closures** with real parameters: `let add = fn(a: Int) => a + k; add(x)` is inlined, and escaping closures become CLVM programs with their captured variables curried in.
- **Every BLS12-381 operator** Chia mainnet supports (`point_add`, `pubkey_for_exp`, G1/G2 arithmetic, `g1_map`/`g2_map`, `bls_pairing_identity`, `bls_verify`), with `+`, `-` and `*` on `PublicKey` / `Signature` values and compile-time checks on point literals.
- **Arbitrary-precision integer literals** and a native 1-byte `%`.
- **`--target hf2`** for hard fork 2 (native `sha256tree`, `keccak256(x)`, 1-byte secp opcodes, `modpow`). `blue build` shows what HF2 would save on mainnet builds: 3,794 B across the 55-puzzle corpus (51,704 B to 47,910 B), and 211 B to 115 B for the standard wallet puzzle.
- **The Chia standard wallet puzzle in Blue:** [`examples/standard/`](examples/standard/) holds a port of `p2_delegated_puzzle_or_hidden_puzzle` (211 B vs. 227 B official) with a test proving identical behavior to the official puzzle.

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

# 7. Migrate an existing native Chialisp (.clsp / .clib / .clinc) or Rue 0.13.x (.rue) puzzle (or directory) into idiomatic Blue
cargo run -p blue-cli -- migrate /path/to/puzzle.clsp -o migrated.blue --verify-equiv
cargo run -p blue-cli -- migrate /path/to/puzzle.rue -o migrated.blue --verify-equiv

# 8. Canonically format, lint, run inline clvmr tests, and verify multi-puzzle SpendBundle protocols
cargo run -p blue-cli -- fmt --check examples/chia_dao_v1
cargo run -p blue-cli -- lint --deny-warnings examples/chia_dao_v1
cargo run -p blue-cli -- test examples/chia_dao_v1
cargo run -p blue-cli -- vp examples/chia_dao_v1

# 9. Run 3-way consensus benchmarks (`chia-dao-v1`, 36-puzzle / 15-CHIP, and Ecosystem dApps suites)
cargo run --release -p blue-cli -- bench
cargo run --release -p blue-cli -- bench --chips
cargo run --release -p blue-cli -- bench --dapps

# 10. Emit a consensus-exact Reverse-Causality Time-Warp trace JSON for any CLVM puzzle + solution
# (any command accepts --target hf2 to compile and run under hard fork 2 rules)
cargo run --release -p blue-cli -- trace --puzzle-hex <PUZZLE_HEX> --solution-hex <SOLUTION_HEX>
```

---

## Workspace Architecture (`14` Modular Rust Crates)

| Crate | Responsibility |
| :--- | :--- |
| [`crates/blue-syntax`](crates/blue-syntax) | Span-tracked lexer (with lossless comment extraction), recursive-descent + Pratt parser (`needs`, `fails`, `linear`, `verify`, `test`, `#[puzzle]`, `#[curried]`, `#[max_cost(N)]`), and AST. |
| [`crates/blue-types`](crates/blue-types) | Bidirectional static type checker (with flow-sensitive `is` narrowing), transitive Blood capability effect checker (`needs` / `fails`), and transitive lifetime-free linear UTXO capability checker (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`). |
| [`crates/blue-verify`](crates/blue-verify) | Deterministic Z3 (`:rlimit 500000`) SMT-LIB2 function contract (`requires`/`ensures`/`ghost`/`prove!`) & totality (`#[total]`/`decreases`) prover, 256-bit `BigInt` & `ClvmVal` Fault-Equivalence Guard-Elision Prover, Per-Puzzle Relational CLVM Translation Validation Prover (`RelationalClvmDenoter`), AnTT trust-tier classifier, and Pure-Rust `wasm32` algebraic prover. |
| [`crates/blue-hir`](crates/blue-hir) | High-level IR, partial `sha256tree` constant folder, single-spine `needs` output threader, unified 76-byte `Q_CURRY` combinator, Kraft Depth-6 Huffman frame lowerer, `clvmr` inline `test` runner, and `blue vp` SpendBundle protocol verifier. |
| [`crates/blue-egraph`](crates/blue-egraph) | Deterministic `BTreeMap` Two-Sorted Evaluated-AST E-Graph Superoptimizer (`7`-byte `(a 2 1)` identity trampolines, totality-guided strict `i` lowering, variadic `sha256`/`concat` constant coalescing, small-preimage digest compression, and Kraft-6 `(CODE . POOL)` hoisting). |
| [`crates/blue-clvm`](crates/blue-clvm) | Closed-form `O(1)` path composition, Kraft-invariant Depth-6 Length-Limited Huffman packer, `sha256tree` `mod_hash`, standard `curry`, `clvmr 0.22.0` `ChiaDialect` profiler, and `TracingChiaDialect` Reverse-Causality Time-Warp stepper. |
| [`crates/blue-store`](crates/blue-store) | Domain-separated `SHA-256` content-addressed Merkle compilation & Z3 proof certificate store (`.blue-cache/`). |
| [`crates/blue-codegen`](crates/blue-codegen) | Unified Dual-Target Driver & Clear-Signing Codegen: `<name>.driver.rs`, `<name>.driver.ts` (zero-dependency), and `<name>.abi.json` (`SEP-2640` & `CHIP-0043` with Z3 translation proof receipts). |
| [`crates/blue-migrate`](crates/blue-migrate) | Automated 4-stage Chialisp (`.clsp` / `.clib` / `.clinc`) & Rue (`.rue`) → `.blue` source migrator (`blue migrate`), inferring Chia-domain types, `#[curried]`, `needs`/`fails`, `decreases`, `#![total]`, and upgrading `unchecked_cast` to Z3 crash-subsumed guards. |
| [`crates/blue-fmt`](crates/blue-fmt) | Lossless comment-preserving canonical `.blue` code formatter (`blue fmt` / `blue fmt --check`) with fail-closed AST round-trip verification. |
| [`crates/blue-lint`](crates/blue-lint) | Chia consensus security, least-authority `needs` hygiene, replay-anchor, and Kraft Depth-6 mempool-cliff linter (`blue lint`). |
| [`crates/blue-lsp`](crates/blue-lsp) | Language Server Protocol (`LSP 3.17`) server (`blue-lsp`) providing real-time diagnostics, context-aware auto-suggestions (`textDocument/completion`), active parameter hints (`signatureHelp`), quick-fix code actions, semantic tokens, Z3/mempool cost hovers, formatting, and symbol navigation for [`editors/oh-my-pi`](editors/oh-my-pi) (`oh-my-pi` / `omp`), [`editors/vim`](editors/vim) (`vi`, `Vim` & `Neovim`), and [`editors/vscode`](editors/vscode) (VS Code, Antigravity & Cursor). |
| [`crates/blue-wasm`](crates/blue-wasm) | WebAssembly (`wasm32-unknown-unknown`) in-browser compiler, `clvmr 0.22.0` profiler, Reverse-Causality Time-Warp tracer (`trace_execution`), formatter, linter, test runner, and Chialisp & Rue migrator (`migrate_source`) powering `verify.proven.blue` and `benchmark.proven.blue`. |
| [`crates/blue-cli`](crates/blue-cli) | `blue` CLI binary (`check`, `fmt`, `lint`, `test`, `verify`, `vp`, `build`, `inspect`, `profile`, `migrate`, `bench`, `trace`). |

---

## IDE & Editor Integrations (`oh-my-pi`, `vi` / `Vim` / `Neovim`, VS Code)

| Editor / IDE | Package | Setup & Capabilities |
| :--- | :--- | :--- |
| **`oh-my-pi` (`omp`)** | [`editors/oh-my-pi`](editors/oh-my-pi) | `bash editors/oh-my-pi/install.sh` — Registers `blue-lsp` in `~/.omp/agent/lsp.json` (auto-suggestions, hovers, code actions, semantic tokens, and post-hashline-edit diagnostics), installs 7 native `omp` tools (`blue_check`, `blue_verify_z3`, `blue_profile_mempool`, `blue_test`, `blue_format`, `blue_migrate_contract`, `blue_migrate_rue`), Tree-sitter `highlights.scm` + `ast-grep` rules, the `proven-blue` TUI theme, and all 5 `SEP-2640` `SKILL.md` playbooks. |
| **`vi`, `Vim` & `Neovim`** | [`editors/vim`](editors/vim) | `bash editors/vim/install.sh` — Zero-plugin `syntax/blue.vim`, `indent/blue.vim`, `<C-x><C-o>` `omnifunc` auto-suggestions (`autoload/blue.vim`), `:make` Quickfix (`compiler/blue.vim`), Universal Ctags (`Ctrl-]` in classic `vi`), and `require("blue_nvim").setup()` native Neovim `blue-lsp` integration. |
| **VS Code / Antigravity / Cursor** | [`editors/vscode`](editors/vscode) | TextMate grammar (`blue.tmLanguage.json`), bracket/comment configuration, and automatic `blue-lsp` client activation on `.blue` workspaces. |

---

## Documentation, Agent Skills & Community

- [MCP 2.0 (`SEP-2640`) Downloadable Agent Skills (`skills/`)](skills/) — `blue-smart-contracts`, `blue-security-and-z3-verification`, `blue-clvm-cost-superoptimization`, `blue-chip-action-layer-dapps`, and `blue-migration-from-chialisp-and-rue`
- [Chia Ecosystem CHIPs 3-Way & Live `testnet11` Benchmarks (`36` Puzzles Across `15` CHIPs)](examples/chips/README.md)
- [Ecosystem dApps & Games 3-Way & Live `testnet11` Benchmarks (`Pot Potato` Covenant)](examples/dapps/README.md)
- [Formal Verification Soundness Ledger (`v0.15.0`)](docs/SOUNDNESS_LEDGER.md)
- [Compiler Internals & Mathematical Proofs Guide](docs/COMPILER_INTERNALS.md)
- [Architecture & Design Decision Ledger (`D1`–`D8`)](docs/ARCHITECTURE_DECISIONS.md)
- [Contributing Guide](CONTRIBUTING.md)
- [Security & Responsible Disclosure Policy](SECURITY.md)
- [Changelog](CHANGELOG.md)
- [Code of Conduct](CODE_OF_CONDUCT.md)

---

## Intellectual Lineage & Open-Source Attribution

Blue is a clean-room Rust implementation that builds upon ideas, specifications, and open-source research from:

- **Blood** ([blood-lang.org](https://blood-lang.org), [`anomalyco/blood`](https://github.com/anomalyco/blood), MIT License, **Kit Langton** and **Anomaly**) — inspired Blue's explicit `needs` and `fails` capability signatures, lifetime-free linear resource handles, content-addressed incremental compilation, and first-class `verify` blocks.
- **Rue** ([rue-lang.com](https://rue-lang.com), [`xch-dev/rue`](https://github.com/xch-dev/rue), Apache-2.0, **Brandon Haggstrom / Rigidity** and `xch-dev`) — pioneered statically typed Rust-like smart-coin ergonomics, curried puzzle parameters, and structured CLVM tree lowering.
- **Rattle & AnTT** ([`anthropics/rattle`](https://github.com/anthropics/rattle), Apache-2.0, Copyright &copy; 2026 **Anthropic, PBC**) — inspired Blue `0.14.0`'s function-attached `requires` / `ensures` contracts with zero-byte caller-discharged preconditions, zero-byte `ghost` struct refinement invariants, inline `prove!` cut lemmas, `#![total]` / `#[partial]` / `decreases` trap-freedom, `--no-cache` cold verification, Soundness Ledger discipline, and `verified_clean` vs. `verified_with_axioms` (`axioms[]`) trust-tier accounting (adapted clean-room in Blue over Z3 SMT-LIB2 and Chia CLVM semantics).
- **Chia, Chialisp & `clvmr`** ([chialisp.com](https://chialisp.com), [`Chia-Network/clvm_rs`](https://github.com/Chia-Network/clvm_rs), [`Chia-Network/chips`](https://github.com/Chia-Network/chips), [`bramcohen/chialisp-shrincs`](https://github.com/bramcohen/chialisp-shrincs), Apache-2.0, **Bram Cohen**, **Richard Kiss** (`CHIP-0068`), **Chia Network, Inc.**, and CHIP authors) — Coin-Set model, `ChiaDialect` virtual machine, `SHRINCS` post-quantum hybrid hash signatures, and Ecosystem CHIP specifications.
- **Z3 Theorem Prover** ([`Z3Prover/z3`](https://github.com/Z3Prover/z3), MIT License, **Leonardo de Moura** and **Nikolaj Bjørner** at **Microsoft Research**), **Equality Saturation / `egg`** ([egraphs-good.github.io](https://egraphs-good.github.io), MIT License, **Max Willsey**, **Chandrakana Nandi**, **Yisu Remy Wang**, **Oliver Flatt**, **Zachary Tatlock**, and **Pavel Panchekha**), Length-Limited Prefix Trees (**David A. Huffman** and **Lawrence G. Kraft**), and **Pot Potato** ([`cameroncooper/pot-potato`](https://github.com/cameroncooper/pot-potato), `0BSD`, **Cameron Cooper**).

---

## License

Licensed under either of

- **Apache License, Version 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>)
- **MIT License** ([`LICENSE-MIT`](LICENSE-MIT) or <http://opensource.org/licenses/MIT>)

at your option (see [`LICENSE`](LICENSE)).

### Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Blue by you, as defined in the Apache-2.0 license, shall be dual licensed as above, without any additional terms or conditions.
