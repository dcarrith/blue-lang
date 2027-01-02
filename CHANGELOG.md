# Changelog

All notable changes to **Blue** are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.17.0] - 2027-01-02

### Added
- **Built-In Post-Quantum `std::pqc` Standard Library, Native `SHRINCS` Signers & Reference Quantum-Safe Covenant (`blue-syntax`, `blue-clvm`, `blue-hir`, `blue-codegen`):**
  - Embedded `#![total]` `std::pqc` (`import std::pqc::*;` / `import std::pqc::shrincs_verify;` across `blue-cli`, `blue-lsp`, and filesystem-free in-browser `blue-wasm`) providing `shrincs_verify(public_key: Bytes48, message_hash: Bytes32, signature: Bytes)` (stateful `FXMSS/WOTS+C` `height < 255` + stateless `SLH-DSA` `height == 255` pure-`SHA-256` signatures, pinned to Bram Cohen's `bramcohen/chialisp-shrincs` `285fd6f`) and `precommit_spend_hash(recipient_ph: Bytes32, amount: Int, salt: Bytes32) -> Bytes32`.
  - Added `blue_clvm::shrincs` (`verify_shrincs_raw`, `derive_stateful_public_key`, `sign_stateful`) and dual-target `SHRINCS` off-chain signing helpers in `<module>.driver.rs` and zero-dependency `<module>.driver.ts`.
  - Added deterministic `quantum_posture` (`"pqc_hash_only"` | `"pqc_hybrid"` | `"ecc_precommit_shielded"` | `"ecc_ephemeral_utxo"` | `"ecc_reused_pubkey_exposed"`) to `<module>.abi.json`, `.driver.rs`, and `.driver.ts`.
  - Added [`examples/pqc/pqc_hybrid_precommit_vault.blue`](examples/pqc/pqc_hybrid_precommit_vault.blue) (`#![total]`, `#![pqc_strict]`): a Z3-verified 2-phase `SHA-256` Precommit + `AssertHeightRelative` Timelock + `2-of-2` Classical (`BLS12-381` `AggSigMe`) & Post-Quantum (`SHRINCS` `Bytes48`) covenant with `emitted.created_mojos == my_amount` balance conservation proven across all spend modes.
- **`CHIP-0068` Runtime CLVM `verify` Operator (`opcode 37`, `--target hf2`; `blue-syntax`, `blue-clvm`, `blue-hir`, `blue-egraph`, `blue-verify`, `blue-migrate`):**
  - Registered `--target hf2` builtin `clvm_verify(cost: Int, index: Bytes | Int | nil, ...args: Any)` (`opcode 37`, `MIN_COST = 500`, canonical non-negative `u64` cost encoding, atom `index` check, strict `NO_UNKNOWN_OPS` mempool mode vs. soft-fork forward-compatibility mode, `"sha256"` and `"shrincs"` HF2 check indices, and Time-Warp `TracingChiaDialect` causal provenance; attributed to **Richard Kiss**, [`Chia-Network/chips#235`](https://github.com/Chia-Network/chips/pull/235)).
  - Added contextual parser disambiguation so top-level `verify theorem(...) { ... }` remains exclusively for `0`-byte compile-time Z3 theorems while expression-level `verify(cost, index, ...)` inside function bodies and migrated Chialisp `(verify cost index ...)` lower cleanly to `clvm_verify(...)`.
  - Added `#![total]` Z3 proof obligation `500 <= cost <= 18_446_744_073_709_551_615` (`chip0068_verify_cost_in_u64_range`) and `#[max_cost(N)]` symbolic cost integration.
- **Opt-In Post-Quantum Hygiene Linter (`blue lint --pqc` & `#![pqc_strict]`; `blue-lint`, `blue-cli`, `blue-fmt`, `blue-lsp`):**
  - Added `#![pqc_strict]` module attribute (formatted idempotently by `blue fmt` and offered in `blue-lsp` completions) and CLI `blue lint --pqc` enforcing `BLUE-PQC001` (curried ECC public-key reuse in coin-creating covenants without `shrincs_verify`), `BLUE-PQC002` (standalone ~256-bit `R1PublicKey` P-256 or `K1PublicKey` `secp256k1` without `shrincs_verify`), and `BLUE-PQC003` (curried-ECC spends without `shrincs_verify` or an N-block `SHA-256` precommit timelock) while preserving `0` warnings on default `blue lint` across all 55 classical CHIP/DAO/dApp benchmark modules.

## [0.16.0] - 2027-01-02

### Added
- **4-Stage Native Chialisp (`.clsp` / `.clib` / `.clinc`) to Blue Migrator (`blue-migrate`, `blue-cli`, `blue-wasm`, `editors/oh-my-pi`):**
  - **Stage 1 (`chialisp_reader` & `chialisp_expand`):** Span- & comment-preserving S-expression reader supporting classic Chialisp through `*standard-cl-26*` (`#(...)` balanced binary trees, improper dotted pairs, `; Curried:` header extraction, 256-bit `BigInt` & `0b`/`0x` literals, `` ` `` / `,` quasiquotation), pre-expansion canonical stdlib recognizer (`sha256tree` -> `tree_hash`, `sha256 1` -> `tree_hash_atom`, `sha256 2` -> `tree_hash_pair`, `curry_hashes`/`curry_hashes_inline` -> `curry_tree_hash`, classic reverse-ordered `puzzle-hash-of-curried-function` -> forward-ordered `curry_tree_hash`, `b32` -> `is Bytes32`, `canon_int` -> `is Int`), `.clib`/`.clinc` resolver (both bundled self-contained and `--no-bundle-includes` `import <lib>;` modes), and deterministic CLVM `defmacro` / `defmac` expansion.
  - **Stage 2 (`chialisp_lift`):** HIR idiom lifter & control-flow unnester inferring `#[curried]` parameters, lifting nested parameter and `assign`/`let`/`let*` destructuring (`(@ alias pat)`, `#(a b c)`, `&rest` call/defun arguments) with alpha-renaming, breaking mutual recursion cycles (`chip0043_mips_m_of_n`), unnesting right-leaning `(if cond body (x "err"))` validation pyramids into flat `assert cond, Err;` guards, lifting all **32** Chia consensus condition opcodes (plus `-42` `ReserveCreateCoin` and CAT2 `-113` `RunTailCondition`), lifting mainnet EIP-712 `softfork` `keccak256` guards into `keccak256_verify`, and lifting Chialisp 23/26 `(lambda ...)` into native Blue closures.
  - **Stage 3 (`chialisp_typeinfer`):** Whole-module Chia-domain Hindley-Milner type & union (`T | nil`) constraint solver, zero-cost `as Int` / `as Bytes` coercion insertion across untyped Chialisp domain puns (`shrincs.clib`), structural `decreases` termination inference, and automatic `#![total]` / `#[total]` VCGen promotion.
  - **Stage 4 (Unified CLI, Wasm Bridge & 52-Puzzle Golden Corpus Gate):** Upgraded `blue migrate <FILE|DIR> [-o <OUT>] [--from auto|chialisp|rue] [-I <DIR>] [--curried <A,B>] [--no-bundle-includes] [--verify-equiv]`, added `WasmRequest::MigrateSource` in `blue-wasm`, added `blue_migrate_contract` to `editors/oh-my-pi`, and verified `100%` canonical `blue-fmt` round-trip idempotency, Z3 + E-Graph compilation, strictly smaller bytecode than `chialisp 0.7.0` (`*standard-cl-26*`), and `100%` bit-for-bit `clvmr 0.22.0` spend condition parity across all **52** real-world Chialisp corpus contracts (`36` Ecosystem CHIPs + `pot_potato` + `15` `chia-dao-v1` & `aether` Opus modules).
- **Complete 32-Opcode Built-In Chia Condition Structs & `lognot` Builtin (`blue-syntax`, `blue-types`, `blue-hir`):**
  - Added typed built-in condition structs for `AggSigParent` (`43`), `AggSigPuzzle` (`44`), `AggSigAmount` (`45`), `AggSigPuzzleAmount` (`46`), `AggSigParentAmount` (`47`), `AggSigParentPuzzle` (`48`), `AssertConcurrentSpend` (`64`), `AssertConcurrentPuzzle` (`65`), and `Softfork` (`90`), plus 1-byte `lognot(x: Int) -> Int` (`opcode 27`) with exact Z3 two's-complement `-1 - x` modeling.

### Fixed
- **Block Expression Prefix Parsing & `Any` Branch Unification (`blue-syntax`, `blue-types`):** Fixed `Parser::parse_prefix` on `{ stmts...; expr }` block expressions (`TokenKind::LBrace`) and ordered `Any` absorption before `is_assignable` in `unify_branch_types` so `[any_val, nil, 0]` unifies to `List<Any>`.

## [0.15.1] - 2027-01-02

### Fixed
- **32-Bit / `wasm32-unknown-unknown` 5-Byte CLVM Atom Length Decoding (`blue-store`):** Decoded 5-byte CLVM atom length prefixes (`0xf8..0xfb`) via `u64` + `usize::try_from` in `sha256tree_serialized_clvm`, preventing 32-bit `usize << 32` shift overflow when compiling `blue-wasm` for `wasm32-unknown-unknown`.

## [0.15.0] - 2027-01-02

### Security & Soundness Hardening (19-Vector Cryptanalysis Mitigation Suite)
- **Consensus Hashing, Z3 VCGen, Trust Boundaries & Guard-Erasure Soundness (`TH-01`, `V-01`–`V-08`, `D4-01`/`E-02`, `VC-01`):**
  - `TH-01`: Unrolled structural `tree_hash(s)` now verifies residual non-spread struct tails (`(sha256 (q . 1) cur)` when `!cur.is_nil()`), trapping fail-closed on smuggled trailing list elements at `0` byte overhead on constructed literals and matching `--target hf2` `(sha256tree s)` bit-for-bit.
  - `V-01`: Introduced `TrustOrigin::{Trusted, RuntimeIsCheck, UntrustedSolution}` in `blue-hir::vcgen` so uncurried `#[puzzle]` `solution` parameters never inject unverified `ghost` struct invariants or fixed byte lengths (`32`/`48`/`96`), discharged all `ghost` and byte-length preconditions when forwarding `solution` arguments to helpers, prevented `x as T` casts from fabricating proof facts, and enforced the consensus `len > 0` invariant when narrowing `!(x is nil)`.
  - `V-02`: Lowered `/` and `%` in `SmtExpr::to_smtlib2` and `eval_int` to exact CLVM floored semantics across negative divisors, and separated unsigned byte-shift `>>>` (`op::LSH`) from arithmetic `>>` (`op::ASH`) in Z3 VCGen.
  - `V-03`: Canonicalized unverified `solution`-derived `Int` operands in `==` / `!=` via unary `(+ x)` (`op::ADD` 1-arg, trapping on smuggled pairs and normalizing non-minimal atoms like `0x00` and `0x0001`), backed by interprocedural fixed-point canonical-`Int` dataflow (`compute_canonical_int_vars`) so `#[curried]` parameters, arithmetic bindings, and loop accumulators pay `0` redundant bytes.
  - `V-04`: Replaced the unsound `Ge | Gt => true` wildcard in `blue-verify::verify_algebraic` with a fail-closed interval + Farkas linear difference prover (`Proven` only when deductively entailed, `Unknown` otherwise).
  - `V-05`: Added recursive structural `merge_sym_val_ite` across `IfExpr` and multi-return `Expr::Block`, havoced `ForFold` accumulators across iterations, tainted `emitted_unbounded` when loops emit conditions, and scanned nested `ForFold`/`ForMap`/`Block` statements for `prove!`.
  - `V-06`: Completed runtime `x is Signature` (`96 B`), `x is Bytes48` (`48 B`), `x is Int`, and `x is Bool` lowering.
  - `V-07` & `V-08`: Enforced `|shift| <= 65535` totality bounds under `#[total]`, required dominating `.length <= K` loop bounds under `#[max_cost(N)]`, updated Mainnet & HF2 BLS symbolic cost formulas to exact `clvmr 0.22.0` tables, made `sanitize_ident` injective (`_u{:02x}_`), and added uninterpreted `depth > 64` & inductive-step `:rlimit` axiom accounting in `RelationalClvmDenoter`.
  - `D4-01` / `E-02`: Hardened `D4` crash-subsumption guard erasure against typed tuple sub-constraints, short-circuit `&&`/`||` RHS expressions, unused `let` bindings, shadowed aliases, early-returning branches, and uninvoked lambdas.
  - `VC-01`: Added `BLUE-S001` lint diagnostic warning on unguarded variable-length `Bytes + Bytes` concatenation inside `sha256` / `keccak256`.
- **Airtight Linearity, Arbitrary-Precision Constant Folding, BLS12-381, Post-Quantum `Bytes48` & E-Graph Isolation (`L-01`, `L-02`, `INT-01`, `BLS-01`, `BLS-02`, `PQC-01`, `E-01`, `E-03`):**
  - `L-01` & `L-02`: Closed all 9 linear capability escape hatches (`for..fold`/`for..map` outer consumption, filtered linear comprehensions, direct `__tup_` prefix bindings without complete tuple unpack, shadowing unconsumed linear variables, struct spread `...base`, short-circuit `&&`/`||` RHS consumption, spread/non-linear `Expr::Invoke`, temporary linear field projections, and block-local exits).
  - `INT-01`: Replaced `i128`-truncated constant folding with `clvmr`-backed arbitrary-precision evaluation (`MAX_CONST_ATOM_BYTES = 65,536`, fixing `> 8`-byte `Int` constant addition and `1 << 119` sign promotion) and added `try_decode_clvm_int` (`<= 16` minimal bytes).
  - `BLS-01`, `BLS-02`, `PQC-01`: Added commutative `Int * PublicKey` / `Int * Signature` scalar multiplication, compile-time rejection of compressed G1/G2 points-at-infinity (`0xc000..00`), `bls_pairing_identity`/`bls_verify` arity and alternating G1/G2 type checks, and the 48-byte `Bytes48` primitive for post-quantum SHRINCS hash-root keys (`dao_shrincs_member.blue`, `107` Z3 proofs).
  - `E-01` & `E-03`: Fixed `is_open_let_frame` and `count_var_uses_in_expr` for `let`-bound first-class closures and keyed `hoist_quoted_pool` by `(PoolRole, ClvmExpr)` (`StaticData` vs. `OpenHelper` vs. `RecBody`) with `max_open_let_depth < 118` overflow protection.
- **Drivers, CHIP-0043 Clear-Signing, Cache Integrity, Import Isolation & DoS Caps (`CG-01`, `CG-02`, `T-01`, `MOD-01`, `T-02`, `LSP-01`):**
  - `CG-01` & `CG-02`: Upgraded `.driver.ts` to Chia's full 5-tier CLVM atom serializer without stack-spreading `...b`, escaped Rust keywords (`r#...`) in `.driver.rs`, emitted executable `validate_preconditions` / `validateCurriedParams` helpers, and added `target` + `delegates_arbitrary_conditions` (`"Delegated.ArbitraryConditions"`) to `<puzzle>.abi.json`.
  - `T-01`, `MOD-01`, `T-02`, `LSP-01`: Enforced UID-isolated `0o700` `.blue-cache` directories with symlink rejection and pure-Rust `sha256tree == mod_hash` verification on every cache read, mangled non-exported/unselected imported module symbols as `__priv_<stem>__<name>`, bounded parser nesting (`MAX_PARSE_DEPTH = 48`), iterative CLVM deserialization depth (`MAX_CLVM_DEPTH = 512`), mutual-recursion cycles, and inline AST node budgets (`262,144`), and capped `blue-lsp` `Content-Length` frames at `16 MiB`.
  - Verified by `16` multi-vector adversarial PoC tests in `crates/blue-hir/tests/v015_cryptanalysis_hardening.rs` + `lsp01` unit tests while maintaining an undefeated **`50 / 50` (`100%`) 3-way benchmark sweep** (`20,637 B` across 36 CHIPs / `18,285 B` HF2; `23,874 B` across 13 `chia-dao-v1` puzzles / `22,962 B` HF2; `1,322 B` on `pot_potato`; `51,704 B` across all 55 puzzles / `47,910 B` HF2; `467` Z3 obligations proven).

## [0.14.2] - 2027-01-01

### Changed
- **Single-Subprocess Batched Z3 Verification & Sub-Millisecond Merkle Cache Reuse (`blue-verify`, `blue-hir`, `blue-store`, `blue-cli`):**
  - Added `Z3Solver::verify_batch`, discharging all `verify` blocks and function-level `#![total]` / `requires` / `ensures` / `decreases` obligations in a single `z3 -in -smt2` subprocess with `(reset)` isolation between queries instead of spawning `O(N)` OS subprocesses.
  - Added `compile_module_bytecode_only` for `--target hf2` byte-savings hints in `blue build` and live execution tracing in `blue trace --file`, eliminating duplicate Z3 proof runs during mainnet builds.
  - Persisted serialized `CompiledModule` and `hf2_bytes` in `IncrementalStore` (`CachedArtifact`), cutting cached `blue build` and `blue verify` invocations on 97-obligation post-quantum modules (`dao_shrincs_member`) from `~61,000 ms` to `< 2 ms` (and cold `blue build` to `~7,500 ms`).

## [0.14.1] - 2027-01-01

### Added
- **Full 59-File Reference Corpus Upgrade (`#![total]` + `v0.14.0` Contracts Across All `55` Puzzles & `4` Libraries):**
  - Upgraded all `59` `.blue` files (`19` in `examples/chia_dao_v1/`, `37` in `examples/chips/blue/`, `2` in `examples/dapps/blue/`, and `1` in `examples/standard/`) to `#![total]` trap-freedom with `decreases { ... }` termination proofs, `requires` / `ensures` / `emitted.*` contracts, zero-byte `ghost` struct refinement invariants (`struct Bag` in `pot_potato` & `pot_potato_v2`), `spec fn` specifications, and caller-proven zero-byte helper preconditions.
  - Expanded proven Z3 proof obligations across the 55-puzzle corpus **`4.2x` (`107` -> `449` proven obligations, `54` L1 runtime guards crash-subsumed, `0` `BLUE-V001` lint warnings across `--deny-warnings`)** while **shrinking total compiled CLVM bytecode by `-184 B` (`51,382 B` -> `51,198 B`, `47,394 B` on `--target hf2`, zero regressions on any puzzle)**:
    - `chip0037_cat_v2.blue`: **`1,227 B` -> `1,147 B` (`-80 B`, `-10.11%` vs. Rue `1,276 B`, `-26.43%` vs. Chialisp 26 `1,559 B`)**, nesting `RunTail` inside `CreateCoin` and replacing eager `&` with short-circuit `&&` on 33-byte `0xcb` ring announcements (preventing a `substr` trap on 0-byte `CreateCoinAnnouncement`s).
    - `aether_mirror_slot.blue`: **`1,022 B` -> `962 B` (`-60 B`)**, moving 4 curried 32-byte invariants into zero-byte `#[curried]` `requires` contracts exported in `aether_mirror_slot.abi.json`.
    - `dao_registry.blue`: **`3,061 B` -> `3,029 B` (`-32 B`, `20` Z3 proofs)**, discharging `config.issuer_pk` 48-byte BLS public-key checks at call sites via a zero-byte `requires` contract on `attest`.
    - `dao_shrincs_member.blue` + `shrincs_lib.blue`: **`3,569 B` -> `3,557 B` (`-12 B`, `97` Z3 proofs)**, proving every WOTS+C, FXMSS, FORS, and SLH-DSA hypertree byte-slice bound and loop termination measure under `#![total]`.
  - **Updated 3-Way Corpus Totals (`clvmr 0.22.0` `MEMPOOL_MODE`):**
    - **36-Puzzle / 15-CHIP Corpus (`examples/chips/`):** **`20,531 B`** (`-7.67%` vs. Rue `0.13.1` `22,236 B`, `-24.98%` vs. Chialisp 26 `27,369 B`; `-7.48%` mempool cost vs. Rue, `-24.61%` vs. Chialisp 26; `18,179 B` on `--target hf2`; `36/36` `verified_clean`).
    - **13-Puzzle `chia-dao-v1` Standard (`examples/chia_dao_v1/`):** **`23,518 B`** (`-7.97%` vs. Rue `0.13.1` `25,554 B`, `-25.96%` vs. Chialisp 26 `31,764 B`; `22,596 B` on `--target hf2`).
- **VCGen, Type-Checker, HIR Crash-Subsumption, Linter & Migrator Enhancements (`blue-types`, `blue-hir`, `blue-lint`, `blue-migrate`):**
  - Added zero-byte specification measure `tree_size(expr) -> Int` for binary S-expression tree induction (`dao_council::walk`, `chip0043_mips_m_of_n::hash_and_run`), typed `SymVal::List` `.first` (with automatic `ghost` struct invariant injection) and `.rest` length tracking, flow-sensitive `is` union narrowing with `cast_memo` stability across chained `&&` guards, 1-byte CLVM two's-complement `[-128, 127]` cast bounds, `D4` Z3 crash-subsumption for non-zero divisor and slice-bound assertions, `(i (not X) T E) ==> (i X E T)` branch inversion, import-aware `lint_module_scoped`, and automatic `decreases { xs.length }` synthesis in `blue migrate`.

## [0.14.0] - 2027-01-01

### Added
- **Bidirectional Static Type-Checker & Airtight Transitive Linearity (`blue-types`):**
  - Full bidirectional type inference and checking across primitives, unions (`T | nil`), structs, tuples, lists, closures, struct destructuring (`let Struct { f1, f2 } = val;`), and flow-sensitive `is` type narrowing across `if`, `assert`, and `matches!` guards.
  - Recursive linear containment enforcement (`type_contains_linear`): embedding a `linear struct` inside a non-linear `struct`, tuple, list, union, closure capture, or `as` cast is rejected at compile time (`LinearFieldContainmentError`, `LinearContainerError`, `LinearCastError`).
- **Inline Function Contracts, `emitted.*` Observers, `spec fn`, Zero-Byte `ghost` Invariants & `prove!` Cut Lemmas (`blue-syntax`, `blue-fmt`, `blue-lsp`, `blue-hir`, `blue-verify`, `blue-codegen`; inspired by [Rattle & AnTT](https://github.com/anthropics/rattle), Apache-2.0, Anthropic, PBC):**
  - Functions and `#[puzzle]` entrypoints accept `requires { ... }`, `ensures(ret) { ... }` / `ensures { ... }`, and `decreases <expr>` clauses.
  - `ensures` clauses can inspect emitted consensus conditions via `emitted.created_mojos`, `emitted.count`, and `emitted.has(Condition { ... })`.
  - `spec fn` declarations provide zero-runtime-byte mathematical specification helpers usable inside `verify`, `requires`, `ensures`, `invariant`, `decreases`, and `prove!(...)`.
  - Structs support zero-runtime-byte `ghost` fields and `invariant { ... }` clauses verified by Z3 at every struct literal and spread update (`Struct { ...base, field: val }`) and erased completely before CLVM layout and `tree_hash` computation.
  - `prove!(expr);` emits a localized Z3 proof obligation and injects `expr` as a cut lemma for subsequent proof obligations in the same scope without generating runtime CLVM bytecode.
  - **Trust-Boundary Contract Semantics on `#[puzzle]`:** Preconditions referencing only `#[curried]` parameters emit `0` runtime bytes and export caller obligations into `<name>.abi.json` (`curriedPreconditions`); preconditions referencing untrusted `solution` parameters emit fail-closed on-chain L1 `(x)` guards (including a 15-byte proper-list length combinator for bounded `xs.length <= K` preconditions) and inject proven facts into function VCGen.
  - Arbitrary-precision 256-bit `BigInt` SMT-LIB2 emission eliminates `i128` truncation in Z3 proof queries.
- **Trap-Freedom (`#[total]` / `#![total]`), `decreases` Termination, `BLUE-V001` Lint & Symbolic Worst-Case `#[max_cost(N)]` (`blue-hir`, `blue-lint`):**
  - `#![total]` (module-level, with `#[partial]` per-function opt-out) and `#[total]` prove absence of division/modulo by zero, negative or inverted `substr` slices, and unnarrowed union field projections, while requiring a non-negative strictly decreasing `decreases` measure on recursive functions.
  - `BLUE-V001` lint flags deployable `#[puzzle]` modules that omit `#![total]` or `#[total]`.
  - `#[max_cost(N)]` computes a target-aware (`mainnet` vs. `hf2`) symbolic worst-case execution + `12,000 * puzzle_bytes` mempool cost bound across all bounded control-flow paths (`symbolicWorstCaseMempoolCost`) alongside concrete sample profiling.
- **Per-Puzzle Relational Z3 Translation Validation, AnTT Trust Tiers & Soundness Ledger (`blue-verify`, `blue-cli`, `docs/SOUNDNESS_LEDGER.md`):**
  - Replaced fixed algebraic templates with `RelationalClvmDenoter`, proving `(eval raw_clvm env) == (eval opt_clvm env)` and exact fault-equivalence over `(EvalRes (EvalOk ClvmVal) (EvalTrap))` in decidable `QF_UFLIA + DT` for every compiled puzzle using Cone-of-Influence query slicing, hash-consed associative `+`/`concat` normalization, and inductive recursive `CONS`-frame invariants (`55 / 55` real-world puzzles verified).
  - Added AnTT-style trust-tier reporting (`verified_clean` vs. `verified_with_axioms` with full `axioms[]` inventory for `assume`, `#[partial]`, `unchecked_cast`, or `--skip-verify`), `blue verify --no-cache` for cold proof re-verification, and [`docs/SOUNDNESS_LEDGER.md`](docs/SOUNDNESS_LEDGER.md).

### Fixed
- **Dominated-Prefix `known_pairs` Soundness Fix (`blue-egraph`, `blue-hir`):** Caught and fixed a circularity uncovered by per-puzzle Z3 relational translation validation on `chip0066_issuance_deadline`, where passing `guaranteed_evaluated_pairs(expr)` as `known_pairs` to `expr` itself allowed `(c (path_first P) (path_rest P)) ==> P` to erase a trailing parameter spine check before invoking a `Tail` closure. Restricted `known_pairs` to strictly dominated prefixes (`pairs_from_dominated_paths`) and forwarded `...spread` suffixes directly in `Expr::Invoke`.

## [0.13.0] - 2026-12-31

### Added
- **Closures:** `fn(x: Int) => expr` and `fn(x: Int) -> T { ... }` are real closures. Direct calls of a `let`-bound closure are inlined; escaping closures compile to CLVM programs with only the referenced outer variables curried in at runtime, so they run like any delegated puzzle. Capturing a `linear` capability is rejected (`LinearCaptureError`).
- **BLS12-381 operators (live on mainnet since the 2024 hard fork):** `point_add` / `g1_add`, `pubkey_for_exp`, `g1_subtract`, `g1_multiply`, `g1_negate`, `g2_add`, `g2_subtract`, `g2_multiply`, `g2_negate`, `g1_map`, `g2_map`, `bls_pairing_identity`, `bls_verify`. `+`, `-`, unary `-` and `* Int` on `PublicKey` / `Signature` values map to these opcodes, matching Rue.
- **Typed BLS literals:** `PublicKey` (G1, 48 B) and `Signature` (G2, 96 B) literals in `const`, typed `let` and `as` casts are length-checked and run through the consensus `point_add` / `g2_add` operator at compile time, so off-curve and wrong-subgroup points fail the build.
- **Arbitrary-precision integer literals:** decimal, hex and binary literals wider than 128 bits (for example the BLS group order) compile to their exact CLVM atoms.
- **`--target hf2`:** opt-in hard fork 2 code generation (native `sha256tree` opcode 63, `keccak256(x)` as a value via opcode 62, 1-byte secp opcodes 64/65, `modpow` opcode 60) with the HF2 `clvmr` flags for `blue test` and `blue trace`. The default `--target mainnet` now runs programs under Chia's mempool flags (`MEMPOOL_MODE` plus operand `LIMITS`). `blue build` on mainnet prints the bytes HF2 would save. Across the 55-puzzle corpus HF2 saves 3,804 B (51,388 B to 47,584 B).
- **Runtime `curry(module, args...)`** builds curried puzzle reveals on-chain.
- **Shared builtin registry (`blue_syntax::BUILTINS`):** the compiler and the language server read one table, with argument-count checks and HF2-only gating; a test compiles a call to every entry.
- **Standard wallet puzzle port:** `examples/standard/p2_delegated_puzzle_or_hidden_puzzle.blue` (211 B vs. 227 B for the official Chialisp puzzle) with an acceptance test proving identical outputs and failures across 9 vectors (delegated spends, hidden-puzzle reveals, wrong keys, invalid points), plus `testnet11_standard_wallet_live.py` for a live spend next to the official puzzle.
- `blue_syntax::walk`: shared scope-aware AST visitors and free-variable analysis.

### Changed
- `a % b` compiles to the native modulus opcode 61 (`ff3d...`, 7 B) instead of `(r (divmod a b))` (11 B): 4 B and 48,000 mempool cost saved per use. The CHIP corpus drops to 20,605 B (-7.33% vs. Rue 0.13.1).
- The disassembler names every operator, but keeps condition codes inside quoted data as numbers.

### Fixed
- Lambda literals no longer discard their parameters (previously a same-named outer variable was silently read instead).
- The language server no longer offers builtins the compiler rejected (`point_add`, `pubkey_for_exp`, `strlen`, `concat`, `sha256tree`).
- Compile-time folding of `/` and `%` now uses CLVM floor semantics (`-7 / 2 == -4`, `7 % -2 == -1`), `+`, `-` and `*` no longer overflow `i128`, and operands wider than 15 bytes are never folded through `i128`.

## [0.12.2] - 2026-12-31

### Added
- `blue trace --file` auto-curries `#[curried]` parameters and synthesizes typed solutions, and traces that hit an `(x)` guard keep every executed step (`haltedError`).

## [0.12.1] - 2026-12-31

### Fixed
- The incremental store falls back to a temporary directory on read-only filesystems.

## [0.12.0] - 2026-12-31

### Added
- **Reverse-Causality CLVM Time-Warp Stepper (`TracingChiaDialect` in `blue-clvm`, `blue-wasm`, and `blue-cli`):**
  - Added `trace_puzzle_execution` (`TracingChiaDialect` wrapping `clvmr 0.22.0` `ChiaDialect` with stable `NodePtr` provenance) recording per-step operator execution costs, operand/output S-expression previews, dataflow `parentSteps` edges, and solution `@path` subtree provenance.
  - Automatically computes Reverse-Causality provenance cones (`EmittedConditionProvenance`) starting at each top-level emitted Chia consensus condition (`CREATE_COIN`, `AGG_SIG_ME`, `RESERVE_FEE`, `ASSERT_COIN_ANNOUNCEMENT`, `ASSERT_MY_AMOUNT`, etc.) and unwinding backwards through cons spines, arithmetic/hash operators, and Kraft-6 Huffman environment lookups to solution inputs and `.blue` source anchors.
  - Exposed via `WasmRequest::TraceExecution` in `blue-wasm` and `blue trace --puzzle-hex ... --solution-hex ...` in `blue-cli` to power `https://benchmark.proven.blue`.

## [0.11.0] - 2026-12-31

### Added
- **Ecosystem dApps & Games 3-Way & Live `testnet11` Corpus (`examples/dapps/`, `blue bench --dapps`):**
  - Ported and benchmarked **Pot Potato** (`cameroncooper/pot-potato`, `0BSD` attribution to Cameron Cooper) across Chialisp 26 (`2,148 B`), Rue `0.13.1` (`1,460 B`), and **Blue `0.11.0` (`1,322 B`, `-9.45%` vs. Rue, `-38.45%` vs. Chialisp 26)** with `5/5` bit-for-bit spend output parity, `-3.77%` head-to-head ping-pong duel CLVM execution cost, `0` `unchecked_cast`s, and `3/3` upstream unit tests passing, bringing Blue to **`50 / 50` undefeated 3-way benchmarks**.
  - Added protocol-upgraded companion **`pot_potato_v2.blue` (`1,346 B`, `MAX_BAG_SIZE = 14`, zero-dust bootstrap)** reducing nested royalty-tree fan-out transactions by `-30.77%` while its 14-holder collapse spend (`16,694,510` mempool cost) still beats Rue `0.13.1`'s 10-holder collapse spend (`17,963,948`, `-7.07%`).
  - Executed and confirmed the complete 16-spend live Pot Potato lifecycle (ping-pong repeat duel, `ClawbackV2` `p2_1_of_n` `10 -> 2` recursive bag collapse, 2-level keyless royalty tree fan-out, and `pot_potato_v2.blue` zero-dust launch) on **Chia `testnet11` at block `5,168,651`** (`tx_id: 0x09033a1b809f4290c94740dc545d591f3fd065d4ba9096aed72d78bba645e7ed`).
- **Zero-Edit Wild Rue Migration & Builtin Upgrades (`blue-migrate`, `blue-hir`):**
  - Added `deep_equal(a, b)` structural `sha256tree` equality builtin, standalone `let memos = Memos { value: ... };` expression lowering, `test fn` preservation & upgrade in `blue migrate`, single-nibble hex byte rendering (`0x2` -> `0x02`),shadow-aware `let` use counting, and Z3 `Pair` (`TypeExpr::Tuple`) crash-subsumption guard erasure (`add_to_bag::new_bag_conditions_is_Pair_crash_subsumption`).

## [0.10.0] - 2026-12-31

### Added
- **108-Contract (`36` Puzzles × `3` Languages) Chia Ecosystem CHIPs 3-Way & Live `testnet11` Benchmark Corpus (`examples/chips/`):**
  - Expanded `examples/chips/` from `18` to **`36` puzzles across `15` CHIP standards**: `CHIP-0005` (Singleton v1.1), `CHIP-0008` (Royalty Splitter), `CHIP-0014` (Partial Offers), `CHIP-0021` (NFT1 Fusion), `CHIP-0037` (CAT2 Ring, EIP-712 Ethereum `keccak256` + `secp256k1` Wallet, Multi-Coin 1-Sig Controller), `CHIP-0038` (Revocable CATs / `rCAT`), `CHIP-0041` (Streaming Payments), `CHIP-0043` (MIPS `1-of-N`, `M-of-N`, WebAuthn Hardware Passkey `secp256r1` Member, Timelock Guard, `p2_delegated_conditions`), `CHIP-0044` (Clawback v2), `CHIP-0045` (Option Contracts), `CHIP-0050` (Action Layer & Slots), `CHIP-0051` (Reward Distributor), `CHIP-0054` (XCHandles), `CHIP-0065` (NFT English Auctions), and `CHIP-0066` (DOG Token Transfer-Fee Layer).
  - Executed and confirmed all **`36 / 36` Blue CHIP puzzles live on Chia `testnet11`** across blocks **`5,168,498`** (`Bundle 1`, `83` CoinSpends) and **`5,168,505`** (`Bundle 2`, `4` CoinSpends) via `examples/chips/testnet11_chips_live_benchmark.py` (`TESTNET11_LIVE_BENCHMARK.md`, `testnet11_chips_live_report.json`).
- **Cryptographic Softfork & ECDSA Intrinsics (`CHIP-0036` / `CHIP-0037` / `CHIP-0043`):**
  - `secp256k1_verify` (`0x13d61f00`), `secp256r1_verify` (`0x1c3a8f00`), `K1PublicKey` / `R1PublicKey` (`33 B`), `K1Signature` / `R1Signature` (`64 B`), and static-length-folded improper-pair `keccak256_verify` inside `(softfork cost 1 ...)` (`53 B` static / `71 B` dynamic vs. Rue's `93 B`), plus `ReserveFee` (`52`) capability & condition lowering.
- **Automated Upstream Rue-to-Blue CHIP Migrator Upgrades (`crates/blue-migrate/tests/upstream_chips_migration.rs`):**
  - Added binary `0b...` literals, nested generic `>>`/`>>>` splitting, struct spread update `Struct { ...base, field: val }`, struct parameter destructuring `...{ f1, f2 }: Ty`, `inline let`, 2-hop mutual-recursion helper inlining, recursive `unchecked_cast` elimination, and `import` preservation across `blue-syntax`, `blue-hir`, `blue-fmt`, and `blue-migrate`.

### Changed
- Added linear `(c (i C A B) rest)` single-emit branch joining (eliminating `O(2^k)` tail duplication across sequential `if/else` emit blocks), open `let`-frame (`Case 2b`) evaluated-path & constructed-frame dominance propagation, constant-cons `(c (q . A) (q . B))` folding, `MUL` and positive-constant `DIV` cheap-atom totality, and the **Symmetric-Trap Branch Totality Theorem** (`branches_have_identical_cheap_trap_domain`) in `blue-hir` and `blue-egraph`.
- Achieved a **`36 / 36` (`100%`) clean sweep** across all 15 Chia Ecosystem CHIP standards (**`20,637 B`** vs. **Rue `0.13.1` `22,236 B`, `-7.19%` bytes / `-7.01%` mempool cost** and **Chialisp 26 `27,369 B`, `-24.60%` bytes / `-24.23%` mempool cost**), bringing Blue to **`49 / 49` undefeated** across `chia-dao-v1` (`13/13`) and Chia Ecosystem CHIPs (`36/36`).

## [0.9.0] - 2026-12-30

### Added
- **Expanded `blue-lsp` (`LSP 3.17` over `stdio`) Language Intelligence:**
  - Context-aware auto-suggestions (`textDocument/completion`) for `#[puzzle]` / `#[curried]` / `#[max_cost(N)]` / `#[should_fail]` attributes, Blood `needs { ... }` & `fails { ... }` capability headers, `emit` Chia consensus conditions (with opcode & consensus cost previews), struct fields, `List<T>` `.first`/`.rest`, and Coin-Set types/intrinsics.
  - Active parameter hints (`textDocument/signatureHelp`), quick-fix code actions (`textDocument/codeAction` for `BLUE-L001` 1-byte fail tags, missing `needs` headers, and `blue-fmt`), and LSP 3.17 semantic highlighting (`textDocument/semanticTokens/full`).
- **Official `oh-my-pi` (`omp`) IDE & Agent Integration (`editors/oh-my-pi/`):**
  - `lsp.json` auto-registration for `blue-lsp`, `@proven-blue/omp-extension` (`src/index.ts`) registering `blue_check`, `blue_verify_z3`, `blue_profile_mempool`, `blue_test`, `blue_format`, and `blue_migrate_rue`, Tree-sitter grammar & `highlights.scm`, `ast-grep` rules, `proven-blue` TUI theme, and one-command `install.sh`.
- **Official `vi`, `Vim` & `Neovim` Package (`editors/vim/`):**
  - Zero-plugin `ftdetect`, `syntax/blue.vim`, `indent/blue.vim`, `ftplugin/blue.vim`, `<C-x><C-o>` `omnifunc` auto-suggestions (`autoload/blue.vim`), `:make` Quickfix (`compiler/blue.vim`), Universal Ctags (`ctags/blue.ctags` for `Ctrl-]` in classic `vi`), native Neovim `lua/blue_nvim/init.lua` LSP setup, and `install.sh`.

### Changed
- Migrated canonical documentation, playground, and package metadata URLs to `https://proven.blue`, `https://learn.proven.blue`, and `https://verify.proven.blue` under `Cerebreal Labs, Inc.` open-source dual licensing (`MIT OR Apache-2.0`).

## [0.8.0] - 2026-12-30

### Added
- **54-Contract Chia Ecosystem CHIPs 3-Way Corpus (`examples/chips/`, `18` puzzles × `3` languages):**
  - Clean-room `MIT OR Apache-2.0` implementations of **CHIP-0050** (Action Layer, Default/Reserve Finalizers, Singleton-Delegated Reserve Vault, Slot, Precommit Layer), **CHIP-0051** (Reward Distributor Sync, New Epoch, Commit/Withdraw Incentives, Initiate Payout, Stake), and **CHIP-0054** (XCHandles Register, Extend, Expire, Time-Locked Update, Resolution Oracle, Dutch-Auction Pricing) across Chialisp 26, Rue `0.13.1`, and **Blue `0.8.0`**, plus `blue bench --chips`.
- **First-Class CHIP-0050/0051/0054 Consensus Intrinsics & Conditions:**
  - `ReserveCreateCoin` (`-42` reserve-routed `CREATE_COIN`, gated by `Ledger.CreateCoin`), announcement conditions `60..63` (`CreateCoinAnnouncement`, `AssertCoinAnnouncement`, `CreatePuzzleAnnouncement`, `AssertPuzzleAnnouncement`), `divmod(a, b)` -> `(divmod a b)`, `gt_bytes(a, b)` -> `(>s a b)`, and Z3 SMT-LIB2 `(div a b)` / `(mod a b)` support.
- **Five `SEP-2640` MCP 2.0 Downloadable Agent Skills (`skills/*/SKILL.md`):**
  - `blue-smart-contracts`, `blue-security-and-z3-verification`, `blue-clvm-cost-superoptimization`, `blue-chip-action-layer-dapps`, and `blue-migration-from-chialisp-and-rue`.

### Changed
- Added Layer-1 `dominated_atoms` totality tracking, boolean `(i C B ())` -> `(all C B)` / `(i C 1 B)` -> `(any C B)` lowering, strict ancestor-pair sibling dominance, and common `(c H ...)` conditional prefix factoring in `blue-egraph`, alongside batch independent `Stmt::Let` Kraft-Huffman frame packing, `Stmt::Assert` `&&` conjunct flattening, `Stmt::If` pure-assert guard joining, `(c head tail)` structural `tree_hash` unrolling, and cost-driven structural `tree_hash` / recursive spine selection in `blue-hir`.
- Achieved an **`18 / 18` clean sweep** across the entire CHIP-0050/0051/0054 suite (**`12,171 B`** vs. **Rue `0.13.1` `12,968 B`, `-6.15%`** and **Chialisp 26 `15,881 B`, `-23.36%`**, `18/18` bit-for-bit identical `chia_rs` `MEMPOOL_MODE` spend outputs), bringing Blue to **`31 / 31` undefeated** across all 13 `chia-dao-v1` and 18 Chia Ecosystem CHIP puzzles while shrinking the 16-puzzle `examples/chia_dao_v1` directory further from `28,466 B` to **`28,072 B`**.

## [0.7.0] - 2026-12-30

### Added
- Four new workspace crates expanding Blue from `10` to **`14` crates**:
  - `blue-fmt` (`blue fmt` / `blue fmt --check`): Lossless comment-preserving canonical `.blue` source formatter with fail-closed AST round-trip verification.
  - `blue-lint` (`blue lint` / `--deny-warnings` / `--json`): Chia consensus security, least-authority `needs` capability hygiene, `AggSigUnsafe` replay-anchor, and Kraft Depth-6 64-slot path-cliff linter.
  - `blue-lsp` (`blue-lsp` binary) + `editors/vscode`: Zero-bloat `LSP 3.17` server over `stdio` with live diagnostics, Z3/mempool cost hovers, document formatting, and symbol navigation for Antigravity, VS Code, and Cursor.
  - `blue-wasm`: Standalone `wasm32-unknown-unknown` in-browser compiler, `clvmr 0.22.0` profiler, formatter, linter, test runner, and Rue migrator powering `code.blue-lang.dev`.
- Four new formal-verification and language differentiators:
  - **Z3 E-Graph Translation Validation**: Mechanically proves superoptimizer rewrite soundness over `ClvmVal` in Z3 (`:rlimit 500000`) and embeds deterministic `SHA-256` `TranslationProofReceipt` certificates in `<puzzle>.abi.json` (`blue-chip0043-abi/v2`).
  - **First-Class Inline `test` Blocks (`blue test`)**: Executes `test name() { ... }` and `#[should_fail]` blocks directly on `clvmr 0.22.0` (`ChiaDialect`).
  - **Multi-Puzzle SpendBundle Protocol Verifier (`blue vp`)**: Verifies cross-puzzle CHIP-0025 `SendMessage` (`66`) / `ReceiveMessage` (`67`) mode-bit closure and Z3 proof receipts across an entire protocol directory.
  - **Parametric Mempool Cost Ceilings (`#[max_cost(N)]`)**: Enforces compile-time generator byte-cost floors and test-time `clvmr` execution budgets.

### Changed
- Added unified single-loop 76-byte `Q_CURRY` combinator, post-pool small-preimage `sha256` digest compression (`7..9 B` vs `35 B`), variadic `sha256`/`concat` adjacent constant coalescing, exact cost-delta `Q_CURRY` selection, and `&&`/`(all ...)` truthy-dominated strict `i` lowering—shrinking the 13-puzzle `chia-dao-v1` suite to **`24,161 B`** (`13/13` puzzles smaller than both **Rue `0.13.1` at `25,554 B`, `-5.45%`** and **Chialisp 26 at `31,764 B`, `-23.94%`**; all 15 puzzles `28,466 B` vs Rue `29,797 B`, `-4.47%`).
- Standardized all prose, documentation, CLI banners, and ABI compiler metadata (`"Blue/0.7.0"`) to refer to the language strictly as **Blue**.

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
