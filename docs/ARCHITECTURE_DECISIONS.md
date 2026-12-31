# Blue — Architecture & Design Decision Tree

> **Etymology:** **Bl**ood ([blood-lang.org](https://blood-lang.org)) + R**ue** ([rue-lang.com](https://rue-lang.com)) = **Blue**
> **Mission:** An agent-native, formally verified, superoptimizing smart-transaction and Coin-Set systems language targeting the Chia Lisp Virtual Machine (**CLVM**) and off-chain SpendBundle drivers.

---

## 1. Empirical Baseline to Beat (`chia-dao-v1` 13-Puzzle Golden Corpus)

Reference corpus: `chia-dao-standard/assets/chip-dcarrith-chia-dao-standard/` (`140` consensus & adversarial test suites, `31` `clvm_rs` VM spend benchmarks, `COST_PER_BYTE = 12,000`, `MAX_COST = 11,000,000,000`).

| Metric | Chialisp 26 (`opus`) | Rue `0.13.1` (`rue`) | Blue Target Goal |
| :--- | :---: | :---: | :---: |
| **Total Suite Bytecode (13 modules)** | `31,764 B` | `25,554 B` (`-19.55%`) | **`<= 22,500 B` (`-12%+` vs. Rue)** |
| **Mean Runtime CLVM Exec Cost** | `1,255,659` | `1,078,410` (`-14.12%`) | **`<= 950,000` (`0` regressions vs. Opus/Rue)** |
| **Mean Total Mempool Cost** | `40,968,691` | `34,581,635` (`-15.59%`) | **`<= 30,500,000` (`-10%` to `-15%` vs. Rue)** |
| **Post-Quantum `dao_shrincs_member` Exec** | `29,842,304` (SLH-DSA) | `25,134,480` (`-15.78%`) | **`<= 21,500,000` (e-graph loop & tree-path opt)** |
| **Full 13-Module Incremental Check/Build** | `29,035 ms` | `6,794 ms` (`~522 ms`/mod) | **`< 50 ms` incremental / `< 800 ms` cold** |
| **Unsound Casts Required (`unchecked_cast`)** | Untyped S-expr | Required for 0-cost narrowing | **`0` (Z3 crash-subsumption & proof erasure)** |
| **Built-in Formal Verification (`verify`)** | None | Inline unit `test` only | **Z3 SMT + Bounded Multi-Spend Model Checker** |

---

## 2. Seven Core Compiler Pillars

1. **Explicit Typed Effects (`needs` & `fails`) → Destination-Passing Condition Threading:**
   - Functions declare required Chia condition/ledger capabilities (`needs { Ledger.CreateCoin, Coin.SelfId, Msg.Receive }`) and failure modes (`fails { InvalidTranche, Unauthorized }`).
   - Compiler automatically lowers effects into a zero-allocation tail-threaded condition accumulator (eliminating manual `tail: List<Condition>` boilerplate and intermediate cons-list appends) and strips `fails` tags to 1-byte `(x)` (`0x08`) in release builds while preserving typed diagnostics in `blue test` / `blue verify`.
2. **Linear Ownership Without Lifetimes (`coin` / `cap` Linear Handles):**
   - Models UTXO value conservation, singleton lineage tokens, and one-shot announcements as linear values consumed exactly once, preventing dropped conditions or double-spend paths at compile time while giving exact reference counts prior to lowering.
3. **Z3-Backed Crash-Subsumption & Observational-Equivalence Guard Erasure:**
   - Uses `z3` (`:rlimit 500000`) over exact CLVM operational semantics (`f`, `r`, `c`, `i`, `l`, `=`, `+`, `sha256`, `coinid`, `x`) to prove when downstream operators already trap on malformed untrusted L1 solution shapes—safely erasing redundant `(l x)` / bounds checks *without* `unchecked_cast`.
4. **Equality Saturation (`e-graphs`) + Pareto Cost Extraction:**
   - Replaces fixed-order greedy peepholes with e-graph saturation scored directly against Chia's consensus cost equation (`12,000 * bytes + sum(weight_i * exec_cost_i)`), eliminating the `+0.8%` to `+27.4%` runtime cost regressions observed in `rue-lir` on 5 of 31 DAO scenarios.
5. **Huffman / ILP-Optimal CLVM Environment Binary-Tree Packing:**
   - Packs curried parameters, solution arguments, and local bindings into an asymmetrical binary cons tree weighted by static + scenario execution frequency so hot bindings receive minimal 1-byte tree-path indices (`2`, `5`, `3`, `7`).
6. **Content-Addressed Incremental Store (`Blake3` AST/IR Merkle Cache):**
   - Hashes every canonicalized function/type definition structurally (inspired by Blood & Unison): gives `< 50 ms` incremental `blue check` / `blue verify` and automatically identifies maximal static subtrees for compile-time partial `sha256tree` folding.
7. **Unified On-Chain Puzzle + Off-Chain Spend Driver Codegen (Optional per Decision Tree):**
   - Eliminates Chia's "95/5 boundary bug class" by generating both canonical `.clvm.hex` (`mod_hash`) and typed off-chain currying / solution-builder / SpendBundle driver bindings from a single module definition.

---

## 3. Active `/grill-me` Decision Ledger

- [x] **D1 (Locked):** Rust Core Compiler (`rustc` + official `clvmr` + `z3` SMT solver + deterministic e-graphs + `SHA-256` content-addressed incremental store), implementing Blood's semantics with clean IR boundaries for future Blood `1.0` self-hosting.
- [x] **D2 (Locked):** Clean Blood-First Syntax (`needs`, `fails`, `verify`, linear `coin`/`cap` types) + built-in `blue migrate --from-rue` AST converter for head-to-head `chia-dao-v1` benchmarking.
- [x] **D3 (Locked):** Unified Dual-Target Compilation (`#[puzzle]` → superoptimized `.clvm.hex` + auto-generated typed off-chain SpendBundle drivers).
- [x] **D4 (Locked):** Adversarial L1 Soundness Mode (`Z3` proves state invariants + *only* erases a runtime guard when `Z3` proves whole-puzzle observational/crash equivalence across *all* arbitrary untrusted S-expression solutions).
- [x] **D5 (Locked):** Capability-typed linear tokens (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`) with explicit `-113` CAT2 TAIL melt & fee sinks.
- [x] **D6 (Locked):** Standard Chia `curry` spine at `#[puzzle]` boundaries (`cat_v2` / `singleton_top_layer_v1_1` / `did_innerpuz` 100% compatible) + frequency-weighted Huffman binary trees for all internal calls/loops + opt-in `#[abi(packed)]`.
- [x] **D7 (Locked):** Strict deterministic e-graph fuel (`BTreeMap` canonical ordering, fixed iteration/enode budgets) & Z3 `:rlimit` steps for 100% bit-for-bit reproducible `mod_hash` across ARM64/x86/CI, optimizing scenario-weighted mempool cost (`12,000 * bytes + sum(w_i * exec_cost_i)`).
- [x] **D8 (Locked):** Emit all three off-chain artifacts alongside `.clvm.hex` and `mod_hashes.json`: Rust typed driver (`*.driver.rs`), zero-dependency TypeScript codec/driver (`*.driver.ts`), and Agent `SEP-2640` / `CHIP-0043` Clear-Signing ABI JSON (`*.abi.json`).
- [x] **D9 (Locked):** Refer to the language strictly as **Blue** across all prose, documentation, CLI banners, PWA titles, and ABI compiler metadata (`"Blue/0.7.0"`), retaining `"blue-lang"` only for GitHub repository URLs, domain hostnames (`blue-lang.dev`), and Cargo crate/submodule paths.
- [x] **D10 (Locked):** Enable unified 76-byte `Q_CURRY`, small-preimage `sha256` digest compression, variadic `sha256`/`concat` constant coalescing, and truthy-dominated strict `i` lowering by default in **Blue `0.7.0`** (`24,161 B`, `13/13` clean sweep vs. Rue `25,554 B` and Chialisp 26 `31,764 B`).
- [x] **D11 (Locked):** Ship Z3 E-Graph Translation Validation proof receipts (`TranslationProofReceipt` in `.abi.json`), inline `test` blocks (`blue test` on `clvmr 0.22.0`), multi-puzzle SpendBundle protocol verification (`blue vp`), and `#[max_cost(N)]` mempool cost ceilings.
- [x] **D12 (Locked):** Hybrid `blue-wasm` (`wasm32-unknown-unknown` C-ABI JSON bridge running real Rust compiler + `clvmr 0.22.0` + `blue-fmt` + `blue-lint` + algebraic prover in browser) paired with rate-limited `POST /api/verify` native Z3 (`:rlimit 500000`) in the hardened `code.blue-lang.dev` container.
- [x] **D13 (Locked):** Expand workspace to **14 crates** (`blue-fmt`, `blue-lint`, `blue-lsp`, `blue-wasm`), ship `editors/vscode` for Antigravity/VS Code/Cursor, and enforce `blue fmt --check`, `blue lint --deny-warnings`, `blue test`, and `blue vp` in CI.
