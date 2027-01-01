# Blue Soundness Ledger (`v0.14.0`)

This document states the exact machine-verified guarantees of the Blue compiler (`blue verify`), its Trusted Computing Base (TCB), and the trust-tier accounting recorded in every generated `<puzzle>.abi.json` (`blue-chip0043-abi/v2`).

> **Conceptual Attribution:** Blue `v0.14.0`'s function-attached `requires` / `ensures` contracts with zero-byte caller-proven preconditions, zero-byte `ghost` struct refinement invariants, inline `prove! { ... };` cut lemmas, `#![total]` / `#[partial]` / `decreases` trap-freedom, `blue verify --no-cache`, Soundness Ledger framing, and `verified_clean` vs. `verified_with_axioms` (`axioms[]`) trust-tier accounting are inspired by **Rattle and AnTT** ([`anthropics/rattle`](https://github.com/anthropics/rattle), Apache License 2.0, Copyright &copy; 2026 Anthropic, PBC). No source code is derived from Rattle or AnTT: Blue implements these concepts clean-room in Rust over Z3 SMT-LIB2 (`QF_UFLIA + DT` and `QF_NIA`) and Chia `clvmr 0.22.0` Layer-1 CLVM semantics (including Chia-specific `#[curried]` vs. `solution` trust boundaries and `emitted.*` ledger condition observers).

---

## 1. Machine-Verified Properties

When `blue verify` (or `blue compile` / `blue build`) succeeds with `verdict_tier: "verified_clean"`, the following properties have been proven without axioms:

1. **Bidirectional Type & Capability Safety (`crates/blue-types`):**
   - Every expression, struct construction, built-in call, and return path conforms statically to its declared Blue type (`Any` is the only dynamic S-expression escape hatch).
   - Every emitted Chia ledger condition (`CreateCoin`, `AggSigMe`, `SendMessage`, `AssertSecondsRelative`, etc.) is covered by the transitive `needs { ... }` effect set of the enclosing function, and every `assert ..., Tag;` / `fail Tag;` is covered by `fails { ... }` when declared.
   - **Airtight Transitive Linearity:** Every `linear struct`—and every struct, tuple, list, or union transitively containing a `linear` field—is consumed **exactly once** on every non-failing control-flow path via `consume(...)`, explicit module-private destructuring (`let VaultCap { .. } = cap;`), or ownership transfer into a linearly typed parameter or return value. Wildcard drops (`let _ = cap;`), casts to `Any`, and unused expression statements are rejected at compile time.

2. **Function-Level Preconditions, Postconditions, & Zero-Byte `ghost` Invariants (`crates/blue-hir/src/vcgen.rs`):**
   - **Internal `fn` `requires { ... }`:** Proven in Z3 at every call site with **`0` on-chain CLVM bytes**.
   - **Trust-Boundary `#[puzzle]` `requires { ... }`:**
     - Clauses referencing uncurried **L1 `solution` parameters** (attacker-controlled at spend time) are automatically lowered to runtime CLVM `assert` guards (and subsequently elided to `0` bytes only if proven crash-subsumed by downstream structural dereferences), then injected as path assumptions for `ensures`.
     - Clauses referencing only **`#[curried]` parameters** emit **`0` on-chain CLVM bytes** and are exported into `curried_preconditions` in `<puzzle>.abi.json`, `<puzzle>.driver.rs`, and `<puzzle>.driver.ts`.
   - **`ensures { ... }` & `emitted.*` Observers:** Proven in Z3 across every returning and fallthrough execution path, exposing `result`, pure `spec fn` helpers, `emitted.created_mojos`, `emitted.count(CondType)`, and `emitted.has(CreateCoin { ... })`.
   - **Zero-Byte `ghost` Struct Invariant Fields:** Proven in Z3 at every struct construction site (`0` serialized CLVM bytes) and injected automatically as assumptions whenever an instance of that struct is in scope.
   - **Inline `prove! { ... };` Cut Lemmas & Arbitrary-Precision `BigInt` Lowering:** Discharged in Z3 over unbounded SMT-LIB2 `Int` (preserving 256-bit BLS12-381 scalar and coin-ID constants without `i128` truncation) and added to the active path context at `0` runtime byte cost.

3. **Strict Totality & Termination (`#[total]` / `#![total]`, Opt-In):**
   - Functions under `#[total]` or `#![total]` are proven in Z3 to never divide or modulo by zero (`a / b`, `a % b`, `divmod`), never index or slice out of bounds (`b[i]`, `b[start..end]`, `substr`), and—when recursive—strictly decrease a non-negative `decreases { measure }` expression at every recursive self-call (`for..fold` and `for..map` over proper lists are structurally finite).
   - Unannotated functions outside `#[total]` receive `BLUE-V001` lint diagnostics on dynamic division/modulo or negative slice indices without breaking lossless `blue migrate` workflows.

4. **Adversarial L1 Crash-Subsumption (`D4`, `crates/blue-verify`):**
   - Runtime structural type assertions (`assert x is Struct`) are erased **if and only if** Z3 proves `UNSAT` on `exists untrusted_solution: DownstreamEvaluatesWithoutTrap(solution) && !GuardHolds(solution)`.

5. **Per-Puzzle Relational E-Graph Translation Validation (`D11` & `v0.14.0`, `crates/blue-verify`):**
   - Both the unoptimized lowered program `raw_clvm` and the e-graph superoptimized / constant-pooled program `opt_clvm` are denoted into the algebraic datatype `(EvalRes (EvalOk ClvmVal) (EvalTrap))` over `(ClvmVal (ClvmNil) (ClvmAtom tag len int) (ClvmPair fst rst))`.
   - Using backward Cone-of-Influence slicing and structural induction over invariant `CONS`-frame backbones for recursive combinators, Z3 proves universal output-value equivalence and fault-equivalence:
     $$\forall\,\text{env} \in \text{ClvmVal}:\;\text{eval}(\text{raw\_clvm}, \text{env}) = \text{eval}(\text{opt\_clvm}, \text{env})$$
   - Both `raw_clvm_sha256` and `opt_clvm_sha256` are pinned in `<puzzle>.abi.json`.

---

## 2. Trusted Computing Base (TCB)

Blue does not depend on an interactive proof kernel (such as Lean or Coq); the TCB consists of:

| Component | Role in TCB | Mitigation |
| :--- | :--- | :--- |
| **Z3 SMT Solver (`5.1+`, `:rlimit`)** | Discharges `QF_UFLIA + DT` relational translation certificates and `QF_NIA` arithmetic contract VCs | Deterministic resource-step budgets (`:rlimit`), `blue verify --no-cache` fresh re-verification, SHA-256 query digest pinning |
| **Blue VCGen & Relational CLVM Denoter (`blue-hir::vcgen`, `blue-verify`)** | Encodes Blue AST contracts and CLVM opcode semantics (`op::APPLY`, `op::IF`, `op::CONS`, `op::SHA256`, arithmetic, traps) into SMT-LIB2 | Positive + negative counterexample regression suite (`v014_verification_acceptance.rs`) and differential `clvmr` execution tests |
| **`clvmr 0.22.0` Consensus Serializer & Runner (`blue-clvm`)** | Official Chia Rust CLVM serializer, `sha256tree`, and cost meter | Consensus-identical implementation used by `chia_rs` full nodes |
| **Symbolic Worst-Case Cost Model (`compute_symbolic_max_cost`)** | Static upper-bound table for `#[max_cost(N)]` across `--target mainnet` and `--target hf2` | Conservative per-opcode ceilings + `clvmr` runtime profiler verification in `blue profile` |

---

## 3. Trust Tiers & Explicit Axiom Accounting (`<puzzle>.abi.json`)

Inspired by **AnTT** (`anthropics/rattle`, Apache-2.0, Anthropic, PBC) and its `verified_clean` / axiom-bearing trust separation, every compiled Blue module records `verdict_tier` and `axioms: [...]` in `<puzzle>.abi.json`:

- **`"verified_clean"` (`axioms: []`):**
  Every contract VC, crash-subsumption erasure, and per-puzzle relational translation obligation was discharged with `unsat` by native Z3 (`z3-smtlib2`), with zero opt-outs or solver timeouts.
- **`"verified_with_axioms"` (`axioms: [...]` non-empty):**
  Compilation succeeded, and every assumption outside pure Z3 `unsat` proof is itemized explicitly:
  - `"totality:partial_opt_out(<fn_name>)"` — function explicitly opted out of `#![total]` via `#[partial]`.
  - `"solver:rlimit_unknown(<obligation>)"` — nonlinear contract VC exceeded deterministic `:rlimit` without finding a counterexample.
  - `"solver:translation_rlimit_unknown(rlimit=<N>)"` — relational translation query exceeded deterministic `:rlimit` without finding a counterexample.
  - `"backend:wasm32_algebraic_prover(no_native_z3_process)"` — compiled inside freestanding `wasm32-unknown-unknown` browser sandbox using Blue's pure-Rust algebraic prover rather than a native `z3` OS subprocess; run `blue verify --no-cache` natively to promote to `"verified_clean"`.

---

## 4. Non-Goals / Out-of-Scope Boundaries for `v0.14.0`

- **Single-Spend Scope (Multi-Block Protocol Liveness lands in `v0.16.0`):** `v0.14.0` contracts prove single-spend functional correctness, condition conservation (`emitted.*`), and bytecode translation equivalence. Multi-coin / multi-block temporal state-space exploration (`Model<State, Action>`, deadlock freedom, and `LeadsTo` liveness) is scheduled for `v0.16.0`.
- **Dynamic First-Class Delegated Programs:** Calls to curried or solution-supplied first-class programs (`inner_puzzle(...solution)`) are modeled via uninterpreted `uf_apply(prog, env)` in relational translation validation and cannot be unfolded by `ensures` unless constrained via conditions or messages.

---

Copyright (c) Cerebreal Labs, Inc. Licensed under Apache-2.0 OR MIT.
