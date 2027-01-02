# Blue Soundness Ledger (`v0.15.0`)

This document states the exact machine-verified guarantees of the Blue compiler (`blue verify`), its Trusted Computing Base (TCB), the `v0.15.0` 19-vector cryptanalysis & soundness hardening invariants, and the trust-tier accounting recorded in every generated `<puzzle>.abi.json` (`blue-chip0043-abi/v2`).

> **Conceptual Attribution:** Blue `v0.14.0`'s function-attached `requires` / `ensures` contracts with zero-byte caller-proven preconditions, zero-byte `ghost` struct refinement invariants, inline `prove! { ... };` cut lemmas, `#![total]` / `#[partial]` / `decreases` trap-freedom, `blue verify --no-cache`, Soundness Ledger framing, and `verified_clean` vs. `verified_with_axioms` (`axioms[]`) trust-tier accounting are inspired by **Rattle and AnTT** ([`anthropics/rattle`](https://github.com/anthropics/rattle), Apache License 2.0, Copyright &copy; 2026 Anthropic, PBC). No source code is derived from Rattle or AnTT: Blue implements these concepts clean-room in Rust over Z3 SMT-LIB2 (`QF_UFLIA + DT` and `QF_NIA`) and Chia `clvmr 0.22.0` Layer-1 CLVM semantics (including Chia-specific `#[curried]` vs. `solution` trust boundaries and `emitted.*` ledger condition observers).

---

## 1. Machine-Verified Properties

When `blue verify` (or `blue compile` / `blue build`) succeeds with `verdict_tier: "verified_clean"`, the following properties have been proven without axioms:

1. **Bidirectional Type & Capability Safety (`crates/blue-types`):**
   - Every expression, struct construction, built-in call, and return path conforms statically to its declared Blue type (`Any` is the only dynamic S-expression escape hatch).
   - Every emitted Chia ledger condition (`CreateCoin`, `AggSigMe`, `SendMessage`, `AssertSecondsRelative`, etc.) is covered by the transitive `needs { ... }` effect set of the enclosing function, and every `assert ..., Tag;` / `fail Tag;` is covered by `fails { ... }` when declared.
   - **Airtight Transitive Linearity (`L-01` & `L-02`):** Every `linear struct`—and every struct, tuple, list, or union transitively containing a `linear` field—is consumed **exactly once** on every non-failing control-flow path via `consume(...)`, explicit module-private destructuring (`let VaultCap { .. } = cap;`), or ownership transfer into a linearly typed parameter or return value. Wildcard drops (`let _ = cap;`), reserved `__tup_` bindings without complete tuple unpacking, variable shadowing of unconsumed resources, `for..fold`/`for..map` outer loop consumption, filtered linear list comprehensions, struct spread (`...base`) overwrites, short-circuit `&&`/`||` RHS consumption, dynamic spread invocation (`prog(...[tok])`), temporary linear field projections (`make_vault(tok).tag`), unconsumed block-local exits, casts to `Any`, and unused expression statements are all rejected at compile time.

2. **Function-Level Preconditions, Postconditions, & Zero-Byte `ghost` Invariants (`crates/blue-hir/src/vcgen.rs`):**
   - **Internal `fn` `requires { ... }`:** Proven in Z3 at every call site with **`0` on-chain CLVM bytes**.
   - **L1 `#[puzzle]` `solution` Trust-Boundary (`V-01`):**
     - Uncurried `#[puzzle]` `solution` parameters bind under `TrustOrigin::UntrustedSolution`: Z3 never assumes fixed byte lengths (`Bytes32`/`PublicKey`/`Bytes48`/`Signature` get `len >= 0`, not `32`/`48`/`96`), fixed struct tag values, or `ghost` struct refinement invariants on unvalidated attacker inputs, and zero-op casts (`raw as Bytes32`) never fabricate runtime proofs; forwarding an untrusted `solution` value to a helper discharges all `ghost` and byte-length obligations at the call site unless guarded on L1 by `assert x is T;` (`V-06`).
     - Clauses referencing uncurried **L1 `solution` parameters** are automatically lowered to runtime CLVM `assert` guards (and subsequently elided to `0` bytes only if proven crash-subsumed by downstream structural dereferences), then injected as path assumptions for `ensures`.
     - Clauses referencing only **`#[curried]` parameters** emit **`0` on-chain CLVM bytes** and are exported into `curried_preconditions` and executable `validate_preconditions` / `validateCurriedParams` helpers (`CG-01`) in `<puzzle>.abi.json`, `<puzzle>.driver.rs`, and `<puzzle>.driver.ts`.
   - **Consensus-Exact Arithmetic, Canonical Equality & Unrolled Hashing (`TH-01`, `V-02`, `V-03`, `INT-01`, `BLS-01`/`BLS-02`/`PQC-01`):**
     - Unrolled structural `tree_hash(s)` verifies residual non-spread struct tails (`(sha256 (q . 1) cur)` when `!cur.is_nil()`), trapping fail-closed on smuggled trailing list elements and matching `--target hf2` `sha256tree` bit-for-bit (`TH-01`).
     - Z3 VCGen models CLVM floored division and modulo across negative divisors and distinguishes unsigned byte-shift `>>>` (`op::LSH`) from arithmetic `>>` (`op::ASH`) (`V-02`), while `==`/`!=` on uncanonicalized `solution`-derived `Int` operands wraps via unary `(+ x)` (`V-03`), constant folding uses `clvmr`-exact arbitrary-precision arithmetic (`INT-01`), BLS12-381 point literals reject compressed points-at-infinity (`0xc000..00`, `BLS-02`), and 48-byte post-quantum hash-root keys use `Bytes48` (`PQC-01`).
   - **`ensures { ... }`, Structural Branch/Loop Merging (`V-05`) & `emitted.*` Observers:** Proven in Z3 across every returning and fallthrough execution path (with recursive structural `IfExpr`/`Block` merging, havoced `ForFold` accumulators, and `emitted_unbounded` tainting when loops emit conditions), exposing `result`, pure `spec fn` helpers, `emitted.created_mojos`, `emitted.count(CondType)`, and `emitted.has(CreateCoin { ... })`.
   - **Zero-Byte `ghost` Struct Invariant Fields:** Proven in Z3 at every struct construction site (`0` serialized CLVM bytes) and injected automatically as assumptions only for `Trusted` or runtime-validated instances.
   - **Inline `prove! { ... };` Cut Lemmas & Arbitrary-Precision `BigInt` Lowering:** Discharged in Z3 over unbounded SMT-LIB2 `Int` (even inside `for..fold`/`for..map` and block expressions) and added to the active path context at `0` runtime byte cost.

3. **Strict Totality, Shift Bounds & Symbolic Worst-Case Cost (`#[total]` / `#![total]`, `V-08`):**
   - Functions under `#[total]` or `#![total]` are proven in Z3 to never divide or modulo by zero (`a / b`, `a % b`, `divmod`), never exceed `clvmr`'s `|shift| <= 65535` shift bound (`<<`, `>>`, `>>>`), never index or slice out of bounds (`b[i]`, `b[start..end]`, `substr`), and—when recursive—strictly decrease a non-negative `decreases { measure }` expression at every recursive self-call (`#[max_cost(N)]` requires dominating `.length <= K` bounds on all loops and uses consensus-exact `clvmr 0.22.0` BLS operator cost formulas).
   - Unannotated functions outside `#[total]` receive `BLUE-V001` lint diagnostics, and variable-length `Bytes + Bytes` concatenations inside `sha256`/`keccak256` receive `BLUE-S001` preimage-ambiguity warnings (`VC-01`).

4. **Adversarial L1 Crash-Subsumption (`D4`, `D4-01` / `E-02`):**
   - Runtime structural type assertions (`assert x is Struct`) are erased **if and only if** every sub-constraint is unconditionally enforced on all non-trapping execution paths (excluding typed tuple sub-elements, short-circuit `&&`/`||` RHS, unused `let` bindings, shadowed aliases, early-returning branches, and uninvoked closure bodies) and Z3 proves `UNSAT` on `exists untrusted_solution: DownstreamEvaluatesWithoutTrap(solution) && !GuardHolds(solution)`.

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
  - `"solver:translation_rlimit_unknown(rlimit=<N>)"` / `"solver:inductive_step_rlimit_unknown(rec=<id>,rlimit=<N>)"` — relational translation or inductive step query exceeded deterministic `:rlimit` without finding a counterexample.
  - `"denoter:depth_cap_exceeded(64)"` — CLVM expression nesting exceeded 64 levels during relational denotation and was modeled via distinct uninterpreted `EvalRes` constants (`V-07`).
  - `"backend:wasm32_algebraic_prover(no_native_z3_process)"` — compiled inside freestanding `wasm32-unknown-unknown` browser sandbox using Blue's fail-closed pure-Rust algebraic/Farkas prover (`V-04`) rather than a native `z3` OS subprocess; run `blue verify --no-cache` natively to promote to `"verified_clean"`.

Every `<puzzle>.abi.json` also records `target` (`"mainnet"` or `"hf2"`) and `chip0043_clear_signing.delegates_arbitrary_conditions` (`true`, appending `"Delegated.ArbitraryConditions"` to `permitted_ledger_actions` whenever a puzzle accepts or invokes a first-class delegated program, `CG-02`), while `.blue-cache/` enforces `0o700` UID-isolated directory permissions, symlink rejection, solver-backend cache keys, and pure-Rust `sha256tree == mod_hash` verification on every cache hit (`T-01`).

---

## 4. Non-Goals / Out-of-Scope Boundaries for `v0.14.0`

- **Single-Spend Scope (Multi-Block Protocol Liveness lands in `v0.16.0`):** `v0.14.0` contracts prove single-spend functional correctness, condition conservation (`emitted.*`), and bytecode translation equivalence. Multi-coin / multi-block temporal state-space exploration (`Model<State, Action>`, deadlock freedom, and `LeadsTo` liveness) is scheduled for `v0.16.0`.
- **Dynamic First-Class Delegated Programs:** Calls to curried or solution-supplied first-class programs (`inner_puzzle(...solution)`) are modeled via uninterpreted `uf_apply(prog, env)` in relational translation validation and cannot be unfolded by `ensures` unless constrained via conditions or messages.

---

Copyright (c) Cerebreal Labs, Inc. Licensed under Apache-2.0 OR MIT.
