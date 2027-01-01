# Blue Compiler Internals & Formal Engineering Guide

This document explains every subsystem of **Blue** (**Bl**ood + R**ue**) in deep compiler-theoretic and CLVM consensus-level detail.

---

## 1. End-to-End Compiler Pipeline (`14` Crates)

```mermaid
flowchart TD
    SRC["Source (.blue) or Migrated (.rue -> blue-migrate)"] --> SYN["blue-syntax: Span Lexer + Pratt/RD Parser"]
    SYN --> STORE["blue-store: SHA-256 Content-Addressed Merkle Cache"]
    SYN --> TYP["blue-types: Static Types + needs/fails Effects + Linear Capabilities"]
    TYP --> Z3["blue-verify: Z3 5.1.0 (:rlimit 500k) Invariant & L1 Crash-Subsumption Prover"]
    Z3 --> HIR["blue-hir: Partial sha256tree Folder + Destination-Passing needs + Kraft-6 Huffman Frames"]
    HIR --> EG["blue-egraph: Sort-Safe BTreeMap E-Graph Superoptimizer (Strict-i & Identity Trampolines)"]
    EG --> CLVM["blue-clvm: clvmr 0.22.0 Consensus Serializer, sha256tree mod_hash & VM Profiler"]
    CLVM --> GEN["blue-codegen: .clvm.hex + .driver.rs + .driver.ts + CHIP-0043/SEP-2640 .abi.json"]
```

---

## 2. Closed-Form `O(1)` CLVM Tree-Path Arithmetic (`blue-clvm`)

In CLVM, the execution environment $E$ is a binary tree of cons pairs. Every integer atom $p \ge 1$ in evaluation position acts as a bit-encoded tree path navigated **LSB-first** from root `1` until reaching the terminating MSB `1`:
- Bit `0` navigates `(f node)` (`first`).
- Bit `1` navigates `(r node)` (`rest`).

Instead of allocating bit-strings or reversing vectors, `blue-clvm` composes arbitrary tree paths up to depth 126 in **two CPU instructions**:
Let $m = 2^{\lfloor \log_2 p \rfloor}$ (`1u128 << (127 - p.leading_zeros())`):

$$\text{path\_first}(p) = p + m, \qquad \text{path\_rest}(p) = p + 2m$$

*Verification on `(FUNC . (outputs . (tail_reveal . (tail_solution . ()))))`:*
- Root = `1` ($m = 1$)
- `FUNC` = $\text{path\_first}(1) = 2$; `ARGS` = $\text{path\_rest}(1) = 3$ ($m = 2$)
- `outputs` = $\text{path\_first}(3) = 5$; `REST1` = $\text{path\_rest}(3) = 7$ ($m = 4$)
- `tail_reveal` = $\text{path\_first}(7) = 11$; `(tail_solution . ())` = $\text{path\_rest}(7) = 15$ ($m = 8$)
- `tail_solution` = $\text{path\_first}(15) = 23$ (`0x17`).

---

## 3. Kraft-Invariant Depth-6 Length-Limited Huffman Environment Packing (`D6`)

### Why Standard Lists Hit a `+24,000` Mempool Cliff After 6 Variables
CLVM encodes integers as **minimal signed two's-complement big-endian byte slices**:
- Paths `1..=127` (`0x01..=0x7f`, tree depth $\le 6$) serialize in **1 single byte** (`12,000` mempool cost).
- At path `128` (`0x80`, tree depth $7$), bit 7 is set! To prevent CLVM from interpreting `0x80` as `-128`, minimal signed encoding **must prepend a `0x00` sign byte**, yielding a 2-byte payload `[0x00, 0x80]` preceded by a 1-byte length prefix `0x82`: `[0x82, 0x00, 0x80]` = **3 serialized bytes (`36,000` mempool cost — a sudden `3x` / `+24,000`-cost cliff on every single variable lookup!)**.
- In a standard right-leaning list `(v0 . (v1 . (v2 . (v3 . (v4 . (v5 . (v6 . ())))))))`, variable `v6` already lands at path `0b10111111 = 191 >= 128` (**3 bytes per reference**).

### Why Unrestricted Huffman Coding Also Fails on Skewed Weights
Unrestricted Huffman minimizes $\sum w_i d_i$, which on a `20:1` loop-frequency skew pushes cold variables past depth 6 (`path >= 128`), inadvertently paying the `+24,000`-cost 3-byte serialization cliff!

### Blue's Constructive Kraft-Capacity Solution
A binary tree of maximum depth $D = 6$ has $2^6 = 64$ depth-6 leaf slots. A subtree of height $h$ requires $2^h$ depth-6 capacity slots. `EnvTreeLayout::build_huffman` maintains the exact **Kraft invariant** across the merging forest $\mathcal{F}$:

$$\sum_{T \in \mathcal{F}} 2^{\text{height}(T)} \le 64, \qquad \forall T \in \mathcal{F}:\ \text{height}(T) \le 6$$

By induction, whenever $N \le 64$ variables, there *always* exists a lowest-weight pair $(T_i, T_j)$ whose merge $h_{\text{new}} = 1 + \max(h_i, h_j) \le 6$ preserves $\sum 2^h \le 64$—placing hot recursive accumulators at depth 1–2 (`paths 2..7`) while **mathematically guaranteeing 100% of up to 64 variables stay inside 1-byte paths (`<= 127`)**.
Meanwhile, top-level `#[puzzle]` boundaries default to `#[abi(chia_standard)]` so outer wrappers (`singleton_top_layer_v1_1`, `cat_v2`, `did_innerpuz`) remain 100% wire-compatible.

---

## 4. Z3 Fault-Equivalence Redundant Guard Elision (`D4`)

### Runtime Structural Checks vs. Manual Opt-Out Casts
Because CLVM evaluates dynamically typed S-expression solutions at runtime:
- Statically typed compilers (`Rue` and `Blue`) emit runtime structural checks (`(i (l args) BODY (x))`) when narrowing union types (`assert args is MilestoneReleaseArgs`).
- When downstream operations already project pair fields (`(f args)`) or invoke strict opcodes (`coinid`), that leading `(l args)` check is redundant at runtime; in Rue, authors can opt out manually via the documented `unchecked_cast::<T>(args)` intrinsic, whereas Blue automates the proof in Z3 so standard checked narrowing achieves the same `0`-byte footprint safely.

### Inductive `ClvmVal` Crash-Subsumption in Z3 (`:rlimit 500000`)
`blue-verify` declares the exact inductive algebraic datatype of CLVM values in SMT-LIB2:

```smt2
(set-option :rlimit 500000)
(declare-datatypes ((ClvmVal 0))
  (((ClvmNil)
    (ClvmAtom (atom-len Int) (atom-int Int))
    (ClvmPair (pair-fst ClvmVal) (pair-rst ClvmVal)))))
```

To erase a guard $G(v)$ protecting body $B(v)$, `blue-verify` constructs the non-trapping precondition $\text{NoTrap}_B(v)$ of $B$'s unconditional strict operations (for example, evaluating `v.parent_parent_id` executes `(f v)`, which traps in `ChiaDialect` unless `(is-ClvmPair v)` holds!) and asks Z3 to refute:

$$\forall v \in \text{ClvmVal}:\quad \text{NoTrap}_B(v) \implies G(v)$$

- **`unsat` (`Proven`):** Any runtime S-expression $v$ that fails $G(v)$ is *already mathematically guaranteed* to fault (`(x)`) inside $B(v)$ before producing any output. `blue-hir` safely elides the redundant $G(v)$ check (`0` bytes) and records the proof certificate in `<module>.abi.json`.
- **`sat` (`Counterexample`):** Z3 found an S-expression shape (e.g., `v = ClvmNil` when a branch does not project `v`) where $G(v)$ is non-redundant, so `blue-hir` automatically retains the runtime `(l v)` check on-chain.

---

## 5. Two-Sorted Homoiconic E-Graph Superoptimization (`blue-egraph`, `D7`)

### The Homoiconic Lisp Spine-Aliasing Trap (and How Blue Prevents It)
In raw untyped S-expressions, `(1 . ())` has two completely incompatible meanings depending on syntactic position:
1. In **evaluated expression position**, `(1 . ())` is `(q . ())`, which evaluates to `()`.
2. In **operator argument-list spine position**, such as the second argument tail of `(c X 1)` = `(4 . (X . (1 . ())))`, `(1 . ())` is a 1-element argument list containing tree-path `1`!

If an untyped `Pair(L, R)` e-graph unions `Pair(1, nil) == nil`, congruence closure corrupts `(c X 1)` into 1-argument `(c X)`, breaking program arity! Similarly, unioning commutative `(= A B) == (= B A)` (`(9 A B)`) in an untyped pair graph could corrupt a 4-argument `(sha256 X 9 A B)` tail!

`blue-egraph` eliminates this entire class of homoiconic bugs by using a **Sort-Safe Evaluated-Expression E-Graph**:
- `ENode::Atom(Vec<u8>)` — evaluated path lookup or `()`
- `ENode::Quote(ClvmExpr)` — quoted data literal (canonicalizing `Quote(()) -> Atom(())`)
- `ENode::OpCall(u8, Vec<EClassId>)` — operator invocation with explicit argument vector (separating argument spines from evaluated expressions by construction)

All map/set structures use `BTreeMap` and `BTreeSet` (zero randomized `HashMap` seeds) under fixed deterministic iteration/enode fuel so `mod_hash` output is **100% bit-for-bit reproducible** across ARM64, x86-64, and CI.

### Signature CLVM Superoptimizations
1. **7-Byte Identity-Frame Entry Trampoline:**
   Replaces 26-byte argument spine unpacking `(a (q . (a 2 (c 2 (c 5 (c 11 23))))) (c (q . F) 1))` with `(a (q . (a 2 1)) (c (q . F) 1))` (`7 bytes`, saving **`19 bytes` = `228,000` mempool cost** per recursive puzzle).
2. **Totality-Guided Lazy-to-Strict `if` Lowering:**
   CLVM's `i` (`0x03`) is strict in all 3 arguments, so compilers wrap conditionals in `(a (i C (q . T) (q . E)) 1)` (`+9 bytes` = `+108,000` byte cost + `110` `a`/`q` cycles). Whenever `blue-egraph`'s path-dominance & totality analyzer proves both `T` and `E` are 100% trap-free (e.g., `(c memos ())` vs `()`, or `[CreateCoin(...)]` vs `conds`), it lowers the branch directly to strict `(i C T E)`.
3. **Universal Negation-Branch Inversion:**
   Applies `(i (not C) T E) === (i C E T)` (unconditionally valid across all atoms, pairs, and non-canonical bytes in CLVM), eliminating `(not ...)` (`5 bytes` = `60,000` byte cost + `~95` cycles per loop iteration).

---

## 6. Blood Typed Effects (`needs` / `fails`) & Linear Capabilities (`D5` & `D8`)

- **Typed Condition Capabilities (`needs`):** Every Chia condition maps to an explicit capability (`Ledger.CreateCoin`, `Cat.RunTail`, `Coin.AssertAmount`, `Coin.AssertPuzzleHash`, `Coin.AssertParentId`, `Msg.Receive`, `Msg.Send`, `Sig.AggSigMe`, `Time.Assert`). `blue-types` enforces transitive capability declarations across the call graph, and `blue-hir` lowers `emit` statements into zero-copy destination-passed cons chains while deduplicating idempotent self-assertions (`AssertMyAmount`, `AssertMyPuzzleHash`).
- **Linear UTXO Handles (`linear struct`):** Built-in and user-defined `linear struct` tokens (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`) enforce affine/linear single-spend discipline without Rust lifetime annotations (`'a`): every non-reverting control-flow branch must consume each linear handle exactly once (supporting both odd-1 `advance` and `-113` `SINGLETON_MELT_AMOUNT` / CAT2 `run_tail` sinks).
- **Dual-Target Off-Chain Drivers & `CHIP-0043` Clear-Signing (`blue-codegen`):** Every `blue build` emits `<name>.clvm.hex`, `<name>.driver.rs`, `<name>.driver.ts`, and `<name>.abi.json` (`SEP-2640` + `CHIP-0043` enclave clear-signing manifest with Z3 proof receipts).


## 7. Closures, Consensus Targets & BLS Values (`0.13.0`)

### Closures
- A `let`-bound closure whose every later use is a direct call (`let f = fn(a: Int) => a + k; f(x)`) is inlined by `blue-hir::closures::inline_direct_lambda_calls`. Each call becomes `{ let __lamN_a0 = x; let a = __lamN_a0; a + k }`: arguments are evaluated before parameters shadow anything, and inlining is skipped if any captured variable is re-bound later in the scope.
- Any other closure is lifted into a standalone `ChiaStandard` program whose parameters are `captures ++ params`. Captures are the closure's free variables that are bound in the enclosing scope (`blue_syntax::walk::free_vars_expr`). At runtime the value is `runtime_curry_expr((q . BODY), captures)`, which evaluates to `(a (q . BODY) (c (q . cap0) ... 1))`, so the closure is invoked like any delegated puzzle: `(a f (c arg0 (c arg1 ())))`. A closure with no captures is just `(q . BODY)`.
- Capturing a `linear` value is a type error (`LinearCaptureError`), since the closure could run zero or many times.

### Consensus targets
- `ClvmTarget::Mainnet` runs with `MEMPOOL_MODE | LIMITS`; `ClvmTarget::Hf2` adds `ENABLE_SHA256_TREE`, `ENABLE_KECCAK_OPS_OUTSIDE_GUARD`, `ENABLE_SECP_OPS`, `NEW_COST_MODEL` and `RELAXED_BLS` (and `clvmr` drops `LIMITS`). The CLI's `--target` sets a thread-local that `execute_puzzle`, the tracer and `OptConfig::default()` read.
- On `hf2`, `tree_hash(x)` lowers to `(sha256tree x)` (op 63, for example 87 B to 5 B for a bare `tree_hash` puzzle), `keccak256_verify` checks directly instead of inside `softfork`, and secp verification uses the 1-byte opcodes 64/65. `modpow` and `keccak256(x)` as a value are rejected on `mainnet`.

### BLS values and integers
- `PublicKey` / `Signature` literals are validated by running `(point_add (q . LIT))` / `(g2_add (q . LIT))` on `clvmr` at compile time.
- Integer literals that overflow `i128` are encoded straight to minimal two's-complement atoms (`blue_syntax::bigint`). Constant folding never pushes them (or any operand wider than 15 bytes) through `i128`; only byte-exact `==` / `!=` fold, and arithmetic is left to the unbounded CLVM runtime.

---

## 8. Soundness Foundation, Function Contracts & Per-Puzzle Relational Translation Validation (`0.14.0`)

> **Conceptual Lineage:** Inline `requires` / `ensures` contracts with zero-byte caller-proven preconditions, zero-byte `ghost` struct refinement invariants, `prove!` cut lemmas, `#![total]` / `decreases` trap-freedom, `--no-cache` cold verification, and `verified_clean` vs. `verified_with_axioms` (`axioms[]`) trust-tier accounting draw conceptual inspiration from **Rattle and AnTT** ([`anthropics/rattle`](https://github.com/anthropics/rattle), Apache-2.0, Copyright &copy; 2026 Anthropic, PBC), implemented clean-room in Rust over Z3 SMT-LIB2 and Chia CLVM semantics.

### Bidirectional Static Typing & Airtight Linear Containment (`blue-types`)
- `blue-types` executes a two-phase bidirectional type pass across all `const`, `struct` (including `ghost` fields and `invariant` clauses), `spec fn`, `fn`, `verify`, and `test` items. Flow-sensitive `x is Variant` narrowing refines `T | nil` and structural unions inside `if` branches, after `assert x is T, Tag;`, and inside `matches!(...)` guards.
- `type_contains_linear` transitively inspects structs, tuples, lists, unions, closure captures, and `as` casts so `linear struct` capabilities (`SingletonLineage`, `MojoBalance`, `TailMeltAuth`, or user-defined linear tokens) can never be laundered into non-linear containers or duplicated via field projection.

### Function VCGen, Trust-Boundary Lowering & Zero-Byte Ghost State (`blue-hir/src/vcgen.rs`)
- **Trust-Boundary `#[puzzle]` Semantics:** Curried puzzle parameters (`#[curried]`) are fixed into `mod_hash` by the coin creator, so `requires` clauses referencing only curried parameters emit `0` on-chain bytes and export machine-readable caller preconditions into `<name>.abi.json` (`curriedPreconditions`). Preconditions referencing untrusted `solution` inputs automatically lower to fail-closed L1 `(x)` guards at puzzle entry (including a 15-byte proper-list length counter when bounding `xs.length <= K`) and become proven assumptions for downstream function VCGen.
- **Modular Callee Summaries & `emitted.*` Observers:** Internal calls verify callee `requires` at each call site and assume callee `ensures` (including `emitted.created_mojos`, `emitted.count`, and `emitted.has(...)` condition accumulators) without re-inlining the callee body.
- **Zero-Byte `ghost` Fields, Struct Invariants & `prove!` Cuts:** `ghost` struct fields exist strictly in `blue-types` and `vcgen.rs`: every struct literal and spread update generates an SMT obligation for `invariant { ... }`, and `blue-hir` strips all `ghost` fields prior to CLVM tuple packing and `tree_hash` unrolling (`0` runtime bytes, identical `mod_hash`). `prove!(P);` verifies `P` at that program point and asserts `P` as a cut lemma for subsequent proof obligations in scope.

### Totality (`#[total]` / `#![total]`), Termination (`decreases`) & Symbolic `#[max_cost(N)]`
- Functions under `#[total]` or `#![total]` (unless opted out with `#[partial]`) emit Z3 proof obligations ensuring every `/`, `%`, `divmod` divisor is non-zero, every `substr` range satisfies `0 <= start <= end <= strlen(s)`, and every union field projection is dominated by an `is` narrowing guard. Recursive total functions must carry a `decreases M` measure for which Z3 proves `M >= 0` at entry and `M_callee < M_caller` at every recursive call.
- `#[max_cost(N)]` evaluates a target-aware (`mainnet` vs. `hf2`) symbolic worst-case execution cost upper bound across all loop-bounded paths (`12,000 * puzzle_bytes + symbolic_exec_max <= N`) in addition to concrete sample profiling.

### Per-Puzzle Z3 Relational CLVM Translation Validation (`RelationalClvmDenoter` in `blue-verify`)
- Every compiled puzzle runs a genuine per-puzzle SMT proof over `(EvalRes (EvalOk ClvmVal) (EvalTrap))` in decidable `QF_UFLIA + DT` proving `(not (= raw_res opt_res))` is `unsat` across arbitrary untrusted `SymEnv` inputs—guaranteeing both value-equivalence and exact trap-equivalence between unoptimized `raw_clvm` and superoptimized `opt_clvm`.
- `RelationalClvmDenoter` models scope-aware lazy-if, open-let, and open-loop recursive trampolines, projects inductive `CONS`-frame backbone invariants across recursive self-calls, hash-conses intermediate SMT definitions (`def_memo`), normalizes associative `+` and `concat` guard sets (`add_memo`, `concat_memo`), and applies backward topological Cone-of-Influence query slicing (`build_sliced_query_smt`) so multi-kilobyte puzzles verify in `< 65 ms`.
- Every verification report and `.abi.json` classifies the module into an AnTT-inspired trust tier (`verified_clean` when `axioms` is empty, or `verified_with_axioms` listing every `assume`, `#[partial]`, `unchecked_cast`, or `--skip-verify` reliance). See [`docs/SOUNDNESS_LEDGER.md`](SOUNDNESS_LEDGER.md) for the full soundness contract and TCB inventory.

