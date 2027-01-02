---
name: blue-security-and-z3-verification
description: Formally verify Chia smart coins in Blue using Z3 (:rlimit 500000) function contracts (requires/ensures/emitted.*/spec fn/ghost/prove!), #[total]/decreases trap-freedom, CHIP-0068 clvm_verify, std::pqc SHRINCS post-quantum covenants, blue lint --pqc, per-puzzle relational CLVM translation validation, AnTT trust tiers, Blood capability effects (needs/fails), transitive linear UTXO handles, and blue vp protocol closure.
version: 0.17.0
---

# Security & Z3 Formal Verification in Blue (`blue-security-and-z3-verification`)

Blue enforces Chia smart-coin safety invariants at compile time through four mechanically checked verification layers inherited from **Blood and Rue**.

## 1. Least-Authority Capability Effects (`needs` & `fails`)

- Every function that emits a Chia condition (directly or transitively through helper calls) MUST declare the exact capability in `needs { ... }`. A helper with `needs { Coin.AssertAmount }` is mathematically incapable of minting coins (`Ledger.CreateCoin`), burning CATs (`Cat.RunTail`), or sending cross-coin messages (`Msg.Send`).
- Never embed ASCII revert strings on-chain: declare typed failure channels in `fails { InsufficientFunds, ExpiredOffer }` and guard conditions with `assert cond, InsufficientFunds;` or `fail ExpiredOffer;`. Blue records full human-readable Clear-Signing diagnostics in `<name>.abi.json` (`CHIP-0043`) while compiling on-chain reverts to 1-byte `(x)`.
- Never emit `AggSigUnsafe` (`49`) without binding the coin ID, puzzle hash, or genesis challenge into the signed message; prefer `AggSigMe` (`50`) so signatures cannot be replayed across coins or networks.

## 2. Lifetime-Free Linear UTXO Handles (`linear struct`)

Use `linear struct` (or built-in `SingletonLineage`, `MojoBalance`, `TailMeltAuth`) to track single-spend UTXO authority across every control-flow branch without Rust lifetime annotations:

```blue
#[puzzle]
export fn singleton_controller(
    #[curried] admin_pk: PublicKey,
    mode: Int,
    next_inner_ph: Bytes32,
    lineage: SingletonLineage,
) needs { Sig.AggSigMe, Ledger.CreateCoin }
  fails { UnknownMode } {
    emit AggSigMe { public_key: admin_pk, message: sha256("gov-v1", next_inner_ph) };
    if mode == 1 {
        consume(lineage, advance, next_inner_ph);
    } else if mode == 2 {
        consume(lineage, melt);
    } else {
        fail UnknownMode;
    }
}
```

- Forgetting `consume(lineage, ...)` on any non-failing branch triggers `LinearUnconsumedResourceError`.
- Consuming `lineage` twice on the same execution path triggers `LinearDoubleSpendError`.
- Embedding a `linear struct` inside a non-linear `struct`, tuple, list, union, closure capture, or `as` cast is rejected at compile time (`LinearFieldContainmentError`, `LinearContainerError`, `LinearCastError`).

## 3. Inline Function Contracts, Zero-Byte `ghost` Invariants, Totality & Per-Puzzle Relational Proofs

1. **Function Contracts (`requires` / `ensures`), `emitted.*` Observers & `spec fn`:**
   ```blue
   #![total]

   spec fn valid_split(total: Int, payout: Int, change: Int) -> Bool {
       return payout > 0 && change >= 0 && payout + change == total;
   }

   #[puzzle]
   export fn split_vault(
       #[curried] min_payout: Int,
       #[curried] change_ph: Bytes32,
       total: Int,
       recipient_ph: Bytes32,
       payout: Int,
   ) -> List<Condition>
     needs { Coin.AssertAmount, Ledger.CreateCoin }
     requires {
       min_payout > 0;
       payout >= min_payout && total >= payout;
     }
     ensures {
       valid_split(total, payout, total - payout)
           && emitted.created_mojos == total
           && emitted.has(AssertMyAmount { amount: total });
     } {
       emit AssertMyAmount { amount: total };
       emit CreateCoin { puzzle_hash: recipient_ph, amount: payout, memos: nil };
       let rem = total - payout;
       if rem > 0 {
           emit CreateCoin { puzzle_hash: change_ph, amount: rem, memos: nil };
       }
   }
   ```
   - **Trust-Boundary Lowering:** Preconditions referencing only `#[curried]` parameters (`min_payout > 0;`) emit `0` runtime bytes and export into `<name>.abi.json` (`curriedPreconditions`); preconditions referencing untrusted `solution` inputs (`payout >= min_payout && total >= payout;`) emit fail-closed on-chain L1 `(x)` guards.
2. **Zero-Byte `ghost` Struct Invariants & `prove!` Cut Lemmas:**
   - Declare `ghost <name>: { <invariant_expr> },` refinement fields on structs to enforce invariants verified by Z3 at every struct construction and spread update, then stripped before CLVM tuple layout and `tree_hash` (`0` runtime bytes).
   - Use `prove! { <lemma> };` to check intermediate facts and inject cut lemmas for Z3 without runtime cost, and `result` inside `ensures { ... }` to bind the return value.
3. **Trap-Freedom (`#![total]` / `#[total]`), Termination (`decreases`) & `BLUE-V001`:**
   - Total functions prove zero division/modulo by zero, valid `substr` / byte-slice bounds, and narrowed union projections; recursive total functions require `decreases { <expr> }` proven non-negative and strictly decreasing. Use `#[partial]` only for explicit opt-out (recorded in `axioms`).
4. **Z3 Fault-Equivalence Guard Elision (`0` manual `unchecked_cast`s):** Narrow unions explicitly with `assert x is MyStruct, MalformedInput;` or `if x is nil { ... }`. When downstream field projections already fault `(x)` on any non-pair atom in CLVM, Z3 automatically elides redundant guards (`-7 B` per guard) and logs them in `crashSubsumedGuards`.
5. **Per-Puzzle Relational CLVM Translation Validation & AnTT Trust Tiers:** Every compiled puzzle runs a per-puzzle Z3 proof in `QF_UFLIA + DT` that `(eval raw_clvm env) == (eval opt_clvm env)` (value + fault equivalence) and reports `trustTier: "verified_clean"` (zero axioms) or `"verified_with_axioms"` (`axioms[]` inventory). Run `blue verify --no-cache <path>` for cold re-verification bypassing `.blue-cache/`.

## 4. Multi-Puzzle SpendBundle Protocol Verification (`blue vp`)

For protocols spanning multiple interacting coins (DAOs, Action Layers, Slots, CAT Makers), run `blue vp <dir>` (or `blue vp <dir> --json`) to verify that every CHIP-0025 `SendMessage` (`66`) mode bit (`0x00..0x3f`) pairs cleanly with a `ReceiveMessage` (`67`) consumer and all Z3 obligations hold (`Protocol Verdict: SOUND`).

## 5. Post-Quantum Smart-Coin Hygiene (`std::pqc`, `#![pqc_strict]` & `CHIP-0068` `clvm_verify`)

- **Embedded `std::pqc` Standard Library:** Import `import std::pqc::*;` in any `.blue` file (or in-browser `verify.proven.blue` session) to use `#![total]` `shrincs_verify(public_key: Bytes48, message_hash: Bytes32, signature: Bytes)` (`FXMSS/WOTS+C` stateful `height < 255` + `SLH-DSA` stateless `height == 255` pure-`SHA-256` signatures) and `precommit_spend_hash(recipient_ph: Bytes32, amount: Int, salt: Bytes32) -> Bytes32`.
- **2-Phase Precommit + `2-of-2` Hybrid Covenants:** Long-lived stateful vaults (`examples/pqc/pqc_hybrid_precommit_vault.blue`) pair `BLS12-381` `AggSigMe` with `shrincs_verify` (`quantum_posture: "pqc_hybrid"` in `<module>.abi.json`) and gate withdrawals behind a 2-phase `SHA-256` precommit + `AssertHeightRelative` timelock, neutralizing both cross-spend key reuse and mempool quantum front-running.
- **Quantum Hygiene Linter (`blue lint --pqc` / `#![pqc_strict]`):** Enforces `BLUE-PQC001` (no unguarded curried ECC public-key reuse across coin-creating spends), `BLUE-PQC002` (no standalone ~256-bit `R1PublicKey` P-256 or `K1PublicKey` `secp256k1` without `shrincs_verify`), and `BLUE-PQC003` (curried-ECC spends require `shrincs_verify` or an N-block `SHA-256` precommit timelock).
- **`CHIP-0068` Runtime CLVM `verify` Operator (`opcode 37`, `--target hf2`):** Top-level `verify theorem(...) { ... }` remains a `0`-byte compile-time Z3 theorem, while `clvm_verify(cost, index, ...args)` (and contextual `verify(cost, index, ...)` inside function bodies) emits `CHIP-0068` `opcode 37` on `--target hf2`, proving `500 <= cost <= 18_446_744_073_709_551_615` under `#![total]` and integrating `cost` into `#[max_cost(N)]`.
