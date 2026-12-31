---
name: blue-security-and-z3-verification
description: Formally verify Chia smart coins in Blue using Z3 (:rlimit 500000) verify obligations, Blood capability effects (needs/fails), lifetime-free linear UTXO handles, zero unchecked_cast L1 crash-subsumption, and blue vp protocol closure.
version: 0.8.0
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

## 3. Deterministic Z3 (`:rlimit 500000`) Proofs & Zero `unchecked_cast`

1. **Value Conservation & Bounds (`verify` blocks):** Prove mojo conservation, odd-amount singleton invariants (`(amt % 2) == 1`), monotonic epochs, and fee splits symbolically across all unbounded integers (`+`, `-`, `*`, `/`, `%`, `if/else`):
   ```blue
   verify payout_conserves_mojos(total: Int, fee: Int, net: Int) {
       assume total > 0 && fee >= 0 && fee <= total;
       assume net == total - fee;
       assert fee + net == total && net >= 0;
   }
   ```
2. **Z3 Fault-Equivalence Guard Elision (`0` manual `unchecked_cast`s):** Instead of requiring manual opt-out casts, narrow unions explicitly with `assert x is MyStruct, MalformedInput;` or `if x is nil { ... }`. When downstream field projections already fault `(x)` on any non-pair atom in CLVM, Blue's Z3 `ClvmVal` prover automatically elides the redundant runtime guard (`-7 B` per guard) and logs the proof obligation in `crashSubsumedGuards`; when non-redundant (e.g., `x` is unprojected on a branch), Z3 finds a model (`sat: x = ClvmNil`) and retains the runtime check.
3. **E-Graph Translation Validation:** Every compiled `.abi.json` embeds a deterministic `TranslationProofReceipt` certifying rewrite equivalence over `ClvmVal`.

## 4. Multi-Puzzle SpendBundle Protocol Verification (`blue vp`)

For protocols spanning multiple interacting coins (DAOs, Action Layers, Slots, CAT Makers), run `blue vp <dir>` (or `blue vp <dir> --json`) to verify that every CHIP-0025 `SendMessage` (`66`) mode bit (`0x00..0x3f`) pairs cleanly with a `ReceiveMessage` (`67`) consumer and all Z3 obligations hold (`Protocol Verdict: SOUND`).
