---
name: blue-chip-action-layer-dapps
description: Build composable multi-action Chia dApps in Blue implementing CHIP-0050 (Action Layer, Slots, Precommit Layer, Reserve Finalizer), CHIP-0051 (Reward Distributor), and CHIP-0054 (XCHandles sorted doubly-linked registries).
version: 0.8.0
---

# Building CHIP-0050, CHIP-0051 & CHIP-0054 Chia dApps in Blue (`blue-chip-action-layer-dapps`)

Modern Chia singleton applications separate state orchestration from pluggable action puzzles using **CHIP-0050 (Action Layer & Slots)**, **CHIP-0051 (Reward Distributor)**, and **CHIP-0054 (XCHandles)**. Complete 3-way verified reference implementations live in `examples/chips/blue/`.

## 1. CHIP-0050 Action Puzzle ABI (`truths -> (new_truths, conditions)`)

Every Action Layer action puzzle receives `truths: (EphemeralState, PersistentState)` as its first uncurried solution parameter alongside action-specific arguments, and returns `((NextEphemeral, NextPersistent), List<Condition>)`:

```blue
export struct CounterState {
    total_ops: Int,
    reserve_ph: Bytes32,
}

#[puzzle]
export fn increment_action(
    #[curried] min_delta: Int,
    truths: (Int, CounterState),
    delta: Int,
) -> ((Int, CounterState), List<Condition>)
  needs { Announce.Puzzle }
  fails { DeltaTooSmall } {
    assert delta >= min_delta, DeltaTooSmall;
    let st: CounterState = truths.rest;
    let next_st = CounterState {
        total_ops: st.total_ops + delta,
        reserve_ph: st.reserve_ph,
    };
    return ((truths.first + 1, next_st), [
        CreatePuzzleAnnouncement { message: tree_hash_atom(next_st.total_ops) },
    ]);
}
```

- **Action Layer Merkle Verification (`chip0050_action_layer.blue`):** Verifies each unique action puzzle once against `merkle_root`, caches verified selectors for O(1) batch reuse in the same spend, threads `(ephemeral . persistent)` across all actions, and delegates coin recreation to `chip0050_default_finalizer` or `chip0050_reserve_finalizer`.
- **Reserve Routing (`-42` `ReserveCreateCoin`):** Action puzzles never recreate the singleton or reserve CAT directly. Emit `ReserveCreateCoin { puzzle_hash: recipient_ph, amount: payout }` (`CREATE_COIN` with magic amount `-42` and recipient/amount payload) so `chip0050_reserve_finalizer` sums inflows/outflows, re-creates the `chip0050_p2_delegated_by_singleton` reserve CAT coin, and exchanges bidirectional `CHIP-0025` `SendMessage`/`ReceiveMessage` (`mode = 18` / `23`) proofs.

## 2. CHIP-0050 0-Mojo `Slot` Coins & 2-Phase `Precommit` Front-Running Shield

- **0-Mojo `Slot` (`chip0050_slot.blue`):** Stores off-singleton key-value records as 0-mojo coins whose curried puzzle hash commits to `(nonce, value_hash)` (`slot_puzzle_hash(slot_1st_curry_hash, value_hash)`). Spending a slot requires `ReceiveMessage { mode: 18, message: value_hash, sender: [singleton_inner_ph] }`, proving the parent singleton authorized consuming that exact state version.
- **2-Phase `Precommit` (`chip0050_precommit_layer.blue`):** Prevents mempool front-running on permissionless actions (such as XCHandles registration or incentive commits). Users first fund a coin curried with `(refund_puzzle_hash_hash, secret_commit_hash)`; in a later block, either the singleton claims it via `SendMessage` (`mode = 18`) or the depositor reclaims funds after `relative_block_height` via `AssertHeightRelative`.

## 3. Sorted Doubly-Linked Uniqueness Proofs (`CHIP-0054` XCHandles) & Epoch Accrual (`CHIP-0051`)

- **On-Chain Non-Membership Proof (`chip0054_xchandles_register.blue`):** Because CLVM coins have no global hash table, store keys as a sorted doubly-linked list of 0-mojo `Slot` coins `(left_key, key, right_key)` bounded by `0x00..00` and `0xff..ff`. Proving a new `handle_hash = tree_hash_atom(handle)` does not yet exist requires spending its two adjacent neighbor slots and asserting `gt_bytes(handle_hash, left_key) && gt_bytes(right_key, handle_hash)`, then recreating three linked slots `(left -> new -> right)` with incremented slot counters!
- **Per-Second Reward Distribution (`chip0051_rd_sync.blue` .. `chip0051_rd_stake.blue`):** Track `cumulative_payout` per share scaled monotonically over `update_time - last_update`, attach a `verify` Z3 block proving `update_time - last_update >= 1` and `fee + net == initiated_amount`, and settle staker rewards through `-42` `ReserveCreateCoin` slots.
