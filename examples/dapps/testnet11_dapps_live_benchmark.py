#!/usr/bin/env python3
"""Live Chia `testnet11` Multi-Phase Pot Potato Game Lifecycle & On-Chain Consensus Benchmark.

Executes the unmodified production `pot_potato.blue` (`PRICE = 1.0 tXCH`, `ROYALTY = 0.001 tXCH`,
`TIME_LOCK = 86,400 s`, `MAX_BAG_SIZE = 10`) AND companion `pot_potato_v2.blue` (`MAX_BAG_SIZE = 14`,
zero-dust bootstrap) live on Chia `testnet11` (`GENESIS_CHALLENGE = 0x37a90eb5...`) in one atomic
SpendBundle demonstrating every game mechanism:

  1. Hop 1 (`pot_potato.blue` Direct Covenant Spend — Ping-Pong Repeat-Holder Duel):
     - Spends `potato_0` (`amount = 0`, `bag = 10` holders `[wallet_ph, holder_1..holder_9]`),
       snatched by `wallet_ph` (repeat top-of-bag holder -> exercises O(1) early-exit search!).
     - Gated by Offer Security Coin #1 asserting `AssertCoinAnnouncement(sha256(cid(potato_0) || wallet_ph))`.
     - Mints real `ClawbackV2` (`p2_1_of_n` + `augmented_condition`) `potato_1` (`1.0 tXCH`) + `royalty_coin_1`.
  2. Hop 2 (Full `ClawbackV2` `p2_1_of_n` -> `augmented_condition` -> `pot_potato.blue` Sender-Path Snatch — `10 -> 2` Bag Collapse!):
     - Spends `potato_1` (`1.0 tXCH`) through the canonical `P2_1_OF_N` Merkle sender proof (`path = 0`, `[hb, hc]`)!
     - Snatched by `challenger_ph` (11th unique holder -> triggers `new_size = 11 > 10` Recursive "Secure the Bag"
       Collapse `11 -> 2`!) + Offer Security Coin #2.
     - Mints real `ClawbackV2` `potato_2` (`2.0 tXCH`, carrying collapsed `size = 2` bag) + `royalty_coin_2`.
  3. Hop 3 (Full `ClawbackV2` `p2_1_of_n` -> `augmented_condition` -> `pot_potato.blue` Final Snatch Back to Wallet):
     - Spends `potato_2` (`2.0 tXCH`) through `P2_1_OF_N`, snatched by `wallet_ph` (`receiver = wallet_ph` so
       our wallet owns the entire `3.0 tXCH` pot!) + Offer Security Coin #3.
     - Mints `potato_3` (`3.0 tXCH` `ClawbackV2` to `wallet_ph`) + `royalty_coin_3` (`size = 2` collapsed root!).
  4. Keyless "Secure the Bag" 2-Level Royalty Tree Fan-Out (`solution = ()`, zero signatures!):
     - Spends `royalty_coin_1` (`10` direct payouts), `royalty_coin_2` (`10` direct payouts), `royalty_coin_3`
       (paying `challenger_ph` + minting `collapsed_child_royalty_coin`), AND `collapsed_child_royalty_coin`
       (fanning out all `10` collapsed prior holders' payouts keylessly on `testnet11`!).
  5. Companion `pot_potato_v2.blue` Live Zero-Dust Bootstrap Spend (`MAX_BAG_SIZE = 14`):
     - Spends `potato_v2_0` (`amount = 0`, `bag = empty`), snatched by `wallet_ph` -> verifies zero 0-mojo dust
       royalty coin emitted on-chain and mints `1.0 tXCH` `ClawbackV2` pot directly to `wallet_ph`.

Security invariant:
  - Zero private keys or mnemonics are ever read, printed, logged, or persisted by this script.
  - 100% of pot outputs (`3.0 tXCH` + `1.0 tXCH` ClawbackV2) and liquid change + wallet royalties return to
    our wallet's own puzzle hash (`wallet_ph`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile
from typing import Any

from chia_rs import (
    AugSchemeMPL,
    Coin,
    CoinRecord,
    CoinSpend,
    G2Element,
    MEMPOOL_MODE,
    Program,
)

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "chips"))
import benchmark_chips_3way as b3  # noqa: E402
import testnet11_chips_live_benchmark as tn11  # noqa: E402

BLUE_DIR = HERE / "blue"
BLUE_BIN = pathlib.Path(os.environ.get("BLUE_BIN", str(REPO_ROOT / "target" / "release" / "blue")))

PRICE = 1_000_000_000_000
ROYALTY = 1_000_000_000
TIME_LOCK = 86_400

# Canonical `chia_puzzles` `p2_1_of_n.clsp.hex` (`mod_hash = 0x46b29fd87fbeb6737600c4543931222a6c1ed3db6fa5601a3ca284a9f4efe780`)
P2_1_OF_N = Program.fromhex(
    "ff02ffff01ff02ffff03ffff09ff05ffff02ff06ffff04ff02ffff04ffff0bffff0101ffff02ff04ffff04ff02"
    "ffff04ff17ff8080808080ffff04ff0bff808080808080ffff01ff02ff17ff2f80ffff01ff088080ff0180ffff"
    "04ffff01ffff02ffff03ffff07ff0580ffff01ff0bffff0102ffff02ff04ffff04ff02ffff04ff09ff80808080"
    "ffff02ff04ffff04ff02ffff04ff0dff8080808080ffff01ff0bffff0101ff058080ff0180ff02ffff03ff1bff"
    "ff01ff02ff06ffff04ff02ffff04ffff02ffff03ffff18ffff0101ff1380ffff01ff0bffff0102ff2bff0580ff"
    "ff01ff0bffff0102ff05ff2b8080ff0180ffff04ffff04ffff17ff13ffff0181ff80ff3b80ff8080808080ffff"
    "010580ff0180ff018080"
)
# Canonical `augmented_condition` (`(c CONDITION (a INNER_PUZZLE inner_solution))`, `mod_hash = 0xd303eafa617bedf0bc05850dd014e10fbddf622187dc07891a2aacba9d8a93f6`)
AUGMENTED_CONDITION = Program.fromhex("ff04ff02ffff02ff05ff0b8080")

P = b3.P
curry = b3.curry_program
curry_th = b3.curry_tree_hash_py
th = tn11.th
cid = tn11.cid
mk_spend = tn11.mk_spend
P2_STD = tn11.P2_STD
TESTNET11_GENESIS = tn11.TESTNET11_GENESIS
MAX_COST = tn11.MAX_COST
COST_PER_BYTE = tn11.COST_PER_BYTE


def compile_dapp_puzzles() -> tuple[Program, Program]:
    assert th(P2_1_OF_N).hex() == "46b29fd87fbeb6737600c4543931222a6c1ed3db6fa5601a3ca284a9f4efe780"
    assert th(AUGMENTED_CONDITION).hex() == "d303eafa617bedf0bc05850dd014e10fbddf622187dc07891a2aacba9d8a93f6"
    out_dir = pathlib.Path(tempfile.mkdtemp(prefix="blue_dapps_tn11_"))
    for name in ("pot_potato", "pot_potato_v2"):
        subprocess.check_call(
            [str(BLUE_BIN), "build", str(BLUE_DIR / f"{name}.blue"), "--out-dir", str(out_dir)],
            stdout=subprocess.DEVNULL,
        )
    v1 = Program.fromhex((out_dir / "pot_potato.clvm.hex").read_text().strip())
    v2 = Program.fromhex((out_dir / "pot_potato_v2.clvm.hex").read_text().strip())
    return v1, v2


def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def tree_hash_atom(b: bytes) -> bytes:
    return sha256(b"\x01" + b)


def tree_hash_pair(l: bytes, r: bytes) -> bytes:
    return sha256(b"\x02" + l + r)


def royalty_puzzle_and_hash(cond_list: list[list[Any]]) -> tuple[Program, bytes]:
    puz = P((1, [[60, b""]] + cond_list))
    return puz, th(puz)


def python_add_to_bag(
    conds: list[list[Any]],
    size: int,
    amt: int,
    recipient: bytes,
    add_amt: int,
    max_bag: int = 10,
) -> tuple[list[list[Any]], int, int, tuple[Program, bytes, int] | None]:
    found = False
    new_conds: list[list[Any]] = []
    for c in conds:
        if not found and c[1] == recipient:
            found = True
            new_conds.append([51, recipient, int(c[2]) + add_amt])
        else:
            new_conds.append(c)
    if not found:
        new_conds = [[51, recipient, add_amt]] + conds
    new_size = size if found else size + 1
    new_amt = amt + add_amt
    if new_size <= max_bag:
        return new_conds, new_size, new_amt, None
    collapsed_puz, collapsed_ph = royalty_puzzle_and_hash(new_conds[1:])
    collapsed_conds = [new_conds[0], [51, collapsed_ph, amt]]
    return collapsed_conds, 2, new_amt, (collapsed_puz, collapsed_ph, amt)


def clawback_v2_components(
    potato_mod: Program,
    potato_state: list[Any],
    creation_ts: int,
) -> dict[str, Any]:
    mod_h = th(potato_mod)
    sender_puz = curry(potato_mod, [mod_h, potato_state])
    sender_ph = th(sender_puz)
    receiver_ph = bytes(potato_state[0])
    p_amt = int(potato_state[1])
    seconds = creation_ts + TIME_LOCK

    before_cond = P([85, seconds])
    after_cond = P([81, seconds])
    sender_aug_puz = curry(AUGMENTED_CONDITION, [before_cond, sender_puz])
    sender_path_hash = th(sender_aug_puz)
    receiver_path_hash = curry_th(th(AUGMENTED_CONDITION), [th(after_cond), receiver_ph])
    push_through_hash = th(P((1, [[81, seconds], [51, receiver_ph, p_amt]])))

    ha = tree_hash_atom(sender_path_hash)
    hb = tree_hash_atom(receiver_path_hash)
    hc = tree_hash_atom(push_through_hash)
    left = tree_hash_pair(ha, hb)
    root_hash = tree_hash_pair(left, hc)

    outer_puz = curry(P2_1_OF_N, [root_hash])
    outer_ph = th(outer_puz)
    return {
        "sender_puz": sender_puz,
        "sender_ph": sender_ph,
        "sender_aug_puz": sender_aug_puz,
        "merkle_siblings": [hb, hc],
        "outer_puz": outer_puz,
        "outer_ph": outer_ph,
        "seconds": seconds,
    }


def build_pot_potato_lifecycle_bundle(
    v1_mod: Program,
    v2_mod: Program,
    funding_coins_spec: list[tuple[bytes, int]],
    funding_synthetic_pk: bytes,
    funding_sk: Any | None,
    base_height: int,
    base_timestamp: int,
    priority_fee: int = 25_000_000_000,
    seed_tag: str = "blue-pot-potato-testnet11-v1",
) -> dict[str, Any]:
    keys: dict[bytes, Any] = {}
    if funding_sk is not None:
        keys[funding_synthetic_pk] = funding_sk

    def det_bls_key(label: str) -> tuple[Any, bytes, Program, bytes]:
        seed = sha256(f"{seed_tag}-bls-{label}".encode("utf-8"))
        sk = AugSchemeMPL.key_gen(seed)
        pk = bytes(sk.get_g1())
        keys[pk] = sk
        puz = curry(P2_STD, [pk])
        return sk, pk, puz, th(puz)

    funding_puz = curry(P2_STD, [funding_synthetic_pk])
    wallet_ph = th(funding_puz)
    funding_coins = [Coin(pid, wallet_ph, amt) for pid, amt in funding_coins_spec]
    primary_fc = funding_coins[0]
    primary_fcid = cid(primary_fc)

    # All 10 initial bag holders & challenger use wallet_ph or BLS-authenticated wallet sinks
    # (routing royalties back to `wallet_ph` while using distinct holder hashes for 1..9 so `size == 10`!).
    holder_phs = [wallet_ph] + [det_bls_key(f"prior-holder-{i}")[3] for i in range(1, 10)]
    _, _, _, challenger_ph = det_bls_key("challenger-11")

    # `base_timestamp` is the latest confirmed transaction block timestamp on `testnet11`,
    # so `AssertSecondsAbsolute(spend_ts)` is already satisfied in mempool while giving the
    # full 120-second `TIME_LOCK_BUFFER` window for next-block confirmation!
    spend_ts = base_timestamp

    v1_mod_hash = th(v1_mod)
    v2_mod_hash = th(v2_mod)

    funding_outputs: list[tuple[bytes, int]] = []
    seed_spends: list[CoinSpend] = []
    game_spends: list[CoinSpend] = []
    spend_ledger: list[dict[str, Any]] = []

    def make_seed_coin(target_ph: bytes, amount: int, label: str) -> Coin:
        _, _, s_puz, s_ph = det_bls_key(f"seed-{label}")
        funding_outputs.append((s_ph, amount))
        s_coin = Coin(primary_fcid, s_ph, amount)
        seed_spends.append(mk_spend(s_coin, s_puz, [0, P((1, [[51, target_ph, amount]])), 0]))
        return Coin(cid(s_coin), target_ph, amount)

    def make_security_spend(potato_coin_id: bytes, buyer_ph: bytes, label: str) -> CoinSpend:
        _, _, sec_puz, sec_ph = det_bls_key(f"security-{label}")
        funding_outputs.append((sec_ph, 0))
        sec_coin = Coin(primary_fcid, sec_ph, 0)
        ann_id = sha256(potato_coin_id + buyer_ph)
        return mk_spend(sec_coin, sec_puz, [0, P((1, [[61, ann_id]])), 0])

    def record_spend(
        stage: str,
        puzzle_name: str,
        coin: Coin,
        puzzle_reveal: Program,
        solution: Any,
        mod_bytes: int,
    ) -> CoinSpend:
        cs = mk_spend(coin, puzzle_reveal, solution)
        exec_cost, _ = puzzle_reveal.run_rust(MAX_COST, MEMPOOL_MODE, cs.solution)
        rev_b = len(bytes(puzzle_reveal))
        sol_b = len(bytes(cs.solution))
        spend_ledger.append(
            {
                "stage": stage,
                "puzzle": puzzle_name,
                "coin_id": "0x" + cid(coin).hex(),
                "parent_coin_id": "0x" + bytes(coin.parent_coin_info).hex(),
                "puzzle_hash": "0x" + bytes(coin.puzzle_hash).hex(),
                "amount_mojos": int(coin.amount),
                "module_bytes": mod_bytes,
                "puzzle_reveal_bytes": rev_b,
                "solution_bytes": sol_b,
                "clvm_exec_cost": int(exec_cost),
                "full_reveal_mempool_cost": int(exec_cost) + (rev_b + sol_b) * COST_PER_BYTE,
            }
        )
        return cs

    # =========================================================================
    # HOP 1: `pot_potato.blue` Direct Covenant Spend — Ping-Pong Top-Holder Duel
    # =========================================================================
    bag0_conds = [[51, h_ph, ROYALTY] for h_ph in holder_phs]
    bag0_size = 10
    bag0_amt = 10 * ROYALTY
    state0 = [challenger_ph, 0, [bag0_conds, bag0_size, bag0_amt]]
    p0_puz = curry(v1_mod, [v1_mod_hash, state0])
    potato_0 = make_seed_coin(th(p0_puz), 0, "potato-0")

    game_spends.append(
        record_spend(
            "hop1_ping_pong_repeat_duel",
            "pot_potato.blue (direct covenant)",
            potato_0,
            p0_puz,
            [wallet_ph, spend_ts],
            len(bytes(v1_mod)),
        )
    )
    game_spends.append(make_security_spend(cid(potato_0), wallet_ph, "hop1"))

    roy1_puz, roy1_ph = royalty_puzzle_and_hash(bag0_conds)
    roy1_coin = Coin(cid(potato_0), roy1_ph, bag0_amt)
    game_spends.append(
        record_spend(
            "hop1_keyless_royalty_fanout",
            "quoted_royalty_bag (10 payouts)",
            roy1_coin,
            roy1_puz,
            [],
            len(bytes(roy1_puz)),
        )
    )

    bag1_conds, bag1_size, bag1_amt, _ = python_add_to_bag(
        bag0_conds, bag0_size, bag0_amt, wallet_ph, ROYALTY, max_bag=10
    )
    state1 = [wallet_ph, PRICE, [bag1_conds, bag1_size, bag1_amt]]
    cb1 = clawback_v2_components(v1_mod, state1, spend_ts)
    potato_1 = Coin(cid(potato_0), cb1["outer_ph"], PRICE)

    # =========================================================================
    # HOP 2: Full `ClawbackV2` (`p2_1_of_n` -> `augmented_condition` -> `pot_potato.blue`)
    #        11th Unique Holder -> `11 -> 2` Recursive "Secure the Bag" Collapse!
    # =========================================================================
    hop2_sol = [(0, cb1["merkle_siblings"]), cb1["sender_aug_puz"], [[challenger_ph, spend_ts]]]
    game_spends.append(
        record_spend(
            "hop2_clawback_v2_bag_collapse_10_to_2",
            "ClawbackV2(p2_1_of_n -> pot_potato.blue)",
            potato_1,
            cb1["outer_puz"],
            hop2_sol,
            len(bytes(v1_mod)),
        )
    )
    game_spends.append(make_security_spend(cid(potato_1), challenger_ph, "hop2"))

    roy2_puz, roy2_ph = royalty_puzzle_and_hash(bag1_conds)
    roy2_coin = Coin(cid(potato_1), roy2_ph, bag1_amt)
    game_spends.append(
        record_spend(
            "hop2_keyless_royalty_fanout",
            "quoted_royalty_bag (10 payouts, repeat top holder 2x)",
            roy2_coin,
            roy2_puz,
            [],
            len(bytes(roy2_puz)),
        )
    )

    bag2_conds, bag2_size, bag2_amt, collapsed_info = python_add_to_bag(
        bag1_conds, bag1_size, bag1_amt, challenger_ph, ROYALTY, max_bag=10
    )
    assert bag2_size == 2 and collapsed_info is not None
    collapsed_child_puz, collapsed_child_ph, collapsed_child_amt = collapsed_info
    state2 = [challenger_ph, 2 * PRICE, [bag2_conds, bag2_size, bag2_amt]]
    cb2 = clawback_v2_components(v1_mod, state2, spend_ts)
    potato_2 = Coin(cid(potato_1), cb2["outer_ph"], 2 * PRICE)

    # =========================================================================
    # HOP 3: Full `ClawbackV2` Final Snatch Back to Our Wallet (`3.0 tXCH` Pot)
    #        + 2-Level Keyless Collapsed Royalty Tree Fan-Out!
    # =========================================================================
    hop3_sol = [(0, cb2["merkle_siblings"]), cb2["sender_aug_puz"], [[wallet_ph, spend_ts]]]
    game_spends.append(
        record_spend(
            "hop3_clawback_v2_post_collapse_snatch",
            "ClawbackV2(p2_1_of_n -> pot_potato.blue)",
            potato_2,
            cb2["outer_puz"],
            hop3_sol,
            len(bytes(v1_mod)),
        )
    )
    game_spends.append(make_security_spend(cid(potato_2), wallet_ph, "hop3"))

    roy3_puz, roy3_ph = royalty_puzzle_and_hash(bag2_conds)
    roy3_coin = Coin(cid(potato_2), roy3_ph, bag2_amt)
    game_spends.append(
        record_spend(
            "hop3_keyless_collapsed_root_fanout",
            "quoted_royalty_bag_root (size=2 -> direct + nested child)",
            roy3_coin,
            roy3_puz,
            [],
            len(bytes(roy3_puz)),
        )
    )

    collapsed_child_coin = Coin(cid(roy3_coin), collapsed_child_ph, collapsed_child_amt)
    game_spends.append(
        record_spend(
            "hop3_keyless_collapsed_nested_child_fanout",
            "quoted_royalty_bag_nested_child (10 collapsed holders)",
            collapsed_child_coin,
            collapsed_child_puz,
            [],
            len(bytes(collapsed_child_puz)),
        )
    )

    bag3_conds, bag3_size, bag3_amt, _ = python_add_to_bag(
        bag2_conds, bag2_size, bag2_amt, wallet_ph, ROYALTY, max_bag=10
    )
    state3 = [wallet_ph, 3 * PRICE, [bag3_conds, bag3_size, bag3_amt]]
    cb3 = clawback_v2_components(v1_mod, state3, spend_ts)
    final_v1_pot_coin = Coin(cid(potato_2), cb3["outer_ph"], 3 * PRICE)

    # =========================================================================
    # COMPANION V2: `pot_potato_v2.blue` (`MAX_BAG_SIZE = 14`, Zero-Dust Bootstrap)
    # =========================================================================
    v2_state0 = [wallet_ph, 0, [[], 0, 0]]
    v2_p0_puz = curry(v2_mod, [v2_mod_hash, v2_state0])
    potato_v2_0 = make_seed_coin(th(v2_p0_puz), 0, "potato-v2-0")
    game_spends.append(
        record_spend(
            "v2_zero_dust_bootstrap_snatch",
            "pot_potato_v2.blue (MAX_BAG_SIZE=14, 0-dust launch)",
            potato_v2_0,
            v2_p0_puz,
            [wallet_ph, spend_ts],
            len(bytes(v2_mod)),
        )
    )
    game_spends.append(make_security_spend(cid(potato_v2_0), wallet_ph, "v2-hop1"))
    v2_state1 = [wallet_ph, PRICE, [[[51, wallet_ph, ROYALTY]], 1, ROYALTY]]
    cb_v2 = clawback_v2_components(v2_mod, v2_state1, spend_ts)
    final_v2_pot_coin = Coin(cid(potato_v2_0), cb_v2["outer_ph"], PRICE)

    # =========================================================================
    # Wallet Funding Spends (3 * PRICE for v1 + 1 * PRICE for v2 + 3 * bag + fee)
    # =========================================================================
    # Total XCH added across the 4 potato mints + 3 royalty bags:
    # - Hop 1 creates `potato_1` (1.0 tXCH) + `roy1_coin` (0.010 tXCH) from `potato_0` (0) -> +1.010 tXCH
    # - Hop 2 creates `potato_2` (2.0 tXCH) + `roy2_coin` (0.011 tXCH) from `potato_1` (1.0 tXCH) -> +1.011 tXCH
    # - Hop 3 creates `potato_3` (3.0 tXCH) + `roy3_coin` (0.012 tXCH) from `potato_2` (2.0 tXCH) -> +1.012 tXCH
    # - V2 Hop 1 creates `potato_v2_1` (1.0 tXCH) + 0 royalty dust from `potato_v2_0` (0) -> +1.000 tXCH
    # Total value created by game covenants + seed coins:
    covenant_net_minted = (4 * PRICE) + bag0_amt + bag1_amt + bag2_amt
    seed_sum = sum(amt for _, amt in funding_outputs)
    total_funding_in = sum(int(fc.amount) for fc in funding_coins)
    total_out_needed = covenant_net_minted + seed_sum + priority_fee
    change_amount = total_funding_in - total_out_needed
    if change_amount <= 0:
        raise RuntimeError(f"Insufficient wallet funding {total_funding_in} < {total_out_needed}")

    change_coin = Coin(primary_fcid, wallet_ph, change_amount)
    primary_conds = (
        [[51, wallet_ph, change_amount], [52, priority_fee]]
        + [[51, ph, amt] for ph, amt in funding_outputs]
    )
    primary_deleg = P((1, primary_conds))
    primary_sig_msg = th(primary_deleg) + primary_fcid + TESTNET11_GENESIS
    funding_spends = [mk_spend(primary_fc, funding_puz, [0, primary_deleg, 0])]
    funding_sig_msgs = ["0x" + primary_sig_msg.hex()]

    # Any secondary funding coin contributes its full balance into the transaction pool
    # (pinned via ASSERT_COIN_ANNOUNCEMENT from primary_fc so it cannot be unbundled!)
    if len(funding_coins) > 1:
        bind_ann_msg = b"pot-potato-multi-fund-v1"
        primary_conds.append([60, bind_ann_msg])
        primary_deleg = P((1, primary_conds))
        primary_sig_msg = th(primary_deleg) + primary_fcid + TESTNET11_GENESIS
        funding_spends = [mk_spend(primary_fc, funding_puz, [0, primary_deleg, 0])]
        funding_sig_msgs = ["0x" + primary_sig_msg.hex()]
        expected_ann = sha256(primary_fcid + bind_ann_msg)
        for sec_fc in funding_coins[1:]:
            sec_deleg = P((1, [[61, expected_ann]]))
            sec_msg = th(sec_deleg) + cid(sec_fc) + TESTNET11_GENESIS
            funding_spends.append(mk_spend(sec_fc, funding_puz, [0, sec_deleg, 0]))
            funding_sig_msgs.append("0x" + sec_msg.hex())

    all_spends = funding_spends + seed_spends + game_spends
    return {
        "keys": keys,
        "wallet_ph": wallet_ph,
        "funding_coins": funding_coins,
        "funding_sig_msgs": funding_sig_msgs,
        "change_coin": change_coin,
        "change_mojos": change_amount,
        "priority_fee_mojos": priority_fee,
        "covenant_net_minted_mojos": covenant_net_minted,
        "final_v1_pot_coin_id": "0x" + cid(final_v1_pot_coin).hex(),
        "final_v2_pot_coin_id": "0x" + cid(final_v2_pot_coin).hex(),
        "collapsed_child_coin_id": "0x" + cid(collapsed_child_coin).hex(),
        "spends": all_spends,
        "spend_ledger": spend_ledger,
        "v1_mod_bytes": len(bytes(v1_mod)),
        "v2_mod_bytes": len(bytes(v2_mod)),
        "v1_mod_hash": "0x" + v1_mod_hash.hex(),
        "v2_mod_hash": "0x" + v2_mod_hash.hex(),
    }


def write_dapps_live_report(report: dict[str, Any]) -> None:
    (HERE / "testnet11_dapps_live_report.json").write_text(json.dumps(report, indent=2) + "\n")
    md = [
        "# Live Chia `testnet11` On-Chain Benchmark: `Pot Potato` Multi-Snatch, `ClawbackV2`, `10 -> 2` Bag Collapse & Keyless Royalty Fan-Out",
        "",
        f"- **Network & Genesis Challenge:** Chia `testnet11` (`{report['genesis_challenge']}`)",
        "- **Original Protocol Attribution:** Cameron Cooper ([`cameroncooper/pot-potato`](https://github.com/cameroncooper/pot-potato), `0BSD`)",
        f"- **Confirmed On-Chain Block Height:** **`testnet11` block `{report['confirmed_block_index']:,}`** (`tx_id`: `{report['tx_id']}`)",
        f"- **Atomic Lifecycle Bundle:** `{report['total_coin_spends']}` `CoinSpend`s | Total Consensus CLVM + Byte Cost: `{report['consensus_bundle_cost']:,}` (`{report['block_utilization_pct']:.2f}%` of 11B block)",
        f"- **Compiled Modules Executed Live:** `pot_potato.blue` (**`{report['v1_mod_bytes']:,} B`**, `mod_hash = {report['v1_mod_hash']}`) + `pot_potato_v2.blue` (**`{report['v2_mod_bytes']:,} B`**, `MAX_BAG_SIZE = 14`, `mod_hash = {report['v2_mod_hash']}`)",
        f"- **Final `ClawbackV2` Pot Coins Routed to Wallet (`{report['wallet_puzzle_hash']}`):**",
        f"  - `pot_potato.blue` (`3.0 tXCH` pot): `{report['final_v1_pot_coin_id']}`",
        f"  - `pot_potato_v2.blue` (`1.0 tXCH` pot, `0` launch dust): `{report['final_v2_pot_coin_id']}`",
        f"  - Collapsed 2-Level Nested Royalty Child Coin (spent keylessly in same block): `{report['collapsed_child_coin_id']}`",
        "",
        "## Confirmed On-Chain `testnet11` Game Lifecycle Spends",
        "",
        "| Game Stage | Covenant / Puzzle | Confirmed Block | `testnet11` Coin ID | Reveal Bytes | CLVM Exec Cost | Full Reveal Mempool Cost |",
        "| :--- | :--- | ---: | :--- | ---: | ---: | ---: |",
    ]
    for r in report["spends"]:
        c_short = f"`{r['coin_id'][:14]}...{r['coin_id'][-8:]}`"
        md.append(
            f"| `{r['stage']}` | `{r['puzzle']}` | `{r['confirmed_block_index']:,}` | {c_short} | `{r['puzzle_reveal_bytes']:,} B` | `{r['clvm_exec_cost']:,}` | `{r['full_reveal_mempool_cost']:,}` |"
        )
    md.append("")
    (HERE / "TESTNET11_LIVE_DAPPS_BENCHMARK.md").write_text("\n".join(md))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mode", choices=["prevalidate", "live-prepare", "live-execute"], required=True)
    ap.add_argument("--state", type=pathlib.Path, default=pathlib.Path("/tmp/blue_pot_potato_tn11_state.json"))
    ap.add_argument(
        "--funding-coins",
        type=str,
        default="0xec77c0d1a28e35a02d349265ea2c5a60fdee70a9ebffe57657b7586611d0b4de:2500000000000,0x78910611f0a5c614ced9a2df3c51c0f4c0bda64892a85a4fbe9bfa437c054f8f:2500000000000",
    )
    ap.add_argument("--priority-fee", type=int, default=25_000_000_000)
    ap.add_argument("--synthetic-pk", type=str, default="")
    ap.add_argument("--funding-sigs", type=str, default="")
    args = ap.parse_args()

    fc_spec: list[tuple[bytes, int]] = []
    for part in args.funding_coins.split(","):
        pid_s, amt_s = part.strip().split(":")
        fc_spec.append((bytes.fromhex(pid_s.removeprefix("0x")), int(amt_s)))

    v1_mod, v2_mod = compile_dapp_puzzles()

    if args.mode == "prevalidate":
        h, ts = 5_168_600, 1_798_736_000
        f_sk = AugSchemeMPL.key_gen(sha256(b"prevalidate-pot-potato-tn11"))
        f_pk = bytes(f_sk.get_g1())
        ctx = build_pot_potato_lifecycle_bundle(
            v1_mod=v1_mod,
            v2_mod=v2_mod,
            funding_coins_spec=fc_spec,
            funding_synthetic_pk=f_pk,
            funding_sk=f_sk,
            base_height=h,
            base_timestamp=ts,
            priority_fee=args.priority_fee,
        )
        known = {
            cid(fc): CoinRecord(fc, h - 20, 0, False, ts - 500)
            for fc in ctx["funding_coins"]
        }
        sb, cost, _ = tn11.sign_and_validate(
            spends=ctx["spends"],
            keys=ctx["keys"],
            known_coins=known,
            height=h,
            timestamp=ts,
            confirmed_height=h + 1,
        )
        print(
            f"PREVALIDATION PASSED: Pot Potato full lifecycle ({len(sb.coin_spends)} CoinSpends, {len(ctx['spend_ledger'])} game stages) verified under TESTNET11_CONSTANTS!"
        )
        print(
            f"  Consensus bundle cost: {cost:,} ({cost / MAX_COST * 100:.2f}% block) | Immediate change: {ctx['change_mojos']:,} mojos + 4.0 tXCH ClawbackV2 to wallet"
        )
        return

    if args.mode == "live-prepare":
        if not args.synthetic_pk:
            raise SystemExit("--synthetic-pk is required for live-prepare")
        h, ts = tn11.get_live_tip()
        syn_pk = bytes.fromhex(args.synthetic_pk.removeprefix("0x"))
        ctx = build_pot_potato_lifecycle_bundle(
            v1_mod=v1_mod,
            v2_mod=v2_mod,
            funding_coins_spec=fc_spec,
            funding_synthetic_pk=syn_pk,
            funding_sk=None,
            base_height=h,
            base_timestamp=ts,
            priority_fee=args.priority_fee,
        )
        state = {
            "base_height": h,
            "base_timestamp": ts,
            "funding_coins": args.funding_coins,
            "priority_fee": args.priority_fee,
            "synthetic_pk": "0x" + syn_pk.hex(),
            "funding_sig_msgs": ctx["funding_sig_msgs"],
            "change_coin_id": "0x" + cid(ctx["change_coin"]).hex(),
            "final_v1_pot_coin_id": ctx["final_v1_pot_coin_id"],
            "final_v2_pot_coin_id": ctx["final_v2_pot_coin_id"],
            "collapsed_child_coin_id": ctx["collapsed_child_coin_id"],
            "change_mojos": ctx["change_mojos"],
        }
        args.state.write_text(json.dumps(state, indent=2) + "\n")
        print(json.dumps(state, indent=2))
        return

    if args.mode == "live-execute":
        state = json.loads(args.state.read_text())
        if not args.funding_sigs:
            raise SystemExit("--funding-sigs is required for live-execute")
        extra_sigs = [
            G2Element.from_bytes(bytes.fromhex(s.strip().removeprefix("0x")))
            for s in args.funding_sigs.split(",")
            if s.strip()
        ]
        syn_pk = bytes.fromhex(state["synthetic_pk"].removeprefix("0x"))
        fc_saved: list[tuple[bytes, int]] = []
        for part in state["funding_coins"].split(","):
            pid_s, amt_s = part.strip().split(":")
            fc_saved.append((bytes.fromhex(pid_s.removeprefix("0x")), int(amt_s)))

        ctx = build_pot_potato_lifecycle_bundle(
            v1_mod=v1_mod,
            v2_mod=v2_mod,
            funding_coins_spec=fc_saved,
            funding_synthetic_pk=syn_pk,
            funding_sk=None,
            base_height=state["base_height"],
            base_timestamp=state["base_timestamp"],
            priority_fee=state["priority_fee"],
        )
        known = {
            cid(fc): CoinRecord(fc, state["base_height"] - 50, 0, False, state["base_timestamp"] - 1000)
            for fc in ctx["funding_coins"]
        }
        sb, cost, _ = tn11.sign_and_validate(
            spends=ctx["spends"],
            keys=ctx["keys"],
            known_coins=known,
            height=state["base_height"],
            timestamp=state["base_timestamp"],
            confirmed_height=state["base_height"] + 1,
            extra_sigs=extra_sigs,
            skip_keys={syn_pk},
        )
        print(f"Broadcasting Pot Potato Lifecycle Bundle ({len(sb.coin_spends)} CoinSpends, cost={cost:,}) to {tn11.COINSET_API}/push_tx ...")
        push = tn11.coinset_post("push_tx", {"spend_bundle": tn11.spend_bundle_to_json_dict(sb)})
        print("push_tx response:", json.dumps(push))
        if not push.get("success") or push.get("status") != "SUCCESS":
            raise RuntimeError(f"push_tx rejected: {push}")

        pot_rec = tn11.wait_for_coin_confirmation(ctx["final_v1_pot_coin_id"], expect_spent=False, timeout_s=240)
        conf_h = int(pot_rec["confirmed_block_index"])
        print(f"POT POTATO LIFECYCLE CONFIRMED ON CHIA TESTNET11 AT BLOCK HEIGHT {conf_h:,}!")

        for r in ctx["spend_ledger"]:
            r["confirmed_block_index"] = conf_h
            r["spent_block_index"] = conf_h

        report = {
            "network": "testnet11",
            "genesis_challenge": "0x" + TESTNET11_GENESIS.hex(),
            "confirmed_block_index": conf_h,
            "tx_id": push.get("tx_id", ""),
            "total_coin_spends": len(sb.coin_spends),
            "consensus_bundle_cost": cost,
            "block_utilization_pct": round(cost / MAX_COST * 100.0, 4),
            "wallet_puzzle_hash": "0x" + ctx["wallet_ph"].hex(),
            "v1_mod_bytes": ctx["v1_mod_bytes"],
            "v2_mod_bytes": ctx["v2_mod_bytes"],
            "v1_mod_hash": ctx["v1_mod_hash"],
            "v2_mod_hash": ctx["v2_mod_hash"],
            "final_v1_pot_coin_id": ctx["final_v1_pot_coin_id"],
            "final_v2_pot_coin_id": ctx["final_v2_pot_coin_id"],
            "collapsed_child_coin_id": ctx["collapsed_child_coin_id"],
            "immediate_change_coin_id": "0x" + cid(ctx["change_coin"]).hex(),
            "immediate_change_mojos": ctx["change_mojos"],
            "priority_fee_mojos": state["priority_fee"],
            "spends": ctx["spend_ledger"],
        }
        write_dapps_live_report(report)


if __name__ == "__main__":
    main()
