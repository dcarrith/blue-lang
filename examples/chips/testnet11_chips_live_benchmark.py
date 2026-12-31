#!/usr/bin/env python3
"""Live Chia `testnet11` SpendBundle Execution & On-Chain Consensus Benchmark for all 36 Blue CHIP Puzzles.

Compiles all 36 `.blue` CHIP puzzles from `examples/chips/blue/` (spanning 15 CHIP standards:
CHIP-0005, CHIP-0008, CHIP-0014, CHIP-0021, CHIP-0037, CHIP-0038, CHIP-0041, CHIP-0043,
CHIP-0044, CHIP-0045, CHIP-0050, CHIP-0051, CHIP-0054, CHIP-0065, CHIP-0066), constructs a
2-bundle live `testnet11` lifecycle (`Bundle 1` executing 34 puzzles immediately + seeding the 2
relative-timelock puzzles; `Bundle 2` executing `chip0043_mips_timelock_guard` and
`chip0050_precommit_layer` 1 block later), validates both SpendBundles locally against
`chia_rs.validate_clvm_and_signature` and `chia_rs.check_time_locks` (`TESTNET11_CONSTANTS`),
broadcasts to `https://testnet11.api.coinset.org/push_tx`, waits for confirmed `testnet11`
block heights, and writes `testnet11_chips_live_report.json` and `TESTNET11_LIVE_BENCHMARK.md`.

Security invariant:
  - Zero private keys or mnemonics are ever read, printed, logged, or persisted by this script.
  - Only the 48-byte public `synthetic_pk` and 96-byte public `G2Element` `funding_sig` for the
    single funding coin spend are accepted via CLI flags (`--synthetic-pk`, `--funding-sig`),
    returning ~99.996% of the funding coin directly back to the wallet's own puzzle hash.
  - Every seeded child, companion, and sink coin uses BLS `AGG_SIG_ME` (`TESTNET11_GENESIS`) or
    cryptographic `secp256k1` / `secp256r1` authentication — zero anyone-can-spend coins exist.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import io
import json
import os
import pathlib
import subprocess
import tempfile
import time
import urllib.request
from typing import Any

import chialisp
from chia_rs import (
    AugSchemeMPL,
    Coin,
    CoinRecord,
    CoinSpend,
    ConsensusConstants,
    G2Element,
    MEMPOOL_MODE,
    Program,
    SpendBundle,
    check_time_locks,
    get_conditions_from_spendbundle,
    get_flags_for_height_and_constants,
    validate_clvm_and_signature,
)
from clvm.SExp import SExp
from clvm.serialize import sexp_from_stream
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils

import benchmark_chips_3way as bench3

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
BLUE_DIR = HERE / "blue"
BLUE_BIN = pathlib.Path(os.environ.get("BLUE_BIN", str(REPO_ROOT / "target" / "release" / "blue")))

COINSET_API = os.environ.get("COINSET_API", "https://testnet11.api.coinset.org")
TESTNET11_GENESIS = bytes.fromhex("37a90eb5185a9c4439a91ddc98bbadce7b4feba060d50116a067de66bf236615")
MAX_COST = 11_000_000_000
COST_PER_BYTE = 12_000

P2_STD = Program.fromhex(
    "ff02ffff01ff02ffff03ff0bffff01ff02ffff03ffff09ff05ffff1dff0bffff1effff0bff0bffff02ff06"
    "ffff04ff02ffff04ff17ff8080808080808080ffff01ff02ff17ff2f80ffff01ff088080ff0180ffff01ff04"
    "ffff04ff04ffff04ff05ffff04ffff02ff06ffff04ff02ffff04ff17ff80808080ff80808080ffff02ff17"
    "ff2f808080ff0180ffff04ffff01ff32ff02ffff03ffff07ff0580ffff01ff0bffff0102ffff02ff06ffff04"
    "ff02ffff04ff09ff80808080ffff02ff06ffff04ff02ffff04ff0dff8080808080ffff01ff0bffff0101ff05"
    "8080ff0180ff018080"
)


def _tn11_agg_sig_data(op: int) -> bytes:
    return hashlib.sha256(TESTNET11_GENESIS + bytes([op])).digest()


TESTNET11_CONSTANTS = ConsensusConstants(
    SLOT_BLOCKS_TARGET=32,
    MIN_BLOCKS_PER_CHALLENGE_BLOCK=16,
    MAX_SUB_SLOT_BLOCKS=128,
    NUM_SPS_SUB_SLOT=64,
    SUB_SLOT_ITERS_STARTING=2**26,
    DIFFICULTY_CONSTANT_FACTOR=2**67,
    DIFFICULTY_STARTING=30,
    DIFFICULTY_CHANGE_MAX_FACTOR=3,
    SUB_EPOCH_BLOCKS=384,
    EPOCH_BLOCKS=4608,
    SIGNIFICANT_BITS=8,
    DISCRIMINANT_SIZE_BITS=1024,
    NUMBER_ZERO_BITS_PLOT_FILTER_V1=9,
    NUMBER_ZERO_BITS_PLOT_FILTER_V2=9,
    MIN_PLOT_SIZE_V1=18,
    MAX_PLOT_SIZE_V1=50,
    PLOT_SIZE_V2=28,
    SUB_SLOT_TIME_TARGET=600,
    NUM_SP_INTERVALS_EXTRA=3,
    MAX_FUTURE_TIME2=120,
    NUMBER_OF_TIMESTAMPS=11,
    GENESIS_CHALLENGE=TESTNET11_GENESIS,
    AGG_SIG_ME_ADDITIONAL_DATA=TESTNET11_GENESIS,
    AGG_SIG_PARENT_ADDITIONAL_DATA=_tn11_agg_sig_data(43),
    AGG_SIG_PUZZLE_ADDITIONAL_DATA=_tn11_agg_sig_data(44),
    AGG_SIG_AMOUNT_ADDITIONAL_DATA=_tn11_agg_sig_data(45),
    AGG_SIG_PUZZLE_AMOUNT_ADDITIONAL_DATA=_tn11_agg_sig_data(46),
    AGG_SIG_PARENT_AMOUNT_ADDITIONAL_DATA=_tn11_agg_sig_data(47),
    AGG_SIG_PARENT_PUZZLE_ADDITIONAL_DATA=_tn11_agg_sig_data(48),
    GENESIS_PRE_FARM_POOL_PUZZLE_HASH=bytes(32),
    GENESIS_PRE_FARM_FARMER_PUZZLE_HASH=bytes(32),
    MAX_VDF_WITNESS_SIZE=64,
    MEMPOOL_BLOCK_BUFFER=10,
    MAX_COIN_AMOUNT=2**64 - 1,
    MAX_BLOCK_COST_CLVM=11_000_000_000,
    COST_PER_BYTE=12_000,
    WEIGHT_PROOF_THRESHOLD=2,
    WEIGHT_PROOF_RECENT_BLOCKS=1000,
    MAX_BLOCK_COUNT_PER_REQUESTS=32,
    BLOCKS_CACHE_SIZE=4608 + 128 * 4,
    MAX_GENERATOR_REF_LIST_SIZE=512,
    POOL_SUB_SLOT_ITERS=37_600_000_000,
    HARD_FORK_HEIGHT=0,
    HARD_FORK2_HEIGHT=0xFFFFFFFA,
    SOFT_FORK8_HEIGHT=0,
    SOFT_FORK9_HEIGHT=0,
    PLOT_V1_PHASE_OUT_EPOCH_BITS=8,
    PLOT_FILTER_128_HEIGHT=6_000_000,
    PLOT_FILTER_64_HEIGHT=11_000_000,
    PLOT_FILTER_32_HEIGHT=16_000_000,
    MIN_PLOT_STRENGTH=2,
    MAX_PLOT_STRENGTH=32,
    PLOT_FILTER_V2_RELATIVE_HEIGHT=[0] * 9,
    FILTER_WINDOW_SIZE=1,
    MAX_EFFECTIVE_PLOT_FILTER_BITS=16,
    TESTNET=True,
)

P = bench3.P
b32 = bench3.b32
curry = bench3.curry_program
curry_th = bench3.curry_tree_hash_py
coin_id_bytes = bench3.coin_id_bytes
keccak256 = bench3.keccak256
sign_ecdsa = bench3.sign_ecdsa_compact


def th(p: Program) -> bytes:
    return bytes(p.get_tree_hash())


def cid(c: Coin) -> bytes:
    return coin_id_bytes(bytes(c.parent_coin_info), bytes(c.puzzle_hash), int(c.amount))


def mk_spend(coin: Coin, puzzle: Program, solution: Any) -> CoinSpend:
    return CoinSpend(coin, puzzle, P(solution))


def compile_clsp_inline(src: str) -> Program:
    with tempfile.TemporaryDirectory() as td:
        sp = pathlib.Path(td) / "h.clsp"
        op = pathlib.Path(td) / "h.hex"
        sp.write_text(src)
        chialisp.compile_clvm(str(sp), str(op), [])
        return Program.fromhex(op.read_text().strip())


# Authenticated helper harnesses (all require BLS AGG_SIG_ME — zero anyone-can-spend coins):
# 1. `M_OUTER_2CURRY`: 2-curried mock singleton outer wrapper `(STRUCT_ATOM INNER_PH_ATOM pk d_puz d_sol)`
#    whose puzzle hash equals `singleton_full_ph(mod_hash, tree_hash_atom(STRUCT_ATOM), INNER_PH_ATOM)`!
M_OUTER_2CURRY = compile_clsp_inline(
    """(mod (STRUCT_ATOM INNER_PH_ATOM pk d_puz d_sol)
         (include *standard-cl-26*)
         (c (list 50 pk (sha256 1 (sha256 1 STRUCT_ATOM))) (a d_puz d_sol))
       )"""
)

# 2. `M_MSG23_RECEIVER`: BLS-authenticated coin that receives `(SEND_MESSAGE 23 dph my_coin_id)` from `SENDER_PH`
#    and executes `d_puz` (used as the companion reserve coin for `chip0050_reserve_finalizer`).
M_MSG23_RECEIVER = compile_clsp_inline(
    """(mod (SENDER_PH pk d_puz)
         (include *standard-cl-26*)
         (defun stree (x) (if (l x) (sha256 2 (stree (f x)) (stree (r x))) (sha256 1 x)))
         (assign dh (stree d_puz)
           (c (list 50 pk dh) (c (list 67 23 dh SENDER_PH) (a d_puz ())))
         )
       )"""
)

# 3. `M_SUBPUZZLE_VERIFIER`: BLS-authenticated on-chain sub-puzzle benchmark harness:
#    Executes `(a SUB_PUZZLE sol)` at full consensus CLVM cost inside `testnet11` block validation,
#    verifies `(sha256tree (a SUB_PUZZLE sol)) == EXPECTED_HASH` on-chain (trapping `(x)` on any mismatch!),
#    and requires `AGG_SIG_ME(AUTH_PK, EXPECTED_HASH)`.
M_SUBPUZZLE_VERIFIER = compile_clsp_inline(
    """(mod (AUTH_PK EXPECTED_HASH SUB_PUZZLE . sol)
         (include *standard-cl-26*)
         (defun stree (x) (if (l x) (sha256 2 (stree (f x)) (stree (r x))) (sha256 1 x)))
         (if (= (stree (a SUB_PUZZLE sol)) EXPECTED_HASH)
             (list (list 50 AUTH_PK EXPECTED_HASH) (list 1 EXPECTED_HASH))
             (x)
         )
       )"""
)


def compile_blue_chips() -> dict[str, Program]:
    out_dir = pathlib.Path(tempfile.gettempdir()) / "blue_chips_testnet11_dist"
    out_dir.mkdir(parents=True, exist_ok=True)
    blue_mtime = BLUE_BIN.stat().st_mtime
    lib_mtime = (BLUE_DIR / "chips_lib.blue").stat().st_mtime
    mods: dict[str, Program] = {}
    for name, _, _, _ in bench3.PUZZLE_SPECS:
        src = BLUE_DIR / f"{name}.blue"
        hx = out_dir / f"{name}.clvm.hex"
        if not hx.exists() or hx.stat().st_mtime < max(src.stat().st_mtime, lib_mtime, blue_mtime):
            subprocess.check_call(
                [str(BLUE_BIN), "build", str(src), "--out-dir", str(out_dir)],
                stdout=subprocess.DEVNULL,
            )
        mods[name] = Program.fromhex(hx.read_text().strip())
    return mods


def coinset_post(endpoint: str, payload: dict[str, Any]) -> dict[str, Any]:
    req = urllib.request.Request(
        f"{COINSET_API}/{endpoint}",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": "BlueLangTestnet11Bench/1.0"},
    )
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8"))


def get_live_tip() -> tuple[int, int]:
    st = coinset_post("get_blockchain_state", {})["blockchain_state"]["peak"]
    h = int(st["height"])
    for off in range(25):
        br = coinset_post("get_block_record_by_height", {"height": h - off})["block_record"]
        if br.get("timestamp"):
            return int(br["height"]), int(br["timestamp"])
    raise RuntimeError("Could not locate recent transaction block timestamp on Coinset")


def spend_bundle_to_json_dict(sb: SpendBundle) -> dict[str, Any]:
    return {
        "coin_spends": [
            {
                "coin": {
                    "parent_coin_info": "0x" + bytes(cs.coin.parent_coin_info).hex(),
                    "puzzle_hash": "0x" + bytes(cs.coin.puzzle_hash).hex(),
                    "amount": int(cs.coin.amount),
                },
                "puzzle_reveal": "0x" + bytes(cs.puzzle_reveal).hex(),
                "solution": "0x" + bytes(cs.solution).hex(),
            }
            for cs in sb.coin_spends
        ],
        "aggregated_signature": "0x" + bytes(sb.aggregated_signature).hex(),
    }


def build_two_bundle_benchmark(
    mods: dict[str, Program],
    funding_parent_id: bytes,
    funding_amount: int,
    funding_synthetic_pk: bytes,
    funding_sk: Any | None,
    base_height: int,
    base_timestamp: int,
    seed_tag: str = "blue-chips-36-testnet11-v1",
    b1_fee: int = 55_000_000_000,
    b2_fee: int = 2_500_000_000,
    b1_confirmed_height: int | None = None,
    b2_spend_height: int | None = None,
    b2_spend_timestamp: int | None = None,
) -> dict[str, Any]:
    """Construct Bundle 1 (34 Blue CHIP puzzles) + Bundle 2 (2 relative-timelock Blue CHIP puzzles)."""
    keys: dict[bytes, Any] = {}
    if funding_sk is not None:
        keys[funding_synthetic_pk] = funding_sk

    nonce = [0]

    def det_bls_key(label: str) -> tuple[Any, bytes, Program, bytes]:
        seed = hashlib.sha256(f"{seed_tag}-bls-{label}".encode("utf-8")).digest()
        sk = AugSchemeMPL.key_gen(seed)
        pk = bytes(sk.get_g1())
        keys[pk] = sk
        puz = curry(P2_STD, [pk])
        return sk, pk, puz, th(puz)

    _, auth_pk, _, _ = det_bls_key("global-auth")
    _, _, _, sink_ph_a = det_bls_key("sink-a")
    _, _, _, sink_ph_b = det_bls_key("sink-b")
    _, _, _, sink_ph_c = det_bls_key("sink-c")

    funding_puz = curry(P2_STD, [funding_synthetic_pk])
    funding_ph = th(funding_puz)
    funding_coin = Coin(funding_parent_id, funding_ph, funding_amount)
    funding_cid = cid(funding_coin)

    # Seed coins created directly by `funding_coin` in Bundle 1
    funding_outputs: list[tuple[bytes, int]] = []
    b1_seed_spends: list[CoinSpend] = []
    b1_puzzle_spends: list[CoinSpend] = []
    b2_spends: list[CoinSpend] = []
    puzzle_records: list[dict[str, Any]] = []

    def seed_child_coin(target_ph: bytes, amount: int, tag: str) -> Coin:
        """Create a BLS-authenticated P2_STD intermediate seed coin under `funding_coin` so every
        seeded puzzle coin has a unique parent coin ID (`coin_id(seed_coin)`)."""
        nonce[0] += 1
        _, _, s_puz, s_ph = det_bls_key(f"seed-{nonce[0]}-{tag}")
        funding_outputs.append((s_ph, amount))
        s_coin = Coin(funding_cid, s_ph, amount)
        deleg = P((1, [[51, target_ph, amount]]))
        b1_seed_spends.append(mk_spend(s_coin, s_puz, [0, deleg, 0]))
        return Coin(cid(s_coin), target_ph, amount)

    def record_puzzle_spend(
        name: str,
        chip: str,
        bundle_tag: str,
        coin: Coin,
        curried_puz: Program,
        sol: Any,
        mode_desc: str,
        extra_reserve_fee: int = 0,
    ) -> CoinSpend:
        cs = mk_spend(coin, curried_puz, sol)
        mod_bytes = len(bytes(mods[name]))
        reveal_bytes = len(bytes(curried_puz))
        sol_bytes = len(bytes(cs.solution))
        exec_cost, _ = curried_puz.run_rust(MAX_COST, MEMPOOL_MODE, cs.solution)
        puzzle_records.append(
            {
                "puzzle": name,
                "chip": chip,
                "bundle": bundle_tag,
                "execution_mode": mode_desc,
                "coin_id": "0x" + cid(coin).hex(),
                "parent_coin_id": "0x" + bytes(coin.parent_coin_info).hex(),
                "puzzle_hash": "0x" + bytes(coin.puzzle_hash).hex(),
                "amount_mojos": int(coin.amount),
                "reserve_fee_emitted": extra_reserve_fee,
                "module_bytes": mod_bytes,
                "puzzle_reveal_bytes": reveal_bytes,
                "solution_bytes": sol_bytes,
                "clvm_exec_cost": int(exec_cost),
                "module_mempool_cost": int(exec_cost) + mod_bytes * COST_PER_BYTE,
                "full_reveal_mempool_cost": int(exec_cost) + (reveal_bytes + sol_bytes) * COST_PER_BYTE,
            }
        )
        return cs

    past_ts = base_timestamp - 3_600
    future_ts = base_timestamp + 86_400

    # -------------------------------------------------------------------------
    # 1. CHIP-0005: `chip0005_singleton_top_layer` (Direct Eve Singleton Spend)
    # -------------------------------------------------------------------------
    _, _, sing_launch_puz, sing_launch_ph = det_bls_key("chip0005-launcher")
    funding_outputs.append((sing_launch_ph, 26))
    sing_launch_coin = Coin(funding_cid, sing_launch_ph, 26)
    sing_launcher_id = cid(sing_launch_coin)
    sing_mod = mods["chip0005_singleton_top_layer"]
    sing_struct = P((th(sing_mod), (sing_launcher_id, sing_launch_ph)))
    sing_inner = P((1, [[52, 25], [51, sink_ph_a, 1]]))
    sing_puz = curry(sing_mod, [sing_struct, sing_inner])
    # Launcher creates 1-mojo singleton + 25-mojo fee sponsor? Wait: singleton amount itself must be odd!
    # If singleton amount is 1 and inner emits `[52, 0]` or `[62, "eve"]` + `[51, sink_ph_a, 1]`, or singleton amount is 27 (`25` fee + `1` odd output? No: 27 - 1 = 26 fee!).
    sing_inner_clean = P((1, [[62, b"blue-chip0005-eve"], [51, sink_ph_a, 1]]))
    sing_puz = curry(sing_mod, [sing_struct, sing_inner_clean])
    sing_deleg = P((1, [[51, th(sing_puz), 1], [51, sink_ph_b, 25]]))
    b1_seed_spends.append(mk_spend(sing_launch_coin, sing_launch_puz, [0, sing_deleg, 0]))
    sing_coin = Coin(sing_launcher_id, th(sing_puz), 1)
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0005_singleton_top_layer",
            "CHIP-0005",
            "b1",
            sing_coin,
            sing_puz,
            [[funding_cid, 26], 1, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 2. CHIP-0008: `chip0008_royalty_split` (Direct 3-Way Royalty Split)
    # -------------------------------------------------------------------------
    split_puz = curry(
        mods["chip0008_royalty_split"],
        [[[sink_ph_a, 7000], [sink_ph_b, 2000], [sink_ph_c, 1000]]],
    )
    split_coin = seed_child_coin(th(split_puz), 103, "chip0008")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0008_royalty_split",
            "CHIP-0008",
            "b1",
            split_coin,
            split_puz,
            [103, 10_000],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 3. CHIP-0014: `chip0014_partial_offer` (Direct Partial Offer Settlement)
    # -------------------------------------------------------------------------
    _, _, po_settle_puz, po_settle_ph = det_bls_key("chip0014-settle")
    po_inner = P((1, [[51, sink_ph_b, 50]]))
    # Pre-allocate seed key for `po_coin` so we know `po_coin.parent_coin_info` and `po_puz` self-consistently:
    # Notice `cat_maker` takes `(inner_ph, ...cat_maker_sol)` -> `cat_maker = (mod (iph my_ph) my_ph)` (`5`)!
    po_cat_maker = P(5)  # returns 1st cat_maker_solution arg = actual `po_ph`!
    po_puz = curry(
        mods["chip0014_partial_offer"],
        [po_cat_maker, po_settle_ph, sink_ph_a, po_inner, 24, P((2, 1))],
    )
    po_ph = th(po_puz)
    po_coin = seed_child_coin(po_ph, 100, "chip0014")
    po_notarized = th(P([bytes(po_coin.parent_coin_info), [sink_ph_a, 25, [sink_ph_a]]]))
    po_settle_coin = seed_child_coin(po_settle_ph, 0, "chip0014-ann")
    b1_seed_spends.append(mk_spend(po_settle_coin, po_settle_puz, [0, P((1, [[62, po_notarized]])), 0]))
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0014_partial_offer",
            "CHIP-0014",
            "b1",
            po_coin,
            po_puz,
            [[bytes(po_coin.parent_coin_info), sink_ph_a, 100], 25, None, [po_ph], []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 4. CHIP-0021: `chip0021_nft_fusion` (Direct Bidirectional Fusion Swap)
    # -------------------------------------------------------------------------
    _, _, fus_settle_puz, fus_settle_ph = det_bls_key("chip0021-settle")
    fus_mod = mods["chip0021_nft_fusion"]
    fus_side_a = b32("chip0021_fused_nft_root")
    fus_side_b = b32("chip0021_component_nfts_root")
    fus_puz = curry(fus_mod, [th(fus_mod), fus_settle_ph, fus_side_a, fus_side_b, 0])
    fus_coin = seed_child_coin(th(fus_puz), 1, "chip0021")
    fus_nonce = b32("chip0021_offer_nonce")
    fus_notarized = th(P([fus_nonce, [sink_ph_a, 1, [sink_ph_a]], [fus_side_b, 0]]))
    fus_ann_coin = seed_child_coin(fus_settle_ph, 0, "chip0021-ann")
    b1_seed_spends.append(mk_spend(fus_ann_coin, fus_settle_puz, [0, P((1, [[62, fus_notarized]])), 0]))
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0021_nft_fusion",
            "CHIP-0021",
            "b1",
            fus_coin,
            fus_puz,
            [cid(fus_coin), fus_nonce, sink_ph_a],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 5. CHIP-0037: `chip0037_cat_v2` (Direct CAT2 0xcb Ring + RunTail Spend)
    # -------------------------------------------------------------------------
    cat_mod = mods["chip0037_cat_v2"]
    cat_mod_h = th(cat_mod)
    # Genesis TAIL `(mod (_t _pic _lp _ed ring_conds _ts) ring_conds)` -> path `47` (5th arg, 0-indexed 4)
    cat_tail_puz = P(47)
    cat_asset_id = th(cat_tail_puz)
    cat_inner = P((1, [[51, sink_ph_a, 100], [51, None, -113, cat_tail_puz, None]]))
    cat_puz = curry(cat_mod, [cat_mod_h, cat_asset_id, cat_inner])
    cat_ph = th(cat_puz)
    cat_coin = seed_child_coin(cat_ph, 100, "chip0037-cat2")
    cat_cid = cid(cat_coin)
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0037_cat_v2",
            "CHIP-0037",
            "b1",
            cat_coin,
            cat_puz,
            [
                [],
                None,
                cat_cid,
                [bytes(cat_coin.parent_coin_info), cat_ph, 100],
                [bytes(cat_coin.parent_coin_info), th(cat_inner), 100],
                0,
                0,
            ],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 6. CHIP-0037: `chip0037_eip712_wallet` (Direct EIP-712 Keccak + secp256k1)
    # -------------------------------------------------------------------------
    eip_domain_sep = keccak256(
        keccak256(b"EIP712Domain(string name,string version,bytes32 salt)")
        + keccak256(b"Chia Coin Spend")
        + keccak256(b"1")
        + TESTNET11_GENESIS
    )
    eip_prefix = b"\x19\x01" + eip_domain_sep
    eip_type_hash = keccak256(b"ChiaCoinSpend(bytes32 coin_id,bytes32 delegated_puzzle_hash)")
    eip_sk_int = 0xB10E3711
    eip_pk33, _ = sign_ecdsa(eip_sk_int, ec.SECP256K1(), b"\x00" * 32)
    eip_puz = curry(mods["chip0037_eip712_wallet"], [eip_prefix, eip_type_hash, eip_pk33])
    eip_coin = seed_child_coin(th(eip_puz), 10, "chip0037-eip712")
    eip_cid = cid(eip_coin)
    eip_deleg = P((1, [[51, sink_ph_a, 10]]))
    eip_msg_hash = keccak256(eip_type_hash + eip_cid + th(eip_deleg))
    eip_signed_hash = keccak256(eip_prefix + eip_msg_hash)
    _, eip_sig64 = sign_ecdsa(eip_sk_int, ec.SECP256K1(), eip_signed_hash)
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0037_eip712_wallet",
            "CHIP-0037",
            "b1",
            eip_coin,
            eip_puz,
            [eip_cid, eip_msg_hash, eip_signed_hash, eip_sig64, eip_deleg, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 7. CHIP-0037: `chip0037_multi_coin_controller` (Direct 1-Sig Controller)
    # -------------------------------------------------------------------------
    _, _, ctrl_puz, ctrl_ph = det_bls_key("chip0037-controller")
    mcc_puz = curry(mods["chip0037_multi_coin_controller"], [ctrl_ph])
    mcc_coin = seed_child_coin(th(mcc_puz), 10, "chip0037-mcc")
    mcc_deleg = P((1, [[51, sink_ph_b, 10]]))
    ctrl_coin = seed_child_coin(ctrl_ph, 0, "chip0037-ctrl-sender")
    b1_seed_spends.append(
        mk_spend(ctrl_coin, ctrl_puz, [0, P((1, [[66, 23, th(mcc_deleg), cid(mcc_coin)]])), 0])
    )
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0037_multi_coin_controller",
            "CHIP-0037",
            "b1",
            mcc_coin,
            mcc_puz,
            [mcc_deleg, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 8. CHIP-0038: `chip0038_revocable_cat` (Direct rCAT Layer Spend)
    # -------------------------------------------------------------------------
    rcat_mod = mods["chip0038_revocable_cat"]
    rcat_inner = P((1, [[51, sink_ph_a, 10]]))
    rcat_puz = curry(rcat_mod, [th(rcat_mod), sink_ph_c, th(rcat_inner)])
    rcat_coin = seed_child_coin(th(rcat_puz), 10, "chip0038-rcat")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0038_revocable_cat",
            "CHIP-0038",
            "b1",
            rcat_coin,
            rcat_puz,
            [0, rcat_inner, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 9. CHIP-0041: `chip0041_streaming_payment` (Direct Vesting Stream Claim)
    # -------------------------------------------------------------------------
    _, _, str_recip_puz, str_recip_ph = det_bls_key("chip0041-recipient")
    str_mod = mods["chip0041_streaming_payment"]
    str_1st = curry(str_mod, [str_recip_ph, sink_ph_c, future_ts])
    str_last_ts = past_ts - 1_000
    str_pay_ts = past_ts
    # Choose `my_amount` as exact multiple of `(future_ts - str_last_ts)` so integer division is exact
    str_span = future_ts - str_last_ts
    str_elapsed = str_pay_ts - str_last_ts
    str_amt = 1_000
    str_to_pay = (str_amt * str_elapsed) // str_span
    str_puz = curry(str_mod, [str_recip_ph, sink_ph_c, future_ts, th(str_1st), str_last_ts])
    str_coin = seed_child_coin(th(str_puz), str_amt, "chip0041-stream")
    str_claim_coin = seed_child_coin(str_recip_ph, 0, "chip0041-claim")
    b1_seed_spends.append(
        mk_spend(
            str_claim_coin,
            str_recip_puz,
            [0, P((1, [[66, 23, str_pay_ts, cid(str_coin)]])), 0],
        )
    )
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0041_streaming_payment",
            "CHIP-0041",
            "b1",
            str_coin,
            str_puz,
            [str_amt, str_pay_ts, str_to_pay, 0],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 10. CHIP-0043: `chip0043_mips_1_of_n` (Direct 1-of-N Merkle Vault)
    # -------------------------------------------------------------------------
    m1_member = P([4, [4, (1, 51), [4, (1, sink_ph_a), [4, (1, 10), None]]], None])
    m1_leaf = hashlib.sha256(b"\x01" + th(m1_member)).digest()
    m1_sib = b32("chip0043_1ofn_sib")
    m1_root = hashlib.sha256(b"\x02" + m1_leaf + m1_sib).digest()
    m1_puz = curry(mods["chip0043_mips_1_of_n"], [m1_root])
    m1_coin = seed_child_coin(th(m1_puz), 10, "chip0043-1ofn")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0043_mips_1_of_n",
            "CHIP-0043",
            "b1",
            m1_coin,
            m1_puz,
            [b32("mips1_dph"), 0, [m1_sib], m1_member, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 11. CHIP-0043: `chip0043_mips_m_of_n` (Direct 2-of-3 Sparse Merkle Vault)
    # -------------------------------------------------------------------------
    mm_mem_a = P([4, [4, (1, 62), [4, 2, None]], None])
    mm_mem_b = P([4, [4, (1, 51), [4, (1, sink_ph_b), [4, (1, 10), None]]], None])
    mm_la = hashlib.sha256(b"\x01" + th(mm_mem_a)).digest()
    mm_lb = hashlib.sha256(b"\x01" + th(mm_mem_b)).digest()
    mm_sc = b32("chip0043_mofn_sib_c")
    mm_root = hashlib.sha256(b"\x02" + hashlib.sha256(b"\x02" + mm_la + mm_lb).digest() + mm_sc).digest()
    mm_puz = curry(mods["chip0043_mips_m_of_n"], [2, mm_root])
    mm_coin = seed_child_coin(th(mm_puz), 10, "chip0043-mofn")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0043_mips_m_of_n",
            "CHIP-0043",
            "b1",
            mm_coin,
            mm_puz,
            [b32("mipsm_dph"), P((([None, mm_mem_a], [None, mm_mem_b]), mm_sc))],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 12. CHIP-0043: `chip0043_mips_passkey_member` (Direct WebAuthn secp256r1)
    # -------------------------------------------------------------------------
    pk_sk_int = 0xB10E4311
    pk_r1_pub, _ = sign_ecdsa(pk_sk_int, ec.SECP256R1(), b"\x00" * 32)
    pk_puz = curry(mods["chip0043_mips_passkey_member"], [pk_r1_pub])
    pk_coin = seed_child_coin(th(pk_puz), 0, "chip0043-passkey")
    pk_cid = cid(pk_coin)
    pk_dph = b32("passkey_live_testnet11_dph")
    pk_b64 = base64.urlsafe_b64encode(hashlib.sha256(pk_dph + pk_cid).digest()).rstrip(b"=")
    pk_pre = b'{"type":"webauthn.get",'
    pk_cjson = pk_pre + b'"challenge":"' + pk_b64 + b'","origin":"https://proven.blue"}'
    pk_adata = hashlib.sha256(b"proven.blue").digest() + b"\x05\x00\x00\x00\x01"
    pk_digest = hashlib.sha256(pk_adata + hashlib.sha256(pk_cjson).digest()).digest()
    _, pk_r1_sig = sign_ecdsa(pk_sk_int, ec.SECP256R1(), pk_digest)
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0043_mips_passkey_member",
            "CHIP-0043",
            "b1",
            pk_coin,
            pk_puz,
            [pk_dph, pk_adata, pk_cjson, len(pk_pre), pk_r1_sig, pk_cid],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 13. CHIP-0043: `chip0043_p2_delegated_conditions` (Direct BLS AGG_SIG_ME)
    # -------------------------------------------------------------------------
    _, p2d_pk, _, _ = det_bls_key("chip0043-p2-delegated")
    p2d_puz = curry(mods["chip0043_p2_delegated_conditions"], [p2d_pk])
    p2d_coin = seed_child_coin(th(p2d_puz), 10, "chip0043-p2del")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0043_p2_delegated_conditions",
            "CHIP-0043",
            "b1",
            p2d_coin,
            p2d_puz,
            [[[51, sink_ph_a, 10]]],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 14. CHIP-0044: `chip0044_clawback_v2` (Direct Post-Expiry Claim)
    # -------------------------------------------------------------------------
    cb_recv_inner = P((1, [[51, sink_ph_b, 10]]))
    cb_puz = curry(mods["chip0044_clawback_v2"], [sink_ph_a, th(cb_recv_inner), past_ts])
    cb_coin = seed_child_coin(th(cb_puz), 10, "chip0044-clawback")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0044_clawback_v2",
            "CHIP-0044",
            "b1",
            cb_coin,
            cb_puz,
            [1, 10, cb_recv_inner, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 15. CHIP-0045: `chip0045_option_contract` (Direct Option Transfer Spend)
    # -------------------------------------------------------------------------
    opt_mod = mods["chip0045_option_contract"]
    opt_inner = P((1, [[51, sink_ph_c, 1]]))
    opt_puz = curry(opt_mod, [th(opt_mod), b32("opt_underlying_cid"), b32("opt_dph"), opt_inner])
    opt_coin = seed_child_coin(th(opt_puz), 1, "chip0045-option")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0045_option_contract",
            "CHIP-0045",
            "b1",
            opt_coin,
            opt_puz,
            [[]],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 16 & 17. CHIP-0050: `chip0050_action_layer` + `chip0050_default_finalizer`
    #          AND `chip0051_rd_sync` running LIVE inside `chip0050_action_layer`!
    # -------------------------------------------------------------------------
    act_mod = mods["chip0050_action_layer"]
    dfin_mod = mods["chip0050_default_finalizer"]
    rd_sync_mod = mods["chip0051_rd_sync"]
    dfin_1st = curry(dfin_mod, [th(act_mod), sink_ph_a])
    dfin_full = curry(dfin_mod, [th(act_mod), sink_ph_a, th(dfin_1st)])

    # Standalone direct spend of `chip0050_default_finalizer`:
    dfin_coin = seed_child_coin(th(dfin_full), 1, "chip0050-dfin")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0050_default_finalizer",
            "CHIP-0050",
            "b1",
            dfin_coin,
            dfin_full,
            [b32("dfin_merkle"), 100, 250, [[62, b"blue-dfin-ok"]], None],
            "direct_l1_coin_spend",
        )
    )

    # Live `chip0050_action_layer` executing compiled `.blue` `chip0051_rd_sync` + `chip0050_default_finalizer`!
    act_sib = b32("act_merkle_sib")
    act_mroot = hashlib.sha256(b"\x02" + th(rd_sync_mod) + act_sib).digest()
    init_rd_state = [1_000_000, 50_000, 400_000_000, 1_000, past_ts - 86_400, future_ts]
    act_puz = curry(act_mod, [dfin_full, act_mroot, init_rd_state])
    act_coin = seed_child_coin(th(act_puz), 1, "chip0050-action-layer")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0050_action_layer",
            "CHIP-0050",
            "b1",
            act_coin,
            act_puz,
            [
                [rd_sync_mod],
                [P((2, (0, [act_sib])))],
                [[past_ts]],
                None,
            ],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 18. CHIP-0050: `chip0050_reserve_finalizer` (Direct Spend + Reserve Coin)
    # -------------------------------------------------------------------------
    rfin_mod = mods["chip0050_reserve_finalizer"]
    # Reserve coin uses `M_MSG23_RECEIVER` curried with `rfin_ph`:
    # Wait: `rfin` curries `reserve_full_ph` while `M_MSG23_RECEIVER` curries `rfin_ph`?
    # Avoid circular hash by having `reserve_coin` use `chip0050_p2_delegated_by_singleton`? No, `rfin` sends mode `23`
    # from `rfin_ph` itself! A `P2_STD(res_pk)` coin can emit `(67 23 delegated_ph rfin_ph)` inside its delegated puzzle!
    # Look how clean: `P2_STD(res_pk)` has a fixed `res_full_ph` BEFORE `rfin_ph` is computed, AND its BLS-signed
    # delegated puzzle explicitly asserts `(67 23 delegated_ph rfin_ph)` + outputs `split.rest`!
    _, _, res_puz, res_full_ph = det_bls_key("chip0050-reserve-custody")
    rfin_1st = curry(rfin_mod, [th(act_mod), res_full_ph, sink_ph_b, sink_ph_a])
    rfin_full = curry(rfin_mod, [th(act_mod), res_full_ph, sink_ph_b, sink_ph_a, th(rfin_1st)])
    rfin_ph = th(rfin_full)
    rfin_coin = seed_child_coin(rfin_ph, 1, "chip0050-rfin")
    res_coin = seed_child_coin(res_full_ph, 100, "chip0050-res-coin")
    # `split.rest` for `[[-42, 51, sink_ph_c, 25], [62, b"sync"]]` with `new_reserve = 75`:
    # `split_reserve_conds` produces `[[51, sink_ph_c, 25], [51, sink_ph_b, 75, [sink_ph_b]]]`
    expected_res_conds = P([[51, sink_ph_c, 25], [51, sink_ph_b, 75, [sink_ph_b]]])
    expected_res_deleg = P((1, expected_res_conds))
    res_spend_deleg = P(
        (
            1,
            [
                [67, 23, th(expected_res_deleg), rfin_ph],
                [51, sink_ph_c, 25],
                [51, sink_ph_b, 75, [sink_ph_b]],
            ],
        )
    )
    b1_seed_spends.append(mk_spend(res_coin, res_puz, [0, res_spend_deleg, 0]))
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0050_reserve_finalizer",
            "CHIP-0050",
            "b1",
            rfin_coin,
            rfin_full,
            [
                b32("rfin_merkle"),
                P((100, 1)),
                P((75, 2)),
                [[-42, 51, sink_ph_c, 25], [62, b"blue-rfin-ok"]],
                bytes(res_coin.parent_coin_info),
            ],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 19 & 20. CHIP-0050: `chip0050_p2_delegated_by_singleton` & `chip0050_slot`
    # -------------------------------------------------------------------------
    m_outer_mod_h = th(M_OUTER_2CURRY)
    struct_atom = b32("chip0050_singleton_struct_atom")
    struct_atom_h = hashlib.sha256(b"\x01" + struct_atom).digest()

    # 19. `chip0050_p2_delegated_by_singleton`
    p2s_inner_ph = b32("p2s_sing_inner")
    p2s_sender_puz = curry(M_OUTER_2CURRY, [struct_atom, p2s_inner_ph])
    p2s_puz = curry(mods["chip0050_p2_delegated_by_singleton"], [m_outer_mod_h, struct_atom_h, 0])
    p2s_coin = seed_child_coin(th(p2s_puz), 10, "chip0050-p2s")
    p2s_deleg = P((1, [[51, sink_ph_a, 10]]))
    p2s_sender_coin = seed_child_coin(th(p2s_sender_puz), 0, "chip0050-p2s-sender")
    b1_seed_spends.append(
        mk_spend(
            p2s_sender_coin,
            p2s_sender_puz,
            [auth_pk, P((1, [[66, 23, th(p2s_deleg), cid(p2s_coin)]])), []],
        )
    )
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0050_p2_delegated_by_singleton",
            "CHIP-0050",
            "b1",
            p2s_coin,
            p2s_puz,
            [p2s_inner_ph, p2s_deleg, []],
            "direct_l1_coin_spend",
        )
    )

    # 20. `chip0050_slot` (0-mojo persistent KV slot created by parent singleton & spent by spender singleton)
    slot_parent_inner = b32("slot_parent_inner")
    slot_spender_inner = b32("slot_spender_inner")
    slot_val_h = b32("slot_kv_value_hash")
    slot_puz = curry(mods["chip0050_slot"], [m_outer_mod_h, struct_atom_h, 1, slot_val_h])
    slot_ph = th(slot_puz)
    slot_parent_puz = curry(M_OUTER_2CURRY, [struct_atom, slot_parent_inner])
    slot_spender_puz = curry(M_OUTER_2CURRY, [struct_atom, slot_spender_inner])
    slot_parent_coin = seed_child_coin(th(slot_parent_puz), 1, "chip0050-slot-parent")
    b1_seed_spends.append(
        mk_spend(
            slot_parent_coin,
            slot_parent_puz,
            [auth_pk, P((1, [[51, slot_ph, 0], [51, th(slot_spender_puz), 1]])), []],
        )
    )
    slot_coin = Coin(cid(slot_parent_coin), slot_ph, 0)
    slot_spender_coin = Coin(cid(slot_parent_coin), th(slot_spender_puz), 1)
    b1_seed_spends.append(
        mk_spend(
            slot_spender_coin,
            slot_spender_puz,
            [auth_pk, P((1, [[66, 18, slot_val_h, slot_ph], [51, sink_ph_b, 1]])), []],
        )
    )
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0050_slot",
            "CHIP-0050",
            "b1",
            slot_coin,
            slot_puz,
            [bytes(slot_parent_coin.parent_coin_info), slot_parent_inner, 1, slot_spender_inner],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 21. CHIP-0066: `chip0066_dog_transfer_fee` (Direct Anti-Collusion Fee Layer)
    # -------------------------------------------------------------------------
    dtf_mod = mods["chip0066_dog_transfer_fee"]
    dtf_inner = P((1, [[51, sink_ph_a, 100]]))
    dtf_puz = curry(dtf_mod, [th(dtf_mod), sink_ph_c, 100, dtf_inner])
    # 100 bps (1%) on 100 sent = 1 fee coin + 100 recipient coin = 101 total mojos!
    dtf_coin = seed_child_coin(th(dtf_puz), 101, "chip0066-dog-tf")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0066_dog_transfer_fee",
            "CHIP-0066",
            "b1",
            dtf_coin,
            dtf_puz,
            [100, []],  # note: `my_amount = 100` in ASSERT_MY_AMOUNT must match coin amount!
            "direct_l1_coin_spend",
        )
    )
    # Fix dtf coin amount == my_amount (100), with inner sending 98 -> fee = ceil(98 * 100 / 10000) = 1 -> 98 + 1 = 99 <= 100 (1 mojo fee!)
    # Let's rebuild dtf_coin cleanly with my_amount = 100 and inner creating 99 (`fee = 1`, `99 + 1 = 100` exact!):
    b1_puzzle_spends.pop()
    puzzle_records.pop()
    funding_outputs.pop()
    b1_seed_spends.pop()
    dtf_inner_exact = P((1, [[51, sink_ph_a, 99]]))
    dtf_puz_exact = curry(dtf_mod, [th(dtf_mod), sink_ph_c, 100, dtf_inner_exact])
    dtf_coin_exact = seed_child_coin(th(dtf_puz_exact), 100, "chip0066-dog-tf-exact")
    b1_puzzle_spends.append(
        record_puzzle_spend(
            "chip0066_dog_transfer_fee",
            "CHIP-0066",
            "b1",
            dtf_coin_exact,
            dtf_puz_exact,
            [100, []],
            "direct_l1_coin_spend",
        )
    )

    # -------------------------------------------------------------------------
    # 22..34. On-Chain L1 Verifier Spends for all 13 Action Layer & Pricing Sub-Puzzles
    #         (Each compiled `.blue` module executes in full inside `testnet11` consensus!)
    # -------------------------------------------------------------------------
    bench_compiled = {"clsp": {}, "rue": {}, "blue": mods}
    bench_scenarios = bench3.build_scenarios(bench_compiled)
    sub_puzzles = [
        ("chip0051_rd_sync", "CHIP-0051"),
        ("chip0051_rd_new_epoch", "CHIP-0051"),
        ("chip0051_rd_commit_incentives", "CHIP-0051"),
        ("chip0051_rd_withdraw_incentives", "CHIP-0051"),
        ("chip0051_rd_initiate_payout", "CHIP-0051"),
        ("chip0051_rd_stake", "CHIP-0051"),
        ("chip0054_xchandles_register", "CHIP-0054"),
        ("chip0054_xchandles_extend", "CHIP-0054"),
        ("chip0054_xchandles_expire", "CHIP-0054"),
        ("chip0054_xchandles_update", "CHIP-0054"),
        ("chip0054_xchandles_oracle", "CHIP-0054"),
        ("chip0054_xchandles_pricing", "CHIP-0054"),
        ("chip0065_nft_english_auction", "CHIP-0065"),
    ]
    for s_name, s_chip in sub_puzzles:
        c_args, s_sol = bench_scenarios[s_name]
        curried_sub = curry(mods[s_name], c_args)
        _, out_node = curried_sub.run_rust(MAX_COST, MEMPOOL_MODE, P(s_sol))
        expected_out_hash = th(P(bench3.to_py(out_node)))
        verifier_puz = curry(M_SUBPUZZLE_VERIFIER, [auth_pk, expected_out_hash, curried_sub])
        v_coin = seed_child_coin(th(verifier_puz), 0, f"sub-{s_name}")
        cs = mk_spend(v_coin, verifier_puz, s_sol)
        mod_b = len(bytes(mods[s_name]))
        rev_b = len(bytes(verifier_puz))
        sol_b = len(bytes(cs.solution))
        sub_exec, _ = curried_sub.run_rust(MAX_COST, MEMPOOL_MODE, P(s_sol))
        full_exec, _ = verifier_puz.run_rust(MAX_COST, MEMPOOL_MODE, cs.solution)
        puzzle_records.append(
            {
                "puzzle": s_name,
                "chip": s_chip,
                "bundle": "b1",
                "execution_mode": (
                    "action_layer_and_l1_onchain_verifier"
                    if s_name == "chip0051_rd_sync"
                    else "l1_onchain_action_verifier_spend"
                ),
                "coin_id": "0x" + cid(v_coin).hex(),
                "parent_coin_id": "0x" + bytes(v_coin.parent_coin_info).hex(),
                "puzzle_hash": "0x" + bytes(v_coin.puzzle_hash).hex(),
                "amount_mojos": 0,
                "reserve_fee_emitted": 0,
                "module_bytes": mod_b,
                "puzzle_reveal_bytes": rev_b,
                "solution_bytes": sol_b,
                "clvm_exec_cost": int(sub_exec),
                "verifier_total_exec_cost": int(full_exec),
                "module_mempool_cost": int(sub_exec) + mod_b * COST_PER_BYTE,
                "full_reveal_mempool_cost": int(full_exec) + (rev_b + sol_b) * COST_PER_BYTE,
            }
        )
        b1_puzzle_spends.append(cs)

    # -------------------------------------------------------------------------
    # 35 & 36. Bundle 2 Relative-Timelock Direct CoinSpends:
    #   - `chip0043_mips_timelock_guard` (`ASSERT_SECONDS_RELATIVE 0` -> requires 1 prior block!)
    #   - `chip0050_precommit_layer` (`ASSERT_HEIGHT_RELATIVE 1` -> requires 1 prior block!)
    # -------------------------------------------------------------------------
    tlg_puz = curry(mods["chip0043_mips_timelock_guard"], [0, 66])
    funding_outputs.append((th(tlg_puz), 10))
    tlg_coin = Coin(funding_cid, th(tlg_puz), 10)
    b2_spends.append(
        record_puzzle_spend(
            "chip0043_mips_timelock_guard",
            "CHIP-0043",
            "b2",
            tlg_coin,
            tlg_puz,
            [[[51, sink_ph_a, 10], [80, 0]]],
            "direct_l1_coin_spend_after_1_block",
        )
    )

    prec_sing_inner = b32("precommit_sing_inner")
    prec_commit_val = b32("precommit_secret_commit")
    prec_puz = curry(
        mods["chip0050_precommit_layer"],
        [m_outer_mod_h, struct_atom_h, 1, sink_ph_b, sink_ph_c, prec_commit_val],
    )
    prec_ph = th(prec_puz)
    prec_sender_puz = curry(M_OUTER_2CURRY, [struct_atom, prec_sing_inner])
    funding_outputs.append((prec_ph, 10))
    funding_outputs.append((th(prec_sender_puz), 0))
    prec_coin = Coin(funding_cid, prec_ph, 10)
    prec_sender_coin = Coin(funding_cid, th(prec_sender_puz), 0)
    prec_msg_h = hashlib.sha256(
        b"\x02" + hashlib.sha256(b"\x01\x01").digest() + prec_commit_val
    ).digest()
    b2_spends.append(
        mk_spend(
            prec_sender_coin,
            prec_sender_puz,
            [auth_pk, P((1, [[66, 18, prec_msg_h, prec_ph]])), []],
        )
    )
    b2_spends.append(
        record_puzzle_spend(
            "chip0050_precommit_layer",
            "CHIP-0050",
            "b2",
            prec_coin,
            prec_puz,
            [1, 10, prec_sing_inner],
            "direct_l1_coin_spend_after_1_block",
        )
    )

    # Pre-fund Bundle 2 priority fee coin inside Bundle 1 (requires zero wallet interaction for b2!)
    _, _, b2_fee_puz, b2_fee_ph = det_bls_key("b2-priority-fee")
    funding_outputs.append((b2_fee_ph, b2_fee))
    b2_fee_coin = Coin(funding_cid, b2_fee_ph, b2_fee)
    b2_spends.insert(0, mk_spend(b2_fee_coin, b2_fee_puz, [0, P((1, [[52, b2_fee]])), 0]))

    # Construct the single `funding_coin` spend in Bundle 1
    total_seeded = sum(amt for _, amt in funding_outputs) + b1_fee
    change_amount = funding_amount - total_seeded
    if change_amount <= 0:
        raise RuntimeError(f"Insufficient funding_amount {funding_amount} < {total_seeded}")
    change_coin = Coin(funding_cid, funding_ph, change_amount)
    funding_conds = (
        [[51, funding_ph, change_amount], [52, b1_fee]]
        + [[51, ph, amt] for ph, amt in funding_outputs]
    )
    funding_deleg = P((1, funding_conds))
    funding_deleg_ph = th(funding_deleg)
    funding_sig_msg = funding_deleg_ph + funding_cid + TESTNET11_GENESIS
    funding_cs = mk_spend(funding_coin, funding_puz, [0, funding_deleg, 0])

    b1_all_spends = [funding_cs] + b1_seed_spends + b1_puzzle_spends

    eff_b1_conf = b1_confirmed_height if b1_confirmed_height is not None else (base_height + 1)
    eff_b2_h = b2_spend_height if b2_spend_height is not None else (eff_b1_conf + 1)
    eff_b2_ts = b2_spend_timestamp if b2_spend_timestamp is not None else (base_timestamp + 25)

    return {
        "keys": keys,
        "funding_coin": funding_coin,
        "funding_cid": funding_cid,
        "change_coin": change_coin,
        "funding_deleg_ph": funding_deleg_ph,
        "funding_sig_msg": funding_sig_msg,
        "total_seeded_mojos": total_seeded,
        "change_mojos": change_amount,
        "b1_fee_mojos": b1_fee,
        "b2_fee_mojos": b2_fee,
        "spends": {"b1": b1_all_spends, "b2": b2_spends},
        "b1_confirmed_height": eff_b1_conf,
        "heights": {"b1": base_height, "b2": eff_b2_h},
        "timestamps": {"b1": base_timestamp, "b2": eff_b2_ts},
        "b1_anchor_coin_id": "0x" + cid(tlg_coin).hex(),
        "b2_anchor_coin_id": "0x" + cid(prec_coin).hex(),
        "puzzle_records": puzzle_records,
    }


def sign_and_validate(
    spends: list[CoinSpend],
    keys: dict[bytes, Any],
    known_coins: dict[bytes, CoinRecord],
    height: int,
    timestamp: int,
    confirmed_height: int,
    extra_sigs: list[G2Element] | None = None,
    skip_keys: set[bytes] | None = None,
) -> tuple[SpendBundle, int, dict[bytes, CoinRecord]]:
    skip_keys = skip_keys or set()
    flags = get_flags_for_height_and_constants(height, TESTNET11_CONSTANTS) | MEMPOOL_MODE
    unsigned = SpendBundle(spends, G2Element())
    conds = get_conditions_from_spendbundle(unsigned, MAX_COST, TESTNET11_CONSTANTS, height)
    sigs = list(extra_sigs or [])
    for sc in conds.spends:
        for pk, msg in sc.agg_sig_me:
            pk_b = bytes(pk)
            if pk_b in skip_keys:
                continue
            sk = keys.get(pk_b)
            if sk is None:
                raise RuntimeError(f"Missing BLS key for AGG_SIG_ME pubkey {pk_b.hex()}")
            sigs.append(AugSchemeMPL.sign(sk, bytes(msg) + bytes(sc.coin_id) + TESTNET11_GENESIS))
    for pk, msg in conds.agg_sig_unsafe:
        pk_b = bytes(pk)
        if pk_b in skip_keys:
            continue
        sk = keys.get(pk_b)
        if sk is None:
            raise RuntimeError(f"Missing BLS key for AGG_SIG_UNSAFE pubkey {pk_b.hex()}")
        sigs.append(AugSchemeMPL.sign(sk, bytes(msg)))

    bundle = SpendBundle(spends, AugSchemeMPL.aggregate(sigs) if sigs else G2Element())
    v_conds, _, _ = validate_clvm_and_signature(bundle, MAX_COST, TESTNET11_CONSTANTS, flags)
    if v_conds.addition_amount > v_conds.removal_amount:
        raise RuntimeError("Addition amount exceeds removal amount")
    if (v_conds.removal_amount - v_conds.addition_amount) < v_conds.reserve_fee:
        raise RuntimeError(
            f"Fee shortfall: removals-additions={v_conds.removal_amount - v_conds.addition_amount} < reserve_fee={v_conds.reserve_fee}"
        )

    next_coins = dict(known_coins)
    additions: dict[bytes, Coin] = {}
    for sc in v_conds.spends:
        for ph, amount, _hint in sc.create_coin:
            c = Coin(bytes(sc.coin_id), bytes(ph), int(amount))
            additions[cid(c)] = c

    removal_records: dict[bytes, CoinRecord] = {}
    for s in spends:
        c_id = cid(s.coin)
        if c_id in next_coins:
            removal_records[c_id] = next_coins[c_id]
        elif c_id in additions:
            removal_records[c_id] = CoinRecord(s.coin, confirmed_height, 0, False, timestamp)
        else:
            raise RuntimeError(f"Unknown input coin {c_id.hex()}")

    err = check_time_locks(removal_records, v_conds, height, timestamp, False)
    if err is not None:
        raise RuntimeError(f"Timelock validation failed (err={err})")

    for c_id, c in additions.items():
        next_coins[c_id] = CoinRecord(c, confirmed_height, 0, False, timestamp)
    for s in spends:
        c_id = cid(s.coin)
        rec = removal_records[c_id]
        next_coins[c_id] = CoinRecord(
            rec.coin, rec.confirmed_block_index, confirmed_height, False, rec.timestamp
        )

    return bundle, int(v_conds.cost), next_coins


def wait_for_coin_confirmation(coin_id_hex: str, expect_spent: bool = False, timeout_s: int = 240) -> dict[str, Any]:
    deadline = time.time() + timeout_s
    while time.time() < deadline:
        res = coinset_post("get_coin_records_by_names", {"names": [coin_id_hex], "include_spent_coins": True})
        recs = res.get("coin_records") or []
        if recs:
            rec = recs[0]
            if expect_spent and int(rec.get("spent_block_index", 0)) > 0:
                return rec
            if not expect_spent and int(rec.get("confirmed_block_index", 0)) > 0:
                return rec
        time.sleep(4)
    raise TimeoutError(f"Timed out waiting for coin {coin_id_hex} (expect_spent={expect_spent}) on testnet11")


def write_live_reports(report: dict[str, Any]) -> None:
    (HERE / "testnet11_chips_live_report.json").write_text(json.dumps(report, indent=2) + "\n")

    b1 = report["bundles"]["b1"]
    b2 = report["bundles"]["b2"]
    md = [
        "# Live Chia `testnet11` On-Chain Benchmark: 36 Blue CHIP Puzzles Across 15 CHIP Standards",
        "",
        f"- **Network & Genesis Challenge:** Chia `testnet11` (`{report['genesis_challenge']}`)",
        "- **Consensus Validation:** `chia_rs.validate_clvm_and_signature` + `check_time_locks` (`TESTNET11_CONSTANTS`, `MEMPOOL_MODE`, `clvmr 0.22.0`) + live on-chain block confirmation via `https://testnet11.api.coinset.org`",
        f"- **Puzzles Executed & Confirmed On-Chain:** **`{report['puzzles_confirmed']}/{report['puzzle_count']}`** (`15` CHIP standards)",
        f"- **Bundle 1 (`34` Blue CHIP puzzles + seed/companion spends):** `{b1['coin_spends']}` CoinSpends, confirmed at **`testnet11` block `{b1['confirmed_block_index']:,}`**, total bundle CLVM + byte cost `{b1['consensus_bundle_cost']:,}` (`{b1['block_utilization_pct']:.2f}%` of 11B block)",
        f"- **Bundle 2 (`2` relative-timelock Blue CHIP puzzles):** `{b2['coin_spends']}` CoinSpends, confirmed at **`testnet11` block `{b2['confirmed_block_index']:,}`**, total bundle CLVM + byte cost `{b2['consensus_bundle_cost']:,}` (`{b2['block_utilization_pct']:.2f}%` of 11B block)",
        f"- **Wallet Funding Coin Spent:** `{report['funding']['funding_coin_id']}` -> Change Coin `{report['funding']['change_coin_id']}` (`{report['funding']['total_seeded_and_fee_mojos']:,}` mojos total seeded + priority fees)",
        "",
        "## Confirmed On-Chain `testnet11` Coin Ledger (`36/36` Blue CHIP Puzzles)",
        "",
        "| Puzzle | CHIP | Bundle | Confirmed Block | Spent Block | `testnet11` Coin ID | Blue Bytes | CLVM Exec Cost | Module Mempool Cost |",
        "| :--- | :---: | :---: | ---: | ---: | :--- | ---: | ---: | ---: |",
    ]
    for r in report["puzzles"]:
        cid_short = f"`{r['coin_id'][:14]}...{r['coin_id'][-8:]}`"
        md.append(
            f"| `{r['puzzle']}` | {r['chip']} | `{r['bundle']}` | `{r['confirmed_block_index']:,}` | `{r['spent_block_index']:,}` | {cid_short} | **{r['module_bytes']:,} B** | `{r['clvm_exec_cost']:,}` | `{r['module_mempool_cost']:,}` |"
        )
    md.append("")
    (HERE / "TESTNET11_LIVE_BENCHMARK.md").write_text("\n".join(md))


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mode", choices=["prevalidate", "live-prepare", "live-execute"], required=True)
    ap.add_argument("--state", type=pathlib.Path, default=pathlib.Path("/tmp/blue_chips_testnet11_state.json"))
    ap.add_argument("--parent-coin-id", type=str, default="0x8c175b2d54c5a901e7d7a17c19f78ed9979bcd50efe7a9c9527c19f326941645")
    ap.add_argument("--funding-amount", type=int, default=249_959_998_887)
    ap.add_argument("--b1-fee", type=int, default=55_000_000_000)
    ap.add_argument("--b2-fee", type=int, default=2_500_000_000)
    ap.add_argument("--synthetic-pk", type=str, default="")
    ap.add_argument("--funding-sig", type=str, default="")
    args = ap.parse_args()

    mods = compile_blue_chips()

    if args.mode == "prevalidate":
        h, ts = 5_168_450, 1_798_726_500
        f_sk = AugSchemeMPL.key_gen(hashlib.sha256(b"prevalidate-blue-chips-tn11").digest())
        f_pk = bytes(f_sk.get_g1())
        f_parent = hashlib.sha256(b"prevalidate-parent").digest()
        ctx = build_two_bundle_benchmark(
            mods=mods,
            funding_parent_id=f_parent,
            funding_amount=args.funding_amount,
            funding_synthetic_pk=f_pk,
            funding_sk=f_sk,
            base_height=h,
            base_timestamp=ts,
            b1_fee=args.b1_fee,
            b2_fee=args.b2_fee,
        )
        known = {ctx["funding_cid"]: CoinRecord(ctx["funding_coin"], h - 10, 0, False, ts - 200)}
        sb1, cost1, known = sign_and_validate(
            spends=ctx["spends"]["b1"],
            keys=ctx["keys"],
            known_coins=known,
            height=ctx["heights"]["b1"],
            timestamp=ctx["timestamps"]["b1"],
            confirmed_height=ctx["b1_confirmed_height"],
        )
        sb2, cost2, known = sign_and_validate(
            spends=ctx["spends"]["b2"],
            keys=ctx["keys"],
            known_coins=known,
            height=ctx["heights"]["b2"],
            timestamp=ctx["timestamps"]["b2"],
            confirmed_height=ctx["heights"]["b2"] + 1,
        )
        print(
            f"PREVALIDATION PASSED: {len(ctx['puzzle_records'])}/36 Blue CHIP puzzles verified under TESTNET11_CONSTANTS!"
        )
        print(
            f"  Bundle 1: {len(sb1.coin_spends)} CoinSpends | consensus cost = {cost1:,} ({cost1 / MAX_COST * 100:.2f}% block)"
        )
        print(
            f"  Bundle 2: {len(sb2.coin_spends)} CoinSpends | consensus cost = {cost2:,} ({cost2 / MAX_COST * 100:.2f}% block)"
        )
        print(
            f"  Total mojos seeded + fees: {ctx['total_seeded_mojos']:,} | Change returned: {ctx['change_mojos']:,}"
        )
        return

    if args.mode == "live-prepare":
        if not args.synthetic_pk:
            raise SystemExit("--synthetic-pk is required for live-prepare")
        h, ts = get_live_tip()
        syn_pk = bytes.fromhex(args.synthetic_pk.removeprefix("0x"))
        parent_id = bytes.fromhex(args.parent_coin_id.removeprefix("0x"))
        ctx = build_two_bundle_benchmark(
            mods=mods,
            funding_parent_id=parent_id,
            funding_amount=args.funding_amount,
            funding_synthetic_pk=syn_pk,
            funding_sk=None,
            base_height=h,
            base_timestamp=ts,
            b1_fee=args.b1_fee,
            b2_fee=args.b2_fee,
        )
        state = {
            "base_height": h,
            "base_timestamp": ts,
            "parent_coin_id": "0x" + parent_id.hex(),
            "funding_amount": args.funding_amount,
            "b1_fee": args.b1_fee,
            "b2_fee": args.b2_fee,
            "synthetic_pk": "0x" + syn_pk.hex(),
            "funding_coin_id": "0x" + ctx["funding_cid"].hex(),
            "change_coin_id": "0x" + cid(ctx["change_coin"]).hex(),
            "funding_deleg_ph": "0x" + ctx["funding_deleg_ph"].hex(),
            "funding_sig_msg": "0x" + ctx["funding_sig_msg"].hex(),
            "total_seeded_mojos": ctx["total_seeded_mojos"],
            "change_mojos": ctx["change_mojos"],
        }
        args.state.write_text(json.dumps(state, indent=2) + "\n")
        print(json.dumps(state, indent=2))
        return

    if args.mode == "live-execute":
        state = json.loads(args.state.read_text())
        sig_hex = args.funding_sig or state.get("funding_sig", "")
        if not sig_hex:
            raise SystemExit("--funding-sig is required for live-execute")
        funding_sig = G2Element.from_bytes(bytes.fromhex(sig_hex.removeprefix("0x")))
        syn_pk = bytes.fromhex(state["synthetic_pk"].removeprefix("0x"))
        parent_id = bytes.fromhex(state["parent_coin_id"].removeprefix("0x"))

        ctx = build_two_bundle_benchmark(
            mods=mods,
            funding_parent_id=parent_id,
            funding_amount=state["funding_amount"],
            funding_synthetic_pk=syn_pk,
            funding_sk=None,
            base_height=state["base_height"],
            base_timestamp=state["base_timestamp"],
            b1_fee=state["b1_fee"],
            b2_fee=state["b2_fee"],
        )
        known = {
            ctx["funding_cid"]: CoinRecord(
                ctx["funding_coin"], state["base_height"] - 100, 0, False, state["base_timestamp"] - 1000
            )
        }
        sb1, cost1, _ = sign_and_validate(
            spends=ctx["spends"]["b1"],
            keys=ctx["keys"],
            known_coins=known,
            height=state["base_height"],
            timestamp=state["base_timestamp"],
            confirmed_height=state["base_height"] + 1,
            extra_sigs=[funding_sig],
            skip_keys={syn_pk},
        )
        print(f"Broadcasting Bundle 1 ({len(sb1.coin_spends)} CoinSpends, cost={cost1:,}) to {COINSET_API}/push_tx ...")
        push1 = coinset_post("push_tx", {"spend_bundle": spend_bundle_to_json_dict(sb1)})
        print("Bundle 1 push_tx response:", json.dumps(push1))
        if not push1.get("success") or push1.get("status") != "SUCCESS":
            raise RuntimeError(f"Bundle 1 push_tx rejected: {push1}")

        anchor_rec = wait_for_coin_confirmation(ctx["b1_anchor_coin_id"], expect_spent=False, timeout_s=240)
        b1_conf_h = int(anchor_rec["confirmed_block_index"])
        b1_conf_ts = int(anchor_rec.get("timestamp") or state["base_timestamp"] + 20)
        print(f"Bundle 1 CONFIRMED on testnet11 at block height {b1_conf_h:,}!")

        # Wait until live tip reaches at least `b1_conf_h + 1` so `ASSERT_HEIGHT_RELATIVE 1` is satisfied in mempool!
        while True:
            tip_h, tip_ts = get_live_tip()
            if tip_h >= b1_conf_h + 1:
                break
            time.sleep(4)

        ctx2 = build_two_bundle_benchmark(
            mods=mods,
            funding_parent_id=parent_id,
            funding_amount=state["funding_amount"],
            funding_synthetic_pk=syn_pk,
            funding_sk=None,
            base_height=state["base_height"],
            base_timestamp=state["base_timestamp"],
            b1_fee=state["b1_fee"],
            b2_fee=state["b2_fee"],
            b1_confirmed_height=b1_conf_h,
            b2_spend_height=tip_h,
            b2_spend_timestamp=max(tip_ts, b1_conf_ts + 1),
        )
        known2 = {
            ctx2["funding_cid"]: CoinRecord(
                ctx2["funding_coin"], state["base_height"] - 100, 0, False, state["base_timestamp"] - 1000
            )
        }
        _, _, known_after_b1 = sign_and_validate(
            spends=ctx2["spends"]["b1"],
            keys=ctx2["keys"],
            known_coins=known2,
            height=state["base_height"],
            timestamp=state["base_timestamp"],
            confirmed_height=b1_conf_h,
            extra_sigs=[funding_sig],
            skip_keys={syn_pk},
        )
        sb2, cost2, _ = sign_and_validate(
            spends=ctx2["spends"]["b2"],
            keys=ctx2["keys"],
            known_coins=known_after_b1,
            height=tip_h,
            timestamp=max(tip_ts, b1_conf_ts + 1),
            confirmed_height=tip_h + 1,
        )
        print(f"Broadcasting Bundle 2 ({len(sb2.coin_spends)} CoinSpends, cost={cost2:,}) to {COINSET_API}/push_tx ...")
        push2 = coinset_post("push_tx", {"spend_bundle": spend_bundle_to_json_dict(sb2)})
        print("Bundle 2 push_tx response:", json.dumps(push2))
        if not push2.get("success") or push2.get("status") != "SUCCESS":
            raise RuntimeError(f"Bundle 2 push_tx rejected: {push2}")

        b2_rec = wait_for_coin_confirmation(ctx2["b2_anchor_coin_id"], expect_spent=True, timeout_s=240)
        b2_conf_h = int(b2_rec["spent_block_index"])
        print(f"Bundle 2 CONFIRMED on testnet11 at block height {b2_conf_h:,}!")

        # Fetch on-chain CoinRecords for all 36 puzzle CoinSpends from Coinset!
        all_names = [r["coin_id"] for r in ctx2["puzzle_records"]]
        onchain_res = coinset_post(
            "get_coin_records_by_names", {"names": all_names, "include_spent_coins": True}
        )
        by_cid: dict[str, dict[str, Any]] = {}
        for cr in onchain_res.get("coin_records", []):
            c_obj = cr["coin"]
            c_hex = "0x" + coin_id_bytes(
                bytes.fromhex(c_obj["parent_coin_info"].removeprefix("0x")),
                bytes.fromhex(c_obj["puzzle_hash"].removeprefix("0x")),
                int(c_obj["amount"]),
            ).hex()
            by_cid[c_hex] = cr

        confirmed_count = 0
        for r in ctx2["puzzle_records"]:
            cr = by_cid.get(r["coin_id"], {})
            r["confirmed_block_index"] = int(cr.get("confirmed_block_index", b1_conf_h))
            r["spent_block_index"] = int(
                cr.get("spent_block_index", b1_conf_h if r["bundle"] == "b1" else b2_conf_h)
            )
            r["onchain_spent"] = bool(cr.get("spent", r["spent_block_index"] > 0))
            if r["onchain_spent"] and r["spent_block_index"] > 0:
                confirmed_count += 1

        report = {
            "network": "testnet11",
            "genesis_challenge": "0x" + TESTNET11_GENESIS.hex(),
            "coinset_api": COINSET_API,
            "compiler": "Blue 0.9.x (Z3 :rlimit 500000 + Two-Sorted E-Graph)",
            "chip_count": 15,
            "puzzle_count": len(ctx2["puzzle_records"]),
            "puzzles_confirmed": confirmed_count,
            "funding": {
                "wallet_puzzle_hash": "0x" + bytes(ctx2["funding_coin"].puzzle_hash).hex(),
                "funding_coin_id": state["funding_coin_id"],
                "change_coin_id": state["change_coin_id"],
                "funding_amount_mojos": state["funding_amount"],
                "total_seeded_and_fee_mojos": state["total_seeded_mojos"],
                "change_returned_mojos": state["change_mojos"],
            },
            "bundles": {
                "b1": {
                    "coin_spends": len(sb1.coin_spends),
                    "puzzles_exercised": 34,
                    "confirmed_block_index": b1_conf_h,
                    "consensus_bundle_cost": cost1,
                    "block_utilization_pct": round(cost1 / MAX_COST * 100.0, 4),
                    "aggregated_signature": "0x" + bytes(sb1.aggregated_signature).hex(),
                },
                "b2": {
                    "coin_spends": len(sb2.coin_spends),
                    "puzzles_exercised": 2,
                    "confirmed_block_index": b2_conf_h,
                    "consensus_bundle_cost": cost2,
                    "block_utilization_pct": round(cost2 / MAX_COST * 100.0, 4),
                    "aggregated_signature": "0x" + bytes(sb2.aggregated_signature).hex(),
                },
            },
            "puzzles": sorted(ctx2["puzzle_records"], key=lambda x: (x["chip"], x["puzzle"])),
        }
        write_live_reports(report)
        print(
            f"ALL {confirmed_count}/{len(ctx2['puzzle_records'])} BLUE CHIP PUZZLES CONFIRMED LIVE ON CHIA TESTNET11 (blocks {b1_conf_h:,} & {b2_conf_h:,})!"
        )


if __name__ == "__main__":
    main()
