#!/usr/bin/env python3
"""Three-way consensus CLVM benchmark & output-parity verifier for Chia Ecosystem CHIPs:
  - CHIP-0050: Action Layer and Slots (6 puzzles)
  - CHIP-0051: Reward Distributor (6 puzzles)
  - CHIP-0054: XCHandles (6 puzzles)

Compiles all 18 puzzles from source across:
  1. Chialisp 26 (`*standard-cl-26*`, `chialisp 0.7.0`)
  2. Rue `0.13.1` (`rue build -x`)
  3. Blue `0.8.0` (`blue build` with Z3 `:rlimit 500000` + Two-Sorted E-Graph)

Executes identical curried + solution spends on Chia consensus `chia_rs.run_chia_program`
(`MEMPOOL_MODE`, `clvmr 0.22.0`), asserts 100% bit-for-bit output equivalence across all 3
compilers, and writes `BENCHMARK_CHIPS_3WAY.md` and `benchmark_chips_3way.json`.
"""
from __future__ import annotations

import hashlib
import io
import json
import os
import pathlib
import subprocess
import tempfile
import time
from typing import Any

import chialisp
from chia_rs import MEMPOOL_MODE, Program
from clvm.SExp import SExp
from clvm.serialize import sexp_from_stream

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CLSP_DIR = HERE / "chialisp"
CLSP_INC = CLSP_DIR / "include"
RUE_DIR = HERE / "rue" / "puzzles"
BLUE_DIR = HERE / "blue"

BLUE_BIN = pathlib.Path(os.environ.get("BLUE_BIN", str(REPO_ROOT / "target" / "release" / "blue")))
RUE_BIN = pathlib.Path(os.environ.get("RUE_BIN", str(pathlib.Path.home() / ".cargo" / "bin" / "rue")))

COST_PER_BYTE = 12_000
MAX_CLVM_COST = 11_000_000_000

PUZZLE_SPECS = [
    # CHIP-0050: Action Layer & Slots
    ("chip0050_action_layer", "CHIP-0050", 3, "Action Layer multi-action Merkle dispatcher"),
    ("chip0050_default_finalizer", "CHIP-0050", 3, "Default singleton state-recreation finalizer"),
    ("chip0050_reserve_finalizer", "CHIP-0050", 5, "Reserve-managing (-42) CAT/XCH finalizer"),
    ("chip0050_p2_delegated_by_singleton", "CHIP-0050", 3, "Singleton-delegated reserve/custody coin"),
    ("chip0050_slot", "CHIP-0050", 4, "0-mojo CoinSet persistent KV storage slot"),
    ("chip0050_precommit_layer", "CHIP-0050", 6, "2-phase anti-frontrunning commit-reveal coin"),
    # CHIP-0051: Reward Distributor
    ("chip0051_rd_sync", "CHIP-0051", 0, "Per-second share-weighted reward accrual sync"),
    ("chip0051_rd_new_epoch", "CHIP-0051", 5, "Epoch rollover, REWARD slot & fee_bps split"),
    ("chip0051_rd_commit_incentives", "CHIP-0051", 3, "Future-epoch sponsor commitment & slot init"),
    ("chip0051_rd_withdraw_incentives", "CHIP-0051", 3, "Pre-epoch sponsor clawback minus penalty"),
    ("chip0051_rd_initiate_payout", "CHIP-0051", 3, "Accrued reward payout with divmod refund"),
    ("chip0051_rd_stake", "CHIP-0051", 3, "Permissionless CAT/NFT staking share update"),
    # CHIP-0054: XCHandles
    ("chip0054_xchandles_register", "CHIP-0054", 2, "Doubly-linked (<s) handle uniqueness register"),
    ("chip0054_xchandles_extend", "CHIP-0054", 2, "Unexpired handle registration renewal"),
    ("chip0054_xchandles_expire", "CHIP-0054", 2, "Post-expiry Dutch auction re-registration"),
    ("chip0054_xchandles_update", "CHIP-0054", 3, "Time-locked handle owner/target update"),
    ("chip0054_xchandles_oracle", "CHIP-0054", 1, "On-chain handle slot resolution oracle"),
    ("chip0054_xchandles_pricing", "CHIP-0054", 5, "Length/digit factor + 28-day halving pricing"),
]


def b32(tag: str) -> bytes:
    return hashlib.sha256(tag.encode("utf-8")).digest()


def compile_all() -> tuple[dict[str, dict[str, Program]], dict[str, float]]:
    compiled: dict[str, dict[str, Program]] = {"clsp": {}, "rue": {}, "blue": {}}
    timings_ms: dict[str, float] = {}
    cache_dir = pathlib.Path(tempfile.gettempdir()) / "blue_chips_3way_cache_v1"
    cache_dir.mkdir(parents=True, exist_ok=True)
    blue_bin_mtime = BLUE_BIN.stat().st_mtime if BLUE_BIN.exists() else 0.0

    inc_mtime = (CLSP_INC / "chips_common.clib").stat().st_mtime
    t0 = time.perf_counter()
    for name, _, _, _ in PUZZLE_SPECS:
        src = CLSP_DIR / f"{name}.clsp"
        cached = cache_dir / f"{name}.clsp.hex"
        if not cached.exists() or cached.stat().st_mtime < max(src.stat().st_mtime, inc_mtime):
            chialisp.compile_clvm(str(src), str(cached), [str(CLSP_INC)])
        compiled["clsp"][name] = Program.fromhex(cached.read_text().strip())
    timings_ms["clsp"] = (time.perf_counter() - t0) * 1000.0

    rue_lib_mtime = (RUE_DIR / "chips_lib.rue").stat().st_mtime
    t1 = time.perf_counter()
    for name, _, _, _ in PUZZLE_SPECS:
        src = RUE_DIR / f"{name}.rue"
        cached = cache_dir / f"{name}.rue.hex"
        if not cached.exists() or cached.stat().st_mtime < max(src.stat().st_mtime, rue_lib_mtime):
            hex_out = subprocess.check_output([str(RUE_BIN), "build", "-x", str(src)], text=True).strip()
            cached.write_text(hex_out)
        compiled["rue"][name] = Program.fromhex(cached.read_text().strip())
    timings_ms["rue"] = (time.perf_counter() - t1) * 1000.0

    blue_out_dir = cache_dir / "blue_dist"
    blue_out_dir.mkdir(parents=True, exist_ok=True)
    blue_lib_mtime = (BLUE_DIR / "chips_lib.blue").stat().st_mtime
    t2 = time.perf_counter()
    for name, _, _, _ in PUZZLE_SPECS:
        src = BLUE_DIR / f"{name}.blue"
        hex_path = blue_out_dir / f"{name}.clvm.hex"
        if (
            not hex_path.exists()
            or hex_path.stat().st_mtime < max(src.stat().st_mtime, blue_lib_mtime, blue_bin_mtime)
        ):
            subprocess.check_call(
                [str(BLUE_BIN), "build", str(src), "--out-dir", str(blue_out_dir)],
                stdout=subprocess.DEVNULL,
            )
        compiled["blue"][name] = Program.fromhex(hex_path.read_text().strip())
    timings_ms["blue"] = (time.perf_counter() - t2) * 1000.0

    return compiled, timings_ms


def build_scenarios(compiled: dict[str, dict[str, Program]]) -> dict[str, tuple[list[Any], list[Any]]]:
    """Return `(curried_args, solution_args)` for every one of the 18 CHIP puzzles."""
    # Helper minimal programs used inside higher-order puzzles (`action_layer`, `p2_delegated`, `stake`, `xchandles`)
    # `(mod ((eph . st) x) (c (c (+ eph 1) (+ st x)) (list (list 51 0x11..11 x))))`
    noop_finalizer = Program.to([4, [4, (1, 51), [4, (1, b32("fin_ph")), [4, 11, (1, None)]]], 23])
    # Simple action: `(c (c (q . 1) 5) (q))` where input is `((eph . st) . (next_state))`
    simple_action = Program.to([4, [4, (1, 1), 5], (1, None)])
    simple_action_hash = bytes(simple_action.get_tree_hash())
    sib_hash = b32("merkle_sibling")
    merkle_root = hashlib.sha256(b"\x02" + simple_action_hash + sib_hash).digest()

    # Delegated puzzle returning `((51 0xaa.. 500))`: `(q . ((51 <ph> 500)))`
    delegated_cond_puz = Program.to((1, [[51, b32("delegated_dest"), 500]]))

    # Lock puzzle for `rd_stake`: env is `(eph custody_ph amount)` -> returns `(amount . ((51 custody_ph 0)))`
    lock_puz = Program.to([4, 11, [4, [4, (1, 51), [4, 5, [4, (1, 0), (1, None)]]], (1, None)]])

    # Pricing puzzle for `xchandles`: use the compiled `chip0054_xchandles_pricing` curried with standard params!
    # Wait: `pricing_ph` in `RegistryState` must equal `pricing_puzzle.get_tree_hash()`, so we pass a compact
    # deterministic pricing program `(q . (640 . 31536000))` (`(1 . (640 . 31536000))`) so all 3 languages
    # receive the exact same `pricing_puzzle` & `pricing_ph`!
    const_pricing_puz = Program.to((1, (640, 31_536_000)))
    const_pricing_ph = bytes(const_pricing_puz.get_tree_hash())
    expired_pricing_puz = Program.to((1, (12_640, 31_536_000)))
    expired_pricing_ph = bytes(expired_pricing_puz.get_tree_hash())

    dist_state = [1_000_000, 50_000, 400_000_000, 1_000, 1_700_000_000, 1_700_086_400]
    dist_state_synced = [1_000_000, 50_000, 0, 1_000, 1_700_086_400, 1_700_086_400]
    reg_state = [b32("cat_maker"), const_pricing_ph, expired_pricing_ph]

    left_key = b"\x10" * 32
    handle_bytes = b"yak"
    handle_hash = hashlib.sha256(b"\x01" + handle_bytes).digest()
    right_key = b"\xff" * 32
    assert left_key < handle_hash < right_key

    return {
        "chip0050_action_layer": (
            [noop_finalizer, merkle_root, 100],
            [
                [simple_action],
                [Program.to((2, (0, [sib_hash]))), Program.to((2, None))],
                [[250], [400]],
                None,
            ],
        ),
        "chip0050_default_finalizer": (
            [b32("action_mod"), b32("launcher_hint"), b32("self_hash")],
            [b32("merkle_root"), 100, 250, [[62, b"ok"]], None],
        ),
        "chip0050_reserve_finalizer": (
            [b32("action_mod"), b32("res_full"), b32("res_inner"), b32("hint"), b32("self_hash")],
            [
                b32("merkle_root"),
                Program.to((10_000, 1)),
                Program.to((7_500, 2)),
                [[-42, 51, b32("recipient"), 2_500], [62, b"sync"]],
                b32("reserve_parent"),
            ],
        ),
        "chip0050_p2_delegated_by_singleton": (
            [b32("sing_mod"), b32("sing_struct"), 0],
            [b32("sing_inner"), delegated_cond_puz, []],
        ),
        "chip0050_slot": (
            [b32("sing_mod"), b32("sing_struct"), 1, b32("slot_val")],
            [b32("parent_parent"), b32("parent_inner"), 1, b32("spender_inner")],
        ),
        "chip0050_precommit_layer": (
            [b32("sing_mod"), b32("sing_struct"), 32, b32("payout_ph"), b32("refund_ph"), b32("commit_val")],
            [1, 640_000, b32("sing_inner")],
        ),
        "chip0051_rd_sync": (
            [],
            [Program.to((None, dist_state)), 1_700_043_200],
        ),
        "chip0051_rd_new_epoch": (
            [b32("reward_slot_1st"), b32("fee_ph"), 500, 604_800, 1_000_000],
            [Program.to((None, dist_state_synced)), 3, 1_700_086_400, 1, 200_000],
        ),
        "chip0051_rd_commit_incentives": (
            [b32("reward_slot_1st"), b32("commit_slot_1st"), 604_800],
            [Program.to((None, dist_state)), 1, 1_700_691_200, 0, 100_000, b32("sponsor_clawback"), 50_000],
        ),
        "chip0051_rd_withdraw_incentives": (
            [b32("reward_slot_1st"), b32("commit_slot_1st"), 8_500],
            [Program.to((None, dist_state)), 2, 1_700_691_200, 0, 150_000, b32("sponsor_clawback"), 50_000],
        ),
        "chip0051_rd_initiate_payout": (
            [b32("entry_slot_1st"), 100, 1_000],
            [Program.to((None, dist_state)), 4, b32("mirror_operator"), 10_000, 25],
        ),
        "chip0051_rd_stake": (
            [b32("entry_slot_1st"), 180, lock_puz],
            [Program.to((0, dist_state)), [500], 2, b32("staker_custody"), 20_000, 1_000],
        ),
        "chip0054_xchandles_register": (
            [b32("precommit_1st"), b32("handle_slot_1st")],
            [
                Program.to((None, reg_state)),
                handle_bytes,
                1_700_000_000,
                1,
                const_pricing_puz,
                0,
                left_key,
                b"\x00" * 32,
                9_999_999_999,
                Program.to((b32("l_own"), b32("l_res"))),
                0,
                right_key,
                b"\xff" * 32,
                9_999_999_999,
                Program.to((b32("r_own"), b32("r_res"))),
                b32("new_owner_id"),
                b32("new_resolved_id"),
                b32("new_owner_ph"),
                b32("refund_ph_hash"),
                b32("precommit_secret"),
            ],
        ),
        "chip0054_xchandles_extend": (
            [b32("payout_ph"), b32("handle_slot_1st")],
            [
                Program.to((None, reg_state)),
                handle_bytes,
                1_700_000_000,
                2,
                const_pricing_puz,
                1,
                left_key,
                right_key,
                1_731_536_000,
                b32("owner_id"),
                b32("resolved_id"),
            ],
        ),
        "chip0054_xchandles_expire": (
            [b32("precommit_1st"), b32("handle_slot_1st")],
            [
                Program.to((None, reg_state)),
                handle_bytes,
                1_732_000_000,
                1,
                expired_pricing_puz,
                2,
                left_key,
                right_key,
                1_731_536_000,
                Program.to((b32("old_own"), b32("old_res"))),
                b32("new_owner_id"),
                b32("new_resolved_id"),
                b32("new_owner_ph"),
                b32("refund_ph_hash"),
                b32("expire_secret"),
            ],
        ),
        "chip0054_xchandles_update": (
            [32, b32("handle_slot_1st"), b32("update_slot_1st")],
            [
                Program.to((None, reg_state)),
                1,
                3,
                handle_hash,
                left_key,
                right_key,
                1_731_536_000,
                b32("old_own"),
                b32("old_res"),
                b32("new_own"),
                b32("new_res"),
                b32("owner_ph"),
                b32("new_owner_ph"),
                5_000_000,
            ],
        ),
        "chip0054_xchandles_oracle": (
            [b32("handle_slot_1st")],
            [
                Program.to((None, reg_state)),
                4,
                handle_hash,
                left_key,
                right_key,
                1_731_536_000,
                b32("owner_id"),
                b32("resolved_id"),
            ],
        ),
        "chip0054_xchandles_pricing": (
            [5, 31_536_000, 86_400, 100_000_000, 0],
            [1_731_708_800, 1_731_536_000, b"y4k", 2],
        ),
    }


def _to_sexp(x: Any) -> SExp:
    if isinstance(x, Program):
        return sexp_from_stream(io.BytesIO(bytes(x)), SExp.to)
    if isinstance(x, SExp):
        return x
    if isinstance(x, tuple):
        assert len(x) == 2
        return SExp.to((_to_sexp(x[0]), _to_sexp(x[1])))
    if isinstance(x, list):
        acc = SExp.null()
        for item in reversed(x):
            acc = SExp.to((_to_sexp(item), acc))
        return acc
    if x is None:
        return SExp.null()
    return SExp.to(bytes(x) if isinstance(x, (bytes, bytearray)) else x)


def P(x: Any) -> Program:
    if isinstance(x, Program):
        return x
    return Program.from_bytes(_to_sexp(x).as_bin())


def to_py(node: Any) -> Any:
    if node.pair is not None:
        return (to_py(node.pair[0]), to_py(node.pair[1]))
    return node.atom


def curry_program(mod_prog: Program, args: list[Any]) -> Program:
    if not args:
        return mod_prog
    env_bytes = b"\x01"
    for a in reversed(args):
        env_bytes = b"\xff\x04\xff\xff\x01" + bytes(P(a)) + b"\xff" + env_bytes + b"\x80"
    return Program.from_bytes(b"\xff\x02\xff\xff\x01" + bytes(P(mod_prog)) + b"\xff" + env_bytes + b"\x80")


def run_spend(mod_prog: Program, curried: list[Any], solution: list[Any]) -> tuple[int, int, bytes]:
    puzzle = curry_program(mod_prog, curried)
    puz_bytes = bytes(mod_prog)
    sol_prog = P(solution)
    exec_cost, out_node = puzzle.run_rust(MAX_CLVM_COST, MEMPOOL_MODE, sol_prog)
    out_bytes = bytes(P(to_py(out_node)))
    return len(puz_bytes), int(exec_cost), out_bytes


def pct_delta(new_val: float, ref_val: float) -> float:
    return ((new_val - ref_val) / ref_val) * 100.0


def main() -> None:
    compiled, timings_ms = compile_all()
    scenarios = build_scenarios(compiled)

    rows = []
    totals = {
        "clsp_bytes": 0,
        "rue_bytes": 0,
        "blue_bytes": 0,
        "clsp_exec": 0,
        "rue_exec": 0,
        "blue_exec": 0,
        "clsp_mempool": 0,
        "rue_mempool": 0,
        "blue_mempool": 0,
    }
    by_chip: dict[str, dict[str, int]] = {}

    for name, chip, _n_curry, desc in PUZZLE_SPECS:
        curried, sol = scenarios[name]
        try:
            c_bytes, c_exec, c_out = run_spend(compiled["clsp"][name], curried, sol)
            r_bytes, r_exec, r_out = run_spend(compiled["rue"][name], curried, sol)
            b_bytes, b_exec, b_out = run_spend(compiled["blue"][name], curried, sol)
        except Exception as exc:
            raise RuntimeError(f"Execution failed on {name}: {exc}") from exc

        if not (c_out == r_out == b_out):
            raise RuntimeError(
                f"Output mismatch on {name}:\n"
                f"  clsp={Program.from_bytes(c_out)}\n"
                f"  rue ={Program.from_bytes(r_out)}\n"
                f"  blue={Program.from_bytes(b_out)}"
            )

        c_mem = c_exec + c_bytes * COST_PER_BYTE
        r_mem = r_exec + r_bytes * COST_PER_BYTE
        b_mem = b_exec + b_bytes * COST_PER_BYTE

        totals["clsp_bytes"] += c_bytes
        totals["rue_bytes"] += r_bytes
        totals["blue_bytes"] += b_bytes
        totals["clsp_exec"] += c_exec
        totals["rue_exec"] += r_exec
        totals["blue_exec"] += b_exec
        totals["clsp_mempool"] += c_mem
        totals["rue_mempool"] += r_mem
        totals["blue_mempool"] += b_mem

        grp = by_chip.setdefault(
            chip,
            {
                "puzzles": 0,
                "clsp_bytes": 0,
                "rue_bytes": 0,
                "blue_bytes": 0,
                "clsp_mempool": 0,
                "rue_mempool": 0,
                "blue_mempool": 0,
            },
        )
        grp["puzzles"] += 1
        grp["clsp_bytes"] += c_bytes
        grp["rue_bytes"] += r_bytes
        grp["blue_bytes"] += b_bytes
        grp["clsp_mempool"] += c_mem
        grp["rue_mempool"] += r_mem
        grp["blue_mempool"] += b_mem

        rows.append(
            {
                "puzzle": name,
                "chip": chip,
                "description": desc,
                "clsp_bytes": c_bytes,
                "rue_bytes": r_bytes,
                "blue_bytes": b_bytes,
                "blue_vs_rue_bytes_pct": round(pct_delta(b_bytes, r_bytes), 2),
                "blue_vs_clsp_bytes_pct": round(pct_delta(b_bytes, c_bytes), 2),
                "clsp_exec_cost": c_exec,
                "rue_exec_cost": r_exec,
                "blue_exec_cost": b_exec,
                "clsp_mempool_cost": c_mem,
                "rue_mempool_cost": r_mem,
                "blue_mempool_cost": b_mem,
                "blue_vs_rue_mempool_pct": round(pct_delta(b_mem, r_mem), 2),
                "blue_vs_clsp_mempool_pct": round(pct_delta(b_mem, c_mem), 2),
                "output_parity_verified": True,
            }
        )

    blue_wins_bytes_vs_rue = sum(1 for r in rows if r["blue_bytes"] <= r["rue_bytes"])
    blue_strict_smaller_vs_rue = sum(1 for r in rows if r["blue_bytes"] < r["rue_bytes"])
    blue_wins_bytes_vs_clsp = sum(1 for r in rows if r["blue_bytes"] < r["clsp_bytes"])
    blue_wins_mempool_vs_clsp = sum(1 for r in rows if r["blue_mempool_cost"] < r["clsp_mempool_cost"])
    blue_wins_mempool_vs_rue = sum(1 for r in rows if r["blue_mempool_cost"] <= r["rue_mempool_cost"])

    summary = {
        "suite": "Chia Ecosystem CHIPs (CHIP-0050 Action Layer & Slots, CHIP-0051 Reward Distributor, CHIP-0054 XCHandles)",
        "compilers": {
            "chialisp": "chialisp 0.7.0 (*standard-cl-26*)",
            "rue": "rue 0.13.1",
            "blue": "Blue 0.8.0 (Z3 :rlimit 500000 + Two-Sorted E-Graph)",
        },
        "vm": "chia_rs run_chia_program (MEMPOOL_MODE, clvmr 0.22.0)",
        "puzzle_count": len(rows),
        "totals": {
            **totals,
            "blue_vs_rue_bytes_pct": round(pct_delta(totals["blue_bytes"], totals["rue_bytes"]), 2),
            "blue_vs_clsp_bytes_pct": round(pct_delta(totals["blue_bytes"], totals["clsp_bytes"]), 2),
            "blue_vs_rue_mempool_pct": round(pct_delta(totals["blue_mempool"], totals["rue_mempool"]), 2),
            "blue_vs_clsp_mempool_pct": round(pct_delta(totals["blue_mempool"], totals["clsp_mempool"]), 2),
            "blue_smaller_or_equal_rue": f"{blue_wins_bytes_vs_rue}/{len(rows)}",
            "blue_strictly_smaller_rue": f"{blue_strict_smaller_vs_rue}/{len(rows)}",
            "blue_strictly_smaller_clsp": f"{blue_wins_bytes_vs_clsp}/{len(rows)}",
            "blue_lower_mempool_clsp": f"{blue_wins_mempool_vs_clsp}/{len(rows)}",
            "blue_lower_or_equal_mempool_rue": f"{blue_wins_mempool_vs_rue}/{len(rows)}",
        },
        "compile_timings_ms": {k: round(v, 2) for k, v in timings_ms.items()},
        "by_chip": {
            chip: {
                **g,
                "blue_vs_rue_bytes_pct": round(pct_delta(g["blue_bytes"], g["rue_bytes"]), 2),
                "blue_vs_clsp_bytes_pct": round(pct_delta(g["blue_bytes"], g["clsp_bytes"]), 2),
                "blue_vs_rue_mempool_pct": round(pct_delta(g["blue_mempool"], g["rue_mempool"]), 2),
                "blue_vs_clsp_mempool_pct": round(pct_delta(g["blue_mempool"], g["clsp_mempool"]), 2),
            }
            for chip, g in by_chip.items()
        },
        "puzzles": rows,
    }

    (HERE / "benchmark_chips_3way.json").write_text(json.dumps(summary, indent=2) + "\n")

    md = [
        "# 3-Way Consensus CLVM Benchmark: CHIP-0050, CHIP-0051 & CHIP-0054",
        "",
        "- **VM & Consensus Flags:** `chia_rs.run_chia_program` (`MEMPOOL_MODE`, `clvmr 0.22.0`, `12,000` cost/byte)",
        "- **Compilers:** Chialisp 26 (`chialisp 0.7.0`, `*standard-cl-26*`) vs. Rue `0.13.1` vs. **Blue `0.8.0`** (`Z3 :rlimit 500000` + Two-Sorted E-Graph)",
        "- **Condition & Output Equivalence:** `18/18` bit-for-bit identical CLVM spend outputs verified across all 3 compilers",
        "",
        "## Suite Summary by CHIP",
        "",
        "| CHIP Standard | Puzzles | Chialisp 26 | Rue 0.13.1 | Blue 0.8.0 | Blue vs. Rue | Blue vs. Chialisp 26 | Blue Mempool Delta vs. CL26 |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    chip_titles = {
        "CHIP-0050": "CHIP-0050 (Action Layer & Slots)",
        "CHIP-0051": "CHIP-0051 (Reward Distributor)",
        "CHIP-0054": "CHIP-0054 (XCHandles)",
    }
    for chip in ["CHIP-0050", "CHIP-0051", "CHIP-0054"]:
        g = summary["by_chip"][chip]
        md.append(
            f"| **{chip_titles[chip]}** | {g['puzzles']} | {g['clsp_bytes']:,} B | {g['rue_bytes']:,} B | **{g['blue_bytes']:,} B** | `{g['blue_vs_rue_bytes_pct']:+.2f}%` | `{g['blue_vs_clsp_bytes_pct']:+.2f}%` | `{g['blue_vs_clsp_mempool_pct']:+.2f}%` |"
        )
    t = summary["totals"]
    md.append(
        f"| **Total (All 18 CHIP Puzzles)** | **18** | **{t['clsp_bytes']:,} B** | **{t['rue_bytes']:,} B** | **{t['blue_bytes']:,} B** | **`{t['blue_vs_rue_bytes_pct']:+.2f}%`** | **`{t['blue_vs_clsp_bytes_pct']:+.2f}%`** | **`{t['blue_vs_clsp_mempool_pct']:+.2f}%`** |"
    )
    md.extend(
        [
            "",
            "## Per-Puzzle Bytecode & Consensus Mempool Cost Ledger (`Exec + 12,000 * Bytes`)",
            "",
            "| Puzzle | CHIP | Chialisp 26 | Rue 0.13.1 | Blue 0.8.0 | Size vs. Rue | Size vs. CL26 | Blue Mempool Cost | Mempool vs. Rue | Mempool vs. CL26 |",
            "| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    for r in rows:
        md.append(
            f"| `{r['puzzle']}` | {r['chip']} | {r['clsp_bytes']:,} B | {r['rue_bytes']:,} B | **{r['blue_bytes']:,} B** | `{r['blue_vs_rue_bytes_pct']:+.2f}%` | `{r['blue_vs_clsp_bytes_pct']:+.2f}%` | `{r['blue_mempool_cost']:,}` | `{r['blue_vs_rue_mempool_pct']:+.2f}%` | `{r['blue_vs_clsp_mempool_pct']:+.2f}%` |"
        )
    md.append("")
    (HERE / "BENCHMARK_CHIPS_3WAY.md").write_text("\n".join(md))

    print("\n".join(md))


if __name__ == "__main__":
    main()
