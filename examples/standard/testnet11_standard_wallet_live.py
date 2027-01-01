#!/usr/bin/env python3
"""Live Chia testnet11 spend of the Blue standard wallet puzzle next to the official one.

Exercises both spend paths of `p2_delegated_puzzle_or_hidden_puzzle` for the Blue port
(`p2_delegated_puzzle_or_hidden_puzzle.blue`) and the official Chialisp puzzle
(`p2_delegated_puzzle_or_hidden_puzzle.clsp.hex`), all under one synthetic key, in a single
SpendBundle confirmed on testnet11:

  1. Funding coin F (Blue port, delegated spend, BLS-signed by the synthetic key) creates:
       - coin B  (Blue port)      -> spent via hidden-puzzle reveal (no signature)
       - coin O1 (official)       -> spent via delegated spend (BLS-signed)
       - coin O2 (official)       -> spent via hidden-puzzle reveal (no signature)
       - change back to the wallet
  2. The hidden puzzle only refunds the spent coin's own amount to the wallet
     (CREATE_COIN wallet_ph amount + ASSERT_MY_AMOUNT amount), so revealing it is safe.

Every output returns to the wallet's own puzzle hash. The original secret key is random, kept
only in the local state file (outside the repository), and never printed.

Modes:
  prevalidate  build and validate everything offline against a simulated funding coin
  prepare      create the state file and print the Blue-port address to fund
  execute      find the funding coin, validate with chia_rs, broadcast, wait for confirmation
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
import time
from typing import Any

from chia_rs import MEMPOOL_MODE, AugSchemeMPL, Coin, CoinRecord, CoinSpend, PrivateKey, Program, run_chia_program

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / "chips"))
import testnet11_chips_live_benchmark as tn11  # noqa: E402

BLUE_BIN = pathlib.Path(os.environ.get("BLUE_BIN", str(REPO_ROOT / "target" / "release" / "blue")))
OFFICIAL = Program.fromhex((HERE / "p2_delegated_puzzle_or_hidden_puzzle.clsp.hex").read_text().strip())
GROUP_ORDER = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001

FUNDING_AMOUNT = 10_000_000_000  # 0.01 tXCH
AMT_B, AMT_O1, AMT_O2 = 3_000_000_001, 3_000_000_003, 3_000_000_005
FEE = 100_000_000


def compile_blue_port() -> Program:
    with tempfile.TemporaryDirectory() as td:
        subprocess.run(
            [str(BLUE_BIN), "build", str(HERE / "p2_delegated_puzzle_or_hidden_puzzle.blue"), "--out-dir", td],
            check=True,
            capture_output=True,
            cwd=td,
        )
        return Program.fromhex(
            pathlib.Path(td, "p2_delegated_puzzle_or_hidden_puzzle.clvm.hex").read_text().strip()
        )


def refund_hidden_puzzle(wallet_ph: bytes) -> Program:
    """(c (c (q . 51) (c (q . WALLET_PH) (c 2 ()))) (c (c (q . 73) (c 2 ())) ()))"""
    q = lambda v: (1, v)  # noqa: E731
    create = [4, q(51), [4, q(wallet_ph), [4, 2, []]]]
    assert_amount = [4, q(73), [4, 2, []]]
    return tn11.P([4, create, [4, assert_amount, []]])


def signed_int(b: bytes) -> int:
    return int.from_bytes(b, "big", signed=True)


def synthetic_keys(sk0: PrivateKey, hidden: Program) -> tuple[bytes, PrivateKey]:
    pk0 = bytes(sk0.get_g1())
    offset = signed_int(hashlib.sha256(pk0 + tn11.th(hidden)).digest()) % GROUP_ORDER
    syn_int = (int.from_bytes(bytes(sk0), "big") + offset) % GROUP_ORDER
    syn_sk = PrivateKey.from_bytes(syn_int.to_bytes(32, "big"))
    return bytes(syn_sk.get_g1()), syn_sk


def bech32m_decode_ph(addr: str) -> bytes:
    charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    data = [charset.index(c) for c in addr[addr.rindex("1") + 1 :]][:-6]
    acc, bits, out = 0, 0, []
    for v in data:
        acc = (acc << 5) | v
        bits += 5
        while bits >= 8:
            bits -= 8
            out.append((acc >> bits) & 0xFF)
    assert len(out) == 32, "expected a 32-byte puzzle hash"
    return bytes(out)


def bech32m_encode_ph(hrp: str, ph: bytes) -> str:
    charset = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
    gens = [0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3]

    def polymod(values: list[int]) -> int:
        chk = 1
        for v in values:
            top = chk >> 25
            chk = ((chk & 0x1FFFFFF) << 5) ^ v
            for i in range(5):
                chk ^= gens[i] if ((top >> i) & 1) else 0
        return chk

    acc, bits, data = 0, 0, []
    for b in ph:
        acc = (acc << 8) | b
        bits += 8
        while bits >= 5:
            bits -= 5
            data.append((acc >> bits) & 31)
    if bits:
        data.append((acc << (5 - bits)) & 31)
    hrp_exp = [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]
    pm = polymod(hrp_exp + data + [0] * 6) ^ 0x2BC830A3
    checksum = [(pm >> 5 * (5 - i)) & 31 for i in range(6)]
    return hrp + "1" + "".join(charset[d] for d in data + checksum)


def build(state: dict[str, Any], funding: Coin) -> dict[str, Any]:
    sk0 = PrivateKey.from_bytes(bytes.fromhex(state["original_sk_hex"]))
    wallet_ph = bytes.fromhex(state["wallet_ph"])
    hidden = refund_hidden_puzzle(wallet_ph)
    syn_pk, syn_sk = synthetic_keys(sk0, hidden)
    pk0 = bytes(sk0.get_g1())

    blue_mod = compile_blue_port()
    blue_puz = tn11.curry(blue_mod, [syn_pk])
    off_puz = tn11.curry(OFFICIAL, [syn_pk])
    blue_ph, off_ph = tn11.th(blue_puz), tn11.th(off_puz)
    assert bytes(funding.puzzle_hash) == blue_ph, "funding coin is not at the Blue-port puzzle hash"

    change = int(funding.amount) - AMT_B - AMT_O1 - AMT_O2 - FEE
    assert change >= 0
    f_conds = [
        [51, blue_ph, AMT_B],
        [51, off_ph, AMT_O1],
        [51, off_ph, AMT_O2],
        [51, wallet_ph, change],
        [52, FEE],
    ]
    f_deleg = tn11.P((1, tn11.P(f_conds)))
    f_id = tn11.cid(funding)
    coin_b = Coin(f_id, blue_ph, AMT_B)
    coin_o1 = Coin(f_id, off_ph, AMT_O1)
    coin_o2 = Coin(f_id, off_ph, AMT_O2)
    o1_deleg = tn11.P((1, tn11.P([[51, wallet_ph, AMT_O1]])))

    spends = [
        tn11.mk_spend(funding, blue_puz, [[], f_deleg, []]),  # Blue: delegated (signed)
        tn11.mk_spend(coin_b, blue_puz, [pk0, hidden, [AMT_B]]),  # Blue: hidden reveal
        tn11.mk_spend(coin_o1, off_puz, [[], o1_deleg, []]),  # Official: delegated (signed)
        tn11.mk_spend(coin_o2, off_puz, [pk0, hidden, [AMT_O2]]),  # Official: hidden reveal
    ]
    return {
        "spends": spends,
        "keys": {syn_pk: syn_sk},
        "syn_pk": syn_pk,
        "blue_ph": blue_ph,
        "off_ph": off_ph,
        "blue_mod": blue_mod,
        "coins": {"F": funding, "B": coin_b, "O1": coin_o1, "O2": coin_o2},
    }


def spend_costs(spends: list[CoinSpend]) -> list[dict[str, Any]]:
    out = []
    for s in spends:
        cost, _ = run_chia_program(bytes(s.puzzle_reveal), bytes(s.solution), tn11.MAX_COST, MEMPOOL_MODE)
        reveal = len(bytes(s.puzzle_reveal))
        sol = len(bytes(s.solution))
        out.append(
            {
                "coin_id": "0x" + tn11.cid(s.coin).hex(),
                "puzzle_reveal_bytes": reveal,
                "solution_bytes": sol,
                "clvm_exec_cost": int(cost),
                "byte_cost": (reveal + sol) * tn11.COST_PER_BYTE,
            }
        )
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mode", choices=["prevalidate", "prepare", "execute"], required=True)
    ap.add_argument("--state", type=pathlib.Path, default=pathlib.Path("/tmp/blue_standard_wallet_tn11_state.json"))
    ap.add_argument("--wallet-address", type=str, default="")
    args = ap.parse_args()

    if args.mode in ("prevalidate", "prepare"):
        if not args.wallet_address:
            raise SystemExit("--wallet-address txch1... is required")
        state = {
            "original_sk_hex": bytes(AugSchemeMPL.key_gen(os.urandom(32))).hex(),
            "wallet_ph": bech32m_decode_ph(args.wallet_address).hex(),
            "wallet_address": args.wallet_address,
        }
        sk0 = PrivateKey.from_bytes(bytes.fromhex(state["original_sk_hex"]))
        hidden = refund_hidden_puzzle(bytes.fromhex(state["wallet_ph"]))
        syn_pk, _ = synthetic_keys(sk0, hidden)
        blue_ph = tn11.th(tn11.curry(compile_blue_port(), [syn_pk]))
        if args.mode == "prepare":
            args.state.write_text(json.dumps(state))
            os.chmod(args.state, 0o600)
            print(json.dumps({"fund_address": bech32m_encode_ph("txch", blue_ph), "amount_mojos": FUNDING_AMOUNT}))
            return
        tip_h, tip_ts = tn11.get_live_tip()
        funding = Coin(hashlib.sha256(b"prevalidate").digest(), blue_ph, FUNDING_AMOUNT)
        ctx = build(state, funding)
        known = {tn11.cid(funding): CoinRecord(funding, tip_h - 10, 0, False, tip_ts - 200)}
        _, cost, _ = tn11.sign_and_validate(ctx["spends"], ctx["keys"], known, tip_h, tip_ts, tip_h)
        print(json.dumps({"prevalidated": True, "bundle_cost": cost, "spends": spend_costs(ctx["spends"])}, indent=2))
        return

    state = json.loads(args.state.read_text())
    sk0 = PrivateKey.from_bytes(bytes.fromhex(state["original_sk_hex"]))
    hidden = refund_hidden_puzzle(bytes.fromhex(state["wallet_ph"]))
    syn_pk, _ = synthetic_keys(sk0, hidden)
    blue_ph = tn11.th(tn11.curry(compile_blue_port(), [syn_pk]))
    recs = tn11.coinset_post(
        "get_coin_records_by_puzzle_hash", {"puzzle_hash": "0x" + blue_ph.hex(), "include_spent_coins": False}
    ).get("coin_records") or []
    recs = [r for r in recs if int(r["coin"]["amount"]) == FUNDING_AMOUNT and int(r.get("confirmed_block_index", 0)) > 0]
    if not recs:
        raise SystemExit("funding coin not confirmed yet at " + bech32m_encode_ph("txch", blue_ph))
    rec = recs[0]
    funding = Coin(
        bytes.fromhex(rec["coin"]["parent_coin_info"][2:]),
        bytes.fromhex(rec["coin"]["puzzle_hash"][2:]),
        int(rec["coin"]["amount"]),
    )
    ctx = build(state, funding)
    tip_h, tip_ts = tn11.get_live_tip()
    known = {tn11.cid(funding): CoinRecord(funding, int(rec["confirmed_block_index"]), 0, False, int(rec.get("timestamp", tip_ts - 60)))}
    bundle, cost, _ = tn11.sign_and_validate(ctx["spends"], ctx["keys"], known, tip_h, tip_ts, tip_h)
    print(f"Broadcasting {len(bundle.coin_spends)} CoinSpends (cost {cost:,}) to {tn11.COINSET_API}/push_tx ...")
    push = tn11.coinset_post("push_tx", {"spend_bundle": tn11.spend_bundle_to_json_dict(bundle)})
    print("push_tx:", json.dumps(push))
    if not push.get("success"):
        raise SystemExit(f"push_tx rejected: {push}")
    spent = tn11.wait_for_coin_confirmation("0x" + tn11.cid(ctx["coins"]["O2"]).hex(), expect_spent=True, timeout_s=600)
    block = int(spent["spent_block_index"])
    labels = ["blue_delegated", "blue_hidden_reveal", "official_delegated", "official_hidden_reveal"]
    costs = spend_costs(ctx["spends"])
    report = {
        "network": "testnet11",
        "confirmed_block_index": block,
        "bundle_cost": cost,
        "blue_compiler": subprocess.run([str(BLUE_BIN), "--version"], capture_output=True, text=True).stdout.strip(),
        "blue_mod_bytes": len(bytes(ctx["blue_mod"])),
        "official_mod_bytes": len(bytes(OFFICIAL)),
        "blue_mod_hash": "0x" + tn11.th(ctx["blue_mod"]).hex(),
        "official_mod_hash": "0x" + tn11.th(OFFICIAL).hex(),
        "spends": [dict(label=l, **c) for l, c in zip(labels, costs)],
    }
    (HERE / "testnet11_standard_wallet_live_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
