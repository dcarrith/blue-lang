#!/usr/bin/env python3
"""Three-way consensus CLVM benchmark & output-parity verifier across 36 Chia Ecosystem CHIP puzzles
spanning 15 CHIP standards:
  - CHIP-0005: Singleton Top Layer v1.1 (1 puzzle)
  - CHIP-0008: Royalty & Treasury Splitter (1 puzzle)
  - CHIP-0014: Pro-Rata Partial & Expiring Offer (1 puzzle)
  - CHIP-0021: Bidirectional NFT1 Fusion & Defusion Swap (1 puzzle)
  - CHIP-0037: CAT2 Asset Ring, EIP-712 Ethereum Wallet & Multi-Coin 1-Sig Controller (3 puzzles)
  - CHIP-0038: Revocable CATs / rCAT Hidden-Puzzle Layer (1 puzzle)
  - CHIP-0041: Linear Time-Vesting Streaming Payment (1 puzzle)
  - CHIP-0043: Meta Inner Puzzle Spec / MIPS Vaults & Passkey Multisig (5 puzzles)
  - CHIP-0044: Finite-Window Clawback Standard v2 (1 puzzle)
  - CHIP-0045: American Put & Call Option Contracts (1 puzzle)
  - CHIP-0050: Action Layer and Slots (6 puzzles)
  - CHIP-0051: Reward Distributor (6 puzzles)
  - CHIP-0054: XCHandles Decentralized Naming (6 puzzles)
  - CHIP-0065: Anti-Sniping English Auctions for NFTs (1 puzzle)
  - CHIP-0066: DOG Token Anti-Collusion Transfer-Fee Layer (1 puzzle)

Compiles all 36 puzzles from source across:
  1. Chialisp 26 (`*standard-cl-26*`, `chialisp 0.7.0`)
  2. Rue `0.13.1` (`rue build -x`)
  3. Blue `0.9.x` (`blue build` with Z3 `:rlimit 500000` + Two-Sorted E-Graph)

Executes identical curried + solution spends on Chia consensus `chia_rs.run_chia_program`
(`MEMPOOL_MODE`, `clvmr 0.22.0`), asserts 100% bit-for-bit output equivalence across all 3
compilers, and writes `BENCHMARK_CHIPS_3WAY.md` and `benchmark_chips_3way.json`.
"""
from __future__ import annotations

import base64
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
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec, utils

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
    # CHIP-0005: Singleton v1.1
    ("chip0005_singleton_top_layer", "CHIP-0005", 2, "Singleton Top Layer v1.1 odd-output lineage & -113 melt"),
    # CHIP-0008: Splitter Puzzle
    ("chip0008_royalty_split", "CHIP-0008", 1, "Proportional NFT royalty & treasury splitter with dust preservation"),
    # CHIP-0014: Partial & Expiring Offer
    ("chip0014_partial_offer", "CHIP-0014", 6, "Pro-rata partial offer settlement & residual balance recreation"),
    # CHIP-0021: NFT1 Fusion
    ("chip0021_nft_fusion", "CHIP-0021", 5, "Bidirectional atomic NFT1 fusion & defusion swap singleton"),
    # CHIP-0037: CAT2 Ring & EIP-712 / 1-Sig Wallet
    ("chip0037_cat_v2", "CHIP-0037", 3, "CAT2 0xcb asset ring conservation & RunTail (-113) layer"),
    ("chip0037_eip712_wallet", "CHIP-0037", 3, "EIP-712 Ethereum typed-data Keccak-256 + secp256k1 wallet"),
    ("chip0037_multi_coin_controller", "CHIP-0037", 1, "Multi-coin 1-signature controller ReceiveMessage delegator"),
    # CHIP-0038: Revocable CATs (rCAT)
    ("chip0038_revocable_cat", "CHIP-0038", 3, "Revocable CAT (rCAT) issuer hidden-puzzle revocation layer"),
    # CHIP-0041: Streaming Payments
    ("chip0041_streaming_payment", "CHIP-0041", 5, "Linear time-vesting XCH/CAT stream with sender clawback"),
    # CHIP-0043: Meta Inner Puzzle Spec (MIPS Vaults)
    ("chip0043_mips_1_of_n", "CHIP-0043", 1, "MIPS 1-of-N binary Merkle custody vault"),
    ("chip0043_mips_m_of_n", "CHIP-0043", 2, "MIPS M-of-N sparse Merkle multisig vault"),
    ("chip0043_mips_passkey_member", "CHIP-0043", 1, "WebAuthn hardware Passkey secp256r1 + Base64URL member"),
    ("chip0043_mips_timelock_guard", "CHIP-0043", 2, "MIPS relative timelock & forbidden condition-opcode firewall"),
    ("chip0043_p2_delegated_conditions", "CHIP-0043", 1, "BLS12-381 AGG_SIG_ME delegated condition list signer"),
    # CHIP-0044: Clawback Standard v2
    ("chip0044_clawback_v2", "CHIP-0044", 3, "Finite-window clawback v2 with push-through escape hatch"),
    # CHIP-0045: Option Contracts
    ("chip0045_option_contract", "CHIP-0045", 4, "American put/call option singleton melt <-> exercise contract"),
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
    # CHIP-0065: English Auctions for NFTs
    ("chip0065_nft_english_auction", "CHIP-0065", 7, "Anti-sniping grace-period NFT English auction bid & verifier"),
    # CHIP-0066: DOG Token Standard
    ("chip0066_dog_transfer_fee", "CHIP-0066", 4, "Anti-collusion holder-change-exempt token transfer-fee layer"),
]

CHIP_TITLES = {
    "CHIP-0005": "CHIP-0005 (Singleton v1.1)",
    "CHIP-0008": "CHIP-0008 (Royalty Splitter)",
    "CHIP-0014": "CHIP-0014 (Partial Offers)",
    "CHIP-0021": "CHIP-0021 (NFT1 Fusion)",
    "CHIP-0037": "CHIP-0037 (CAT2 & EIP-712 Wallet)",
    "CHIP-0038": "CHIP-0038 (Revocable CATs / rCAT)",
    "CHIP-0041": "CHIP-0041 (Streaming Payments)",
    "CHIP-0043": "CHIP-0043 (MIPS Multisig & Passkeys)",
    "CHIP-0044": "CHIP-0044 (Clawback Standard v2)",
    "CHIP-0045": "CHIP-0045 (Option Contracts)",
    "CHIP-0050": "CHIP-0050 (Action Layer & Slots)",
    "CHIP-0051": "CHIP-0051 (Reward Distributor)",
    "CHIP-0054": "CHIP-0054 (XCHandles)",
    "CHIP-0065": "CHIP-0065 (NFT English Auctions)",
    "CHIP-0066": "CHIP-0066 (DOG Token Standard)",
}


def b32(tag: str) -> bytes:
    return hashlib.sha256(tag.encode("utf-8")).digest()


def clvm_int_bytes(v: int) -> bytes:
    if v == 0:
        return b""
    length = (v.bit_length() + 8) // 8
    raw = v.to_bytes(length, "big", signed=True)
    while len(raw) > 1 and (
        (raw[0] == 0x00 and (raw[1] & 0x80) == 0)
        or (raw[0] == 0xFF and (raw[1] & 0x80) != 0)
    ):
        raw = raw[1:]
    return raw


def coin_id_bytes(parent: bytes, ph: bytes, amount: int) -> bytes:
    return hashlib.sha256(parent + ph + clvm_int_bytes(amount)).digest()


def keccak256(data: bytes) -> bytes:
    """Pure-Python FIPS-202 / Original Keccak-256 (0x01 domain pad, rate 136 B)."""
    rc = [
        0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
        0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
        0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
        0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
        0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
        0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
    ]
    rot = [
        [0, 36, 3, 41, 18],
        [1, 44, 10, 45, 2],
        [62, 6, 43, 15, 61],
        [28, 55, 25, 21, 56],
        [27, 20, 39, 8, 14],
    ]
    mask = (1 << 64) - 1
    rol = lambda x, n: ((x << n) | (x >> (64 - n))) & mask
    state = [[0] * 5 for _ in range(5)]
    padded = bytearray(data)
    padded.append(0x01)
    while len(padded) % 136 != 0:
        padded.append(0x00)
    padded[-1] |= 0x80
    for off in range(0, len(padded), 136):
        block = padded[off : off + 136]
        for i in range(17):
            lane = int.from_bytes(block[i * 8 : (i + 1) * 8], "little")
            state[i % 5][i // 5] ^= lane
        for rnd in range(24):
            c = [state[x][0] ^ state[x][1] ^ state[x][2] ^ state[x][3] ^ state[x][4] for x in range(5)]
            d = [c[(x - 1) % 5] ^ rol(c[(x + 1) % 5], 1) for x in range(5)]
            for x in range(5):
                for y in range(5):
                    state[x][y] ^= d[x]
            b = [[0] * 5 for _ in range(5)]
            for x in range(5):
                for y in range(5):
                    b[y][(2 * x + 3 * y) % 5] = rol(state[x][y], rot[x][y])
            for x in range(5):
                for y in range(5):
                    state[x][y] = b[x][y] ^ ((~b[(x + 1) % 5][y] & mask) & b[(x + 2) % 5][y])
            state[0][0] ^= rc[rnd]
    out = bytearray()
    for y in range(5):
        for x in range(5):
            out.extend(state[x][y].to_bytes(8, "little"))
            if len(out) >= 32:
                return bytes(out[:32])
    return bytes(out[:32])


def sign_ecdsa_compact(seed_int: int, curve: ec.EllipticCurve, msg_hash32: bytes) -> tuple[bytes, bytes]:
    order = (
        0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
        if isinstance(curve, ec.SECP256R1)
        else 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    )
    sk = ec.derive_private_key(seed_int, curve)
    pk33 = sk.public_key().public_bytes(
        serialization.Encoding.X962, serialization.PublicFormat.CompressedPoint
    )
    der = sk.sign(msg_hash32, ec.ECDSA(utils.Prehashed(hashes.SHA256())))
    r, s = utils.decode_dss_signature(der)
    if s > order // 2:
        s = order - s
    return pk33, r.to_bytes(32, "big") + s.to_bytes(32, "big")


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
    return Program.from_bytes(
        b"\xff\x02\xff\xff\x01" + bytes(P(mod_prog)) + b"\xff" + env_bytes + b"\x80"
    )


def curry_tree_hash_py(mod_hash: bytes, arg_hashes: list[bytes]) -> bytes:
    h_one = hashlib.sha256(b"\x01\x01").digest()
    h_two = hashlib.sha256(b"\x01\x02").digest()
    h_four = hashlib.sha256(b"\x01\x04").digest()
    h_nil = hashlib.sha256(b"\x01").digest()
    sp = lambda l, r: hashlib.sha256(b"\x02" + l + r).digest()
    env_h = h_one
    for ah in reversed(arg_hashes):
        env_h = sp(h_four, sp(sp(h_one, ah), sp(env_h, h_nil)))
    return sp(h_two, sp(sp(h_one, mod_hash), sp(env_h, h_nil)))


def compile_all() -> tuple[dict[str, dict[str, Program]], dict[str, float]]:
    compiled: dict[str, dict[str, Program]] = {"clsp": {}, "rue": {}, "blue": {}}
    timings_ms: dict[str, float] = {}
    cache_dir = pathlib.Path(tempfile.gettempdir()) / "blue_chips_3way_cache_v2"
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
            hex_out = subprocess.check_output(
                [str(RUE_BIN), "build", "-x", str(src)],
                cwd=str(HERE / "rue"),
                text=True,
            ).strip()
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
    """Return `(curried_args, solution_args)` for all 36 Chia Ecosystem CHIP puzzles."""
    # 1. CHIP-0005 Singleton Top Layer v1.1 (Eve spend with ReserveFee + odd CreateCoin)
    sing_mod_ph = b32("singleton_top_layer_v1_1")
    sing_parent_parent = b32("sing_parent_parent")
    sing_launcher_ph = b32("sing_launcher_ph")
    sing_launcher_id = coin_id_bytes(sing_parent_parent, sing_launcher_ph, 1)
    sing_struct = P((sing_mod_ph, (sing_launcher_id, sing_launcher_ph)))
    sing_inner = P((1, [[52, 25], [51, b32("sing_next_inner"), 1]]))

    # 2. CHIP-0014 Partial Offer (`cat_maker = (q . <cat_ph>)`, partial fill 250 out of 1000)
    po_cat_ph = b32("partial_offer_cat_ph")
    po_cat_maker = P((1, po_cat_ph))
    po_inner_puz = P((1, [[62, b"partial-fill-ok"]]))

    # 3. CHIP-0037 CAT2 Ring (standard 1-coin ring spend with lineage proof)
    cat_mod_h = b32("cat_v2_mod_hash")
    cat_asset_id = b32("cat_v2_asset_id")
    cat_inner_puz = P((1, [[51, b32("cat_recipient_inner"), 1000], [52, 10]]))
    cat_inner_ph = bytes(cat_inner_puz.get_tree_hash())
    cat_full_ph = curry_tree_hash_py(
        cat_mod_h,
        [
            hashlib.sha256(b"\x01" + cat_mod_h).digest(),
            hashlib.sha256(b"\x01" + cat_asset_id).digest(),
            cat_inner_ph,
        ],
    )
    cat_parent_parent = b32("cat_parent_parent")
    cat_parent_cid = coin_id_bytes(cat_parent_parent, cat_full_ph, 1000)
    cat_my_cid = coin_id_bytes(cat_parent_cid, cat_full_ph, 1000)

    # 4. CHIP-0037 EIP-712 Wallet (Keccak-256 + secp256k1 ECDSA)
    eip_domain_prefix = b"\x19\x01" + b32("eip712_domain_separator_testnet11")
    eip_type_hash = keccak256(b"ChiaCoinSpend(bytes32 coin_id,bytes32 delegated_puzzle_hash)")
    eip_my_id = b32("eip712_coin_id")
    eip_delegated_puz = P((1, [[51, b32("eip712_recipient"), 5000]]))
    eip_delegated_ph = bytes(eip_delegated_puz.get_tree_hash())
    eip_msg_hash = keccak256(eip_type_hash + eip_my_id + eip_delegated_ph)
    eip_signed_hash = keccak256(eip_domain_prefix + eip_msg_hash)
    eip_pk33, eip_sig64 = sign_ecdsa_compact(0xB10E37, ec.SECP256K1(), eip_signed_hash)

    # 5. CHIP-0038 Revocable CAT (normal inner spend wrapping CREATE_COIN)
    rcat_inner_puz = P((1, [[51, b32("rcat_dest"), 750], [52, 5]]))
    rcat_inner_ph = bytes(rcat_inner_puz.get_tree_hash())

    # 6. CHIP-0043 MIPS 1-of-N & M-of-N & Passkey Member
    # MIPS member puzzle: `(mod (dph . sol) (list (list 62 dph)))` -> `(c (c (q . 62) (c 2 ())) ())`
    mips_member_a = P([4, [4, (1, 62), [4, 2, None]], None])
    mips_member_b = P([4, [4, (1, 60), [4, 2, None]], None])
    mips_leaf_a = hashlib.sha256(b"\x01" + bytes(mips_member_a.get_tree_hash())).digest()
    mips_leaf_b = hashlib.sha256(b"\x01" + bytes(mips_member_b.get_tree_hash())).digest()
    mips_sib_c = b32("mips_blinded_branch_c")
    mips_1ofn_root = hashlib.sha256(b"\x02" + mips_leaf_a + mips_sib_c).digest()
    mips_sub_ab = hashlib.sha256(b"\x02" + mips_leaf_a + mips_leaf_b).digest()
    mips_mofn_root = hashlib.sha256(b"\x02" + mips_sub_ab + mips_sib_c).digest()
    mips_mofn_proof = P((([None, mips_member_a], [None, mips_member_b]), mips_sib_c))

    # Passkey WebAuthn member (`secp256r1` + Base64URL challenge in `clientDataJSON`)
    pk_dph = b32("passkey_delegated_ph")
    pk_cid = b32("passkey_coin_id")
    pk_b64 = base64.urlsafe_b64encode(hashlib.sha256(pk_dph + pk_cid).digest()).rstrip(b"=")
    pk_prefix = b'{"type":"webauthn.get",'
    pk_client_json = pk_prefix + b'"challenge":"' + pk_b64 + b'","origin":"https://proven.blue"}'
    pk_auth_data = b32("authenticator_rp_id_hash") + b"\x05\x00\x00\x00\x01"
    pk_sig_digest = hashlib.sha256(pk_auth_data + hashlib.sha256(pk_client_json).digest()).digest()
    pk_r1_pub, pk_r1_sig = sign_ecdsa_compact(0xB10E43, ec.SECP256R1(), pk_sig_digest)

    # 7. CHIP-0044 Clawback v2 (Receiver post-expiry claim)
    cb_recv_puz = P((1, [[51, b32("clawback_final_dest"), 9000]]))
    cb_recv_ph = bytes(cb_recv_puz.get_tree_hash())

    # 8. CHIP-0045 Option Contract (Exercise spend: `-113` melt + `SEND_MESSAGE 23`)
    opt_underlying_cid = b32("option_underlying_coin_id")
    opt_underlying_dph = b32("option_underlying_delegated_ph")
    opt_inner_puz = P((1, [[51, None, -113], [66, 23, opt_underlying_dph, opt_underlying_cid]]))

    # 9. CHIP-0066 DOG Transfer Fee Layer
    dog_tf_inner = P((1, [[51, b32("dog_recipient"), 1000], [52, 5]]))

    # Existing 18 CHIP-0050 / CHIP-0051 / CHIP-0054 helpers
    noop_finalizer = Program.to([4, [4, (1, 51), [4, (1, b32("fin_ph")), [4, 11, (1, None)]]], 23])
    simple_action = Program.to([4, [4, (1, 1), 5], (1, None)])
    simple_action_hash = bytes(simple_action.get_tree_hash())
    sib_hash = b32("merkle_sibling")
    merkle_root = hashlib.sha256(b"\x02" + simple_action_hash + sib_hash).digest()
    delegated_cond_puz = Program.to((1, [[51, b32("delegated_dest"), 500]]))
    lock_puz = Program.to([4, 11, [4, [4, (1, 51), [4, 5, [4, (1, 0), (1, None)]]], (1, None)]])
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

    return {
        "chip0005_singleton_top_layer": (
            [sing_struct, sing_inner],
            [[sing_parent_parent, 1], 1, []],
        ),
        "chip0008_royalty_split": (
            [[[b32("artist_a"), 7000], [b32("artist_b"), 2000], [b32("charity_c"), 1000]]],
            [10_003, 10_000],
        ),
        "chip0014_partial_offer": (
            [po_cat_maker, b32("settlement_mod"), b32("maker_recv"), po_inner_puz, 99, P((2, 1))],
            [[b32("po_parent"), b32("po_inner_ph"), 1000], 250, None, [], []],
        ),
        "chip0021_nft_fusion": (
            [b32("fusion_mod"), b32("offer_settle_ph"), b32("side_a_nft"), b32("side_b_nfts"), 0],
            [b32("fusion_coin_id"), b32("fusion_nonce"), b32("fusion_taker_ph")],
        ),
        "chip0037_cat_v2": (
            [cat_mod_h, cat_asset_id, cat_inner_puz],
            [
                [],
                [cat_parent_parent, cat_inner_ph, 1000],
                cat_my_cid,
                [cat_parent_cid, cat_full_ph, 1000],
                [cat_parent_cid, cat_inner_ph, 1000],
                0,
                0,
            ],
        ),
        "chip0037_eip712_wallet": (
            [eip_domain_prefix, eip_type_hash, eip_pk33],
            [eip_my_id, eip_msg_hash, eip_signed_hash, eip_sig64, eip_delegated_puz, []],
        ),
        "chip0037_multi_coin_controller": (
            [b32("wallet_controller_ph")],
            [delegated_cond_puz, []],
        ),
        "chip0038_revocable_cat": (
            [b32("rcat_mod_hash"), b32("rcat_hidden_ph"), rcat_inner_ph],
            [0, rcat_inner_puz, []],
        ),
        "chip0041_streaming_payment": (
            [b32("stream_recipient"), b32("stream_clawback"), 1_800_000_000, b32("stream_self"), 1_700_000_000],
            [1_000_000, 1_725_000_000, 250_000, 0],
        ),
        "chip0043_mips_1_of_n": (
            [mips_1ofn_root],
            [b32("mips_dph"), 0, [mips_sib_c], mips_member_a, []],
        ),
        "chip0043_mips_m_of_n": (
            [2, mips_mofn_root],
            [b32("mips_mofn_dph"), mips_mofn_proof],
        ),
        "chip0043_mips_passkey_member": (
            [pk_r1_pub],
            [pk_dph, pk_auth_data, pk_client_json, len(pk_prefix), pk_r1_sig, pk_cid],
        ),
        "chip0043_mips_timelock_guard": (
            [86_400, 66],
            [[[51, b32("guarded_dest"), 2500], [80, 86_400], [52, 10]]],
        ),
        "chip0043_p2_delegated_conditions": (
            [b"\x97" + b32("bls_g1_pk_part1") + b"\x42" * 15],
            [[[51, b32("bls_dest"), 4200], [52, 15]]],
        ),
        "chip0044_clawback_v2": (
            [b32("clawback_sender_ph"), cb_recv_ph, 1_750_000_000],
            [1, 9000, cb_recv_puz, []],
        ),
        "chip0045_option_contract": (
            [b32("option_mod_hash"), opt_underlying_cid, opt_underlying_dph, opt_inner_puz],
            [[]],
        ),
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
        "chip0065_nft_english_auction": (
            [10_000, 500, 1_800_000_000, 300, 250, 500, 1_000_000],
            [
                P((None, (10_750, (0, (10_000, b32("prev_bidder_ph")))))),
                12_000,
                b32("new_bidder_ph"),
                1,
            ],
        ),
        "chip0066_dog_transfer_fee": (
            [b32("dog_tf_mod"), b32("dog_issuer_ph"), 100, dog_tf_inner],
            [1000, []],
        ),
    }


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
    ordered_chips: list[str] = []

    for name, chip, _n_curry, desc in PUZZLE_SPECS:
        if chip not in ordered_chips:
            ordered_chips.append(chip)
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
        "suite": (
            f"Chia Ecosystem CHIPs ({len(rows)} puzzles across {len(ordered_chips)} CHIP standards: "
            + ", ".join(ordered_chips)
            + ")"
        ),
        "compilers": {
            "chialisp": "chialisp 0.7.0 (*standard-cl-26*)",
            "rue": "rue 0.13.1",
            "blue": "Blue 0.14.1 (Z3 :rlimit 500000 + Relational Translation Proofs + Two-Sorted E-Graph)",
        },
        "vm": "chia_rs run_chia_program (MEMPOOL_MODE, clvmr 0.22.0)",
        "chip_count": len(ordered_chips),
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
                **by_chip[chip],
                "title": CHIP_TITLES.get(chip, chip),
                "blue_vs_rue_bytes_pct": round(
                    pct_delta(by_chip[chip]["blue_bytes"], by_chip[chip]["rue_bytes"]), 2
                ),
                "blue_vs_clsp_bytes_pct": round(
                    pct_delta(by_chip[chip]["blue_bytes"], by_chip[chip]["clsp_bytes"]), 2
                ),
                "blue_vs_rue_mempool_pct": round(
                    pct_delta(by_chip[chip]["blue_mempool"], by_chip[chip]["rue_mempool"]), 2
                ),
                "blue_vs_clsp_mempool_pct": round(
                    pct_delta(by_chip[chip]["blue_mempool"], by_chip[chip]["clsp_mempool"]), 2
                ),
            }
            for chip in ordered_chips
        },
        "puzzles": rows,
    }

    (HERE / "benchmark_chips_3way.json").write_text(json.dumps(summary, indent=2) + "\n")

    md = [
        f"# 3-Way Consensus CLVM Benchmark: {len(rows)} Chia Ecosystem Puzzles Across {len(ordered_chips)} CHIP Standards",
        "",
        "- **VM & Consensus Flags:** `chia_rs.run_chia_program` (`MEMPOOL_MODE`, `clvmr 0.22.0`, `12,000` cost/byte)",
        "- **Compilers:** Chialisp 26 (`chialisp 0.7.0`, `*standard-cl-26*`) vs. Rue `0.13.1` vs. **Blue** (`Z3 :rlimit 500000` + Two-Sorted E-Graph)",
        f"- **Condition & Output Equivalence:** `{len(rows)}/{len(rows)}` bit-for-bit identical CLVM spend outputs verified across all 3 compilers",
        "",
        "## Suite Summary by CHIP",
        "",
        "| CHIP Standard | Puzzles | Chialisp 26 | Rue 0.13.1 | Blue | Blue vs. Rue | Blue vs. Chialisp 26 | Blue Mempool Delta vs. CL26 |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for chip in ordered_chips:
        g = summary["by_chip"][chip]
        md.append(
            f"| **{CHIP_TITLES.get(chip, chip)}** | {g['puzzles']} | {g['clsp_bytes']:,} B | {g['rue_bytes']:,} B | **{g['blue_bytes']:,} B** | `{g['blue_vs_rue_bytes_pct']:+.2f}%` | `{g['blue_vs_clsp_bytes_pct']:+.2f}%` | `{g['blue_vs_clsp_mempool_pct']:+.2f}%` |"
        )
    t = summary["totals"]
    md.append(
        f"| **Total (All {len(rows)} CHIP Puzzles / {len(ordered_chips)} CHIPs)** | **{len(rows)}** | **{t['clsp_bytes']:,} B** | **{t['rue_bytes']:,} B** | **{t['blue_bytes']:,} B** | **`{t['blue_vs_rue_bytes_pct']:+.2f}%`** | **`{t['blue_vs_clsp_bytes_pct']:+.2f}%`** | **`{t['blue_vs_clsp_mempool_pct']:+.2f}%`** |"
    )
    md.extend(
        [
            "",
            "## Per-Puzzle Bytecode & Consensus Mempool Cost Ledger (`Exec + 12,000 * Bytes`)",
            "",
            "| Puzzle | CHIP | Chialisp 26 | Rue 0.13.1 | Blue | Size vs. Rue | Size vs. CL26 | Blue Mempool Cost | Mempool vs. Rue | Mempool vs. CL26 |",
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
