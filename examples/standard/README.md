# Chia Standard Puzzles in Blue

## `p2_delegated_puzzle_or_hidden_puzzle` (the standard wallet puzzle)

| File | What it is |
| :--- | :--- |
| [`p2_delegated_puzzle_or_hidden_puzzle.blue`](p2_delegated_puzzle_or_hidden_puzzle.blue) | Blue port with the original parameter layout |
| [`p2_delegated_puzzle_or_hidden_puzzle.clsp.hex`](p2_delegated_puzzle_or_hidden_puzzle.clsp.hex) | Official compiled puzzle from [chia_puzzles](https://github.com/Chia-Network/chia_puzzles) commit `c8a5d63` (Apache-2.0), unchanged |
| [`testnet11_standard_wallet_live.py`](testnet11_standard_wallet_live.py) | Live testnet11 spend of both puzzles through both spend paths |

| Compiler | Bytes |
| :--- | ---: |
| Chialisp (official) | 227 B |
| Rue 0.13.1 (its own port) | 211 B |
| Blue 0.13.0, `--target mainnet` | 211 B |
| Blue 0.13.0, `--target hf2` | 115 B |

The port is checked against the official puzzle by
[`crates/blue-hir/tests/v013_acceptance.rs`](../../crates/blue-hir/tests/v013_acceptance.rs)
(`standard_wallet_port_matches_the_official_puzzle`). Both puzzles are curried with the same
synthetic key and run on `clvmr` against 9 solutions: delegated spends (quoted and identity
delegated puzzles, with and without conditions), a correct hidden-puzzle reveal, and failures
for a wrong hidden puzzle, a wrong original key, an invalid G1 point and a mismatched synthetic
key. Outputs are identical and both reject exactly the same cases.

> [!IMPORTANT]
> The Blue port has its own mod hash. Wallets identify standard coins by the official puzzle's
> hash, so real wallets must keep using the official bytes. The port shows that Blue can express
> the wallet's synthetic-key logic with the BLS operators added in 0.13.0.

### Live testnet11 spend

```bash
# Uses chia_rs for validation and signing; the original key is random and stays in /tmp.
python testnet11_standard_wallet_live.py --mode prevalidate --wallet-address txch1...
python testnet11_standard_wallet_live.py --mode prepare --wallet-address txch1...
# fund the printed address with 0.01 tXCH, then:
python testnet11_standard_wallet_live.py --mode execute
```

One SpendBundle spends the funding coin through the Blue port's delegated path (BLS-signed),
then spends one Blue coin and one official coin through the hidden-puzzle path and one official
coin through the delegated path. Every output returns to the wallet.
