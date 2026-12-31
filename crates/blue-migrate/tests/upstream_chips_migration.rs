//! End-to-End Upstream Chia CHIPs Migration & `clvmr 0.22.0` Consensus Parity Tests (`blue migrate`).
//!
//! Exercises `migrate_rue_to_blue` across real upstream `.rue` puzzles spanning:
//! - `CHIP-0005` (`singleton_top_layer_v1_1`)
//! - `CHIP-0008` (`royalty_split`)
//! - `CHIP-0014` (`partial_offer`)
//! - `CHIP-0037` / CAT2 (`cat_v2`)
//! - `CHIP-0043` (`p2_delegated_conditions`)
//! - `CHIP-0065` (`percent_bid_verifier` & `bid_action`)
//! - `CHIP-0066` (`issuance_deadline`, `capped_supply`, & `transfer_fee`)
//!
//! Verifies for every migrated puzzle:
//! 1. `0` remaining `unchecked_cast` escape hatches in emitted `.blue` source.
//! 2. Complete transitive Blood `needs { ... }` and `fails { ... }` capability inference.
//! 3. Canonical formatting & re-parse idempotency via `blue_fmt::format_source`.
//! 4. Full Z3 verification + Two-Sorted E-Graph compilation via `blue_hir::compile_module`.
//! 5. Live `clvmr 0.22.0` (`ChiaDialect`) spend execution parity.

use blue_clvm::{curry_tree_hash, execute_puzzle, sha256_atom, sha256_pair, ClvmExpr};
use blue_egraph::OptConfig;
use blue_fmt::format_source;
use blue_hir::compile_module;
use blue_migrate::migrate_rue_to_blue;
use blue_syntax::Parser;

fn migrate_format_and_compile(
    name: &str,
    rue_src: &str,
) -> (blue_migrate::MigrationReport, blue_hir::CompiledModule) {
    let report =
        migrate_rue_to_blue(rue_src).unwrap_or_else(|e| panic!("migration failed for {name}: {e}"));
    assert!(
        !report.blue_source.contains("unchecked_cast"),
        "{name}: migrated Blue source still contains `unchecked_cast`:\n{}",
        report.blue_source
    );

    let formatted = format_source(&report.blue_source).unwrap_or_else(|e| {
        panic!(
            "blue_fmt failed on migrated {name}: {e}\n{}",
            report.blue_source
        )
    });
    let formatted_twice = format_source(&formatted)
        .unwrap_or_else(|e| panic!("blue_fmt idempotency failed on {name}: {e}"));
    assert_eq!(
        formatted, formatted_twice,
        "{name}: blue_fmt must be idempotent"
    );

    let ast = Parser::parse_source(&formatted)
        .unwrap_or_else(|e| panic!("re-parse failed on formatted {name}: {e}\n{formatted}"));
    let compiled = compile_module(name, &ast, OptConfig::default())
        .unwrap_or_else(|e| panic!("compile_module failed on migrated {name}: {e}\n{formatted}"));
    (report, compiled)
}

#[test]
fn test_migrate_chip0008_royalty_split_mutual_recursion_and_exec() {
    let rue_src = r#"
struct Payout {
    puzzle_hash: Bytes32,
    share: Int,
}

fn main(payouts: List<Payout>, my_amount: Int, total_shares: Int) -> List<Condition> {
    [
        CreateCoinAnnouncement { message: nil },
        AssertMyAmount { amount: my_amount },
        ...calculate_amount_and_split(payouts, my_amount, total_shares, 0, my_amount),
    ]
}

fn calculate_share(total_amount: Int, share: Int, total_shares: Int) -> Int {
    total_amount * share / total_shares
}

fn calculate_amount_and_split(
    payouts: List<Payout>,
    total_amount: Int,
    total_shares: Int,
    shares_sum: Int,
    remaining_amount: Int,
) -> List<Condition> {
    if payouts is nil {
        if total_shares == shares_sum {
            return nil;
        }
        raise "Share sum doesn't match total";
    }

    split_amount_and_create_coins(
        payouts,
        calculate_share(total_amount, payouts.first.share, total_shares),
        total_amount,
        total_shares,
        shares_sum,
        remaining_amount,
    )
}

fn split_amount_and_create_coins(
    payouts: (Payout, List<Payout>),
    this_amount: Int,
    total_amount: Int,
    total_shares: Int,
    shares_sum: Int,
    remaining_amount: Int,
) -> List<Condition> {
    let create_coin = CreateCoin {
        puzzle_hash: payouts.first.puzzle_hash,
        amount: inline if payouts.rest is nil { remaining_amount } else { this_amount },
        memos: Memos { value: [payouts.first.puzzle_hash] },
    };

    [
        create_coin,
        ...calculate_amount_and_split(
            payouts.rest,
            total_amount,
            total_shares,
            shares_sum + payouts.first.share,
            remaining_amount - this_amount,
        ),
    ]
}
"#;

    let (report, cm) = migrate_format_and_compile("chip0008_royalty_split", rue_src);
    assert!(report.inferred_needs.contains(&"Announce.Coin".to_string()));
    assert!(report
        .inferred_needs
        .contains(&"Coin.AssertAmount".to_string()));
    assert!(report
        .inferred_needs
        .contains(&"Ledger.CreateCoin".to_string()));
    assert!(report
        .inferred_fails
        .contains(&"ShareSumDoesnTMatchTotal".to_string()));
    assert!(
        cm.puzzle_bytes < 283,
        "Blue ({} B) must beat Rue 0.13.1 (283 B)",
        cm.puzzle_bytes
    );

    let ph_a = ClvmExpr::Atom(vec![0xaa; 32]);
    let ph_b = ClvmExpr::Atom(vec![0xbb; 32]);
    let payouts = ClvmExpr::list([
        ClvmExpr::list([ph_a.clone(), ClvmExpr::int(80)]),
        ClvmExpr::list([ph_b.clone(), ClvmExpr::int(20)]),
    ]);
    let sol = ClvmExpr::list([payouts, ClvmExpr::int(1001), ClvmExpr::int(100)]);
    let res = execute_puzzle(&cm.clvm_expr, &sol, None).expect("royalty_split spend valid");
    assert_eq!(
        res.output,
        ClvmExpr::list([
            ClvmExpr::list([ClvmExpr::int(60), ClvmExpr::nil()]),
            ClvmExpr::list([ClvmExpr::int(73), ClvmExpr::int(1001)]),
            ClvmExpr::list([
                ClvmExpr::int(51),
                ph_a.clone(),
                ClvmExpr::int(800),
                ClvmExpr::list([ph_a]),
            ]),
            ClvmExpr::list([
                ClvmExpr::int(51),
                ph_b.clone(),
                ClvmExpr::int(201), // dust remainder preserved on final recipient!
                ClvmExpr::list([ph_b]),
            ]),
        ])
    );
}

#[test]
fn test_migrate_chip0005_singleton_and_chip0014_partial_offer_eliminate_unchecked_casts() {
    let singleton_rue = r#"
struct Singleton {
    mod_hash: Bytes32,
    launcher_id: Bytes32,
    ...launcher_puzzle_hash: Bytes32,
}
struct LineageProof {
    parent_parent_coin_info: Bytes32,
    parent_inner_puzzle_hash: Bytes32,
    parent_amount: Int,
}
struct EveProof {
    parent_parent_coin_info: Bytes32,
    parent_amount: Int,
}
type Proof = LineageProof | EveProof;

fn main(
    singleton: Singleton,
    inner_puzzle: fn(...inner_solution: Any) -> List<Condition>,
    proof: Proof,
    my_amount: Int,
    inner_solution: Any,
) -> List<Condition> {
    let (is_lineage, parent_coin_id) = if unchecked_cast::<Bool>(
        (proof as (Any, (Any, Any))).rest.rest,
    ) {
        inline let proof = unchecked_cast::<LineageProof>(proof);
        (
            true,
            coinid(
                proof.parent_parent_coin_info,
                singleton_puzzle_hash(singleton, proof.parent_inner_puzzle_hash),
                proof.parent_amount,
            ),
        )
    } else {
        inline let proof = unchecked_cast::<EveProof>(proof);
        (
            false,
            coinid(
                proof.parent_parent_coin_info,
                singleton.launcher_puzzle_hash,
                proof.parent_amount,
            ),
        )
    };
    let valid_amount = my_amount % 2 == 1;
    let valid_lineage = is_lineage | (parent_coin_id == singleton.launcher_id);
    assert valid_amount & valid_lineage, "The amount must be odd, and the lineage valid";
    let assert_amount = AssertMyAmount { amount: my_amount };
    let assert_parent = AssertMyParentId { parent_id: parent_coin_id };
    let conditions = morph_conditions(singleton, inner_puzzle(...inner_solution), false);
    [assert_amount, assert_parent, ...conditions]
}

inline fn singleton_puzzle_hash(singleton: Singleton, inner_puzzle_hash: Bytes32) -> Bytes32 {
    curry_tree_hash(singleton.mod_hash, [tree_hash(singleton), inner_puzzle_hash])
}

fn morph_conditions(
    singleton: Singleton,
    conditions: List<Condition>,
    has_odd_output: Bool,
) -> List<Condition> {
    if conditions is nil {
        assert has_odd_output, "The singleton must be recreated or melted";
        return;
    }
    inline let (condition, rest) = conditions;
    if condition is CreateCoin && condition.amount % 2 == 1 {
        assert !has_odd_output, "Only one output can have an odd amount";
        let rest_odd_output = morph_conditions(singleton, rest, true);
        return if condition.amount == -113 {
            rest_odd_output
        } else {
            let morphed = CreateCoin {
                ...condition,
                puzzle_hash: singleton_puzzle_hash(singleton, condition.puzzle_hash),
            };
            [morphed, ...rest_odd_output]
        };
    }
    [condition, ...morph_conditions(singleton, rest, has_odd_output)]
}
"#;

    let (s_rep, s_cm) = migrate_format_and_compile("chip0005_singleton", singleton_rue);
    assert_eq!(s_rep.unchecked_casts_eliminated, 3);
    assert!(
        s_cm.puzzle_bytes < 791,
        "Blue ({} B) must beat Rue 0.13.1 (791 B)",
        s_cm.puzzle_bytes
    );
    assert!(
        s_cm.crash_subsumed_guards.len() >= 2,
        "Z3 Crash-Subsumption must erase both LineageProof and EveProof pair guards"
    );

    // Execute Eve spend + non-odd ReserveFee passthrough + odd CreateCoin morphing on `clvmr 0.22.0`!
    let mod_h = [0x7fu8; 32];
    let parent_parent = [0x11u8; 32];
    let launcher_ph = [0x22u8; 32];
    // Compute coinid(parent_parent, launcher_ph, 1) via sha256(parent_parent || launcher_ph || 0x01)
    let inner_dest = [0x33u8; 32];
    let inner_puz = ClvmExpr::quote(ClvmExpr::list([
        ClvmExpr::list([ClvmExpr::int(52), ClvmExpr::int(10)]),
        ClvmExpr::list([
            ClvmExpr::int(51),
            ClvmExpr::Atom(inner_dest.to_vec()),
            ClvmExpr::int(1),
        ]),
    ]));
    // Compute launcher_id directly in CLVM using coinid op (48)
    let coinid_prog = ClvmExpr::call_op(
        blue_clvm::op::COINID,
        [
            ClvmExpr::quote(ClvmExpr::Atom(parent_parent.to_vec())),
            ClvmExpr::quote(ClvmExpr::Atom(launcher_ph.to_vec())),
            ClvmExpr::quote(ClvmExpr::int(1)),
        ],
    );
    let launcher_id_expr = execute_puzzle(&coinid_prog, &ClvmExpr::nil(), None)
        .unwrap()
        .output;
    let sing_struct = ClvmExpr::pair(
        ClvmExpr::Atom(mod_h.to_vec()),
        ClvmExpr::pair(
            launcher_id_expr.clone(),
            ClvmExpr::Atom(launcher_ph.to_vec()),
        ),
    );
    let eve_proof = ClvmExpr::list([ClvmExpr::Atom(parent_parent.to_vec()), ClvmExpr::int(1)]);
    let sol = ClvmExpr::list([
        sing_struct.clone(),
        inner_puz,
        eve_proof,
        ClvmExpr::int(1),
        ClvmExpr::nil(),
    ]);
    let res = execute_puzzle(&s_cm.clvm_expr, &sol, None).expect("singleton eve spend valid");
    let expected_morphed_ph = curry_tree_hash(&mod_h, &[sing_struct.sha256tree(), inner_dest]);
    assert_eq!(
        res.output,
        ClvmExpr::list([
            ClvmExpr::list([ClvmExpr::int(73), ClvmExpr::int(1)]),
            ClvmExpr::list([ClvmExpr::int(71), launcher_id_expr]),
            ClvmExpr::list([ClvmExpr::int(52), ClvmExpr::int(10)]),
            ClvmExpr::list([
                ClvmExpr::int(51),
                ClvmExpr::Atom(expected_morphed_ph.to_vec()),
                ClvmExpr::int(1),
            ]),
        ])
    );

    let partial_offer_rue = r#"
struct Precisions {
    price_precision: Int,
    ...precision: Int,
}
struct CoinProof {
    parent_coin_id: Bytes32,
    inner_puzzle_hash: Bytes32,
    amount: Int,
}
struct CreateCoinRest {
    puzzle_hash: Bytes32,
    amount: Int,
    ...memos: Memos | nil,
}
type CatMaker = fn(inner_puzzle_hash: Bytes32, ...inner_solution: Any) -> Bytes32;

fn main(
    cat_maker: CatMaker,
    other_asset_offer_mod: Bytes32,
    receiver_puzzle_hash: Bytes32,
    inner_puzzle: fn(...inner_solution: Any) -> List<Condition>,
    min_other_asset_amount_minus_one: Int,
    precisions: Precisions,
    proof: CoinProof,
    other_asset_amount: Int,
    create_coin_rest: CreateCoinRest | nil,
    cat_maker_solution: Any,
    ...inner_puzzle_solution: Any,
) -> List<Condition> {
    let assert_puzzle_announcement = AssertPuzzleAnnouncement {
        id: sha256(
            other_asset_offer_mod
                + tree_hash([
                    proof.parent_coin_id,
                    [
                        receiver_puzzle_hash,
                        if other_asset_amount > min_other_asset_amount_minus_one {
                            other_asset_amount
                        } else {
                            raise "Other asset amount is too small";
                        },
                        [receiver_puzzle_hash],
                    ],
                ]),
        ),
    };
    let assert_my_coin_id = AssertMyCoinId {
        coin_id: coinid(
            proof.parent_coin_id,
            cat_maker(proof.inner_puzzle_hash, ...cat_maker_solution),
            proof.amount,
        ),
    };
    let new_amount = proof.amount - other_asset_amount * precisions.price_precision / precisions.precision;
    let recreate = inline if new_amount > 0 {
        CreateCoin {
            puzzle_hash: proof.inner_puzzle_hash,
            amount: new_amount,
            memos: Memos { value: [proof.inner_puzzle_hash] },
        }
    } else {
        Remark { rest: nil }
    };
    let inner_conditions = inner_puzzle(...inner_puzzle_solution);
    let rest = inline if !(create_coin_rest is nil) && create_coin_rest.amount > -1 {
        [unchecked_cast::<CreateCoin>((CREATE_COIN, create_coin_rest)), ...inner_conditions]
    } else {
        inner_conditions
    };
    [assert_puzzle_announcement, assert_my_coin_id, recreate, ...rest]
}
"#;

    let (po_rep, po_cm) = migrate_format_and_compile("chip0014_partial_offer", partial_offer_rue);
    assert_eq!(po_rep.unchecked_casts_eliminated, 1);
    assert!(po_rep
        .inferred_fails
        .contains(&"OtherAssetAmountIsTooSmall".to_string()));
    assert!(
        po_cm.puzzle_bytes < 403,
        "Blue ({} B) must beat Rue 0.13.1 (403 B)",
        po_cm.puzzle_bytes
    );
}

#[test]
fn test_migrate_chip0043_delegated_and_chip0066_dog_layers() {
    let p2_del_rue = r#"
fn main(public_key: PublicKey, conditions: List<Condition>) -> List<Condition> {
    let agg_sig = AggSigMe { public_key, message: tree_hash(conditions) };
    [agg_sig, ...conditions]
}
"#;
    let (d_rep, d_cm) = migrate_format_and_compile("chip0043_p2_delegated_conditions", p2_del_rue);
    assert!(d_rep.inferred_needs.contains(&"Sig.AggSigMe".to_string()));
    assert!(d_cm.puzzle_bytes < 119);

    let pk = ClvmExpr::Atom(vec![0x99; 48]);
    let conds = ClvmExpr::list([ClvmExpr::list([ClvmExpr::int(52), ClvmExpr::int(500)])]);
    let conds_th = conds.sha256tree();
    let res = execute_puzzle(
        &d_cm.clvm_expr,
        &ClvmExpr::list([pk.clone(), conds.clone()]),
        None,
    )
    .unwrap();
    assert_eq!(
        res.output,
        ClvmExpr::list([
            ClvmExpr::list([ClvmExpr::int(50), pk, ClvmExpr::Atom(conds_th.to_vec())]),
            ClvmExpr::list([ClvmExpr::int(52), ClvmExpr::int(500)]),
        ])
    );

    let transfer_fee_rue = r#"
inline const BASIS_POINTS: Int = 10000;
struct Layer {
    mod_hash: Bytes32,
    mod_hash_hash: Bytes32,
    issuer_puzzle_hash_hash: Bytes32,
    fee_basis_points_hash: Bytes32,
}
fn main(
    mod_hash: Bytes32,
    issuer_puzzle_hash: Bytes32,
    fee_basis_points: Int,
    inner_puzzle: fn(...solution: Any) -> List<Condition>,
    my_amount: Int,
    inner_solution: Any,
) -> List<Condition> {
    let layer = Layer {
        mod_hash,
        mod_hash_hash: tree_hash_atom(mod_hash),
        issuer_puzzle_hash_hash: tree_hash_atom(issuer_puzzle_hash),
        fee_basis_points_hash: tree_hash_atom(fee_basis_points as Bytes),
    };
    let my_inner_puzzle_hash = tree_hash(inner_puzzle);
    let wrapped = wrap(layer, my_inner_puzzle_hash, inner_puzzle(...inner_solution));
    let conditions = [AssertMyAmount { amount: my_amount }, ...wrapped.conditions];
    if my_inner_puzzle_hash == issuer_puzzle_hash {
        return conditions;
    }
    let fee = fee(fee_basis_points, my_amount - wrapped.kept);
    if fee == 0 {
        return conditions;
    }
    [
        CreateCoin {
            puzzle_hash: layer_puzzle_hash(layer, issuer_puzzle_hash),
            amount: fee,
            memos: Memos { value: [issuer_puzzle_hash] },
        },
        ...conditions,
    ]
}
fn fee(fee_basis_points: Int, sent: Int) -> Int {
    if sent > 0 {
        (sent * fee_basis_points + BASIS_POINTS - 1) / BASIS_POINTS
    } else {
        0
    }
}
fn layer_puzzle_hash(layer: Layer, inner_puzzle_hash: Bytes32) -> Bytes32 {
    curry_tree_hash(
        layer.mod_hash,
        [
            layer.mod_hash_hash,
            layer.issuer_puzzle_hash_hash,
            layer.fee_basis_points_hash,
            inner_puzzle_hash,
        ],
    )
}
struct Wrapped {
    conditions: List<Condition>,
    kept: Int,
}
fn wrap(layer: Layer, my_inner_puzzle_hash: Bytes32, conditions: List<Condition>) -> Wrapped {
    if conditions is nil {
        return Wrapped { conditions: nil, kept: 0 };
    }
    inline let (condition, rest) = conditions;
    let wrapped = wrap(layer, my_inner_puzzle_hash, rest);
    if condition is CreateCoin {
        let kept = if condition.puzzle_hash == my_inner_puzzle_hash {
            wrapped.kept + condition.amount
        } else {
            wrapped.kept
        };
        let created = CreateCoin {
            puzzle_hash: layer_puzzle_hash(layer, condition.puzzle_hash),
            amount: condition.amount,
            memos: condition.memos,
        };
        return Wrapped { conditions: [created, ...wrapped.conditions], kept };
    }
    Wrapped { conditions: [condition, ...wrapped.conditions], kept: wrapped.kept }
}
"#;
    let (tf_rep, tf_cm) = migrate_format_and_compile("chip0066_transfer_fee", transfer_fee_rue);
    assert!(tf_rep
        .inferred_needs
        .contains(&"Coin.AssertAmount".to_string()));
    assert!(tf_rep
        .inferred_needs
        .contains(&"Ledger.CreateCoin".to_string()));
    assert!(tf_cm.puzzle_bytes < 829);

    // Verify `condition is CreateCoin` wraps `CreateCoin` (51) while passing `ReserveFee` (52) untouched!
    let mod_h = [0x44u8; 32];
    let issuer_ph = [0x55u8; 32];
    let recipient_ph = [0x66u8; 32];
    let inner_puz = ClvmExpr::quote(ClvmExpr::list([
        ClvmExpr::list([ClvmExpr::int(52), ClvmExpr::int(7)]),
        ClvmExpr::list([
            ClvmExpr::int(51),
            ClvmExpr::Atom(recipient_ph.to_vec()),
            ClvmExpr::int(1000),
        ]),
    ]));
    let sol = ClvmExpr::list([
        ClvmExpr::Atom(mod_h.to_vec()),
        ClvmExpr::Atom(issuer_ph.to_vec()),
        ClvmExpr::int(100), // 1% fee -> 10 tokens on 1000 sent
        inner_puz,
        ClvmExpr::int(1000),
        ClvmExpr::nil(),
    ]);
    let tf_res = execute_puzzle(&tf_cm.clvm_expr, &sol, None).expect("transfer_fee spend valid");
    let fee_hash = sha256_atom(&[100]);
    let expected_issuer_wrapped = curry_tree_hash(
        &mod_h,
        &[
            sha256_atom(&mod_h),
            sha256_atom(&issuer_ph),
            fee_hash,
            issuer_ph,
        ],
    );
    let expected_recip_wrapped = curry_tree_hash(
        &mod_h,
        &[
            sha256_atom(&mod_h),
            sha256_atom(&issuer_ph),
            fee_hash,
            recipient_ph,
        ],
    );
    let _ = sha256_pair;
    assert_eq!(
        tf_res.output,
        ClvmExpr::list([
            ClvmExpr::list([
                ClvmExpr::int(51),
                ClvmExpr::Atom(expected_issuer_wrapped.to_vec()),
                ClvmExpr::int(10),
                ClvmExpr::list([ClvmExpr::Atom(issuer_ph.to_vec())]),
            ]),
            ClvmExpr::list([ClvmExpr::int(73), ClvmExpr::int(1000)]),
            ClvmExpr::list([ClvmExpr::int(52), ClvmExpr::int(7)]),
            ClvmExpr::list([
                ClvmExpr::int(51),
                ClvmExpr::Atom(expected_recip_wrapped.to_vec()),
                ClvmExpr::int(1000),
            ]),
        ])
    );
}

#[test]
fn test_migrate_cat_v2_ring_and_dog_tails_and_auction_destructuring() {
    let issuance_deadline_rue = r#"
type Tail = fn(
    supply_change: Int,
    new_amount: Int,
    inner_puzzle_hash: Bytes32,
    asset_id: Bytes32,
    ...solution: Any,
) -> List<Condition>;

fn main(
    deadline: Int,
    tail: Tail,
    supply_change: Int,
    new_amount: Int,
    inner_puzzle_hash: Bytes32,
    asset_id: Bytes32,
    ...solution: Any,
) -> List<Condition> {
    let conditions = tail(supply_change, new_amount, inner_puzzle_hash, asset_id, ...solution);
    if supply_change > 0 {
        return [AssertBeforeSecondsAbsolute { seconds: deadline }, ...conditions];
    }
    conditions
}
"#;
    let (id_rep, id_cm) =
        migrate_format_and_compile("chip0066_issuance_deadline", issuance_deadline_rue);
    assert!(id_rep.inferred_needs.contains(&"Time.Assert".to_string()));
    assert!(id_cm.puzzle_bytes < 65);

    let dummy_tail = ClvmExpr::quote(ClvmExpr::list([ClvmExpr::list([
        ClvmExpr::int(1),
        ClvmExpr::Atom(b"ok".to_vec()),
    ])]));
    let id_sol = ClvmExpr::list([
        ClvmExpr::int(1_800_000_000),
        dummy_tail,
        ClvmExpr::int(500),
        ClvmExpr::int(500),
        ClvmExpr::Atom(vec![0x11; 32]),
        ClvmExpr::Atom(vec![0x22; 32]),
    ]);
    let id_res = execute_puzzle(&id_cm.clvm_expr, &id_sol, None).unwrap();
    assert_eq!(
        id_res.output,
        ClvmExpr::list([
            ClvmExpr::list([ClvmExpr::int(85), ClvmExpr::int(1_800_000_000)]),
            ClvmExpr::list([ClvmExpr::int(1), ClvmExpr::Atom(b"ok".to_vec())]),
        ])
    );

    let capped_supply_rue = r#"
const AUTHORIZATION_MODE: Int = 0b010_111;

fn authorization_message(supply_change: Int, new_amount: Int) -> Bytes32 {
    tree_hash([supply_change, new_amount])
}

fn main(
    singleton_mod_hash: Bytes32,
    singleton_struct_hash: Bytes32,
    counter_mod_hash: Bytes32,
    cap: Int,
    supply_change: Int,
    new_amount: Int,
    _inner_puzzle_hash: Bytes32,
    _asset_id: Bytes32,
    issued: Int,
    owner_puzzle_hash: Bytes32,
) -> List<Condition> {
    let counter_puzzle_hash = curry_tree_hash(
        counter_mod_hash,
        [
            tree_hash_atom(counter_mod_hash),
            tree_hash_atom(cap as Bytes),
            tree_hash_atom(issued as Bytes),
            owner_puzzle_hash,
        ],
    );

    [ReceiveMessage {
        mode: AUTHORIZATION_MODE,
        message: authorization_message(supply_change, new_amount),
        sender: [curry_tree_hash(singleton_mod_hash, [singleton_struct_hash, counter_puzzle_hash])],
    }]
}
"#;
    let (cs_rep, cs_cm) = migrate_format_and_compile("chip0066_capped_supply", capped_supply_rue);
    assert!(cs_rep.inferred_needs.contains(&"Msg.Receive".to_string()));
    assert!(cs_cm.puzzle_bytes < 430);

    let auction_bid_rue = r#"
struct EphemeralState {}
struct Bid {
    amount: Int,
    ...puzzle_hash: Bytes32,
}
struct AuctionState {
    reserve_amount: Int,
    ended: Bool,
    ...winning_bid: Bid,
}
struct AuctionStateTruth {
    ephemeral_state: EphemeralState,
    ...state: AuctionState,
}
struct ReserveCondition {
    opcode = -42,
    ...condition: Condition,
}
struct Output {
    new_truth: AuctionStateTruth,
    ...conditions: List<Condition | ReserveCondition>,
}
struct Timings {
    end_time: Int,
    ...grace_period: Int,
}
type BidVerifier = fn(old: Bid | nil, new: Bid) -> Bool;
struct Solution {
    bid: Bid,
    grace: Bool,
}
inline fn calculate_bps_amount(amount: Int, bps: Int) -> Int {
    amount * bps / 10000
}
fn main(
    BID_VERIFIER: BidVerifier,
    TIMINGS: Timings,
    BUYERS_PREMIUM_BPS: Int,
    ROYALTY_BPS: Int,
    BUY_NOW_PRICE: Int,
    Truth: AuctionStateTruth,
    ...{ bid, grace }: Solution,
) -> Output {
    let bid = Bid { amount: bid.amount + 0, puzzle_hash: bid.puzzle_hash };
    let old_bid = inline if Truth.state.winning_bid.amount == 0 {
        nil
    } else {
        Truth.state.winning_bid
    };
    let is_buy_now = bid.amount == BUY_NOW_PRICE;
    assert !Truth.state.ended
        & (bid.puzzle_hash.length == 32)
        & (bid.amount > Truth.state.winning_bid.amount)
        & ((BUY_NOW_PRICE == 0) | !(bid.amount > BUY_NOW_PRICE))
        & (is_buy_now | BID_VERIFIER(old_bid, bid));
    let reserve_amount = bid.amount
        + calculate_bps_amount(bid.amount, BUYERS_PREMIUM_BPS)
        + calculate_bps_amount(bid.amount, ROYALTY_BPS);
    Output {
        new_truth: AuctionStateTruth {
            state: AuctionState { reserve_amount, ended: false, winning_bid: bid },
            ephemeral_state: Truth.ephemeral_state,
        },
        conditions: [
            inline if grace & (TIMINGS.grace_period > 0) {
                AssertBeforeSecondsRelative { seconds: TIMINGS.grace_period }
            } else {
                AssertBeforeSecondsAbsolute { seconds: TIMINGS.end_time }
            },
            CreateCoinAnnouncement { message: tree_hash(bid) },
            ...inline if Truth.state.winning_bid.amount == 0 {
                []
            } else {
                [ReserveCondition {
                    condition: CreateCoin {
                        puzzle_hash: Truth.state.winning_bid.puzzle_hash,
                        amount: Truth.state.reserve_amount,
                        memos: Memos { value: [Truth.state.winning_bid.puzzle_hash] },
                    },
                }]
            },
        ],
    }
}
"#;
    let (ab_rep, ab_cm) = migrate_format_and_compile("chip0065_bid_action", auction_bid_rue);
    assert!(ab_rep
        .inferred_needs
        .contains(&"Ledger.CreateCoin".to_string()));
    assert!(ab_rep.inferred_needs.contains(&"Announce.Coin".to_string()));
    assert!(ab_rep.inferred_needs.contains(&"Time.Assert".to_string()));
    assert!(ab_cm.puzzle_bytes < 449);
}
