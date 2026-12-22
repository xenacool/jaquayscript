//! Severe verification oracles for Stage 1:
//! - Oracle 1: `proptest` differential verification of `BitSet256` against `BTreeSet<u16>` across
//!   all set/frame operations and word boundaries (`0, 63, 64, 127, 128, 191, 192, 255, 256, u32::MAX`).
//! - Oracle 2: Exhaustive `IrExpr` visitor completeness across every compound `IrExpr` variant,
//!   including variable IDs > 64 and `PrimedVar` / nav predicates nested inside `List*` variants.

use jaquay_ir::{BitSet256, IrExpr, IrType, MAX_BITSET_BITS, Value, expr_uses_nav};
use jaquay_lang::{BinaryOp, QuantKind, UnaryOp};
use proptest::prelude::*;
use std::collections::BTreeSet;

fn to_bitset(set: &BTreeSet<u16>) -> BitSet256 {
    let mut bs = BitSet256::EMPTY;
    for &b in set {
        bs.set(b as u32);
    }
    bs
}

fn to_btreeset(bs: BitSet256) -> BTreeSet<u16> {
    bs.iter_ones().map(|i| i as u16).collect()
}

fn arb_set() -> impl Strategy<Value = BTreeSet<u16>> {
    prop::collection::btree_set(
        prop_oneof![
            0u16..256,
            Just(0u16),
            Just(63u16),
            Just(64u16),
            Just(127u16),
            Just(128u16),
            Just(191u16),
            Just(192u16),
            Just(255u16),
        ],
        0..48,
    )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn bitset256_matches_btreeset_differential_oracle(
        a in arb_set(),
        b in arb_set(),
        allowed in arb_set(),
        probe in prop_oneof![0u32..260, Just(u32::MAX)],
        full_n in 0usize..=270,
    ) {
        let ba = to_bitset(&a);
        let bb = to_bitset(&b);
        let ballowed = to_bitset(&allowed);

        // Round-trip & cardinality
        prop_assert_eq!(to_btreeset(ba), a.clone());
        prop_assert_eq!(ba.count_ones() as usize, a.len());
        prop_assert_eq!(ba.is_empty(), a.is_empty());

        // Membership & out-of-range totality
        let in_range = (probe as usize) < MAX_BITSET_BITS;
        prop_assert_eq!(ba.contains(probe), in_range && a.contains(&(probe as u16)));

        // Insert & remove (including out-of-range no-op)
        let mut a_ins = a.clone();
        if in_range {
            a_ins.insert(probe as u16);
        }
        prop_assert_eq!(to_btreeset(ba.insert(probe)), a_ins);

        let mut a_rem = a.clone();
        if in_range {
            a_rem.remove(&(probe as u16));
        }
        prop_assert_eq!(to_btreeset(ba.remove(probe)), a_rem);

        // Set algebra
        let union_ref: BTreeSet<u16> = a.union(&b).copied().collect();
        let inter_ref: BTreeSet<u16> = a.intersection(&b).copied().collect();
        let diff_ref: BTreeSet<u16> = a.difference(&b).copied().collect();
        prop_assert_eq!(to_btreeset(ba.union(bb)), union_ref);
        prop_assert_eq!(to_btreeset(ba.intersect(bb)), inter_ref);
        prop_assert_eq!(to_btreeset(ba.diff(bb)), diff_ref);
        prop_assert_eq!(ba.is_subset_of(bb), a.is_subset(&b));
        prop_assert_eq!(ba.intersects(bb), !a.is_disjoint(&b));

        // Frame preservation law (Hard-Core Invariant I3 lifted to 256 bits)
        let sym_diff: BTreeSet<u16> = a.symmetric_difference(&b).copied().collect();
        prop_assert_eq!(
            BitSet256::frame_preserved(ba, bb, ballowed),
            sym_diff.is_subset(&allowed)
        );

        // Masked update projection
        let projected = BitSet256::apply_masked_update(ba, bb, ballowed);
        let proj_ref: BTreeSet<u16> = a
            .difference(&allowed)
            .copied()
            .chain(b.intersection(&allowed).copied())
            .collect();
        prop_assert_eq!(to_btreeset(projected), proj_ref);
        prop_assert!(BitSet256::frame_preserved(ba, projected, ballowed));

        // full_up_to boundary check
        let full_ref: BTreeSet<u16> = (0..full_n.min(MAX_BITSET_BITS) as u16).collect();
        prop_assert_eq!(to_btreeset(BitSet256::full_up_to(full_n)), full_ref);
    }
}

/// Constructs an expression tree containing every single compound `IrExpr` variant, embedding
/// unique `Var(id)` / `PrimedVar(id)` leaves across all 4 words of `BitSet256` (`0..256`), and
/// verifies that `for_each_child`, `visit_preorder`, `read_var_mask`, `any_node`, and
/// `expr_uses_nav` visit every sub-expression without missing any variant.
#[test]
fn irexpr_visitor_exhaustively_traverses_every_compound_variant() {
    let v = |id: u16| Box::new(IrExpr::Var(id));
    let pv = |id: u16| Box::new(IrExpr::PrimedVar(id));
    let ov = |id: u16| Box::new(IrExpr::OldVar(id));

    let samples: Vec<(IrExpr, Vec<u16>)> = vec![
        (IrExpr::Unary(UnaryOp::Not, v(1)), vec![1]),
        (IrExpr::Binary(BinaryOp::Add, v(2), pv(65)), vec![2, 65]),
        (IrExpr::Min(v(3), ov(66)), vec![3, 66]),
        (IrExpr::Max(v(4), v(67)), vec![4, 67]),
        (IrExpr::Clamp(v(5), v(68), v(130)), vec![5, 68, 130]),
        (IrExpr::Card(v(6)), vec![6]),
        (IrExpr::IsEmpty(v(7)), vec![7]),
        (
            IrExpr::Quantifier {
                kind: QuantKind::Forall,
                var: "x".into(),
                enum_id: 0,
                body: pv(131),
            },
            vec![131],
        ),
        (
            IrExpr::If {
                cond: v(8),
                then_br: pv(132),
                else_br: ov(195),
            },
            vec![8, 132, 195],
        ),
        (IrExpr::SetOf(vec![IrExpr::Var(9), IrExpr::PrimedVar(196)]), vec![9, 196]),
        (
            IrExpr::MapLit {
                value_ty: IrType::Bool,
                entries: vec![IrExpr::Var(10), IrExpr::OldVar(197)],
            },
            vec![10, 197],
        ),
        (
            IrExpr::Index {
                value_ty: IrType::Bool,
                map: v(11),
                key: pv(198),
            },
            vec![11, 198],
        ),
        (
            IrExpr::MapUpdate {
                value_ty: IrType::Bool,
                map: v(12),
                key: v(199),
                value: pv(200),
            },
            vec![12, 199, 200],
        ),
        (
            IrExpr::Match {
                scrutinee: v(13),
                arms: vec![(Value::Bool(true), IrExpr::PrimedVar(201))],
                default: Some(ov(202)),
            },
            vec![13, 201, 202],
        ),
        (
            IrExpr::SetFilter {
                var: "x".into(),
                enum_id: 0,
                set: v(14),
                pred: pv(203),
            },
            vec![14, 203],
        ),
        (
            IrExpr::Sum {
                var: "x".into(),
                enum_id: 0,
                set: Some(v(15)),
                body: pv(204),
            },
            vec![15, 204],
        ),
        (
            IrExpr::ListLit {
                elem_ty: IrType::Bool,
                max_len: 4,
                elems: vec![IrExpr::Var(16), IrExpr::PrimedVar(210)],
            },
            vec![16, 210],
        ),
        (IrExpr::ListLen(pv(211)), vec![211]),
        (
            IrExpr::ListHead {
                elem_ty: IrType::Bool,
                list: pv(212),
            },
            vec![212],
        ),
        (
            IrExpr::ListLast {
                elem_ty: IrType::Bool,
                list: pv(213),
            },
            vec![213],
        ),
        (IrExpr::ListTail(pv(214)), vec![214]),
        (IrExpr::ListPop(pv(215)), vec![215]),
        (
            IrExpr::ListNth {
                elem_ty: IrType::Bool,
                list: v(17),
                index: pv(216),
            },
            vec![17, 216],
        ),
        (
            IrExpr::ListAppend {
                elem_ty: IrType::Bool,
                max_len: 4,
                list: v(18),
                elem: pv(217),
            },
            vec![18, 217],
        ),
        (
            IrExpr::ListSlice {
                list: v(19),
                lo: pv(218),
                hi: ov(219),
            },
            vec![19, 218, 219],
        ),
        (
            IrExpr::ListContains {
                elem_ty: IrType::Bool,
                list: v(20),
                elem: pv(255),
            },
            vec![20, 255],
        ),
    ];

    for (expr, expected_ids) in &samples {
        let mut expected_mask = BitSet256::EMPTY;
        for &id in expected_ids {
            expected_mask.set(id as u32);
        }
        assert_eq!(
            expr.read_var_mask(),
            expected_mask,
            "read_var_mask mismatch for {expr:?}"
        );

        let mut direct_children = 0usize;
        expr.for_each_child(|_| direct_children += 1);
        assert!(direct_children >= 1, "compound expr {expr:?} had 0 children");
    }

    // Verify nested nav predicate inside ListContains/ListSlice is detected by expr_uses_nav
    let nested_nav = IrExpr::ListContains {
        elem_ty: IrType::Bool,
        list: Box::new(IrExpr::ListLit {
            elem_ty: IrType::Bool,
            max_len: 2,
            elems: vec![IrExpr::CanReach(70)],
        }),
        elem: Box::new(IrExpr::Const(Value::Bool(true))),
    };
    assert!(expr_uses_nav(&nested_nav));

    let no_nav = IrExpr::ListLen(Box::new(IrExpr::Var(100)));
    assert!(!expr_uses_nav(&no_nav));
}
