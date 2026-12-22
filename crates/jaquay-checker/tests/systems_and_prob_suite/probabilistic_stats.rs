//! Severe verification oracles for exact probabilistic & statistical branch-mass analysis (#14):
//! 1. Analytical hypergeometric oracle on `examples/showcase/deck_of_fates.jaq`
//! 2. Independent brute-force memoryless-policy + exact Gaussian elimination `proptest` oracle
//!    falsifying Sound Interval Value Iteration (`reach_prob_min`, `reach_prob_max`, `induce_dtmc`)
//!    across random cyclic MDPs with Maximal End Components
//! 3. Weighted chance branches (`weight w`), inline check `prob p/q`, declarative `prob_min`,
//!    `prob_max`, `choice_impact` (TV + MI), and fail-closed `BoundedUnknown` on truncation.

use jaquay_checker::{
    CheckConfig, MdpAction, MdpModel, PlayerActionKey, PolicyKind, StatsConfig, Verdict,
    analyze_program_stats, check_program,
};
use jaquay_ir::{IrExpr, compile_program};
use jaquay_lang::{parse_program, parse_program_file};
use proptest::prelude::*;
use std::collections::VecDeque;
use std::path::Path;

/// Independent exact DTMC reachability solver via backward reachability + Gaussian elimination
/// with partial pivoting (completely independent of Sound Interval Value Iteration!).
fn exact_dtmc_reach_gaussian(trans: &[Vec<(usize, f64)>], targets: &[bool]) -> Vec<f64> {
    let n = trans.len();
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, edges) in trans.iter().enumerate() {
        for &(v, p) in edges {
            if p > 0.0 {
                rev[v].push(u);
            }
        }
    }
    let mut can_reach = targets.to_vec();
    let mut q: VecDeque<usize> = (0..n).filter(|&s| targets[s]).collect();
    while let Some(u) = q.pop_front() {
        for &p in &rev[u] {
            if !can_reach[p] {
                can_reach[p] = true;
                q.push_back(p);
            }
        }
    }

    // Unknown states: those that can reach target and are not already target.
    let unknowns: Vec<usize> = (0..n).filter(|&s| can_reach[s] && !targets[s]).collect();
    let mut out = vec![0.0f64; n];
    for s in 0..n {
        if targets[s] {
            out[s] = 1.0;
        }
    }
    let m = unknowns.len();
    if m == 0 {
        return out;
    }
    let mut pos = vec![usize::MAX; n];
    for (idx, &s) in unknowns.iter().enumerate() {
        pos[s] = idx;
    }
    // Solve (I - P_UU) x = P_UT * 1
    let mut a = vec![vec![0.0f64; m + 1]; m];
    for (row, &s) in unknowns.iter().enumerate() {
        a[row][row] = 1.0;
        for &(t, p) in &trans[s] {
            if targets[t] {
                a[row][m] += p;
            } else if pos[t] != usize::MAX {
                a[row][pos[t]] -= p;
            }
        }
    }
    for col in 0..m {
        let mut piv = col;
        for r in (col + 1)..m {
            if a[r][col].abs() > a[piv][col].abs() {
                piv = r;
            }
        }
        a.swap(col, piv);
        let diag = a[col][col];
        if diag.abs() < 1e-14 {
            continue;
        }
        for cell in &mut a[col][col..=m] {
            *cell /= diag;
        }
        let piv_row = a[col].clone();
        for (r, row) in a.iter_mut().enumerate().take(m) {
            if r != col {
                let f = row[col];
                if f.abs() > 0.0 {
                    for (cell, &pv) in row[col..=m].iter_mut().zip(&piv_row[col..=m]) {
                        *cell -= f * pv;
                    }
                }
            }
        }
    }
    for (row, &s) in unknowns.iter().enumerate() {
        out[s] = a[row][m].clamp(0.0, 1.0);
    }
    out
}

/// Generates a random finite MDP with `n` states, `1..=3` actions per state (some cyclic / MEC-forming),
/// and a non-empty target mask, and checks `reach_prob_min` and `reach_prob_max` against exhaustive
/// enumeration of ALL memoryless deterministic policies solved by exact Gaussian elimination!
fn random_mdp_strategy() -> impl Strategy<Value = (MdpModel, Vec<bool>)> {
    (3usize..=5usize).prop_flat_map(|n| {
        let target_mask = prop::collection::vec(any::<bool>(), n);
        // For each state, 1..=3 actions; each action has 1..=3 weighted transitions.
        let actions_strat = prop::collection::vec(
            prop::collection::vec(
                prop::collection::vec((0..n, 1u32..=10u32), 1..=3),
                1..=3,
            ),
            n,
        );
        (Just(n), target_mask, actions_strat).prop_map(|(n, mut targets, raw_acts)| {
            // Ensure at least one target and one non-target state so problems are non-trivial.
            targets[n - 1] = true;
            targets[0] = false;
            let mut actions = Vec::with_capacity(n);
            for (s, s_acts) in raw_acts.into_iter().enumerate() {
                if targets[s] {
                    // Make targets absorbing (or allow actions; reachability stops at targets).
                    actions.push(Vec::new());
                    continue;
                }
                let mut m_acts = Vec::new();
                for (ai, raw_tr) in s_acts.into_iter().enumerate() {
                    let mut agg = std::collections::BTreeMap::new();
                    let mut tot = 0.0f64;
                    for (t, w) in raw_tr {
                        *agg.entry(t).or_insert(0.0) += w as f64;
                        tot += w as f64;
                    }
                    let transitions = agg.into_iter().map(|(t, w)| (t, w / tot)).collect();
                    m_acts.push(MdpAction {
                        key: PlayerActionKey::Action {
                            action_id: ai as u16,
                            args: Vec::new(),
                        },
                        transitions,
                    });
                }
                actions.push(m_acts);
            }
            let mdp = MdpModel::from_raw_for_test(n, actions);
            (mdp, targets)
        })
    })
}

// Helper trait to construct arbitrary MDPs in tests cleanly via `StateGraph`-free path?
// Wait: MdpModel has private `parent_region`, so let's test via real `.jaq` OR construct MdpModel
// with a public constructor `MdpModel::new(num_states, init_states, actions)`!
trait MdpTestCtor {
    fn from_raw_for_test(n: usize, actions: Vec<Vec<MdpAction>>) -> MdpModel;
}

impl MdpTestCtor for MdpModel {
    fn from_raw_for_test(n: usize, actions: Vec<Vec<MdpAction>>) -> MdpModel {
        MdpModel::from_actions(n, vec![0], actions)
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(80))]

    #[test]
    fn proptest_sound_interval_vi_brackets_exact_all_policies_gaussian_oracle(
        (mdp, targets) in random_mdp_strategy()
    ) {
        let n = mdp.num_states;
        let eps = 1e-9;
        let p_min = mdp.reach_prob_min(&targets, eps, 50_000).expect("P_min converges");
        let p_max = mdp.reach_prob_max(&targets, eps, 50_000).expect("P_max converges");
        let dtmc = mdp.induce_dtmc(PolicyKind::Uniform);
        let p_pol = dtmc.reach_prob_max(&targets, eps, 50_000).expect("DTMC converges");

        // Enumerate ALL memoryless deterministic policies and solve each via exact Gaussian elimination!
        let mut choice_counts = vec![1usize; n];
        for (s, slot) in choice_counts.iter_mut().enumerate() {
            if !mdp.actions[s].is_empty() {
                *slot = mdp.actions[s].len();
            }
        }
        let total_policies: usize = choice_counts.iter().product();
        let mut exact_min = vec![1.0f64; n];
        let mut exact_max = vec![0.0f64; n];

        for mut idx in 0..total_policies {
            let mut trans = vec![Vec::new(); n];
            for s in 0..n {
                let k = choice_counts[s];
                let a = idx % k;
                idx /= k;
                if !mdp.actions[s].is_empty() {
                    trans[s] = mdp.actions[s][a].transitions.clone();
                }
            }
            let vals = exact_dtmc_reach_gaussian(&trans, &targets);
            for s in 0..n {
                if vals[s] < exact_min[s] {
                    exact_min[s] = vals[s];
                }
                if vals[s] > exact_max[s] {
                    exact_max[s] = vals[s];
                }
            }
        }

        // Exact DTMC under uniform policy via Gaussian elimination
        let uniform_trans: Vec<Vec<(usize, f64)>> = (0..n)
            .map(|s| {
                if dtmc.actions[s].is_empty() {
                    Vec::new()
                } else {
                    dtmc.actions[s][0].transitions.clone()
                }
            })
            .collect();
        let exact_pol = exact_dtmc_reach_gaussian(&uniform_trans, &targets);

        for s in 0..n {
            // Sound bracketing invariants:
            prop_assert!(
                p_min[s].lo - 1e-7 <= exact_min[s] && exact_min[s] <= p_min[s].hi + 1e-7,
                "state {s}: P_min [{}, {}] failed to bracket exact Gaussian min {}",
                p_min[s].lo, p_min[s].hi, exact_min[s]
            );
            prop_assert!(
                p_max[s].lo - 1e-7 <= exact_max[s] && exact_max[s] <= p_max[s].hi + 1e-7,
                "state {s}: P_max [{}, {}] failed to bracket exact Gaussian max {}",
                p_max[s].lo, p_max[s].hi, exact_max[s]
            );
            prop_assert!(
                p_pol[s].lo - 1e-7 <= exact_pol[s] && exact_pol[s] <= p_pol[s].hi + 1e-7,
                "state {s}: DTMC [{}, {}] failed to bracket exact Gaussian uniform {}",
                p_pol[s].lo, p_pol[s].hi, exact_pol[s]
            );
            // Monotonicity: 0 <= P_min <= P_policy <= P_max <= 1
            prop_assert!(p_min[s].lo <= p_pol[s].hi + 1e-7);
            prop_assert!(p_pol[s].lo <= p_max[s].hi + 1e-7);
        }
    }
}

#[test]
fn analytical_hypergeometric_oracle_on_deck_of_fates() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/showcase/deck_of_fates.jaq");
    let ast = parse_program_file(&path).unwrap();
    let prog = compile_program(&ast).unwrap();

    // Compile `--when reading_done` and `--target first_card == Sun || second_card == Sun`
    let mut ast_ext = ast.clone();
    ast_ext.properties.extend(
        parse_program(
            "invariant __w: reading_done; invariant __t: first_card == Sun || second_card == Sun;",
        )
        .unwrap()
        .properties,
    );
    let c_ext = compile_program(&ast_ext).unwrap();
    let len = c_ext.properties.len();
    let when_expr = match &c_ext.properties[len - 2] {
        jaquay_ir::IrProperty::Invariant { expr, .. } => expr.clone(),
        _ => unreachable!(),
    };
    let sun_expr = match &c_ext.properties[len - 1] {
        jaquay_ir::IrProperty::Invariant { expr, .. } => expr.clone(),
        _ => unreachable!(),
    };

    let v1 = prog.vars.iter().find(|v| v.name == "first_card").unwrap();
    let v2 = prog.vars.iter().find(|v| v.name == "second_card").unwrap();
    let vars = vec![
        (v1.name.clone(), IrExpr::Var(v1.id), v1.ty.clone()),
        (v2.name.clone(), IrExpr::Var(v2.id), v2.ty.clone()),
    ];

    let report = analyze_program_stats(
        &prog,
        StatsConfig::default(),
        Some(("SunDrawn", &sun_expr)),
        Some(("reading_done", &when_expr)),
        &vars,
    )
    .unwrap();

    assert!(!report.truncated);
    // 1. P(Sun in 2 draws without replacement from 5 cards) = 2/5 = 0.40 EXACTLY!
    let tgt = report.target_summary.as_ref().unwrap();
    assert!(
        (tgt.policy_prob.mid() - 0.4).abs() < 1e-8
            && (tgt.mdp_min.mid() - 0.4).abs() < 1e-8
            && (tgt.mdp_max.mid() - 0.4).abs() < 1e-8,
        "expected exact 2/5 = 0.40, got {tgt:?}"
    );

    // 2. All 20 ordered pairs have exact probability mass 1/20 = 0.05 and sum to 1.0!
    assert_eq!(report.outcome_masses.len(), 20);
    assert!(
        (report.total_policy_outcome_mass.mid() - 1.0).abs() < 1e-7,
        "conservation violated: {:?}",
        report.total_policy_outcome_mass
    );
    for om in &report.outcome_masses {
        assert!(
            (om.policy_prob.mid() - 0.05).abs() < 1e-8
                && (om.mdp_min.mid() - 0.05).abs() < 1e-8
                && (om.mdp_max.mid() - 0.05).abs() < 1e-8,
            "pair {:?} expected 0.05, got {:?}",
            om.tuple,
            om
        );
    }

    // 3. All 20 reaction `<<match>>` arms have exact hitting probability 0.05!
    assert_eq!(report.match_arm_masses.len(), 20);
    for arm in &report.match_arm_masses {
        assert!(
            (arm.policy_hit_prob.mid() - 0.05).abs() < 1e-8
                && (arm.mdp_max_hit_prob.mid() - 0.05).abs() < 1e-8,
            "arm {} expected 0.05, got {:?}",
            arm.pattern_label,
            arm
        );
    }
}

#[test]
fn weighted_nondet_check_prob_declarative_properties_and_truncation_fail_closed() {
    let src = r#"
region Arena;
enum Outcome { Unresolved, CritWin, SafeWin, Defeat }

state {
    location: region = Arena;
    done: bool = false;
    outcome: Outcome = Unresolved;
    chose_risk: bool = false;
}

action SafeRoute() {
    requires !done;
    modifies done, outcome;
    nondet {
        Hit weight 3 => { outcome = SafeWin; done = true; }
        Miss weight 1 => { outcome = Defeat; done = true; }
    }
}

title: RiskyDuel
location: Arena
requires: !done
modifies: done, outcome, chose_risk
---
-> Gamble everything <<red_check Gamble prob 2/5>>
    <<pass>>
        <<set chose_risk = true>>
        <<set outcome = CritWin>>
        <<set done = true>>
    <<fail>>
        <<set chose_risk = true>>
        <<set outcome = Defeat>>
        <<set done = true>>
    <<endcheck>>
===

// Optimal player takes SafeRoute -> P_max(Win) = 3/4 = 0.75; worst-case player takes RiskyDuel -> P_min(Win) = 2/5 = 0.40!
prob_max OptimalWinAtLeast75: (outcome == SafeWin || outcome == CritWin) >= 3/4;
prob_max OptimalWinAtMost75: (outcome == SafeWin || outcome == CritWin) <= 3/4;
prob_min WorstWinAtLeast40: (outcome == SafeWin || outcome == CritWin) >= 2/5;
prob_min WorstWinAtMost40: (outcome == SafeWin || outcome == CritWin) <= 2/5;
prob_max ImpossibleNinety: (outcome == SafeWin || outcome == CritWin) >= 9/10;
choice_impact RiskVsSafe: chose_risk vs !chose_risk at done over (outcome) min_tv 1/2;
"#;

    let prog = compile_program(&parse_program(src).unwrap()).unwrap();
    let rep = check_program(&prog, CheckConfig { max_states: 1000 });
    assert!(!rep.overall_pass, "ImpossibleNinety should fail");

    let verdict_of = |name: &str| {
        rep.properties
            .iter()
            .find(|p| p.name == name)
            .unwrap()
            .verdict
            .clone()
    };
    assert_eq!(verdict_of("OptimalWinAtLeast75"), Verdict::Pass);
    assert_eq!(verdict_of("OptimalWinAtMost75"), Verdict::Pass);
    assert_eq!(verdict_of("WorstWinAtLeast40"), Verdict::Pass);
    assert_eq!(verdict_of("WorstWinAtMost40"), Verdict::Pass);
    assert_eq!(verdict_of("ImpossibleNinety"), Verdict::Fail);
    assert_eq!(verdict_of("RiskVsSafe"), Verdict::Pass);

    // Truncated exploration MUST fail closed with BoundedUnknown (never a false Pass)!
    let trunc = check_program(&prog, CheckConfig { max_states: 2 });
    assert!(trunc.truncated);
    assert_eq!(
        trunc
            .properties
            .iter()
            .find(|p| p.name == "OptimalWinAtLeast75")
            .unwrap()
            .verdict
            .clone(),
        Verdict::BoundedUnknown
    );
}

#[test]
fn glass_parliament_vs_illusion_bug_choice_impact_tv_and_mi() {
    let good_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/showcase/glass_parliament.jaq");
    let good_prog = compile_program(&parse_program_file(&good_path).unwrap()).unwrap();
    let good_stats =
        analyze_program_stats(&good_prog, StatsConfig::default(), None, None, &[]).unwrap();
    assert!(!good_stats.truncated);
    let fm = good_stats
        .choice_impacts
        .iter()
        .find(|c| c.name == "FactionMatters")
        .unwrap();
    assert!(
        (fm.tv_distance - 1.0).abs() < 1e-7,
        "disjoint faction rulings must have TV == 1.0, got {}",
        fm.tv_distance
    );
    assert!(
        (fm.mutual_info_bits - 1.0).abs() < 1e-6,
        "symmetric disjoint faction rulings must have MI == 1.0 bit, got {}",
        fm.mutual_info_bits
    );

    // Illusion-of-choice bug collapses Ledger rulings -> strictly lower TV & MI!
    let bug_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/showcase/glass_parliament_illusion_bug.jaq");
    let bug_prog = compile_program(&parse_program_file(&bug_path).unwrap()).unwrap();
    let bug_stats =
        analyze_program_stats(&bug_prog, StatsConfig::default(), None, None, &[]).unwrap();
    let bug_fm = bug_stats
        .choice_impacts
        .iter()
        .find(|c| c.name == "FactionMatters")
        .unwrap();
    assert!(
        bug_fm.tv_distance < 0.9,
        "illusion-of-choice bug must show TV < 1.0, got {}",
        bug_fm.tv_distance
    );
    assert!(
        bug_fm.mutual_info_bits < 0.9,
        "illusion-of-choice bug must show MI < 1.0 bit, got {}",
        bug_fm.mutual_info_bits
    );
}
