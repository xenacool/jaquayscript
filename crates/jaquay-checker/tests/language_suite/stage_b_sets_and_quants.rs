use jaquay_checker::{
    CheckConfig, CheckOptions, SymbolicConfig, check_program, check_program_symbolic,
    check_program_with_options,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse");
    compile_program(&ast).expect("compile")
}

fn compile_err(src: &str) -> String {
    let ast = parse_program(src).expect("parse");
    compile_program(&ast)
        .expect_err("expected compile error")
        .to_string()
}

#[test]
fn set_of_regions_and_region_quantifiers_match_explicit_and_symbolic() {
    let src = r#"
        region Camp, Woods, Shrine, Peak;
        state {
            loc: region = Camp;
            visited_r: set<Region> = {Camp};
            beacons: set<Region> = {};
        }
        navmap {
            edge Camp <-> Woods when true;
            edge Woods <-> Shrine when true;
            edge Shrine <-> Peak when (Woods in beacons);
        }
        action MarkRegion() {
            requires !(loc in visited_r) || !(loc in beacons);
            modifies visited_r, beacons;
            visited_r = visited_r union {loc};
            if !at(Camp) {
                beacons = beacons union {loc};
            }
        }
        action FastTravel() {
            requires card(visited_r) >= 2;
            modifies loc;
            choose dest in (visited_r diff {loc}) {
                loc = dest;
            }
        }
        invariant BeaconsSubsetVisited: beacons subset visited_r;
        invariant CampAlwaysVisited: Camp in visited_r;
        invariant FilteredBeaconCount:
            card(filter(visited_r, r => r != Camp)) <= card(visited_r);
        invariant AllRegionsValid:
            forall r in Region :: ((r in beacons) => (r in visited_r));
        invariant EveryBeaconVisited:
            forall r in beacons :: (r in visited_r);
        reachable CanLightPeak: (Peak in beacons) && (exists r in visited_r :: r == Peak);
        no_softlock AlwaysCanReachPeak: AG (!(Peak in beacons) => EF (Peak in beacons));
    "#;
    let prog = compile(src);
    let explicit = check_program(&prog, CheckConfig { max_states: 10_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(explicit.overall_pass, "explicit failed: {explicit:?}");
    assert!(sym.overall_pass, "symbolic failed: {sym:?}");
    assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));
}

#[test]
fn range_quantifiers_sum_fold_filter_and_choose_one_exact_semantics() {
    // Tests:
    // - empty range `5..2` vacuous truth (forall=true, exists=false, count=0, sum=0)
    // - non-empty range `1..4` (sum = 10, count even = 2)
    // - `filter`, `sum`, `fold` (canonical ascending order), `choose_one` (lowest index + fallback)
    let src = r#"
        enum Item { Sword, Shield, Ring, Gem }
        state {
            bag: set<Item> = {};
            weight: map<Item, int[1..4]> = { Sword: 1, Shield: 2, Ring: 3, Gem: 4 };
            picked: Item = Sword;
        }
        action Acquire() {
            requires card(bag) < 4;
            modifies bag, picked;
            choose it in ({Sword, Shield, Ring, Gem} diff bag) {
                bag = bag union {it};
                picked = choose_one(bag, x => weight[x] >= 2, Sword);
            }
        }
        invariant VacuousEmptyRange:
            (forall i in 5..2 :: i == 999)
            && !(exists i in 5..2 :: true)
            && (count i in 5..2 :: true) == 0
            && sum(5..2, i => i) == 0;
        invariant RangeArithmetic:
            sum(1..4, i => i) == 10
            && (count i in 1..4 :: (i % 2) == 0) == 2
            && (forall i in 1..4 :: i >= 1 && i <= 4)
            && (exists i in 1..4 :: i * i == 9);
        invariant HeavyFilterMatchesSum:
            sum(filter(bag, x => weight[x] >= 3), x => weight[x]) <= 7
            && sum(bag, x => weight[x]) <= sum(Item, x => weight[x]);
        invariant FoldCanonicalOrder:
            // With `bag == {Shield, Gem}`, ascending order processes Shield (2) then Gem (4):
            // ((0 * 10 + 2) * 10 + 4) == 24 (whereas reverse order would be 42!).
            (bag == {Shield, Gem}) => (fold(bag, 0, (acc, x) => acc * 10 + weight[x]) == 24);
        invariant ChooseOneLowestIndex:
            // When Shield and Ring are both in bag (both weight >= 2), Shield (idx 1) must beat Ring (idx 2).
            ((Shield in bag) && (Ring in bag)) => (choose_one(bag, x => weight[x] >= 2, Sword) == Shield);
        invariant ChooseOneFallbackWhenNone:
            (bag == {Sword}) => (choose_one(bag, x => weight[x] >= 3, Sword) == Sword);
        reachable AllFourCollected: card(bag) == 4 && sum(bag, x => weight[x]) == 10;
    "#;
    let prog = compile(src);
    let explicit = check_program(&prog, CheckConfig { max_states: 5_000 });
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(explicit.overall_pass, "explicit failed: {explicit:?}");
    assert!(sym.overall_pass, "symbolic failed: {sym:?}");
    assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));
}

#[test]
fn symmetry_gate_allows_symmetric_filter_sum_and_rejects_fold_choose_one() {
    // 1. Permitted under `symmetric enum`: `forall/exists/count` over set, `filter`, `sum`, generalized `choose`.
    let ok_src = r#"
        symmetric enum Brazier { B0, B1, B2, B3 }
        state {
            lit: set<Brazier> = {};
            charge: map<Brazier, int[0..2]> = { _: 0 };
        }
        action LightOne() {
            requires card(lit) < 4;
            modifies lit, charge;
            choose b in Brazier where !(b in lit) {
                lit = lit union {b};
                charge[b] = 2;
            }
        }
        invariant ChargedMatchesLit:
            card(filter(lit, b => charge[b] == 2)) == card(lit)
            && sum(lit, b => charge[b]) == card(lit) * 2
            && (forall b in lit :: charge[b] == 2);
        reachable AllLit: card(lit) == 4 && sum(lit, b => charge[b]) == 8;
    "#;
    let prog = compile(ok_src);
    let full = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 1_000,
            use_symmetry: false,
            use_por: false,
        },
    );
    let reduced = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 1_000,
            use_symmetry: true,
            use_por: false,
        },
    );
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");
    assert!(full.overall_pass);
    assert!(reduced.overall_pass);
    assert!(sym.overall_pass);
    assert_eq!(full.states_explored, 16);
    assert_eq!(reduced.states_explored, 5, "4 symmetric braziers collapse 16 -> 5 orbits");
    assert_eq!(sym.reachable_states_exact, Some(16));

    // 2. Rejected under `symmetric enum` (Hard-Core Invariant I-Q2): `fold`
    let err_fold = compile_err(
        r#"
        symmetric enum Brazier { B0, B1 }
        state { lit: set<Brazier> = {}; }
        invariant Bad: fold(lit, 0, (acc, b) => acc + 1) >= 0;
        "#,
    );
    assert!(err_fold.contains("fold() over symmetric"), "got: {err_fold}");

    // 3. Rejected under `symmetric enum` (Hard-Core Invariant I-Q2): `choose_one`
    let err_choose = compile_err(
        r#"
        symmetric enum Brazier { B0, B1 }
        state { lit: set<Brazier> = {}; }
        invariant Bad: choose_one(lit, b => true, choose_one(lit, c => true, B0)) == B0;
        "#,
    );
    assert!(err_choose.contains("symmetric"), "got: {err_choose}");

    // 4. Rejected range > 64 elements
    let err_range = compile_err(
        r#"
        state { x: int[0..1] = 0; }
        invariant Huge: forall i in 0..100 :: i >= 0;
        "#,
    );
    assert!(err_range.contains("exceeds maximum width of 64"), "got: {err_range}");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn differential_oracle_stage_b_symbolic_matches_explicit(
        w0 in 1i64..=3,
        w1 in 1i64..=3,
        w2 in 1i64..=3,
        thresh in 2i64..=5,
        range_hi in 0i64..=4,
    ) {
        let src = format!(
            r#"
            enum Gem {{ Ruby, Jade, Opal }}
            region R0, R1, R2;
            state {{
                loc: region = R0;
                seen: set<Region> = {{R0}};
                bag: set<Gem> = {{}};
                val: map<Gem, int[1..3]> = {{ Ruby: {w0}, Jade: {w1}, Opal: {w2} }};
                done: bool = false;
            }}
            navmap {{
                edge R0 <-> R1 when true;
                edge R1 <-> R2 when (card(bag) >= 1);
            }}
            action Collect() {{
                requires !done && card(bag) < 3;
                modifies bag, seen;
                seen = seen union {{loc}};
                choose g in ({{Ruby, Jade, Opal}} diff bag) {{
                    bag = bag union {{g}};
                }}
            }}
            action Finish() {{
                requires !done && sum(bag, g => val[g]) >= {thresh} && (exists r in seen :: r == R0);
                modifies done;
                done = true;
            }}
            invariant FilterBound:
                card(filter(bag, g => val[g] >= 2)) <= card(bag);
            invariant FoldMatchesSum:
                fold(bag, 0, (acc, g) => acc + val[g]) == sum(bag, g => val[g]);
            invariant RangeSumBound:
                sum(0..{range_hi}, i => i) == ({range_hi} * ({range_hi} + 1)) / 2;
            invariant ChooseOneInBagOrDefault:
                let best = choose_one(bag, g => val[g] >= 2, Ruby) in
                    (best in bag) || (best == Ruby);
            reachable CanFinish: done;
            no_softlock NoSoftlock: AG (!done => EF done);
            "#
        );

        let prog = compile(&src);
        let explicit = check_program(&prog, CheckConfig { max_states: 20_000 });
        prop_assert!(!explicit.truncated);
        let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic");

        prop_assert_eq!(sym.reachable_states_exact, Some(explicit.states_explored as u128));
        prop_assert_eq!(sym.overall_pass, explicit.overall_pass);
        for (ep, sp) in explicit.properties.iter().zip(sym.properties.iter()) {
            prop_assert_eq!(&ep.verdict, &sp.verdict, "mismatch on {}", ep.name);
            prop_assert!(sp.trace_replayed);
        }
    }
}
