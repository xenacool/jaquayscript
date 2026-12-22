use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn write_temp_jaq(name: &str, content: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("jaquay_economy_cli_tests");
    fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join(name);
    fs::write(&path, content).expect("write temp jaq");
    path
}

#[test]
fn cli_economy_json_flags_broken_and_passes_fixed_spec() {
    let bin = env!("CARGO_BIN_EXE_jaquay");

    let broken = r#"
enum Curio { BronzeSeal, Bauble }

region Square, Sanctum, Archive;

state {
    loc: region = Square;
    coins: int[0..10] = 5;
    bag: set<Curio> = {BronzeSeal};
    entered: bool = false;
    rescued: bool = false;
    lore_found: bool = false;
}

navmap {
    edge Square -> Sanctum when entered;
    edge Sanctum <-> Archive when (BronzeSeal in bag);
}

action BuyBauble() {
    requires at(Square) && !entered && (Bauble !in bag) && coins >= 3;
    modifies coins, bag;
    coins -= 3;
    bag = bag union {Bauble};
}

action SellBauble() {
    requires at(Square) && !entered && (Bauble in bag) && coins <= 6;
    modifies coins, bag;
    coins += 4;
    bag = bag diff {Bauble};
}

action SellSeal() {
    requires at(Square) && !entered && (BronzeSeal in bag) && coins <= 8;
    modifies coins, bag;
    coins += 2;
    bag = bag diff {BronzeSeal};
}

action EnterSanctum() {
    requires at(Square) && !entered;
    modifies entered;
    entered = true;
}

action RescueHostage() {
    requires at(Sanctum) && !rescued && coins >= 5;
    modifies coins, rescued;
    coins -= 5;
    rescued = true;
}

action ReadArchive() {
    requires at(Archive) && !lore_found;
    modifies lore_found;
    lore_found = true;
}

reachable Rescued: rescued;
reachable LoreFound: lore_found;
"#;

    let broken_path = write_temp_jaq("broken_economy.jaq", broken);
    let out = Command::new(bin)
        .args(["economy", broken_path.to_str().unwrap(), "--json"])
        .output()
        .expect("run jaquay economy");
    assert_eq!(
        out.status.code(),
        Some(1),
        "broken economy must exit 1; stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON output from jaquay economy");
    assert_eq!(v["overall_pass"], false);
    assert!(
        !v["spend_softlocks"].as_array().unwrap().is_empty(),
        "expected spend_softlocks in JSON"
    );
    assert!(
        !v["disposable_key_items"].as_array().unwrap().is_empty(),
        "expected disposable_key_items in JSON"
    );
    assert!(
        !v["arbitrage_cycles"].as_array().unwrap().is_empty(),
        "expected arbitrage_cycles in JSON"
    );

    let fixed = r#"
enum Curio { BronzeSeal, Bauble }

region Square, Sanctum, Archive;

state {
    loc: region = Square;
    coins: int[0..10] = 5;
    bag: set<Curio> = {BronzeSeal};
    rescued: bool = false;
    lore_found: bool = false;
}

navmap {
    edge Square <-> Sanctum when true;
    edge Sanctum <-> Archive when (BronzeSeal in bag);
}

action BuyBauble() {
    requires at(Square) && (Bauble !in bag) && coins >= 4;
    modifies coins, bag;
    coins -= 4;
    bag = bag union {Bauble};
}

action SellBauble() {
    requires at(Square) && (Bauble in bag) && coins <= 7;
    modifies coins, bag;
    coins += 3;
    bag = bag diff {Bauble};
}

action RescueHostage() {
    requires at(Sanctum) && !rescued;
    modifies rescued;
    rescued = true;
}

action ReadArchive() {
    requires at(Archive) && !lore_found;
    modifies lore_found;
    lore_found = true;
}

reachable Rescued: rescued;
reachable LoreFound: lore_found;
"#;

    let fixed_path = write_temp_jaq("fixed_economy.jaq", fixed);
    let out_fixed = Command::new(bin)
        .args(["economy", "--json", fixed_path.to_str().unwrap()])
        .output()
        .expect("run jaquay economy on fixed spec");
    assert_eq!(
        out_fixed.status.code(),
        Some(0),
        "fixed economy must exit 0; stdout={}\nstderr={}",
        String::from_utf8_lossy(&out_fixed.stdout),
        String::from_utf8_lossy(&out_fixed.stderr)
    );
    let vf: serde_json::Value =
        serde_json::from_slice(&out_fixed.stdout).expect("valid JSON on fixed spec");
    assert_eq!(vf["overall_pass"], true);
    assert!(vf["spend_softlocks"].as_array().unwrap().is_empty());
    assert!(vf["disposable_key_items"].as_array().unwrap().is_empty());
    assert!(vf["arbitrage_cycles"].as_array().unwrap().is_empty());

    // Error path: unknown resource variable must fail cleanly with exit 1.
    let err_out = Command::new(bin)
        .args([
            "economy",
            fixed_path.to_str().unwrap(),
            "--resources",
            "nonexistent_var",
        ])
        .output()
        .expect("run jaquay economy with invalid resource");
    assert_eq!(err_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&err_out.stderr).contains("unknown resource variable"),
        "expected clean error message, stderr={}",
        String::from_utf8_lossy(&err_out.stderr)
    );
}
