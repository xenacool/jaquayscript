# JaquayScript

**Write branching dialogue, world state, and map connections in one file. Catch softlocks, dead branches, and fake choices automatically before you ship.**

Branching games break in quiet ways. A player buys an optional item early and runs out of gold for the quest door three rooms later. A writer changes a flag and accidentally makes 40 lines of dialogue impossible to reach. Two big story branches split apart, rejoin at a set-piece scene, and silently play the exact same response.

Playtesters catch a handful of paths. JaquayScript checks **every** reachable combination of rooms, items, flags, and dialogue choices automatically, and uses the **same compiled file** to run the dialogue and world rules inside your live game.

---

## See It Catch a Real Bug in 2 Seconds

You don't need any background in Yarn Spinner or formal methods to read a `.jaq` file. Here's a tiny harbor scene with a classic RPG softlock hiding in plain sight:

```text
region Pier, Gatehouse, LanternRoom;

state {
    loc: region = Pier;
    coins: int[0..10] = 5;
    has_key: bool = false;
    beacon_lit: bool = false;
}

navmap {
    edge Pier <-> Gatehouse;
    edge Gatehouse <-> LanternRoom when has_key;
}

title: HarborVendor
location: Pier
modifies: coins
---
Vendor: Care for a brass spyglass? Five coins.
-> Buy the spyglass <<if coins >= 5>> <<once>>
    <<set coins -= 5>>
    Vendor: Fine choice.
-> Keep moving
    Vendor: Safe harbor, then.
===

action BuyLanternKey() {
    requires at(Gatehouse) && !has_key && coins >= 5;
    modifies coins, has_key;
    coins -= 5;
    has_key = true;
}

action LightBeacon() {
    requires at(LanternRoom) && !beacon_lit;
    modifies beacon_lit;
    beacon_lit = true;
}

// Rule: from any state where the beacon isn't lit yet, there must still be a way to light it.
no_softlock AlwaysWinnable: AG (!beacon_lit => EF beacon_lit);
```

Run `jaquay check` on that file. It walks all 14 reachable states and immediately prints the exact playthrough that breaks the game:

```text
[FAIL] AlwaysWinnable (no_softlock) — SOFTLOCK DETECTED at state #4
  (loc=Pier, coins=0, has_key=false, beacon_lit=false) — no valid path to goal remains!
  Counterexample trace (kernel replay verified: true):
     0. <init>                                   => loc=Pier, coins=5, has_key=false, beacon_lit=false
     1. Talk(HarborVendor)                       => loc=Pier, coins=5, has_key=false, beacon_lit=false
     2. Choose(HarborVendor: "Buy the spyglass") => loc=Pier, coins=0, has_key=false, beacon_lit=false
```

The player starts with 5 coins, buys the optional spyglass on the pier, and can never afford the lantern key at the gatehouse. Every counterexample JaquayScript prints is replayed through the actual runtime engine, so you know the bug is real.

---

## Why Use JaquayScript?

Game designer **Jennell Jaquays** pioneered non-linear adventure design ("Jaquaying the dungeon"): multiple entrances, looping maps, secret bypasses, and faction routes reshaped by player choices. Once four or five world variables interact with a spatial map, skill checks, and multi-turn dialogues, the combinations multiply past what any team can track in a spreadsheet.

JaquayScript gives writers and engineers four practical guarantees:

- **One source of truth.** Dialogue (`---` / `===`), map edges (`navmap`), world rules (`action`), and win/safety checks live together in `.jaq` files. Your live game runs the exact same compiled IR (`jaquay-runtime` + `jaquay codegen`) that the checker verifies, so design docs and game code stay in sync.
- **Automatic bug hunting across every path.** Catch unwinnable softlocks, unreachable dialogue nodes, dead choices, broken invariants, and economy or key-item traps before QA ever touches the build.
- **Design audits built for narrative RPGs.** Verify that diverging choices actually change shared set-piece scenes (`meaningful_choice`, `jaquay blindspots`, `jaquay matrix`), check skill-check odds (`jaquay stats`), test whether killing an NPC breaks the main quest (`failsafe_completable`), audit day/time clocks (`jaquay runs`), and inspect clue graphs (`jaquay investigate`).
- **Ready-to-use authoring tools.** Generate typed Rust host code (`jaquay codegen`), checksummed save files, localization CSVs (`jaquay strings`), offline interactive HTML graph profilers (`jaquay graph --format html`), an interactive playtrace simulator (`jaquay sim`), and an editor LSP server (`jaquay lsp`).

Under the hood, the checker scales from small puzzles to million-state worlds (explicit search, symbolic BDDs, compositional zones, slicing, and fuzzing), and its core kernel and proof-carrying certificates are backed by Lean 4 and Google Anneal.

---

## Quickstart

Everything runs locally with Rust (`cargo`).

```bash
# 1. Check a verified mini-dungeon (passes all safety, reachability, and anti-softlock checks)
cargo run --offline --bin jaquay -- check examples/mini_jaquays/dungeon.jaq

# 2. Catch an intentional softlock and inspect the replayed counterexample trace
cargo run --offline --bin jaquay -- check examples/mini_jaquays/dungeon_softlock_bug.jaq

# 3. Play the 2D ASCII demo driven directly by generated JaquayScript host code
cargo run --offline --release --bin jaquay-demo -- --seed 42
```

Want to learn JaquayScript step by step? Start with the [Beginner Tutorial](docs/tutorial/00-index.md) (assumes zero prior Yarn Spinner or formal-methods background).

Want to verify the full workspace (`371` Rust tests, clippy, example checks, and the Lean 4 metatheory + differential oracle)? Run:

```bash
scripts/verify-local.sh --no-anneal
```

---

## Documentation

| Document | What you'll find there |
| :--- | :--- |
| [docs/tutorial/00-index.md](docs/tutorial/00-index.md) | **Start here:** hands-on beginner tutorial (*The Saltmarsh Lighthouse*) for anyone new to Yarn Spinner or formal verification. |
| [docs/language-reference.md](docs/language-reference.md) | Complete syntax and semantics guide for `.jaq` files (types, navmaps, actions, dialogue, skill checks, casts, clocks, properties, slicing, and zones). |
| [docs/host-integration.md](docs/host-integration.md) | Embedding JaquayScript in a Rust game (`jaquay codegen`, `DialoguePresenter`, checksummed saves, `NavMapEngine` checks, `HostStateOracle` fuzzing, localization, and LSP). |
| [docs/cli-and-audits.md](docs/cli-and-audits.md) | Complete CLI command guide (`check`, `matrix`, `stats`, `blindspots`, `builds`, `economy`, `investigate`, `graph`, `sim`, `codegen`, `lsp`) and `scripts/verify-local.sh` stages. |
| [docs/spec.md](docs/spec.md) | Hard-Core Invariants (`I1`-`I6`), assumptions, and the compact language operator specification. |
| [docs/tcb-and-verification.md](docs/tcb-and-verification.md) | Honest 3-tier Trusted Computing Base (TCB) breakdown: measured LoC for Google Anneal (`v1.rs`), Lean 4 metatheory & proof-carrying certificates, and empirically tested Rust crates. |
| [`examples/README.md`](examples/README.md) | Catalog of `38` runnable `.jaq` specs (tutorial chapters, mechanic guides, dungeons, multi-act linked zones, CRPG demos, and formal benchmarks). |
| [`crates/jaquay-runtime`](crates/jaquay-runtime) | Shared runtime crate (`DialoguePresenter`, checksummed `SaveState` JSON, `NavMapEngine` contract checker). |
