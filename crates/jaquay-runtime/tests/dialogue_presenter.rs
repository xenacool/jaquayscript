use jaquay_ir::{
    EffectArg, compile_program, execute_specific_action,
};
use jaquay_lang::parse_program;
use jaquay_runtime::{
    DialoguePresenter, PresenterCheckKind, PresenterCheckStatus, PresenterPhase,
};

const RPG_DEMO: &str = r#"
region VaultDoor, Workshop;

state {
    location: region = VaultDoor;
    skill: int[0..2] = 0;
    has_pass: bool = false;
    door_open: bool = false;
}

navmap {
    edge VaultDoor <-> Workshop;
}

action TrainSkill() {
    requires location == Workshop && skill < 2 else "Must train at the Workshop before mastering the lock.";
    modifies skill;
    skill = skill + 1;
}

action ForgePass() {
    requires location == Workshop && !has_pass;
    modifies has_pass;
    has_pass = true;
}

title: VaultGuard
location: VaultDoor
requires: has_pass else "The guard shakes his head: 'No writ, no audience.'"
modifies: door_open
---
Guard: "Halt, traveler." #vo_halt #line:guard_1
Guard: "Show your writ before approaching the brass lock." #line:guard_2
<<emit PlaySfx("brass_latch", skill)>>
-> Pick the lock <<white_check PickLock on skill>>
    <<pass>>
        <<set door_open = true>>
        Guard: "Impressive work." #line:guard_pass
        <<emit OpenVault("picked")>>
    <<fail>>
        Guard: "The pick snaps. Come back when you're sharper." #line:guard_fail
        <<emit PlaySfx("pick_snap", skill)>>
    <<endcheck>>
-> Bluff past him <<red_check Bluff>>
    <<pass>>
        <<set door_open = true>>
        Guard: "Carry on, inspector." #line:bluff_pass
    <<fail>>
        Guard: "Nice try. Don't waste my breath again." #line:bluff_fail
    <<endcheck>>
-> Ask about the seal <<once>>
    Guard: "Forged in the old foundry." #line:seal_lore
    <<jump VaultGuard>>
-> Step away
    Guard: "Wise choice." #line:leave
    <<stop>>
===

ambient title: Mural
location: VaultDoor
---
Narrator: "Faded gilding depicts the founding charter." #line:mural_1
<<emit InspectMural("vault_charter")>>
-> Read the footnote <<check Lore>>
    <<pass>>
        Narrator: "You spot a hidden mason's mark." #line:mural_lore_pass
    <<fail>>
        Narrator: "The script is too weathered to read." #line:mural_lore_fail
    <<endcheck>>
-> Step back
    <<stop>>
===
"#;

#[test]
fn presenter_line_by_line_cursor_effects_blocked_hints_checks_and_save_roundtrip() {
    let prog = compile_program(&parse_program(RPG_DEMO).unwrap()).unwrap();
    let mut presenter = DialoguePresenter::from_program(prog.clone());

    assert_eq!(presenter.phase(), PresenterPhase::Idle);
    assert!(presenter.current_line().is_none());

    // 1. Blocked dialogue exposes diegetic `requires ... else "..."` hint!
    let guard_id = prog.nodes.iter().find(|n| n.title == "VaultGuard").unwrap().id;
    let blocked = presenter
        .explain_blocked_dialogue(guard_id)
        .expect("VaultGuard should be blocked without pass");
    assert_eq!(
        blocked.hints,
        vec!["The guard shakes his head: 'No writ, no audience.'".to_string()]
    );
    assert!(presenter.enter_dialogue(guard_id).is_err());

    // Blocked action also surfaces diegetic hint!
    let train_id = prog.actions.iter().find(|a| a.name == "TrainSkill").unwrap().id;
    let act_blocked = presenter
        .explain_blocked_action(train_id, &[])
        .expect("TrainSkill should be blocked at VaultDoor");
    assert_eq!(
        act_blocked.hints,
        vec!["Must train at the Workshop before mastering the lock.".to_string()]
    );

    // 2. Ambient dialogue plays line-by-line, surfaces Passive check metadata, and leaves WorldState unchanged!
    let pre_ambient_state = presenter.world_state().clone();
    presenter.enter_dialogue_by_title("Mural").unwrap();
    assert_eq!(presenter.phase(), PresenterPhase::Speaking);
    assert_eq!(presenter.remaining_lines(), 1);
    assert_eq!(presenter.current_line().unwrap().line_id.as_deref(), Some("mural_1"));
    assert!(presenter.visible_choices().is_empty(), "choices hidden until lines revealed");

    // Advance past the line -> AwaitingChoice
    assert!(presenter.advance_line().is_none());
    assert_eq!(presenter.phase(), PresenterPhase::AwaitingChoice);
    let mural_choices = presenter.visible_choices();
    assert_eq!(mural_choices.len(), 2);
    assert_eq!(mural_choices[0].check_name.as_deref(), Some("Lore"));
    assert_eq!(mural_choices[0].check_kind, Some(PresenterCheckKind::Passive));
    assert_eq!(mural_choices[0].check_status, Some(PresenterCheckStatus::Open));
    assert!(mural_choices[0].available);
    let effs = presenter.drain_effects();
    assert_eq!(effs.len(), 1);
    assert_eq!(effs[0].name, "InspectMural");
    assert_eq!(effs[0].args, vec![EffectArg::Str("vault_charter".into())]);

    // Exit ambient node cleanly -> exact original WorldState preserved!
    presenter.choose(1).unwrap();
    assert_eq!(presenter.phase(), PresenterPhase::Idle);
    assert_eq!(presenter.world_state(), &pre_ambient_state);

    // 3. Move to Workshop, forge pass, return to VaultDoor
    let mut st = presenter.world_state().clone();
    // Move VaultDoor -> Workshop
    let step_ws = jaquay_ir::step_all_enabled(&prog, &st)
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move { to: 1, .. }))
        .unwrap();
    st = step_ws.next_state;
    let forge_id = prog.actions.iter().find(|a| a.name == "ForgePass").unwrap().id;
    st = execute_specific_action(&prog, &st, forge_id, None).unwrap().next_state;
    let step_vd = jaquay_ir::step_all_enabled(&prog, &st)
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move { to: 0, .. }))
        .unwrap();
    presenter.set_world_state(step_vd.next_state);

    // 4. Enter VaultGuard -> 2 buffered lines revealed one by one on advance_line()!
    assert!(presenter.explain_blocked_dialogue(guard_id).is_none());
    presenter.enter_dialogue(guard_id).unwrap();
    assert_eq!(presenter.phase(), PresenterPhase::Speaking);
    assert_eq!(presenter.remaining_lines(), 2);
    assert_eq!(presenter.current_line().unwrap().line_id.as_deref(), Some("guard_1"));
    assert_eq!(presenter.current_line().unwrap().tags, vec!["vo_halt".to_string()]);

    let second = presenter.advance_line().expect("second line should appear");
    assert_eq!(second.line_id.as_deref(), Some("guard_2"));
    assert_eq!(presenter.phase(), PresenterPhase::Speaking);
    assert_eq!(presenter.remaining_lines(), 1);

    assert!(presenter.advance_line().is_none());
    assert_eq!(presenter.phase(), PresenterPhase::AwaitingChoice);
    let effects = presenter.drain_effects();
    assert_eq!(effects.len(), 1);
    assert_eq!(effects[0].name, "PlaySfx");
    assert_eq!(
        effects[0].args,
        vec![EffectArg::Str("brass_latch".into()), EffectArg::Int(0)]
    );

    // Inspect initial choices metadata
    let ch = presenter.visible_choices();
    assert_eq!(ch.len(), 4);
    assert_eq!(ch[0].check_name.as_deref(), Some("PickLock"));
    assert_eq!(
        ch[0].check_kind,
        Some(PresenterCheckKind::White {
            current_watermark: Some(0)
        })
    );
    assert_eq!(ch[0].check_status, Some(PresenterCheckStatus::Open));
    assert!(ch[0].available);

    assert_eq!(ch[1].check_name.as_deref(), Some("Bluff"));
    assert_eq!(ch[1].check_kind, Some(PresenterCheckKind::Red));
    assert_eq!(ch[1].check_status, Some(PresenterCheckStatus::Open));
    assert!(ch[1].available);

    // 5. Select <<once>> choice 2 ("Ask about the seal") -> jumps back to VaultGuard with choice 2 marked once_used
    presenter.choose(2).unwrap();
    presenter.skip_lines();
    let ch_after_once = presenter.visible_choices();
    assert!(!ch_after_once[2].available);
    assert!(ch_after_once[2].once_used);
    assert!(ch_after_once[2].blocked_reason.as_deref().unwrap().contains("once"));

    // 6. Fail Red check Bluff (host rolls fail) -> exits node; re-enter -> Bluff is PermanentlyFailed!
    presenter
        .choose_with_outcomes(1, &["Bluff::Fail"])
        .unwrap();
    assert_eq!(presenter.current_line().unwrap().line_id.as_deref(), Some("bluff_fail"));
    assert!(presenter.advance_line().is_none());
    assert_eq!(presenter.phase(), PresenterPhase::Idle);

    presenter.enter_dialogue(guard_id).unwrap();
    presenter.skip_lines();
    let ch_after_red_fail = presenter.visible_choices();
    assert!(!ch_after_red_fail[1].available);
    assert_eq!(
        ch_after_red_fail[1].check_status,
        Some(PresenterCheckStatus::PermanentlyFailed)
    );
    assert!(
        ch_after_red_fail[1]
            .blocked_reason
            .as_deref()
            .unwrap()
            .contains("Red")
    );

    // 7. Fail White check PickLock at skill=0 -> locks at watermark 0!
    presenter
        .choose_with_outcomes(0, &["PickLock::Fail"])
        .unwrap();
    assert_eq!(presenter.current_line().unwrap().line_id.as_deref(), Some("guard_fail"));
    assert!(presenter.advance_line().is_none());

    // Re-enter VaultGuard -> PickLock is LockedUntilWatermark { locked_at: 0, current: Some(0) }!
    presenter.enter_dialogue(guard_id).unwrap();
    presenter.skip_lines();
    let ch_locked = presenter.visible_choices();
    assert!(!ch_locked[0].available);
    assert_eq!(
        ch_locked[0].check_status,
        Some(PresenterCheckStatus::LockedUntilWatermark {
            locked_at: 0,
            current: Some(0),
        })
    );

    // 8. Mid-dialogue Save/Restore round-trip preserves active dialogue cursor + Red/White check locks!
    let save_json = presenter.save_json();
    let mut restored = DialoguePresenter::from_program(prog.clone());
    restored.load_json(&save_json).unwrap();
    assert_eq!(restored.phase(), PresenterPhase::AwaitingChoice);
    assert_eq!(restored.active_node_title(), Some("VaultGuard"));
    let restored_choices = restored.visible_choices();
    assert_eq!(restored_choices, ch_locked);

    // 9. Step away, train skill to 1 at Workshop, return -> White check PickLock automatically REOPENS!
    restored.choose(3).unwrap();
    restored.skip_lines();
    let mut st2 = restored.world_state().clone();
    st2 = jaquay_ir::step_all_enabled(&prog, &st2)
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move { to: 1, .. }))
        .unwrap()
        .next_state;
    st2 = execute_specific_action(&prog, &st2, train_id, None).unwrap().next_state;
    st2 = jaquay_ir::step_all_enabled(&prog, &st2)
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move { to: 0, .. }))
        .unwrap()
        .next_state;
    restored.set_world_state(st2);

    restored.enter_dialogue(guard_id).unwrap();
    restored.skip_lines();
    let ch_reopened = restored.visible_choices();
    assert!(ch_reopened[0].available, "White check must reopen when skill > locked_at");
    assert_eq!(
        ch_reopened[0].check_kind,
        Some(PresenterCheckKind::White {
            current_watermark: Some(1)
        })
    );
    assert_eq!(ch_reopened[0].check_status, Some(PresenterCheckStatus::Open));
    assert!(!ch_reopened[1].available, "Red check stays permanently failed");

    // Pass reopened White check -> emits OpenVault("picked")!
    restored.drain_effects();
    restored
        .choose_with_outcomes(0, &["PickLock::Pass"])
        .unwrap();
    assert_eq!(restored.current_line().unwrap().line_id.as_deref(), Some("guard_pass"));
    let win_effects = restored.drain_effects();
    assert_eq!(win_effects.len(), 1);
    assert_eq!(win_effects[0].name, "OpenVault");
    assert_eq!(win_effects[0].args, vec![EffectArg::Str("picked".into())]);
}
