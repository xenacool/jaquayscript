use jaquay_demo::reliquary_session::{ReliquaryGame, ReliquaryOutput};
use jaquay_demo::session::{CommandOutput, DungeonGame};
use std::io::{self, BufRead, Write};

fn print_mini_output(out: &CommandOutput) {
    for line in &out.lines {
        let mut meta = Vec::new();
        if let Some(id) = &line.line_id {
            meta.push(format!("#line:{id}"));
        }
        for tag in &line.tags {
            meta.push(format!("#{tag}"));
        }
        let suffix = if meta.is_empty() {
            String::new()
        } else {
            format!(" [{}]", meta.join(" "))
        };
        if let Some(speaker) = &line.speaker {
            println!("  {speaker}: {}{suffix}", line.text);
        } else {
            println!("  {}{suffix}", line.text);
        }
    }
    for ev in &out.events {
        println!("  [EVENT] {ev:?}");
    }
    for msg in &out.messages {
        println!("  > {msg}");
    }
}

fn print_reliquary_output(out: &ReliquaryOutput) {
    for line in &out.lines {
        let mut meta = Vec::new();
        if let Some(id) = &line.line_id {
            meta.push(format!("#line:{id}"));
        }
        for tag in &line.tags {
            meta.push(format!("#{tag}"));
        }
        let suffix = if meta.is_empty() {
            String::new()
        } else {
            format!(" [{}]", meta.join(" "))
        };
        if let Some(speaker) = &line.speaker {
            println!("  {speaker}: {}{suffix}", line.text);
        } else {
            println!("  {}{suffix}", line.text);
        }
    }
    for (en, var) in &out.picks {
        println!("  [SAMPLE] {en}::{var}");
    }
    for ev in &out.events {
        println!("  [EVENT] {ev:?}");
    }
    for msg in &out.messages {
        println!("  > {msg}");
    }
}

fn run_mini(args: &[String]) {
    let mut game = DungeonGame::new();

    if args.iter().any(|a| a == "--verify-navmap") {
        match game.runtime.verify_navmap_all_reachable(&game.tilemap) {
            Ok(cov) => {
                println!(
                    "[PASS] Exhaustive NavMap contract verified across {} reachable states ({} configurations, {} edge queries).",
                    cov.states_explored, cov.configurations_checked, cov.edge_queries
                );
                return;
            }
            Err(errs) => {
                eprintln!("[FAIL] NavMap contract violations:");
                for err in errs {
                    eprintln!("  - {err}");
                }
                std::process::exit(1);
            }
        }
    }

    if let Some(idx) = args.iter().position(|a| a == "--script") {
        let script = args.get(idx + 1).cloned().unwrap_or_default();
        let commands: Vec<&str> = script
            .split(';')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect();
        println!("{}", game.render_screen());
        for cmd in commands {
            println!("\n$ {cmd}");
            let out = game.handle_command(cmd);
            print_mini_output(&out);
            println!("{}", game.render_screen());
            if out.quit {
                break;
            }
        }
        return;
    }

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    println!("{}", game.render_screen());
    print!("jaquay-demo[mini]> ");
    let _ = stdout.flush();
    for line in stdin.lock().lines() {
        let Ok(cmd) = line else {
            break;
        };
        let out = game.handle_command(&cmd);
        print_mini_output(&out);
        if out.quit {
            break;
        }
        println!("\n{}", game.render_screen());
        print!("jaquay-demo[mini]> ");
        let _ = stdout.flush();
    }
}

fn run_reliquary(args: &[String], seed: u64) {
    let mut game = ReliquaryGame::new(seed);

    if args.iter().any(|a| a == "--verify-navmap") {
        match game.runtime.verify_navmap_all_reachable(&game.tilemap) {
            Ok(cov) => {
                println!(
                    "[PASS] Exhaustive Sunken Reliquary NavMap contract verified across {} reachable states ({} configurations, {} edge queries).",
                    cov.states_explored, cov.configurations_checked, cov.edge_queries
                );
                return;
            }
            Err(errs) => {
                eprintln!("[FAIL] Sunken Reliquary NavMap contract violations:");
                for err in errs {
                    eprintln!("  - {err}");
                }
                std::process::exit(1);
            }
        }
    }

    if let Some(idx) = args.iter().position(|a| a == "--script") {
        let script = args.get(idx + 1).cloned().unwrap_or_default();
        let commands: Vec<&str> = script
            .split(';')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect();
        println!("{}", game.render_screen());
        for cmd in commands {
            println!("\n$ {cmd}");
            let out = game.handle_command(cmd);
            print_reliquary_output(&out);
            println!("{}", game.render_screen());
            if out.quit {
                break;
            }
        }
        return;
    }

    let stdin = io::stdin();
    let mut stdout = io::stdout();
    println!("{}", game.render_screen());
    print!("jaquay-demo[reliquary]> ");
    let _ = stdout.flush();
    for line in stdin.lock().lines() {
        let Ok(cmd) = line else {
            break;
        };
        let out = game.handle_command(&cmd);
        print_reliquary_output(&out);
        if out.quit {
            break;
        }
        println!("\n{}", game.render_screen());
        print!("jaquay-demo[reliquary]> ");
        let _ = stdout.flush();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut scenario = "reliquary".to_string();
    let mut seed: u64 = 42;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--scenario" => {
                if let Some(s) = args.get(i + 1) {
                    scenario = s.to_ascii_lowercase();
                    i += 1;
                } else {
                    eprintln!("error: --scenario expects 'reliquary' or 'mini'");
                    std::process::exit(2);
                }
            }
            "--seed" => {
                if let Some(v) = args.get(i + 1).and_then(|s| s.parse::<u64>().ok()) {
                    seed = v;
                    i += 1;
                } else {
                    eprintln!("error: --seed expects an unsigned 64-bit integer");
                    std::process::exit(2);
                }
            }
            _ => {}
        }
        i += 1;
    }

    match scenario.as_str() {
        "reliquary" => run_reliquary(&args, seed),
        "mini" => run_mini(&args),
        other => {
            eprintln!("error: unknown --scenario '{other}' (expected 'reliquary' or 'mini')");
            std::process::exit(2);
        }
    }
}
