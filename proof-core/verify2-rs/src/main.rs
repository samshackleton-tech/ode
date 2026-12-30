mod accord_read;
mod arith;
mod assumed;
mod blake3;
mod calls;
#[cfg(test)]
mod claims;
mod delivered;
mod exec;
mod exec_read;
mod expr;
mod fn_read;
mod lists;
mod memory;
mod outputs;
mod places;
mod parser;
mod state;
mod step;
mod table;
mod verify;
mod ways;
mod word;

use std::env;
use std::path::Path;
use std::process;

/// What this verifier makes of a contract, if one can ask it of this kind of processor: what the program writes, or what is asked of
/// the function and promised; and each definition.
fn reading_of(arm: bool, bytes: &[u8]) -> Result<Vec<String>, String> {
    let (defs, needs, mut lines) = if String::from_utf8_lossy(bytes).contains("\nexecutable {") || bytes.starts_with(b"executable {") {
        let (defs, spec) = exec_read::parse_exec(arm, bytes)?;
        (defs.into_iter().collect::<Vec<_>>(), spec.needs, vec![format!("stdout {}", spec.out_expr)])
    } else {
        let (defs, f) = fn_read::read_function(arm, bytes)?;
        let lines = fn_read::lines_of(&f);
        (defs, f.needs, lines)
    };
    let table = table::Table::of_machine(arm)?;
    if let Some(w) = needs.iter().find(|w| !table.has_feature(w)) {
        return Err(format!("unknown processor feature `{w}`"));
    }
    lines.extend(defs.iter().map(|(name, d)| format!("def {name}{} = {}", d.params.iter().map(|p| format!(" {p}")).collect::<String>(), d.body)));
    Ok(lines)
}

/// And of a contract, which names no processor, or of an object or a program: its functions and their instructions.
fn reading(bytes: &Vec<u8>) -> Result<Vec<String>, String> {
    if bytes.starts_with(b"\x7fELF") {
        return delivered::read_file(bytes);
    }
    reading_of(false, bytes).or_else(|_| reading_of(true, bytes))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let read = |p: &String| std::fs::read(p).map_err(|e| format!("reading {p}: {e}"));
    let texts = |from: usize| args[from..].iter().map(read).collect::<Result<Vec<_>, _>>();
    let answer = match args.first().map(String::as_str) {
        Some("--read") if args.len() == 2 => read(&args[1]).and_then(|b| reading(&b)),
        Some("--table") if args.len() == 2 && ["x86-64", "arm64"].contains(&args[1].as_str()) => {
            print!("{}", table::text_of(args[1] == "arm64"));
            return;
        }
        Some("--statement") if args.len() >= 3 => texts(3).and_then(|t| Ok(vec![verify::verify_files(Path::new(&args[1]), Path::new(&args[2]), &t)?])),
        Some(id) if args.len() >= 2 && !id.starts_with('-') => texts(2).and_then(|t| Ok(vec![delivered::verify_file(id, &read(&args[1])?, &t)?])),
        _ => {
            eprintln!("usage: accord-verify-rust ID FILE [CONTRACT ...]");
            eprintln!("       accord-verify-rust --statement STATEMENT PROOF [CONTRACT ...]");
            eprintln!("       accord-verify-rust --read FILE");
            eprintln!("       accord-verify-rust --table x86-64|arm64");
            process::exit(2);
        }
    };
    match answer {
        Ok(lines) => lines.iter().for_each(|l| println!("{l}")),
        Err(e) => {
            println!("refused: {e}");
            process::exit(1);
        }
    }
}
