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

/// What this verifier makes of a contract: what the program writes, or what is asked of the function and promised; and each
/// definition. Of an object or a program: its functions and their instructions.
fn reading(bytes: &Vec<u8>) -> Result<Vec<String>, String> {
    if bytes.starts_with(b"\x7fELF") {
        return delivered::read_file(bytes);
    }
    let (defs, mut lines) = if String::from_utf8_lossy(bytes).contains("\nexecutable {") || bytes.starts_with(b"executable {") {
        let (defs, spec) = exec_read::parse_exec_ocl(false, bytes)?;
        (defs.into_iter().collect::<Vec<_>>(), vec![format!("stdout {}", spec.out_expr)])
    } else {
        let (defs, f) = fn_read::read_function(false, bytes)?;
        (defs, fn_read::lines_of(&f))
    };
    lines.extend(defs.iter().map(|(name, d)| format!("def {name}{} = {}", d.params.iter().map(|p| format!(" {p}")).collect::<String>(), d.body)));
    Ok(lines)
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
            eprintln!("usage: ode-verify2 ID FILE [CONTRACT ...]");
            eprintln!("       ode-verify2 --statement STATEMENT PROOF [CONTRACT ...]");
            eprintln!("       ode-verify2 --read FILE");
            eprintln!("       ode-verify2 --table x86-64|arm64");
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
