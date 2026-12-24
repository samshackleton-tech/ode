mod arith;
mod assumed;
mod calls;
mod exec;
mod exec_read;
mod expr;
mod fn_read;
mod parser;
mod state;
mod step;
mod table;
mod verify;
mod word;

use std::env;
use std::path::Path;
use std::process;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() == 2 && args[0] == "--read" {
        // What this verifier makes of a contract: what the program writes, or what is asked of the function and
        // promised; and each definition.
        let bytes = std::fs::read(&args[1]).unwrap_or_default();
        let executable = String::from_utf8_lossy(&bytes).contains("\nexecutable {") || bytes.starts_with(b"executable {");
        let read = if executable {
            exec_read::parse_exec_ocl(false, &bytes).map(|(defs, spec)| (defs.into_iter().collect(), vec![format!("stdout {}", spec.out_expr)]))
        } else {
            fn_read::read_function(false, &bytes).map(|(defs, f)| (defs, fn_read::lines_of(&f)))
        };
        match read {
            Ok((defs, lines)) => {
                lines.iter().for_each(|l| println!("{l}"));
                for (name, d) in &defs {
                    println!("def {name}{} = {}", d.params.iter().map(|p| format!(" {p}")).collect::<String>(), d.body);
                }
            }
            Err(e) => {
                println!("refused: {e}");
                process::exit(1);
            }
        }
        return;
    }
    let path = |i: usize| Path::new(&args[i]);
    let texts = |from: usize| args[from..].iter().map(|a| std::fs::read(a).map_err(|e| format!("reading {a}: {e}"))).collect::<Result<Vec<_>, _>>();
    let (found, what) = match args.first().map(String::as_str) {
        Some("--function") if args.len() >= 6 => {
            (texts(6).and_then(|t| fn_read::verify_function_files(path(1), path(2), &args[3], path(4), path(5), &t)), "verify2")
        }
        Some("--exec") if args.len() >= 6 => {
            (texts(6).and_then(|t| exec::verify_exec_files(path(1), path(2), path(3), path(4), path(5), &t)), "verify2-exec")
        }
        Some(a) if args.len() >= 3 && !a.starts_with('-') => (texts(3).and_then(|t| verify::verify_files(path(0), path(1), path(2), &t)), "verify2"),
        _ => {
            eprintln!("usage: ode-verify2 --function TABLE CHOSEN_ACC NAME STATEMENT PROOF [ASSUMED_ACC ...]");
            eprintln!("       ode-verify2 TABLE STATEMENT PROOF [ASSUMED_ACC ...]");
            eprintln!("       ode-verify2 --exec TABLE EXPECTED_OCL EMBEDDED_OCL STATEMENT PROOF [ASSUMED_ACC ...]");
            eprintln!("       ode-verify2 --read ACC");
            process::exit(2);
        }
    };
    match found {
        Ok(s) if s.assumed.is_empty() => println!("shown ({} function{}, {what})", s.functions, if s.functions == 1 { "" } else { "s" }),
        Ok(s) => println!("requires {}", s.assumed.join(" ")),
        Err(e) => {
            println!("refused: {e}");
            process::exit(1);
        }
    }
}
