mod arith;
mod calls;
mod exec;
mod exec_read;
mod expr;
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
    if (args.len() == 6 && args[0] == "--exec") || (args.len() > 6 && args[0] == "--runner") {
        let required = &args[6..];
        match exec::verify_exec_files(
            Path::new(&args[1]),
            Path::new(&args[2]),
            Path::new(&args[3]),
            Path::new(&args[4]),
            Path::new(&args[5]),
            required,
        ) {
            Ok(_) if !required.is_empty() => println!("requires {}", required.join(" ")),
            Ok(n) => {
                println!("shown ({n} function{}, verify2-exec)", if n == 1 { "" } else { "s" });
            }
            Err(e) => {
                println!("refused: {e}");
                process::exit(1);
            }
        }
        return;
    }
    if args.len() == 2 && args[0] == "--read" {
        // What this verifier makes of an executable's contract: each definition, and what the program writes.
        let bytes = std::fs::read(&args[1]).unwrap_or_default();
        match exec_read::parse_exec_ocl(false, &bytes) {
            Ok((defs, spec)) => {
                for (name, d) in &defs {
                    println!("def {name}{} = {}", d.params.iter().map(|p| format!(" {p}")).collect::<String>(), d.body);
                }
                println!("stdout {}", spec.out_expr);
            }
            Err(e) => {
                println!("refused: {e}");
                process::exit(1);
            }
        }
        return;
    }
    if args.len() != 3 {
        eprintln!("usage: ode-verify2 TABLE STATEMENT PROOF");
        eprintln!("       ode-verify2 --exec TABLE EXPECTED_OCL EMBEDDED_OCL STATEMENT PROOF");
        eprintln!("       ode-verify2 --runner TABLE EXPECTED_OCL EMBEDDED_OCL STATEMENT PROOF SYMBOL ...");
        eprintln!("       ode-verify2 --read ACC");
        process::exit(2);
    }
    match verify::verify_files(Path::new(&args[0]), Path::new(&args[1]), Path::new(&args[2])) {
        Ok(n) => {
            println!("shown ({n} function{}, verify2)", if n == 1 { "" } else { "s" });
        }
        Err(e) => {
            println!("refused: {e}");
            process::exit(1);
        }
    }
}
