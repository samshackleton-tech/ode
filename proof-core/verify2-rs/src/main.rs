mod arith;
mod calls;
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
    if args.len() != 3 {
        eprintln!("usage: ode-verify2 TABLE STATEMENT PROOF");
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
