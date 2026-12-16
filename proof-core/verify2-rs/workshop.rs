//! Conditional proof replay for the Workshop. No object delivery mode.
#![allow(dead_code)]
#[path = "src/arith.rs"] mod arith;
#[path = "src/calls.rs"] mod calls;
#[path = "src/expr.rs"] mod expr;
#[path = "src/parser.rs"] mod parser;
#[path = "src/state.rs"] mod state;
#[path = "src/step.rs"] mod step;
#[path = "src/table.rs"] mod table;
#[path = "src/verify.rs"] mod verify;
#[path = "src/word.rs"] mod word;

use std::{collections::HashMap, path::Path};

fn draft(args: &[String]) -> Result<(), String> {
    let [tab, st, pf, names @ ..] = args else { return Err("expected a draft".into()) };
    let table = table::Table::read(Path::new(tab))?;
    let mut stmt = parser::parse_statement(Path::new(st))?;
    let proof = parser::parse_proof(Path::new(pf))?;
    if names.is_empty() || names.len() >= stmt.fns.len() {
        return Err("expected headers followed by the actual functions".into());
    }
    let mut required = HashMap::new();
    for (name, f) in names.iter().zip(stmt.fns.drain(..names.len())) {
        if f.name != *name || !f.instrs.is_empty() || f.piece.is_some() || proof.contains_key(name) {
            return Err(format!("{name} is not a header"));
        }
        if f.argregs.is_some() || f.retreg.is_some() || f.keeps.is_some() || f.keeps_vec.is_some()
            || f.decreases.is_some() || f.stacklin.is_some() || f.stackbits.is_some()
            || !f.needs.is_empty() || !f.needsif.is_empty() {
            return Err(format!("{name}: expected a fixed C boundary"));
        }
        calls::validate_calling_conv(&f)?;
        if required.insert(name.clone(), f).is_some() {
            return Err(format!("duplicate header {name}"));
        }
    }
    verify::verify_after(&table, &stmt, &proof, required)?;
    println!("requires {}", names.join(" "));
    Ok(())
}

fn main() {
    if let Err(msg) = draft(&std::env::args().skip(1).collect::<Vec<_>>()) {
        println!("{msg}");
        std::process::exit(1);
    }
}
