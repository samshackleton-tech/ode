//! What was delivered: one file with a function or a program, its contract and its proof.
//!
//! A linker, or the system, acts on more of a file than its instructions: flags, relocations, sections of code in other forms.
//! So for given parts there is one file, which `File::bytes` writes, and any other is refused. `File::find` looks for the
//! parts, and nothing relies on it.
//!
//! A file that exports `_start` and requires nothing is a program that the system can start. There the calls are in place. In any
//! other file they are for a linker to fill, and relocations say where they are.

use crate::accord1;
use crate::assumed;
use crate::blake3::{contract_id, contract_name};
use crate::exec::verify_program;
use crate::exec_read::parse_exec;
use crate::fn_read::read_function;
use crate::parser::{parse_proof_str, parse_statement_str, FnDecl, Instrs};
use crate::table::{EffStmt, Table};
use crate::verify::{said, verify_after};
use std::collections::{HashMap, HashSet};

type Res<T> = Result<T, String>;

/// Where a program's code is loaded; the page before it has the head of the file.
const CODE: u64 = 0x401000;
const PAGE: u64 = 0x1000;

#[derive(PartialEq)]
struct File {
    arm: bool,
    functions: Vec<(String, Vec<u8>)>, // with zeros where a call says how far; the last is the one it exports
    needs: Vec<String>,               // the functions that it calls and does not have
    calls: Vec<(usize, usize)>,       // where in the code a call says how far, in order, and which of `functions` and then `needs` it calls
    contract: Vec<u8>,
    proof: Vec<u8>,
}

struct Section<'a> {
    name: &'a str,
    kind: u64,
    flags: u64,
    link: usize,
    info: usize,
    align: usize,
    entry: u64,
    bytes: Vec<u8>,
}

/// The numbers, each in so many bytes, the lowest first.
fn put(out: &mut Vec<u8>, numbers: &[(usize, u64)]) {
    numbers.iter().for_each(|&(size, n)| out.extend(&n.to_le_bytes()[..size]));
}

/// The number in `size` bytes at a place; 0 if there are not so many.
fn get(bytes: &[u8], at: usize, size: usize) -> usize {
    at.checked_add(size).and_then(|end| bytes.get(at..end)).map_or(0, |b| b.iter().rev().fold(0, |n, &b| n << 8 | usize::from(b)))
}

fn fill(out: &mut Vec<u8>, align: usize, with: &[u8]) {
    let gap = out.len().next_multiple_of(align) - out.len();
    out.extend(with.iter().cycle().take(gap));
}

/// Each name closed by a zero, after a first zero; and where each starts.
fn names<'a>(all: impl Iterator<Item = &'a str>) -> (Vec<u8>, Vec<u64>) {
    let (mut out, mut at) = (vec![0], Vec::new());
    for name in all {
        at.push(out.len() as u64);
        out.extend(name.as_bytes());
        out.push(0);
    }
    (out, at)
}

impl File {
    /// The code: every function starts at a multiple of 16, after instructions that do nothing. And where each starts.
    fn code(&self) -> (Vec<u8>, Vec<usize>) {
        let (mut out, mut starts) = (Vec::new(), Vec::new());
        for (_, code) in &self.functions {
            fill(&mut out, 16, if self.arm { &[0x1F, 0x20, 0x03, 0xD5] } else { &[0x90] });
            starts.push(out.len());
            out.extend(code);
        }
        (out, starts)
    }

    fn called(&self, k: usize) -> Option<&str> {
        self.functions.iter().map(|(n, _)| n).chain(&self.needs).nth(k).map(String::as_str)
    }

    /// The system can start it.
    fn is_program(&self) -> bool {
        self.needs.is_empty() && self.functions.last().is_some_and(|(name, _)| name == "_start")
    }

    /// The one file with these parts.
    fn bytes(&self) -> Option<Vec<u8>> {
        let program = self.is_program();
        let (mut code, starts) = self.code();
        if code.len() >= 1 << 27 || !self.calls.windows(2).all(|two| two[0].0 < two[1].0) {
            return None; // (no distance is too long for a call)
        }
        let mut relocations = Vec::new();
        for &(at, k) in &self.calls {
            let word = get(&code, at, 4);
            if program {
                let ahead = *starts.get(k)? as i64 - at as i64;
                let n = if self.arm { word as i64 | ahead >> 2 & 0x3FF_FFFF } else { ahead - 4 };
                code.get_mut(at..at + 4)?.copy_from_slice(&n.to_le_bytes()[..4]);
            } else {
                // on AArch64 a jump to a function has another kind than a call
                let (kind, add) = if !self.arm { (4, -4) } else if word >> 26 == 0b100101 { (283, 0) } else { (282, 0) };
                put(&mut relocations, &[(8, at as u64), (4, kind), (4, k as u64 + 1), (8, add as u64)]);
            }
        }

        let base = if program { CODE } else { 0 };
        let (strings, at) = names(self.functions.iter().map(|(n, _)| n).chain(&self.needs).map(String::as_str));
        let mut symbols = vec![0; 24];
        for (k, &name) in at.iter().enumerate() {
            let own = self.functions.get(k).map(|(_, code)| (base + starts[k] as u64, code.len() as u64));
            let kind = if own.is_none() { 0x10 } else if k + 1 == self.functions.len() { 0x12 } else { 0x02 };
            let (value, size) = own.unwrap_or((0, 0));
            put(&mut symbols, &[(4, name), (2, kind), (2, u64::from(own.is_some())), (8, value), (8, size)]);
        }

        let plain = |name, bytes| Section { name, kind: 1, flags: 0, link: 0, info: 0, align: 1, entry: 0, bytes };
        let size = code.len() as u64;
        let mut sections = vec![Section { flags: 6, align: 16, ..plain(".text", code) }];
        if !program {
            sections.push(plain(".note.GNU-stack", vec![]));
        }
        let related = !relocations.is_empty();
        let symtab = sections.len() + 1 + usize::from(related);
        if related {
            sections.push(Section { kind: 4, flags: 0x40, link: symtab, info: 1, align: 8, entry: 24, ..plain(".rela.text", relocations) });
        }
        sections.push(Section { kind: 2, link: symtab + 1, info: self.functions.len(), align: 8, entry: 24, ..plain(".symtab", symbols) });
        sections.push(Section { kind: 3, ..plain(".strtab", strings) });
        sections.push(Section { kind: 3, ..plain(".shstrtab", vec![]) });
        sections.push(plain(".accord", self.contract.clone()));
        sections.push(plain(".accord.proof", self.proof.clone()));
        let (strings, at) = names(sections.iter().map(|s| s.name));
        sections[symtab + 1].bytes = strings;

        let head = if program { PAGE as usize } else { 64 };
        let mut out = vec![0; head];
        let mut headers = vec![0; 64];
        for (s, &name) in sections.iter().zip(&at) {
            fill(&mut out, s.align, &[0]);
            let address = if s.flags == 6 { base } else { 0 };
            put(&mut headers, &[(4, name), (4, s.kind), (8, s.flags), (8, address), (8, out.len() as u64), (8, s.bytes.len() as u64)]);
            put(&mut headers, &[(4, s.link as u64), (4, s.info as u64), (8, s.align as u64), (8, s.entry)]);
            out.extend(&s.bytes);
        }
        fill(&mut out, 8, &[0]);

        let entry = if program { base + *starts.last()? as u64 } else { 0 };
        let (kind, loads, each) = if program { (2, 3, 56) } else { (1, 0, 0) };
        let mut start = b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0".to_vec();
        put(&mut start, &[(2, kind), (2, if self.arm { 183 } else { 62 }), (4, 1), (8, entry), (8, if program { 64 } else { 0 })]);
        put(&mut start, &[(8, out.len() as u64), (4, 0), (2, 64), (2, each), (2, loads), (2, 64)]);
        put(&mut start, &[(2, sections.len() as u64 + 1), (2, symtab as u64 + 2)]);
        if program {
            // the first page, to read; the code, to read and to run; and a stack that is not to run
            for (kind, flags, at, address, size, unit) in [(1, 4, 0, CODE - PAGE, PAGE, PAGE), (1, 5, PAGE, CODE, size, PAGE), (0x6474_E551, 6, 0, 0, 0, 16)] {
                put(&mut start, &[(4, kind), (4, flags), (8, at), (8, address), (8, address), (8, size), (8, size), (8, unit)]);
            }
        }
        out[..start.len()].copy_from_slice(&start);
        out.extend(headers);
        Some(out)
    }

    /// What the parts of a file may be.
    fn find(table: &Table, file: &[u8]) -> Option<File> {
        let count = get(file, 60, 2);
        let section = |k: usize| {
            let h = get(file, 40, 8).checked_add(64 * k)?;
            let at = get(file, h.checked_add(24)?, 8);
            file.get(at..at.checked_add(get(file, h.checked_add(32)?, 8))?)
        };
        let symtab = count.checked_sub(5)?;
        let (code, symbols, strings) = (section(1)?, section(symtab)?, section(symtab + 1)?);
        let program = get(file, 16, 2) == 2;
        let base = if program { CODE as usize } else { 0 };
        let mut out = File {
            arm: get(file, 18, 2) == 183,
            functions: Vec::new(),
            needs: Vec::new(),
            calls: Vec::new(),
            contract: section(count - 2)?.to_vec(),
            proof: section(count - 1)?.to_vec(),
        };
        let (mut starts, mut left) = (Vec::new(), code.len());
        for s in symbols.chunks_exact(24).skip(1) {
            let name = strings.get(get(s, 0, 4)..)?.split(|&b| b == 0).next()?;
            let name = std::str::from_utf8(name).ok()?.to_string();
            if get(s, 6, 2) == 0 {
                out.needs.push(name);
                continue;
            }
            let (start, size) = (get(s, 8, 8).checked_sub(base)?, get(s, 16, 8));
            left = left.checked_sub(size)?; // no byte is of two functions
            starts.push(start);
            out.functions.push((name, code.get(start..start.checked_add(size)?)?.to_vec()));
        }
        if program {
            for (k, (_, code)) in out.functions.iter_mut().enumerate() {
                take_calls(table, out.arm, &starts, starts[k], code, &mut out.calls);
            }
        } else if count == 9 {
            for r in section(3)?.chunks_exact(24) {
                out.calls.push((get(r, 0, 8), get(r, 12, 4).checked_sub(1)?));
            }
        }
        Some(out)
    }

    /// The instructions of each function, up to its last byte.
    fn instructions(&self, table: &Table) -> Res<Vec<Instrs>> {
        let places: HashMap<usize, usize> = self.calls.iter().copied().collect();
        let (_, starts) = self.code();
        let (mut out, mut calls) = (Vec::new(), 0);
        for ((name, code), start) in self.functions.iter().zip(starts) {
            let called = |at: usize| self.called(*places.get(&(start + at))?);
            let (mut all, mut at) = (Instrs::new(), 0);
            while at < code.len() {
                let (row, need, text, callee, end) = table.at(code, at, &called).ok_or_else(|| format!("at +{at}, an instruction that is not in the table (in `{name}`)"))?;
                // a linker puts a distance only into a call, or a jump that is always taken
                calls += usize::from(callee && row.effect.iter().any(|e| matches!(e, EffStmt::Call(..) | EffStmt::Jump(_, None))));
                all.insert(at as u64, (end as u64, need, text));
                at = end;
            }
            out.push(all);
        }
        if calls != self.calls.len() {
            return Err("a relocation of the file is no call".into());
        }
        Ok(out)
    }
}

/// Finds the calls in a function of a program, by reading its instructions, and puts zeros where they say how far.
fn take_calls(table: &Table, arm: bool, starts: &[usize], start: usize, code: &mut [u8], calls: &mut Vec<(usize, usize)>) {
    let mut at = 0;
    while at < code.len() {
        let word = get(code, at, 4) as u32;
        let (call, jump, place, ahead) = if arm {
            (word >> 26 == 0b100101, word >> 26 == 0b000101, at, i64::from((word << 6) as i32 >> 4))
        } else {
            (word as u8 == 0xE8, word as u8 == 0xE9, at + 1, i64::from(get(code, at + 1, 4) as i32) + 4)
        };
        let to = (start + place) as i64 + ahead;
        let outside = to < start as i64 || to >= (start + code.len()) as i64;
        let callee = starts.iter().position(|&s| s as i64 == to).filter(|_| place + 4 <= code.len() && (call || jump && outside));
        at = match callee {
            Some(k) => {
                calls.push((start + place, k));
                let left = if arm { word & 0xFC00_0000 } else { 0 };
                code[place..place + 4].copy_from_slice(&left.to_le_bytes());
                place + 4
            }
            None => table.at(code, at, &|_| None).map_or(at + 1, |found| found.4),
        };
    }
}

/// The parts of the file with these bytes, and what the instructions of its machine do.
fn parts(bytes: &Vec<u8>) -> Res<(Table, File)> {
    let table = Table::of_machine(get(bytes, 18, 2) == 183)?;
    let file = File::find(&table, bytes).filter(|f| f.bytes().as_ref() == Some(bytes)).ok_or("the bytes of this file are not the ones that its code, contract and proof determine")?;
    Ok((table, file))
}

/// The functions of a file and their instructions, in the lines of a statement.
pub fn read_file(bytes: &Vec<u8>) -> Res<Vec<String>> {
    let (table, file) = parts(bytes)?;
    let mut out = Vec::new();
    for ((name, _), instrs) in file.functions.iter().zip(file.instructions(&table)?) {
        out.push(format!("fn {name}"));
        let mut all: Vec<_> = instrs.into_iter().collect();
        all.sort();
        out.extend(all.into_iter().map(|(at, (end, need, text))| format!("i {at} {end} {}{text}", need.map_or(String::new(), |w| format!("needs={w} ")))));
    }
    Ok(out)
}

/// The file keeps the contract with the hash `id`, whose text it has, if the functions that it requires keep those in `texts`.
pub fn verify_file(id: &str, bytes: &Vec<u8>, texts: &[Vec<u8>]) -> Res<String> {
    let (table, file) = parts(bytes)?;
    let (arm, chosen) = (file.arm, &file.contract);
    let accord = if accord1::is_accord1(chosen) { Some(accord1::read(chosen)?) } else { None };
    let theirs = accord.as_ref().map_or_else(|| contract_id(chosen), |a| a.id.clone());
    if theirs != id {
        return Err(format!("the contract in this file is {theirs}, and not {id}"));
    }
    let text = std::str::from_utf8(&file.proof).map_err(|_| "the proof is not UTF-8")?;

    // The proof about a contract of Accord 1 is about one in the terms of this verifier, and has that first.
    let (restated, text) = match &accord {
        None => (None, text),
        Some(accord) => {
            if let Some(n) = file.needs.first() {
                return Err(format!("this file requires `{n}`, and a file that requires a contract is not read yet"));
            }
            let (restated, rest) = accord1::proof_parts(text)?;
            let (defs, contract) = read_function(arm, restated.as_bytes())?;
            accord.is_restated(arm, &contract, &defs.iter().cloned().collect()).map_err(|missing| {
                let mut promises = std::str::from_utf8(chosen).unwrap_or("").lines().filter(|l| l.starts_with("ensures "));
                let line = missing.and_then(|k| promises.nth(k)).map_or(String::new(), |l| format!(": it does not show `{l}`"));
                format!("the proof is about another contract than the one that was chosen{line}")
            })?;
            (Some((defs, contract)), rest)
        }
    };

    // the contracts that are required, each found by its hash
    let given: HashMap<String, &Vec<u8>> = texts.iter().map(|t| (contract_name(t), t)).collect();
    let find = |n: &String| given.get(n).map(|t| t.to_vec()).ok_or_else(|| format!("`{n}` is required, and its contract is not given"));
    let texts = match texts.len() == file.needs.len() {
        true => file.needs.iter().map(find).collect::<Res<Vec<_>>>()?,
        false => return Err(format!("{} contracts are given, and {} are required", texts.len(), file.needs.len())),
    };

    // The proof section. First what it says of the functions before the last; then the proof.
    let first = |l: &str| l.split(' ').find(|w| !w.is_empty()).unwrap_or("def").to_string();
    let head: usize = text.split_inclusive('\n').take_while(|l| first(l) != "for").map(str::len).sum();
    let (inner, proof) = text.split_at(head);
    if let Some(l) = inner.lines().find(|l| ["i", "machine"].contains(&first(l).as_str())) {
        return Err(format!("the code of a file is in its code, and not in its proof: {l}"));
    }
    if let Some(l) = inner.lines().rev().take_while(|l| first(l) != "fn").find(|l| first(l) != "def") {
        return Err(format!("the contract of the last function is the one that was chosen, and the proof says more of it: {l}"));
    }
    let mut stmt = parse_statement_str(inner)?;
    if !stmt.fns.iter().map(|f| &f.name).eq(file.functions.iter().map(|(n, _)| n)) {
        return Err("the proof is of other functions than the file has".into());
    }
    if !stmt.assumed.iter().map(|a| &a.name).eq(&file.needs) {
        return Err("the proof relies on other contracts than the file".into());
    }
    let mut distinct = HashSet::new();
    if !stmt.fns.iter().map(|f| &f.name).chain(&file.needs).all(|n| distinct.insert(n)) {
        return Err("two functions have one name".into());
    }
    for (f, instrs) in stmt.fns.iter_mut().zip(file.instructions(&table)?) {
        f.machine = if arm { "arm64" } else { "x86-64" }.into();
        f.instrs = instrs;
    }
    if let Some(accord) = &accord {
        let needed = stmt.fns.iter().flat_map(|f| f.instrs.values()).filter_map(|(_, need, _)| need.as_ref());
        if let Some(w) = needed.filter(|w| !accord.allows(w)).min() {
            return Err(format!("an instruction needs `{w}`, which the contract does not allow"));
        }
    }
    let last = stmt.fns.pop().ok_or("a file without a function")?;

    if last.name == "_start" && accord.is_none() {
        let (defs, spec) = parse_exec(arm, chosen)?;
        return Ok(said(verify_program(&table, defs.into_iter().collect(), spec, &stmt, &last, proof, &texts)?, &texts));
    }
    if last.name != format!("accord_{id}") {
        return Err(format!("the file exports `{}`, and not the function with this contract", last.name));
    }
    let (defs, contract) = restated.map_or_else(|| read_function(arm, chosen), Ok)?;
    if let Some((f, _)) = defs.iter().find(|(f, _)| stmt.defs.contains_key(f)) {
        return Err(format!("the proof defines `{f}`, which the chosen contract defines"));
    }
    stmt.defs.extend(defs);
    stmt.fns.push(FnDecl { name: last.name, instrs: last.instrs, ..contract });
    let known = assumed::contracts(&table, &stmt.defs, &stmt.assumed, &texts)?;
    Ok(said(verify_after(&table, &stmt, &parse_proof_str(proof)?, known)?, &texts))
}
