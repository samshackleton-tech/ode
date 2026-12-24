//! How the instructions of a table are written in bytes.
//!
//! Under a row of a table stand the ways its instances are written, one a line: `= ENCODING ; OPERANDS`. The heads of
//! `core/x86.tab` and `arm64/arm64.tab` explain the notation.
//!
//! An instruction is read in two steps. `Code::find` takes bytes apart into fields, and is relied on for nothing. `Code::write`
//! puts the fields together again: the bytes are an instruction of this way only if the very same ones come out.

use crate::state::X86_REGS;
use crate::table::{Pat, PLACEHOLDER_REGS, PLACEHOLDER_VECS};

/// What the placeholders of a row are in an instance: a register's number, or a number of 64 bits.
pub type Instance = Vec<(String, u64)>;

/// What a field holds: what a placeholder is, or always this number.
#[derive(Clone, Debug, PartialEq)]
enum Val {
    Hole(String),
    Is(u64),
}

/// The fields of an x86-64 instruction. `Added` is the register in the opcode.
#[derive(Clone, Copy, Debug)]
enum Part {
    Reg,
    Rm,
    Base,
    Index,
    Disp,
    Vvvv,
    Mask,
    Added,
    Number,
    Target,
}
use Part::*;
const PARTS: [Part; 10] = [Reg, Rm, Base, Index, Disp, Vvvv, Mask, Added, Number, Target];

/// What the fields hold in one instruction.
type Held = [u64; 10];

#[derive(Clone, Copy, Debug, Default, PartialEq)]
enum Prefix {
    #[default]
    Old,
    Vex,
    Evex,
}

#[derive(Clone, Debug, Default)]
struct Code {
    prefix: Prefix,
    pp: u8,                // the byte 66 or F3 that comes first; in a VEX or EVEX prefix 1 or 2
    wide: bool,            // W
    long: bool,            // a vector of 512 bits
    map: usize,            // which of MAPS stands before the opcode
    opcode: u8,
    modrm: bool,
    digit: Option<u64>,    // in the place of a register
    size: usize,           // of the number, or the distance of a jump, that comes last
    signed: bool,
    below: Option<u64>,
    scale: u64,            // the unit of a one-byte displacement
    low_bytes: Vec<Part>,  // these are registers' low bytes
    holds: [Vec<Val>; 10],
    fixed: Instance,
}

const MAPS: [&[u8]; 4] = [&[], &[0x0F], &[0x0F, 0x38], &[0x0F, 0x3A]];

/// What a field of an AArch64 word holds, if its placeholder is v.
#[derive(Clone, Debug, PartialEq)]
enum How {
    Is,
    Over(u64), // v / k
    From(u64), // k - v
    Ahead,     // how many instructions v lies ahead, with a sign
}

#[derive(Clone, Debug)]
struct Field {
    hole: String,
    low: u32,
    width: u32,
    how: How,
}

#[derive(Clone, Debug)]
enum Form {
    Bytes(Vec<u8>),
    Word { value: u32, mask: u32, fields: Vec<Field> },
    Code(Code),
}

#[derive(Clone, Debug)]
pub struct Way {
    form: Form,
    /// The placeholder of the function that is called. (A jump calls one if the file says so for its place.)
    callee: Option<String>,
    decimal: Vec<String>, // the numbers that the decoded row has in decimal
    pub need: Option<String>,
}

/// The function that a linker puts at a place, by the object's relocations.
pub type Calls<'a> = &'a dyn Fn(usize) -> Option<&'a str>;

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Cursor<'_> {
    fn number(&mut self, size: usize, signed: bool) -> Option<u64> {
        let b = self.bytes.get(self.at..self.at.checked_add(size)?)?;
        self.at += size;
        let n = b.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b));
        let above = 64 - 8 * size as u32;
        Some(if signed && size > 0 { ((n << above) as i64 >> above) as u64 } else { n })
    }

    fn byte(&mut self) -> Option<u64> {
        self.number(1, false)
    }

    fn expect(&mut self, bytes: &[u8]) -> Option<()> {
        bytes.iter().try_for_each(|&b| (self.byte()? == u64::from(b)).then_some(()))
    }
}

impl Code {
    /// The fields of the instruction at `at`, and where it ends. Nothing relies on it: `write` tells whether it was right.
    fn find(&self, bytes: &[u8], at: usize) -> Option<(Held, usize)> {
        let mut c = Cursor { bytes, at };
        let (mut r, mut x, mut b, mut held) = (0, 0, 0, [0; 10]);
        let above = |p: u64| (8 * (1 - p / 128), 1 - p / 64 % 2, 1 - p / 32 % 2);
        match self.prefix {
            Prefix::Old => {
                if self.pp != 0 {
                    c.expect(&[self.pp])?;
                }
                if let Some(rex @ 0x40..=0x4F) = bytes.get(c.at) {
                    (r, x, b) = (u64::from(rex / 4 % 2 * 8), u64::from(rex / 2 % 2), u64::from(rex % 2));
                    c.at += 1;
                }
                c.expect(MAPS[self.map])?;
            }
            Prefix::Vex => {
                let first = c.byte()?;
                (r, x, b) = above(c.byte()?);
                if first == 0xC4 {
                    c.at += 1;
                } else {
                    (x, b) = (0, 0);
                }
                held[Vvvv as usize] = 15 - u64::from(*bytes.get(c.at - 1)?) / 8 % 16;
            }
            Prefix::Evex => {
                c.expect(&[0x62])?;
                let (p, q, s) = (c.byte()?, c.byte()?, c.byte()?);
                (r, x, b) = above(p);
                r += 16 * (1 - p / 16 % 2);
                held[Vvvv as usize] = 15 - q / 8 % 16 + 16 * (1 - s / 8 % 2);
                held[Mask as usize] = s % 8;
            }
        }
        held[Added as usize] = c.byte()? % 8 + 8 * b;
        if self.modrm {
            let m = c.byte()?;
            held[Reg as usize] = m / 8 % 8 + r;
            if m / 64 == 3 {
                held[Rm as usize] = m % 8 + 8 * b + if self.prefix == Prefix::Evex { 16 * x } else { 0 };
            } else {
                let mut base = m % 8;
                if base == 4 {
                    let s = c.byte()?;
                    base = s % 8;
                    held[Index as usize] = s / 8 % 8 + 8 * x;
                }
                held[Base as usize] = base + 8 * b;
                held[Disp as usize] = match m / 64 {
                    0 => 0,
                    1 => c.number(1, true)?.wrapping_mul(self.scale),
                    _ => c.number(4, true)?,
                };
            }
        }
        let last = c.number(self.size, self.signed)?;
        held[Number as usize] = last;
        held[Target as usize] = (c.at as u64).wrapping_add(last);
        PARTS.iter().filter(|&&p| self.holds[p as usize].is_empty()).for_each(|&p| held[p as usize] = 0);
        Some((held, c.at))
    }

    /// The bytes of an instruction with these fields at `at`. `called`: its last four bytes are for a linker to fill.
    fn write(&self, held: &Held, at: usize, called: bool) -> Option<Vec<u8>> {
        let is = |p: Part| held[p as usize];
        let has = |p: Part| !self.holds[p as usize].is_empty();
        let reg = self.digit.unwrap_or(is(Reg));

        // the ModRM byte, and what belongs to it
        let mut tail: Vec<u8> = Vec::new();
        let (mut x, mut b) = (0, is(Added) / 8);
        if has(Base) {
            let (base, index, disp) = (is(Base), is(Index), is(Disp) as i64);
            if has(Index) && index == 4 {
                return None; // there it says: no index
            }
            let sib = has(Index) || base % 8 == 4;
            let units = disp / self.scale as i64;
            let (mode, bytes) = if disp == 0 && base % 8 != 5 {
                (0, vec![])
            } else if disp % self.scale as i64 == 0 && i8::try_from(units).is_ok() {
                (1, vec![units as u8])
            } else {
                (2, i32::try_from(disp).ok()?.to_le_bytes().to_vec())
            };
            tail.push((mode * 64 + reg % 8 * 8 + if sib { 4 } else { base % 8 }) as u8);
            if sib {
                tail.push((if has(Index) { index % 8 } else { 4 } * 8 + base % 8) as u8);
            }
            tail.extend(bytes);
            (x, b) = (if has(Index) { index / 8 } else { 0 }, base / 8);
        } else if self.modrm {
            tail.push((192 + reg % 8 * 8 + is(Rm) % 8) as u8);
            (x, b) = (is(Rm) / 16, is(Rm) / 8 % 2);
        }

        // what comes before
        let (w, r, v) = (u64::from(self.wide), reg / 8 % 2, is(Vvvv));
        let above = (1 - r) * 128 + (1 - x) * 64 + (1 - b) * 32;
        let last = (15 - v % 16) * 8 + u64::from(self.pp);
        let mut out: Vec<u8> = Vec::new();
        match self.prefix {
            Prefix::Old => {
                if self.pp != 0 {
                    out.push(self.pp);
                }
                // Without a REX prefix, 4 to 7 are not the low bytes of rsp, rbp, rsi and rdi, but ah, ch, dh and bh.
                let low = self.low_bytes.iter().any(|&p| (4..8).contains(&is(p)));
                let rex = w * 8 + r * 4 + x * 2 + b;
                if rex != 0 || low {
                    out.push((64 + rex) as u8);
                }
                out.extend(MAPS[self.map]);
            }
            Prefix::Vex => {
                if self.map == 1 && (w, x, b) == (0, 0, 0) {
                    out.extend([0xC5, ((1 - r) * 128 + last) as u8]);
                } else {
                    out.extend([0xC4, (above + self.map as u64) as u8, (w * 128 + last) as u8]);
                }
            }
            Prefix::Evex => out.extend([
                0x62,
                (above + (1 - reg / 16) * 16 + self.map as u64) as u8,
                (w * 128 + last + 4) as u8,
                (u64::from(self.long) * 64 + (1 - v / 16) * 8 + is(Mask)) as u8,
            ]),
        }
        out.push(self.opcode + (is(Added) % 8) as u8);
        out.extend(tail);

        let end = (at + out.len() + self.size) as u64;
        let last = if called { 0 } else if has(Target) { is(Target).wrapping_sub(end) } else { is(Number) };
        out.extend(&last.to_le_bytes()[..self.size]);
        Some(out)
    }
}

/// The placeholder h as this number, beside what the others are; none if it was something else, or if there is no such mask. (Which
/// general registers can stand in a row, the row says.)
fn settle(all: &mut Instance, h: &str, n: u64) -> Option<()> {
    if h == "M" && n >= 8 {
        return None;
    }
    match all.iter().find(|(g, _)| g == h) {
        Some((_, old)) => (*old == n).then_some(()),
        None => {
            all.push((h.to_string(), n));
            Some(())
        }
    }
}

impl Way {
    /// What stands at `at`, if it was written in this way: what the placeholders are, the function called, and its end.
    pub fn read_at<'a>(&self, bytes: &[u8], at: usize, calls: Calls<'a>) -> Option<(Instance, Option<&'a str>, usize)> {
        let mut all = Instance::new();
        let end = match &self.form {
            Form::Bytes(b) => (bytes.get(at..at + b.len())? == b.as_slice()).then_some(at + b.len())?,
            Form::Word { .. } => at + 4,
            Form::Code(c) => c.find(bytes, at)?.1,
        };
        let callee = end.checked_sub(4).and_then(calls);
        // A jump with a place for any distance can go to a function too.
        let may = match &self.form {
            Form::Bytes(_) => false,
            Form::Word { fields, .. } => fields.iter().any(|f| f.how == How::Ahead && f.width == 26),
            Form::Code(c) => self.callee.is_some() || !c.holds[Target as usize].is_empty() && c.size == 4,
        };
        if self.callee.is_some() && callee.is_none() || callee.is_some() && !may {
            return None;
        }
        match &self.form {
            Form::Bytes(_) => {}
            Form::Word { value, mask, fields } => {
                let word = u32::from_le_bytes(bytes.get(at..end)?.try_into().ok()?);
                if word & mask != *value {
                    return None;
                }
                for f in fields {
                    let v = u64::from(word >> f.low) & ((1 << f.width) - 1);
                    let n = match f.how {
                        How::Ahead if callee.is_some() && v == 0 => continue, // a linker fills it
                        How::Ahead if callee.is_some() => return None,
                        How::Is => v,
                        How::Over(k) => v * k,
                        How::From(k) => k.checked_sub(v)?,
                        How::Ahead => {
                            let above = 64 - f.width;
                            u64::try_from(at as i64 + 4 * ((v << above) as i64 >> above)).ok()?
                        }
                    };
                    settle(&mut all, &f.hole, n)?;
                }
            }
            Form::Code(c) => {
                let (held, _) = c.find(bytes, at)?;
                if c.write(&held, at, callee.is_some())? != bytes[at..end] {
                    return None;
                }
                for (h, n) in &c.fixed {
                    settle(&mut all, h, *n)?;
                }
                for p in PARTS {
                    let (holds, n) = (&c.holds[p as usize], held[p as usize]);
                    let can = match p {
                        Target if callee.is_some() => continue,
                        Target => n as i64 >= 0,
                        Number => c.below.map_or(true, |k| n < k),
                        Mask => n != 0, // there it says: no mask
                        _ => true,
                    };
                    for v in holds {
                        match v {
                            Val::Hole(h) if can => settle(&mut all, h, n)?,
                            Val::Is(k) if can && *k == n => {}
                            _ => return None,
                        }
                    }
                }
            }
        }
        Some((all, callee, end))
    }

    /// The row of the table with this instance in it.
    pub fn row(&self, pattern: &[Pat], arm: bool, all: &Instance, callee: Option<&str>) -> Vec<Pat> {
        let is = |h: &str| all.iter().find(|(g, _)| g == h).map(|(_, n)| *n);
        let jump = |h: &str| match &self.form {
            Form::Word { fields, .. } => fields.iter().any(|f| f.hole == h && f.how == How::Ahead),
            Form::Code(c) => c.holds[Target as usize].iter().any(|v| *v == Val::Hole(h.to_string())),
            Form::Bytes(_) => false,
        };
        let atom = |t: &str| {
            if let Some(h) = t.strip_prefix('.').filter(|h| PLACEHOLDER_REGS.contains(h)) {
                return is(h).map_or(t.to_string(), |n| if arm { format!(".x{n}") } else { format!(".{}", X86_REGS[n as usize]) });
            }
            match (is(t), callee) {
                (Some(n), _) if t == "M" || PLACEHOLDER_VECS.contains(&t) || self.decimal.iter().any(|d| d == t) => n.to_string(),
                (Some(n), _) => format!("{n:#x}"),
                (None, Some(f)) if self.callee.as_deref() == Some(t) || jump(t) => f.to_string(),
                _ => t.to_string(),
            }
        };
        fn fill(p: &Pat, atom: &dyn Fn(&str) -> String) -> Pat {
            match p {
                Pat::Atom(t) => Pat::Atom(atom(t)),
                Pat::List(l) => Pat::List(l.iter().map(|p| fill(p, atom)).collect()),
            }
        }
        pattern.iter().map(|p| fill(p, &atom)).collect()
    }

    /// A line `= ENCODING ; OPERANDS`, without its `=`. None: it names read-only data, and an object has none.
    pub fn read(line: &str, need: Option<String>) -> Result<Option<Way>, String> {
        let (encoding, operands) = line.split_once(';').unwrap_or((line, ""));
        let operands: Vec<&str> = operands.split_ascii_whitespace().collect();
        let bits: String = encoding.split_ascii_whitespace().collect();
        if bits.len() == 32 && bits.bytes().all(|c| matches!(c, b'0' | b'1') || c.is_ascii_alphabetic()) {
            return Way::word(&bits, &operands, need).map(Some);
        }
        Way::code(encoding, &operands, need).map_err(|e| format!("{e} in the encoding {line}"))
    }

    /// `= BITS ; NOTES` of AArch64's table.
    fn word(bits: &str, notes: &[&str], need: Option<String>) -> Result<Way, String> {
        let (mut value, mut mask) = (0, 0);
        let mut places: Vec<(char, u32, u32)> = Vec::new(); // each letter, with its lowest bit and its width
        for (c, bit) in bits.chars().zip((0..32).rev()) {
            if matches!(c, '0' | '1') {
                mask |= 1 << bit;
                value |= u32::from(c == '1') << bit;
                continue;
            }
            match places.iter_mut().find(|(d, _, _)| *d == c) {
                Some((_, low, width)) if *low == bit + 1 => (*low, *width) = (bit, *width + 1),
                Some(_) => return Err(format!("the places of {c} do not lie together in {bits}")),
                None => places.push((c, bit, 1)),
            }
        }
        let mut fields: Vec<Field> =
            places.iter().filter(|(c, _, _)| c.is_ascii_uppercase()).map(|&(c, low, width)| Field { hole: c.to_string(), low, width, how: How::Is }).collect();
        let mut told = String::new();
        let mut callee = None;
        for note in notes {
            let bad = || format!("the note {note} in {bits}");
            let (l, r) = note.split_once('=').ok_or_else(bad)?;
            let (hole, letter, how) = match l {
                "needs" => continue,
                "call" => {
                    fields.iter_mut().find(|f| f.hole == r).ok_or_else(bad)?.how = How::Ahead;
                    callee = Some(r.to_string());
                    continue;
                }
                "pc" => (r, r.to_ascii_lowercase(), How::Ahead),
                _ => match (r.split_once('*'), r.split_once('-')) {
                    (Some((c, k)), _) => (l, c.to_string(), How::Over(k.parse().map_err(|_| bad())?)),
                    (_, Some((k, c))) => (l, c.to_string(), How::From(k.parse().map_err(|_| bad())?)),
                    _ => (l, r.to_string(), How::Is),
                },
            };
            let &(_, low, width) = places.iter().find(|(c, _, _)| c.to_string() == letter).ok_or_else(bad)?;
            fields.push(Field { hole: hole.to_string(), low, width, how });
            told += &letter;
        }
        if places.iter().any(|(c, _, _)| c.is_ascii_lowercase() && !told.contains(*c)) {
            return Err(format!("a field that no note explains, in {bits}"));
        }
        Ok(Way { form: Form::Word { value, mask, fields }, callee, decimal: Vec::new(), need })
    }

    /// `= ENCODING ; OPERANDS` of x86-64's table.
    fn code(encoding: &str, operands: &[&str], need: Option<String>) -> Result<Option<Way>, String> {
        let hex = |t: &str| (t.len() == 2).then(|| u8::from_str_radix(t, 16).ok()).flatten();
        let mut t = encoding.split_ascii_whitespace().peekable();
        if operands.is_empty() {
            if let Some(bytes) = encoding.split_ascii_whitespace().map(hex).collect::<Option<Vec<u8>>>() {
                return Ok(Some(Way { form: Form::Bytes(bytes), callee: None, decimal: Vec::new(), need }));
            }
        }
        let mut c = Code { scale: 1, ..Default::default() };
        let mut decimal = Vec::new();
        let mut callee = None;

        if let Some(p) = t.next_if(|t| t.contains("VEX.")) {
            for part in p.split('.') {
                match part {
                    "VEX" => c.prefix = Prefix::Vex,
                    "EVEX" => c.prefix = Prefix::Evex,
                    "512" if c.prefix == Prefix::Evex => c.long = true,
                    "66" => c.pp = 1,
                    "F3" => c.pp = 2,
                    "0F" => c.map = 1,
                    "0F38" => c.map = 2,
                    "0F3A" => c.map = 3,
                    "W1" => c.wide = true,
                    "128" | "W0" => {}
                    _ => return Err(part.to_string()),
                }
            }
        } else {
            if let Some(p) = t.next_if(|t| matches!(*t, "66" | "F3")) {
                c.pp = hex(p).unwrap_or(0);
            }
            c.wide = t.next_if_eq(&"REX.W").is_some();
            if t.next_if_eq(&"0F").is_some() {
                // 38 and 3A are a part of the map only if an opcode comes after them
                let rest: Vec<&str> = t.clone().take(2).collect();
                c.map = match rest[..] {
                    ["38", op] if hex(op).is_some() => 2,
                    ["3A", op] if hex(op).is_some() => 3,
                    _ => 1,
                };
                if c.map > 1 {
                    t.next();
                }
            }
        }
        let mut count = false;
        let op = t.next().ok_or("no opcode")?;
        c.opcode = hex(op.strip_suffix("+r").unwrap_or(op)).ok_or(op)?;
        for t in t {
            let (size, signed) = match t {
                "cb" | "ib" => (1, false),
                "sb" | "rel8" => (1, true),
                "id" => (4, false),
                "sd" | "rel32" => (4, true),
                "iq" => (8, false),
                _ if t.starts_with('/') => {
                    c.modrm = true;
                    c.digit = t[1..].parse().ok();
                    continue;
                }
                _ => {
                    c.scale = t.strip_prefix("d8*").and_then(|k| k.parse().ok()).ok_or(t)?;
                    continue;
                }
            };
            (c.size, c.signed) = (size, signed);
            count = t == "cb";
        }
        for o in operands {
            let (l, r) = o.split_once('=').ok_or(*o)?;
            let vals = |r: &str| -> Vec<Val> {
                r.split(',')
                    .map(|x| match (X86_REGS.iter().position(|g| *g == x), x.parse()) {
                        (Some(g), _) => Val::Is(g as u64),
                        (_, Ok(n)) => Val::Is(n),
                        _ => Val::Hole(x.to_string()),
                    })
                    .collect()
            };
            let part = match l {
                "needs" => continue,
                "call" => {
                    callee = Some(r.to_string());
                    continue;
                }
                "data" | "data1" | "data4" | "data16" => return Ok(None),
                "mem" => {
                    let parts: Vec<&str> = r.split('+').collect();
                    let (base, index, disp) = match parts[..] {
                        [b, n] => (b, None, n),
                        [b, s, n] => (b, Some(s), n),
                        _ => return Err(o.to_string()),
                    };
                    c.holds[Base as usize] = vals(base);
                    c.holds[Index as usize] = index.map_or(Vec::new(), vals);
                    c.holds[Disp as usize] = vals(disp);
                    continue;
                }
                "imm" => {
                    let (r, below) = r.split_once('<').map_or((r, None), |(r, k)| (r, k.parse().ok()));
                    c.below = below;
                    c.holds[Number as usize] = vals(r);
                    continue;
                }
                "reg8" | "reg" => Reg,
                "rm8" | "rm" => Rm,
                "vvvv" => Vvvv,
                "k" => Mask,
                "r" => Added,
                "rel" => Target,
                _ => {
                    let [Val::Is(n)] = vals(r)[..] else { return Err(o.to_string()) };
                    c.fixed.push((l.to_string(), n));
                    decimal.push(l.to_string());
                    continue;
                }
            };
            if l.ends_with('8') {
                c.low_bytes.push(part);
            }
            c.holds[part as usize] = vals(r);
        }
        if count {
            decimal.extend(c.holds[Number as usize].iter().filter_map(|v| if let Val::Hole(h) = v { Some(h.clone()) } else { None }));
        }
        Ok(Some(Way { form: Form::Code(c), callee, decimal, need }))
    }
}
