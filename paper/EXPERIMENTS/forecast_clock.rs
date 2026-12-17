//! Run one assigned seat in a separate process per placement. All timings,
//! load windows and paired decisions come from bench-hashes' clocks crate.
use clocks::{load, summary};
use std::collections::BTreeMap;
use std::ffi::{c_char, c_void, CString};
use std::{env, fs, hint::black_box, slice};

#[link(name = "dl")]
unsafe extern "C" {
    fn dlopen(path: *const c_char, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
}

type Read = unsafe extern "C" fn(*const u8, u64) -> u64;
type Compress = unsafe extern "C" fn(*mut u8, *const u8, *const u8, u64, u64);
const CASES: usize = 8;

#[repr(align(64))]
struct Input([u8; 512]);
#[repr(align(64))]
struct Output([u8; 128]);

struct Case {
    input: Input,
    output: Output,
    original: Vec<u8>,
    expected: Vec<u8>,
    start: usize,
    dst: usize,
    args: (u64, u64),
}

fn number(s: &[u8]) -> u64 {
    u64::from_le_bytes(s.try_into().unwrap())
}

fn vectors(path: &str, block: bool) -> [Case; CASES] {
    let bytes = fs::read(path).unwrap();
    let mut rest = &bytes[..];
    let cases = std::array::from_fn(|i| {
        let n = number(&rest[..8]) as usize;
        let (original, tail) = rest[8..].split_at(n);
        let (expected, next) = tail.split_at(if block { 64 } else { 8 });
        rest = next;
        let args = if block {
            assert_eq!(n, 112);
            (number(&original[96..104]), number(&original[104..]))
        } else {
            (n as u64, 0)
        };
        let mut input = Input([0; 512]);
        let start = 7 * i;
        input.0[start..start + n].copy_from_slice(original);
        Case {
            input,
            output: Output([0xa5; 128]),
            original: original.to_vec(),
            expected: expected.to_vec(),
            start,
            dst: 3 * i,
            args,
        }
    });
    assert!(rest.is_empty());
    cases
}

fn load_entry(so: &str, sym: &str, image: &str, entry: usize, layout: usize) -> *mut c_void {
    let path = CString::new(so).unwrap();
    let name = CString::new(sym).unwrap();
    let code = fs::read(image).unwrap();
    assert!(entry < code.len());
    // The driver links exactly one previously audited member per file.
    // Keep this handle open for the rest of the process.
    let handle = unsafe { dlopen(path.as_ptr(), 2) };
    assert!(!handle.is_null(), "cannot load {so}");
    let f = unsafe { dlsym(handle, name.as_ptr()) };
    assert!(!f.is_null(), "missing {sym}");
    assert_eq!(f as usize % 4096, layout);
    let first = f.cast::<u8>().wrapping_sub(entry);
    assert_eq!(unsafe { slice::from_raw_parts(first, code.len()) }, code);
    f
}

impl Case {
    fn src(&self) -> *const u8 {
        self.input.0.as_ptr().wrapping_add(self.start)
    }

    fn compress(&mut self, f: Compress) {
        let src = self.src();
        let dst = self.output.0.as_mut_ptr().wrapping_add(self.dst);
        // Two disjoint runs and a fresh destination; 32 + 64 input bytes.
        unsafe { f(dst, src, src.add(32), self.args.0, self.args.1) }
    }

    fn check(&mut self, fp: *mut c_void, block: bool) {
        if block {
            self.output.0.fill(0xa5);
            self.compress(unsafe { std::mem::transmute::<*mut c_void, Compress>(fp) });
            let mut want = [0xa5; 128];
            want[self.dst..self.dst + 64].copy_from_slice(&self.expected);
            assert_eq!(self.output.0, want);
        } else {
            let f = unsafe { std::mem::transmute::<*mut c_void, Read>(fp) };
            assert_eq!(unsafe { f(self.src(), self.args.0) }, number(&self.expected));
        }
        assert_eq!(self.input.0[self.start..self.start + self.original.len()], self.original);
    }
}

fn exercise(path: &str, timed: bool) {
    let list = fs::read_to_string(path).unwrap();
    assert_eq!(list.lines().count(), 24);
    let mut stamps = vec![];
    if timed {
        println!("clock {} {}", clocks::WALL_CLOCK, clocks::read_overhead());
        load::tick();
    }
    for line in list.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [key, so, symbol, image, entry, layout, inputs, kind] = fields[..] else {
            panic!("manifest width")
        };
        assert!(matches!(kind, "block" | "read"));
        let block = kind == "block";
        let ptr = load_entry(so, symbol, image, entry.parse().unwrap(), layout.parse().unwrap());
        let mut cases = vectors(inputs, block);
        for case in &mut cases {
            case.check(ptr, block);
        }
        if !timed {
            println!("checked {key}");
            continue;
        }
        let batches = if block {
            let f = unsafe { std::mem::transmute::<*mut c_void, Compress>(ptr) };
            clocks::measure(12, 8_000_000, || {
                for case in &mut cases {
                    case.compress(f);
                }
            })
        } else {
            let f = unsafe { std::mem::transmute::<*mut c_void, Read>(ptr) };
            clocks::measure(12, 8_000_000, || {
                for case in &cases {
                    black_box(unsafe { f(case.src(), case.args.0) });
                }
            })
        };
        for case in &mut cases {
            case.check(ptr, block);
        }
        let mut cycles = 0u128;
        let counted = batches.iter().all(|s| s.counts.is_some());
        assert!(counted || (cfg!(target_arch = "aarch64") && batches.iter().all(|s| s.counts.is_none())));
        for b in &batches {
            stamps.push(b.started_ns);
            let c = b.counts.unwrap_or_default();
            let ticks = c.p.cycles + c.e.cycles;
            assert!(!counted || ticks > 0);
            cycles += u128::from(ticks);
            println!("batch {key} {} {} {} {ticks} {}", b.started_ns, b.wall_ns, b.calls, c.p.instructions + c.e.instructions);
        }
        let (wall, calls) = summary::mean_totals(batches.iter().map(|b| (b.wall_ns, b.calls)));
        println!("total {key} {wall} {} {cycles}", calls * CASES as u128);
    }
    if !timed {
        return;
    }
    let windows = load::windows();
    for w in &windows {
        println!("window {} {} {} {}", w.start_ns, w.end_ns, w.other_milli_cpus, w.steal_milli_cpus);
    }
    assert!(!windows.is_empty() && stamps.iter().all(|t| windows.iter().any(|w| w.holds(*t))));
    println!("load {}", if windows.iter().any(|w| w.busy()) { "busy" } else { "quiet" });
}

type Cost = (u128, Option<u128>);
fn totals(path: &str) -> BTreeMap<String, Cost> {
    let text = fs::read_to_string(path).unwrap();
    assert!(text.ends_with("load quiet\n"));
    let mut values = BTreeMap::new();
    for line in text.lines().filter(|s| s.starts_with("total ")) {
        let f = line.split_whitespace().collect::<Vec<_>>();
        let n: u64 = f[3].parse().unwrap();
        let mean = |s: &str| summary::mean([(s.parse().unwrap(), n)]);
        let value = (mean(f[2]), (f[4] != "0").then(|| mean(f[4])));
        assert!(values.insert(f[1].to_string(), value).is_none());
    }
    assert_eq!(values.len(), 24);
    values
}

fn compare(paths: &[String]) {
    assert_eq!(paths.len(), 16);
    let mut groups: BTreeMap<String, Vec<(Cost,Cost)>> = BTreeMap::new();
    for pair in paths.chunks_exact(2) {
        let (a,b) = (totals(&pair[0]), totals(&pair[1]));
        assert!(a.keys().eq(b.keys()));
        for (name,c) in a {
            groups.entry(name.clone()).or_default().push((c,b[&name]));
        }
    }
    let wall: Vec<Vec<_>> = groups.values().map(|v|v.iter().map(|(a,b)|(a.0,b.0)).collect()).collect();
    let judgments = summary::discoveries(&wall, 50, 50);
    for ((name,v),j) in groups.iter().zip(judgments) {
        assert_eq!(v.len(), 8);
        let cycles: Option<Vec<_>> = v.iter().map(|(a,b)| Some((a.1?, b.1?))).collect();
        let clocks = cycles.map_or_else(|| "NA".into(), |s|summary::geometric_mean_permille(&s).to_string());
        println!("decision {name} {:?} {} {clocks}", j.verdict, j.ratio_permille);
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    match args[1].as_str() {
        "quiet" => load::wait_until_quiet(),
        "check" => exercise(&args[2],false),
        "sample" => exercise(&args[2],true),
        "compare" => compare(&args[2..]),
        _ => panic!("expected quiet, check, sample, or compare"),
    }
}
