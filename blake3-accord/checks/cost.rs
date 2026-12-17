//! Compile this identical caller against one release rlib at a time.
//! `answers` exercises the workload with no timing. Only run `sample`
//! under the bench lock. The clocks and decisions come from bench-hashes.
use clocks::{Counts, load, summary};
use contender::{Mode, convenience as c, throughput as t};
use std::collections::BTreeMap;
use std::{env, fs, hint::black_box};

struct Run {
    timed: bool,
    starts: Vec<u64>,
}

impl Run {
    fn cell(&mut self, id: &str, mut call: impl FnMut()) {
        call();
        if !self.timed {
            return;
        }
        let mut counts = Counts::default();
        let samples = clocks::measure(12, 8_000_000, &mut call);
        for sample in &samples {
            self.starts.push(sample.started_ns);
            let c = sample.counts.expect("need a hardware cycle counter");
            counts = counts.plus(c);
            println!(
                "sample {id} {} {} {} {} {} {} {} {} {} {}",
                sample.started_ns,
                sample.wall_ns,
                sample.calls,
                sample.cpu_ns.unwrap_or(0),
                c.p.cycles,
                c.p.instructions,
                c.p.time_ns,
                c.e.cycles,
                c.e.instructions,
                c.e.time_ns
            );
        }
        let (wall, calls) = summary::mean_totals(samples.iter().map(|x| (x.wall_ns, x.calls)));
        let cycles = counts.p.cycles + counts.e.cycles;
        assert!(cycles > 0);
        println!(
            "total {id} {wall} {calls} {cycles} {}",
            counts.p.instructions + counts.e.instructions
        );
    }
}

// Compare every output on both sides before timing. Saving the whole
// answer avoids accepting agreement on a sampled byte or a short hash.
fn answer(name: &str, bytes: &[u8]) {
    use std::fmt::Write;
    let mut text = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(text, "{b:02x}").unwrap();
    }
    println!("answer {name} {text}");
}

fn exercise(timed: bool) {
    contender::initialize();
    println!("version {}", contender::BUILD_VERSION);
    println!(
        "state {} {}",
        size_of::<c::Hasher>(),
        size_of::<contender::OutputReader>()
    );
    println!("entry {}", c::hash as *const () as usize % 4096);
    if timed {
        println!("clock {}", clocks::WALL_CLOCK);
        println!("overhead {}", clocks::read_overhead());
        load::tick();
    }
    let mut run = Run {
        timed,
        starts: Vec::new(),
    };
    let mut mem = vec![t::Block::ZERO; 16385];
    for (i, v) in t::Block::bytes_mut(&mut mem).iter_mut().enumerate() {
        *v = (i % 251) as u8;
    }
    let input = &t::Block::bytes(&mem)[..1 << 20];
    for len in [0, 32, 64, 65, 256, 1024, 4096, 16384, 65536, 1 << 20] {
        let tag = format!("hash-{len}");
        let bytes = &input[..len];
        run.cell(&tag, || {
            black_box(c::hash(black_box(bytes)));
        });
        answer(&tag, c::hash(bytes).as_bytes());
    }
    let key = [89; 32];
    let mode = Mode::Keyed(&key);
    run.cell("keyed-64", || {
        black_box(c::hash_with(mode, black_box(&input[..64])));
    });
    answer("keyed-64", c::hash_with(mode, &input[..64]).as_bytes());
    for (n, piece) in [(64, 64), (4096, 128), (1 << 20, 16384)] {
        let tag = format!("feed-{n}-{piece}");
        let feed = || {
            let mut h = c::Hasher::new(Mode::Plain, None);
            for part in black_box(&input[..n]).chunks(piece) {
                h.update(part);
            }
            h.finalize()
        };
        run.cell(&tag, || {
            black_box(feed());
        });
        answer(&tag, feed().as_bytes());
    }
    let tree = t::TreeHasher::new(Mode::Plain);
    run.cell("tree-16384", || {
        black_box(tree.hash(black_box(&input[..16384])));
    });
    answer("tree-16384", tree.hash(&input[..16384]).as_bytes());
    let mut out = [[0; 32]; 256];
    for (n, len) in [(16, 64), (256, 64), (256, 1024)] {
        let tag = format!("batch-{n}-{len}");
        let batch = t::Batch::from_blocks(&mem[..n * len / 64], len);
        run.cell(&tag, || {
            t::hash_many(Mode::Plain, black_box(&batch), black_box(&mut out[..n]));
            black_box(&out[..n]);
        });
        answer(&tag, out[..n].as_flattened());
    }
    let packed: [[u8; 32]; 256] =
        std::array::from_fn(|i| input[i * 32..i * 32 + 32].try_into().unwrap());
    run.cell("packed-256-32", || {
        tree.hash_many(black_box(&packed[..]), black_box(&mut out));
        black_box(&out);
    });
    answer("packed-256-32", out.as_flattened());
    let mut bytes = [0; 4096];
    run.cell("xof-4096", || {
        let mut reader = c::hash_xof(mode, black_box(&input[..32]));
        reader.fill(black_box(&mut bytes));
        black_box(&bytes);
    });
    answer("xof-4096", &bytes);
    let mut nodes = [[0; 16]; 256];
    run.cell("tweak-256-32", || {
        tree.compress_many_32_sequential_trunc16(black_box(&packed), 123, black_box(&mut nodes));
        black_box(&nodes);
    });
    answer("tweak-256-32", nodes.as_flattened());
    let seeds = nodes;
    run.cell("chain-256-16", || {
        tree.compress_chains_16_strided_trunc16(
            black_box(&seeds),
            456,
            100,
            16,
            black_box(&mut nodes),
        );
        black_box(&nodes);
    });
    answer("chain-256-16", nodes.as_flattened());
    let indices: [u32; 16] = std::array::from_fn(|i| i as u32 * 39);
    let counters: [u64; 16] = std::array::from_fn(|i| (i as u64) << 32);
    run.cell("paths-16-15", || {
        tree.compress_merkle_paths_trunc16(
            black_box(&seeds),
            16,
            15,
            &indices,
            None,
            &counters,
            777,
            black_box(&mut nodes[..16]),
        );
        black_box(&nodes[..16]);
    });
    answer("paths-16-15", nodes[..16].as_flattened());
    if timed {
        let windows = load::windows();
        for w in &windows {
            println!(
                "window {} {} {} {}",
                w.start_ns, w.end_ns, w.other_milli_cpus, w.steal_milli_cpus
            );
        }
        if windows.is_empty()
            || !run
                .starts
                .iter()
                .all(|t| windows.iter().any(|w| w.holds(*t)))
        {
            panic!("missing machine load readings");
        }
        println!(
            "load {}",
            if windows.iter().any(|w| w.busy()) {
                "busy"
            } else {
                "quiet"
            }
        );
    }
}

type Costs = BTreeMap<String, (u128, u128)>;
fn data(path: &str) -> (Costs, Vec<String>) {
    let lines = fs::read_to_string(path).unwrap();
    assert!(lines.ends_with("load quiet\n"));
    let mut cells = Costs::new();
    let mut output = Vec::new();
    for l in lines.lines() {
        if l.starts_with("answer ") {
            output.push(l.to_owned());
        }
        if !l.starts_with("total ") {
            continue;
        }
        let v = l.split_whitespace().collect::<Vec<_>>();
        let calls: u64 = v[3].parse().unwrap();
        let mean = |s: &str| summary::mean([(s.parse().unwrap(), calls)]);
        assert!(
            cells
                .insert(v[1].into(), (mean(v[2]), mean(v[4])))
                .is_none()
        );
    }
    assert!(!cells.is_empty() && cells.len() == output.len());
    (cells, output)
}

fn compare(paths: &[String]) {
    assert!(paths.len() >= 6 && paths.len().is_multiple_of(2));
    let mut cells = BTreeMap::new();
    for pair in paths.chunks_exact(2) {
        let (a, x) = data(&pair[0]);
        let (b, y) = data(&pair[1]);
        assert_eq!(x, y);
        assert!(a.keys().eq(b.keys()));
        for (name, c) in a {
            let other = b[&name];
            let entry = cells
                .entry(name)
                .or_insert_with(|| (Vec::new(), Vec::new()));
            entry.0.push((c.0, other.0));
            entry.1.push((c.1, other.1));
        }
    }
    let walls: Vec<_> = cells.values().map(|c| c.0.clone()).collect();
    let judgments = summary::discoveries(&walls, 50, 50);
    for ((name, (t, c)), j) in cells.iter().zip(judgments) {
        assert_eq!(t.len() * 2, paths.len());
        // Absolute costs are the arithmetic means of the placement means;
        // comparisons use the paired ratios, never ratios of these columns.
        let milli = |x: u128| ((x * 1000 / t.len() as u128) + (1 << 63)) >> 64;
        println!(
            "result {name} {:?} {} {} {} {} {} {}",
            j.verdict,
            j.ratio_permille,
            summary::geometric_mean_permille(c),
            milli(t.iter().map(|p| p.0).sum()),
            milli(t.iter().map(|p| p.1).sum()),
            milli(c.iter().map(|p| p.0).sum()),
            milli(c.iter().map(|p| p.1).sum())
        );
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    match args[0].as_str() {
        "answers" => exercise(false),
        "quiet" => load::wait_until_quiet(),
        "sample" => exercise(true),
        "compare" => compare(&args[1..]),
        _ => panic!("expected answers, quiet, sample, or compare"),
    }
}
