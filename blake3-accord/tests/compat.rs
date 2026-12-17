//! No BLAKE3-Servil code is in the implementation. The released package
//! and the official implementation are independent test oracles.
use baseline::{Mode as Other, convenience as old, throughput as b};
use blake3_accord::{self as a, Mode, convenience as c, throughput as t};
use std::panic::{AssertUnwindSafe, catch_unwind};

const KEY: &[u8; 32] = b"whats the Elvish word for friend";
const CONTEXT: &str = "BLAKE3 2019-12-27 16:29:52 test vectors context";
const MODES: [(Mode<'static>, Other<'static>); 3] = [
    (Mode::Plain, Other::Plain),
    (Mode::Keyed(KEY), Other::Keyed(KEY)),
    (Mode::DeriveKey(CONTEXT), Other::DeriveKey(CONTEXT)),
];
fn start() {
    a::initialize();
    baseline::initialize();
}
fn data(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i % 251) as u8).collect()
}
fn fails(f: impl FnOnce()) {
    assert!(catch_unwind(AssertUnwindSafe(f)).is_err());
}

#[test]
fn all_official_vectors() {
    start();
    let raw = include_str!("../../reference/blake3-servil/test_vectors/test_vectors.json");
    let input = data(102400);
    let mut count = 0;
    let context = t::context_key(CONTEXT);
    assert_eq!(context.as_bytes(), b::context_key(CONTEXT).as_bytes());
    for case in raw.split("\"input_len\": ").skip(1) {
        let n: usize = case.split(',').next().unwrap().parse().unwrap();
        let msg = &input[..n];
        for ((mode, reference), name) in MODES.into_iter().zip(["hash", "keyed_hash", "derive_key"])
        {
            let text = case
                .split_once(&format!("\"{name}\": \""))
                .unwrap()
                .1
                .split('"')
                .next()
                .unwrap();
            assert_eq!(text.len(), 262);
            let bytes: [u8; 131] =
                std::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap());
            let expected = a::Hash::from_slice(&bytes[..32]).unwrap();
            assert_eq!(c::hash_with(mode, msg), expected, "{name} {n}");
            assert_eq!(
                old::hash_with(reference, msg).as_bytes(),
                expected.as_bytes()
            );
            assert_eq!(t::TreeHasher::new(mode).on_this_core().hash(msg), expected);
            let mut xof = c::hash_xof(mode, msg);
            let mut got = [0; 131];
            xof.fill(&mut got);
            assert_eq!(bytes, got);
            for width in [1, 63, 64, 511, 1024, 1025, 16384, 65537] {
                let mut h = c::Hasher::new(mode, Some(n as u64));
                for part in msg.chunks(width) {
                    h.update(part).update(&[]);
                }
                let mut saved = h.finalize_xof();
                assert_eq!(h.finalize(), expected, "{name} {n} piece {width}");
                h.update(b"more");
                for buf in got.chunks_mut(7) {
                    saved.fill(buf);
                }
                assert_eq!(saved.position(), 131);
                assert_eq!(got, bytes);
            }
            count += 1;
        }
        assert_eq!(
            c::hash_with(Mode::DeriveKeyWith(&context), msg),
            c::hash_with(Mode::DeriveKey(CONTEXT), msg)
        );
    }
    assert_eq!(count, 105);
}

#[test]
fn derivation_across_two_tree_boundaries() {
    start();
    let material = data(65539);
    for len in [0, 1, 63, 64, 65, 1024, 1025, 4096, 16384, 32768, 65537] {
        let context = "a".repeat(len);
        let key = t::context_key(&context);
        assert_eq!(key.as_bytes(), b::context_key(&context).as_bytes());
        for n in [0, 17, 64, 1024, 1025, 8192, 32768, 65536, 65537] {
            let input = &material[1..][..n];
            let expected = blake3::derive_key(&context, input);
            assert_eq!(c::hash_with(Mode::DeriveKey(&context), input), expected);
            assert_eq!(c::hash_with(Mode::DeriveKeyWith(&key), input), expected);
        }
    }
}

#[test]
fn shared_input_for_both_derivation_phases() {
    start();
    let text = "abcdefghijklmnopqrstuvwxyz".repeat(2700);
    for n in [0, 63, 64, 65, 1024, 1025, 16384, 32768, 65537] {
        for i in 0..64 {
            let context = &text[i..][..n];
            let material = &text.as_bytes()[63 - i..][..65538 - n];
            let expected = blake3::derive_key(context, material);
            assert_eq!(c::hash_with(Mode::DeriveKey(context), material), expected);
        }
    }
}

#[test]
fn incremental_clone_output_and_seek() {
    start();
    let bytes = data(1_048_583);
    for (mode, reference) in MODES {
        let mut new = c::Hasher::new(mode, None);
        let mut other = old::Hasher::new(reference, None);
        let mut copied = c::Hasher::new(Mode::Plain, Some(u64::MAX));
        for (i, part) in bytes.chunks(8311).enumerate() {
            new.update(part);
            other.update(part);
            copied.clone_from(&new);
            assert_eq!(
                new.finalize().as_bytes(),
                other.finalize().as_bytes(),
                "piece {i}"
            );
            let mut more = other.clone();
            assert_eq!(
                copied.update(b"+").finalize().as_bytes(),
                more.update(b"+").finalize().as_bytes()
            );
        }
        let mut x = new.finalize_xof();
        let mut y = other.finalize_xof();
        for position in [0, 63, 1, 64, 65, 123_456, (1 << 44) + 17, u64::MAX - 17050] {
            x.set_position(position);
            y.set_position(position);
            let mut saved = x.clone();
            for width in [1, 0, 9, 63, 64, 65, 255, 16384] {
                let mut dst = vec![0; width];
                let mut want = vec![0; width];
                x.fill(&mut dst);
                y.fill(&mut want);
                assert_eq!(x.position(), y.position());
                assert_eq!(dst, want);
                saved.fill(&mut dst);
                assert_eq!(dst, want);
            }
        }
        x.set_position(u64::MAX - 1);
        let mut dst = [77; 2];
        fails(|| x.fill(&mut dst));
        assert_eq!(x.position(), u64::MAX - 1);
        assert_eq!(dst, [77; 2]);
        x.fill(&mut dst[..1]);
        x.fill(&mut []);
        assert_eq!(x.position(), u64::MAX);
    }
    for n in [0, 1, 48, 64, 193, 1024, 65536, bytes.len()] {
        assert_eq!(c::hash(&bytes[..n]), *blake3::hash(&bytes[..n]).as_bytes());
        assert_eq!(
            c::hash_with(Mode::Keyed(KEY), &bytes[..n]),
            *blake3::keyed_hash(KEY, &bytes[..n]).as_bytes()
        );
        assert_eq!(
            c::hash_with(Mode::DeriveKey(CONTEXT), &bytes[..n]),
            blake3::derive_key(CONTEXT, &bytes[..n])
        );
    }
}

#[test]
fn last_group_across_clones_and_worker_boundaries() {
    start();
    let data = data(160 * 1024 + 7);
    let cuts = [
        1, 1023, 1024, 1025, 2048, 4095, 4096, 8192, 16383, 16384, 16385, 32768,
    ];
    for (mode, reference) in MODES {
        let mut h = c::Hasher::new(mode, Some(100_000));
        let mut seen = 0;
        let workers = a::__private::tree_subtree_halves;
        for (i, n) in cuts.into_iter().chain(cuts.into_iter().rev()).enumerate() {
            let stop = data.len().min(seen + n);
            let piece = &data[seen..stop];
            if i % 3 == 1 {
                a::__private::hasher_update_with(&mut h, piece, 2048, &workers);
            } else {
                h.update(piece);
            }
            seen = stop;
            let mut saved = h.clone();
            let mut buf = [0; 129];
            let mut expected = [0; 129];
            h.finalize_xof().fill(&mut buf);
            old::hash_xof(reference, &data[..seen]).fill(&mut expected);
            assert_eq!(buf, expected);
            assert_eq!(saved.update(b"").finalize(), expected[..32]);
            saved.update(&data[seen..]);
            assert_eq!(
                saved.finalize().as_bytes(),
                old::hash_with(reference, &data).as_bytes()
            );
        }
    }
}

#[test]
fn wide_boundaries_and_partial_groups() {
    start();
    #[cfg(target_arch = "x86_64")]
    {
        let wide = std::is_x86_feature_detected!("avx2")
            && std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("avx512vl");
        assert_eq!(
            a::__private::Sme2Turn::acquire().simd_degree(),
            if wide { 16 } else { 1 }
        );
    }
    let mut state = 0x84a3_d756_e19b_203fu64;
    let bytes: Vec<_> = (0..(1 << 20) + 66)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect();
    for power in 12..=20 {
        let size = 1 << power;
        for n in [size - 1, size, size + 1] {
            let offset = (power * 7 + n) % 64;
            let src = &bytes[offset..offset + n];
            assert_eq!(c::hash(src), *blake3::hash(src).as_bytes(), "plain {n}");
            let expected = blake3::keyed_hash(KEY, src);
            assert_eq!(c::hash_with(Mode::Keyed(KEY), src), *expected.as_bytes());
            let mut stream = c::Hasher::new(Mode::Keyed(KEY), None);
            for chunk in src.chunks(16 * 1024) {
                stream.update(chunk);
            }
            assert_eq!(stream.finalize(), *expected.as_bytes());
        }
    }
    for offset in 0..=64 {
        // Use a complete group as a root, then inside a larger tree
        // next to another group and a partial final chunk.
        for size in [16384, 32768, 32768 + 16384 + 733] {
            let src = &bytes[offset..][..size];
            assert_eq!(c::hash(src), *blake3::hash(src).as_bytes());
        }
    }
    // The caller chooses the address at which each output slice starts.
    let mut xof = c::hash_xof(Mode::Plain, &bytes);
    let mut expected = [0; 2048];
    blake3::Hasher::new()
        .update(&bytes)
        .finalize_xof()
        .fill(&mut expected);
    let mut target = [0; 2052];
    for offset in 0..4 {
        target.fill(79);
        xof.set_position(0);
        xof.fill(&mut target[offset..offset + 2048]);
        assert_eq!(target[offset..offset + 2048], expected);
        assert!(
            target[..offset]
                .iter()
                .chain(&target[offset + 2048..])
                .all(|&x| x == 79)
        );
    }
    let tree = t::TreeHasher::new(Mode::Keyed(KEY));
    let base = (1 << 44) + 64;
    let children: Vec<_> = (0..66)
        .map(|i| tree.subtree_cv(0, base + i, &bytes[i as usize..][..1024]))
        .collect();
    let mut got = [t::Cv::unset(); 33];
    tree.parent_cvs(&children, &mut got);
    for (i, value) in got.iter().enumerate() {
        assert_eq!(
            *value,
            tree.parent_cv(&children[2 * i], &children[2 * i + 1])
        );
    }
    for n in [0usize, 5, 64, 65, 129, 576, 960, 961, 1001, 1024] {
        let mut slots = vec![t::Block([61; 64]); 33 * n.div_ceil(64).max(1)];
        let batch = t::Batch::from_blocks_with(&mut slots, n, |i, msg| {
            msg.copy_from_slice(&bytes[i * 1027..][..n]);
        });
        let mut out = [[0; 32]; 33];
        tree.hash_many(&batch, &mut out);
        for (i, hash) in out.iter().enumerate() {
            assert_eq!(
                hash,
                blake3::keyed_hash(KEY, &bytes[i * 1027..][..n]).as_bytes()
            );
        }
    }
}

#[test]
fn digest_and_hex_contracts() {
    start();
    for k in 0u8..=255 {
        let bytes = std::array::from_fn(|i| k.wrapping_add(i as u8));
        let x = a::Hash::from(bytes);
        let y = baseline::Hash::from_bytes(bytes);
        let h = x.to_hex();
        assert_eq!(&*h, y.to_hex().as_str());
        assert_eq!(format!("{x:?}"), format!("{y:?}"));
        assert_eq!(x, h.to_uppercase().parse::<a::Hash>().unwrap());
        assert_eq!(x.as_slice(), y.as_slice());
        assert_eq!(x, bytes);
        assert_ne!(x, bytes[..31]);
        for i in 0..32 {
            let mut z = bytes;
            z[i] ^= 1;
            assert_ne!(x, a::Hash::from(z));
            assert_ne!(x, z[..]);
        }
        for pos in 0..64 {
            let mut digits = *h.as_bytes();
            digits[pos] = k;
            let got = a::Hash::from_hex(digits)
                .map(|h| h.to_string())
                .map_err(|e| e.to_string());
            let want = baseline::Hash::from_hex(digits)
                .map(|h| h.to_string())
                .map_err(|e| e.to_string());
            assert_eq!(got, want);
        }
    }
    let map = std::collections::HashMap::from([(c::hash(b"map").to_hex(), 1)]);
    assert_eq!(map.get(c::hash(b"map").to_hex().as_str()), Some(&1));
    assert!(a::Hash::from_hex("").is_err());
    assert!(a::Hash::from_slice(&[0; 31]).is_err());
}

fn pack<const N: usize>(mode: Mode, reference: Other, count: usize)
where
    [[u8; N]]: t::Prepared + b::Prepared,
{
    use t::Prepared;
    let messages = (0..count)
        .map(|i| std::array::from_fn(|j| (j ^ i) as u8))
        .collect::<Vec<[u8; N]>>();
    let new = t::TreeHasher::new(mode);
    let old = b::TreeHasher::new(reference);
    let mut got = vec![[0; 32]; count];
    let mut want = vec![[0; 32]; count];
    let msg = &messages[..];
    new.hash_many(msg, &mut got);
    old.hash_many(msg, &mut want);
    assert_eq!(got, want);
    got.fill([0; 32]);
    let cut = count / 3;
    t::hash_many(mode, &msg.part(0..cut), &mut got[..cut]);
    t::hash_many(mode, &msg.part(cut..count), &mut got[cut..]);
    assert_eq!(got, want);
    let ctr: Vec<_> = (0..count)
        .map(|i| u64::MAX.wrapping_sub((i as u64) << 32))
        .collect();
    let mut got = vec![[0; 16]; count];
    let mut want = vec![[0; 16]; count];
    new.compress_many_at_trunc16(msg, &ctr, &mut got);
    old.compress_many_at_trunc16(msg, &ctr, &mut want);
    assert_eq!(got, want);
}

#[test]
fn assembled_and_packed_batches() {
    start();
    use t::{Batch, Block};
    assert_eq!(core::mem::align_of::<Block>(), 64);
    let mut blocks = [Block::ZERO; 3];
    Block::bytes_mut(&mut blocks)[65] = 87;
    assert_eq!(blocks[1].0[1], 87);
    assert_eq!(
        Block::from_bytes(Block::bytes(&blocks)),
        Some(blocks.as_slice())
    );
    assert_eq!(Block::from_bytes(&Block::bytes(&blocks)[1..65]), None);
    assert_eq!(Block::from_bytes(&[]), Some(&[][..]));
    for (mode, reference) in MODES {
        for count in [0, 1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 81, 128, 257] {
            pack::<16>(mode, reference, count);
            pack::<32>(mode, reference, count);
            pack::<64>(mode, reference, count);
        }
        for n in [
            0usize, 1, 16, 31, 32, 63, 64, 65, 128, 256, 511, 1024, 1031, 2048, 8192, 16870,
        ] {
            let mut mem = vec![Block([0xbb; 64]); 37 * n.div_ceil(64).max(1)];
            let batch = Batch::from_blocks_with(&mut mem, n, |i, m| m.fill(i as u8));
            assert_eq!(batch.message_len(), n);
            assert_eq!(batch.len(), 37);
            assert!(!batch.is_empty());
            let mut out = [[0; 32]; 37];
            t::hash_many(mode, &batch, &mut out);
            for (i, value) in out.iter().enumerate() {
                let want = old::hash_with(reference, &vec![i as u8; n]);
                assert_eq!(value, want.as_bytes());
                if n > 0 {
                    let slot = n.div_ceil(64) * 64;
                    assert!(
                        Block::bytes(batch.blocks())[i * slot + n..(i + 1) * slot]
                            .iter()
                            .all(|&b| b == 0)
                    );
                }
            }
            if n.is_multiple_of(64) {
                let whole = Batch::from_blocks(batch.blocks(), n);
                assert_eq!(whole.len(), 37);
                assert_eq!(t::hash_blocks(mode, whole.blocks(), n), out[0]);
            }
        }
    }
    fails(|| {
        Batch::from_blocks(&blocks, 32);
    });
    fails(|| {
        Batch::from_blocks(&blocks, 128);
    });
    fails(|| {
        Batch::from_blocks_with(&mut blocks, usize::MAX, |_, _| {});
    });
}

fn check_slots<const N: usize, const COUNT: usize>()
where
    [[u8; N]]: t::Prepared,
{
    let bytes = data(COUNT * N + 64);
    let counters = std::array::from_fn::<_, COUNT, _>(|i| {
        ((i as u64) << 32) | u64::from(0xffff_fff8_u32.wrapping_add(i as u32))
    });
    let tree = t::TreeHasher::new(Mode::Keyed(KEY));
    for offset in 0..64 {
        let src = bytes[offset..][..COUNT * N].as_chunks::<N>().0;
        let mut digests = vec![91; COUNT * 32 + 64];
        let mut nodes = vec![91; COUNT * 16 + 64];
        let start = 64 - offset;
        tree.hash_many(src, digests[start..][..COUNT * 32].as_chunks_mut::<32>().0);
        tree.compress_many_at_trunc16(
            src,
            &counters,
            nodes[start..][..COUNT * 16].as_chunks_mut::<16>().0,
        );
        for (i, input) in src.iter().enumerate() {
            let full = blake3::keyed_hash(KEY, input);
            assert_eq!(digests[start + 32 * i..][..32], *full.as_bytes());
            let node = tree.compress_at(input, counters[i]);
            assert_eq!(nodes[start + 16 * i..][..16], node.as_bytes()[..16]);
        }
        for (buf, n) in [(&digests[..], 32), (&nodes[..], 16)] {
            assert!(
                buf[..start]
                    .iter()
                    .chain(&buf[start + COUNT * n..])
                    .all(|&b| b == 91)
            );
        }
    }
}

#[test]
fn packed_offsets_and_counter_halves() {
    start();
    check_slots::<16, 33>();
    check_slots::<32, 33>();
    check_slots::<64, 33>();
    // Two pairs, a single group and one final row. The single group
    // must resume at counter index 64, not at index zero.
    check_slots::<32, 81>();
    check_slots::<64, 81>();
}

#[test]
fn independent_chunk_roots_and_padded_neighbors() {
    start();
    use t::{Batch, Block, Prepared};
    const COUNT: usize = 81;
    let bytes = data((COUNT + 2) * 1025);
    for n in [63usize, 64, 65, 960, 961, 1023, 1024, 1025] {
        let mut slots = vec![Block::ZERO; (COUNT + 2) * n.div_ceil(64)];
        let input = |i: usize| &bytes[1025 * i..][..n];
        let batch = Batch::from_blocks_with(&mut slots, n, |i, row| row.copy_from_slice(input(i)));
        // Skip a whole row before calling. Each row still starts at
        // counter zero, and a short last block still has its own length.
        let middle = batch.part(1..COUNT + 1);
        for (mode, reference) in MODES {
            let mut out = [[0x3d; 32]; COUNT + 2];
            t::TreeHasher::new(mode).hash_many(&middle, &mut out[1..=COUNT]);
            assert_eq!((out[0], out[COUNT + 1]), ([0x3d; 32], [0x3d; 32]));
            for (i, hash) in out[1..=COUNT].iter().enumerate() {
                assert_eq!(hash, old::hash_with(reference, input(i + 1)).as_bytes());
            }
        }
    }
}

#[test]
fn chain_groups_carry_between_steps() {
    start();
    let tree = t::TreeHasher::new(Mode::Keyed(KEY));
    // Two 32-chain calls, a group of 16 and one final message.
    const N: usize = 81;
    let seeds: [[u8; 16]; N] = std::array::from_fn(|i| std::array::from_fn(|j| (i * 53 + j) as u8));
    let bases: [u64; N] = std::array::from_fn(|i| {
        let high = if i % 7 == 0 { u32::MAX } else { i as u32 };
        (u64::from(high) << 32) | u64::from(u32::MAX - (i % 13) as u32)
    });
    let mut expected = seeds;
    for step in 0..=16 {
        let mut out = [[0x79; 16]; N + 2];
        tree.compress_chains_16_trunc16(&seeds, &bases, step, &mut out[1..=N]);
        assert_eq!(&out[1..=N], &expected);
        assert_eq!((out[0], out[N + 1]), ([0x79; 16], [0x79; 16]));
        for (i, node) in expected.iter_mut().enumerate() {
            let hash = tree.compress_at(node, bases[i].wrapping_add(u64::from(step)));
            node.copy_from_slice(&hash.as_bytes()[..16]);
        }
    }
}

#[test]
fn counter_tweaks_chains_and_merkle_paths() {
    start();
    let msg = data(65);
    let near_end = u64::MAX - 7;
    for (mode, reference) in MODES {
        let a = t::TreeHasher::new(mode);
        let b = b::TreeHasher::new(reference);
        for n in 0..=64 {
            let mut got = [[0; 32]; 35];
            let mut want = got;
            for start in [0, 0xffff_fffe, near_end] {
                a.compress_counter_range(&msg[..n], start, &mut got);
                b.compress_counter_range(&msg[..n], start, &mut want);
                assert_eq!(got, want);
                for (k, x) in want.iter().enumerate() {
                    assert_eq!(a.compress_at(&msg[..n], start.wrapping_add(k as u64)), *x);
                }
            }
        }
        fails(|| {
            a.compress_at(&msg, 0);
        });
        for n in [0, 1, 2, 7, 16, 19, 32, 43, 81, 97] {
            let init: Vec<[u8; 16]> = (0..n).map(|i| [i as u8; 16]).collect();
            let seq: Vec<[u8; 32]> = (0..n).map(|i| [i as u8; 32]).collect();
            let ids: Vec<_> = (0..n)
                .map(|i| (i as u32).wrapping_mul(0xcdef_0175))
                .collect();
            let ct: Vec<_> = (0..n)
                .map(|i| near_end.wrapping_add(i as u64 * 23))
                .collect();
            let mut got = vec![[0; 16]; n];
            let mut want = got.clone();
            a.compress_many_32_sequential_trunc16(&seq, near_end, &mut got);
            b.compress_many_32_sequential_trunc16(&seq, near_end, &mut want);
            assert_eq!(got, want);
            for steps in [0, 1, 2, 33] {
                a.compress_chains_16_trunc16(&init, &ct, steps, &mut got);
                b.compress_chains_16_trunc16(&init, &ct, steps, &mut want);
                assert_eq!(got, want);
                for stride in [0, 23, u32::MAX] {
                    a.compress_chains_16_strided_trunc16(&init, near_end, stride, steps, &mut got);
                    b.compress_chains_16_strided_trunc16(&init, near_end, stride, steps, &mut want);
                    assert_eq!(got, want);
                }
            }
            for height in [0, 1, 7, 32, 40] {
                let stride = height + 3;
                let mut records = vec![[0; 16]; (n * stride).saturating_sub(2)];
                for (j, v) in records.iter_mut().enumerate() {
                    *v = std::array::from_fn(|k| (j * 3 + k * 11) as u8);
                }
                for leaf in [None, Some(ct.as_slice())] {
                    a.compress_merkle_paths_trunc16(
                        &records, stride, height, &ids, leaf, &ct, near_end, &mut got,
                    );
                    b.compress_merkle_paths_trunc16(
                        &records, stride, height, &ids, leaf, &ct, near_end, &mut want,
                    );
                    assert_eq!(got, want);
                    if leaf.is_none() {
                        for (i, v) in want.iter().enumerate() {
                            let p = i * stride;
                            let args = &records[p + 1..p + 1 + height];
                            assert_eq!(
                                a.compress_merkle_path_trunc16(
                                    &records[p],
                                    args,
                                    ids[i],
                                    ct[i],
                                    near_end
                                ),
                                *v
                            );
                        }
                    }
                }
            }
        }
        let mut out = [[3; 16]; 2];
        fails(|| {
            a.compress_merkle_paths_trunc16(&[], usize::MAX, 0, &[0, 1], None, &[1, 2], 1, &mut out)
        });
        fails(|| a.compress_merkle_paths_trunc16(&[], 4, 4, &[0, 1], None, &[1, 2], 1, &mut out));
        fails(|| a.compress_many_at_trunc16(&[[0; 16]], &[0, 1], &mut out));
        assert_eq!(out, [[3; 16]; 2]);
    }
}

#[test]
fn subtrees_parents_and_coordinates() {
    start();
    let bytes = data(256 * 1024);
    for (mode, reference) in MODES {
        let a = t::TreeHasher::new(mode);
        let b = b::TreeHasher::new(reference);
        for level in 0..=7 {
            let n = 1024 << level;
            assert_eq!(t::level_of(n), level);
            for i in [0, 1, 23, (u64::MAX / n) - 1] {
                let x = a.subtree_cv(level, i, &bytes[..n as usize]);
                let y = b.subtree_cv(level, i, &bytes[..n as usize]);
                assert_eq!(
                    (x.level(), x.index(), x.as_bytes()),
                    (y.level(), y.index(), y.as_bytes())
                );
            }
            let n = n as usize;
            let left = a.subtree_cv(level, 0, &bytes[..n]);
            let right = a.subtree_cv(level, 1, &bytes[n..2 * n]);
            assert_eq!(
                a.parent_cv(&left, &right),
                a.subtree_cv(level + 1, 0, &bytes[..2 * n])
            );
            assert_eq!(
                t::LastCv::from(right),
                a.last_cv(1 << level, &bytes[n..2 * n])
            );
            for count in [n + 1, n + 100, 2 * n - 1, 2 * n] {
                assert_eq!(t::left_len(count as u64), n as u64);
                let tail = a.last_cv(1 << level, &bytes[n..count]);
                assert_eq!(
                    tail.as_bytes(),
                    b.last_cv(1 << level, &bytes[n..count]).as_bytes()
                );
                assert_eq!(tail.len(), (count - n) as u64);
                assert_eq!(tail.first_chunk(), 1 << level);
                assert_eq!(
                    a.root_hash(&left, &tail, count as u64).as_bytes(),
                    b.hash(&bytes[..count]).as_bytes()
                );
                assert_eq!(
                    a.last_parent_cv(&left, &tail),
                    a.last_cv(0, &bytes[..count])
                );
            }
        }
        let children: Vec<_> = bytes
            .as_chunks::<1024>()
            .0
            .iter()
            .enumerate()
            .map(|(i, x)| a.subtree_cv(0, i as u64, x))
            .collect();
        let mut parents = [t::Cv::unset(); 128];
        a.parent_cvs(&children, &mut parents);
        for (i, cv) in parents.iter().enumerate() {
            assert_eq!(
                cv.as_bytes(),
                b.subtree_cv(1, i as u64, &bytes[2048 * i..2048 * (i + 1)])
                    .as_bytes()
            );
        }
        let mut empty = [t::Cv::unset()];
        fails(|| a.parent_cvs(&children[1..3], &mut empty));
        assert_eq!(empty[0].as_bytes(), &[0; 32]);
        fails(|| {
            a.parent_cv(&children[1], &children[2]);
        });
        fails(|| {
            a.root_hash(&children[0], &t::LastCv::from(children[1]), 2047);
        });
    }
    assert_eq!(t::left_len(u64::MAX), 1 << 63);
    assert_eq!(t::level_of(1 << 63), 53);
    fails(|| {
        t::level_of(3072);
    });
    fails(|| {
        t::left_len(1024);
    });
    fails(|| {
        t::Cv::unset().index();
    });
    fails(|| {
        t::Cv::at(53, 1, [0; 32]);
    });
    fails(|| {
        t::LastCv::at(3, 1025, [0; 32]);
    });
    fails(|| {
        t::LastCv::at((1 << 54) - 1, 1024, [0; 32]);
    });
}

#[test]
fn collection_order_preflight_and_reset() {
    start();
    let mut aa = Vec::new();
    let mut bb = Vec::new();
    let input = data(65538);
    for (mode, other) in MODES {
        for _ in 0..8 {
            aa.push(c::Hasher::new(mode, Some(123456)));
            bb.push(old::Hasher::new(other, Some(123456)));
        }
    }
    let pieces: Vec<_> = (0..91).map(|j| (j * 7 % 24, &input[..j * 551])).collect();
    t::update_each(&mut aa, &pieces);
    b::update_each(&mut bb, &pieces);
    let mut got = [[0; 32]; 17];
    let mut want = got;
    let which: [usize; 17] = std::array::from_fn(|i| i * 5 % 24);
    fails(|| t::update_each(&mut aa, &[(0, b"no"), (24, b"bad")]));
    fails(|| t::finalize_each(&mut aa, &[2, 1, 2], &mut got[..3]));
    fails(|| t::finalize_each(&mut aa, &[2, 1, 24], &mut got[..3]));
    assert_eq!(got, want);
    t::finalize_each(&mut aa, &which, &mut got);
    b::finalize_each(&mut bb, &which, &mut want);
    assert_eq!(got, want);
    for (x, y) in aa.iter_mut().zip(&mut bb) {
        assert_eq!(x.finalize().as_bytes(), y.finalize().as_bytes());
        assert_eq!(
            x.update(b"more").finalize().as_bytes(),
            y.update(b"more").finalize().as_bytes()
        );
    }
    let blocks = vec![t::Block([91; 64]); 512];
    let items: Vec<_> = (0..31).map(|i| (&blocks[..], i * 1027)).collect();
    let mut got = [[0; 32]; 31];
    t::hash_each(Mode::Plain, &items, &mut got);
    for ((_, n), v) in items.iter().zip(got) {
        assert_eq!(&v, old::hash(&t::Block::bytes(&blocks)[..*n]).as_bytes());
    }
}

#[test]
fn companion_contracts() {
    use a::__private as p;
    use baseline::__private as old_p;
    start();
    let input = data(32769);
    for hint in [
        None,
        Some(8191),
        Some(8192),
        Some(10000),
        Some(1_034_240),
        Some(u64::MAX),
    ] {
        let mut hasher = c::Hasher::new(Mode::Plain, hint);
        assert_eq!(
            p::hasher_length_hint(&hasher),
            old_p::hasher_length_hint(&old::Hasher::new(Other::Plain, hint))
        );
        let calls = std::cell::Cell::new(0);
        let collect = |tree: &t::TreeHasher, h, i, x: &[u8]| {
            calls.set(calls.get() + 1);
            p::tree_subtree_halves(tree, h, i, x)
        };
        p::hasher_update_with(&mut hasher, &input[..16384], 8192, &collect);
        assert_eq!(hasher.finalize(), c::hash(&input[..16384]));
        p::hasher_update_with(&mut hasher, &input[16384..], 8192, &collect);
        assert_eq!(hasher.finalize(), c::hash(&input));
        assert_eq!(calls.get(), 2);
    }
    let mut bad = c::Hasher::new(Mode::Plain, None);
    fails(|| {
        p::hasher_update_with(&mut bad, &input, 2048, &|_, _, _, _| [t::Cv::unset(); 2]);
    });
    fails(|| {
        bad.finalize();
    });
    fails(|| {
        bad.update(&[]);
    });
    let tree = t::TreeHasher::new(Mode::Plain);
    let mut group = [[0; 32]; 3];
    assert!(p::tree_try_hash_group(
        &tree,
        3,
        |i| &input[i..i + 64],
        |i, v| group[i] = v
    ));
    for (i, x) in group.iter().enumerate() {
        assert_eq!(x, tree.hash(&input[i..i + 64]).as_bytes());
    }
    assert!(!p::tree_try_hash_group(
        &tree,
        3,
        |i| &input[..i + 64],
        |_, _| panic!("invalid group")
    ));
    let turn = p::Sme2Turn::acquire();
    assert!(turn.simd_degree() > 0);
    assert_eq!(
        p::tree_subtree_cv_under(&tree, &turn, 0, 1, &input[..1024]),
        tree.subtree_cv(0, 1, &input[..1024])
    );
    assert!(!turn.is_sme2() || p::has_sme2());
    let slots = [1; 48];
    // SAFETY: three complete packed messages of 16 bytes.
    let batch = unsafe { p::part_from_checked_slots(&slots, 16, 16) };
    t::hash_many(Mode::Plain, &batch, &mut group);
    assert_eq!(group, [*c::hash(&slots[..16]).as_bytes(); 3]);
}

#[test]
#[should_panic(expected = "the first child is at an odd index")]
fn reject_a_swapped_layer_by_position() {
    start();
    let children = [t::Cv::at(1, 1, [0; 32]), t::Cv::at(1, 0, [0; 32])];
    t::TreeHasher::new(Mode::Plain).parent_cvs(&children, &mut [t::Cv::unset()]);
}

#[test]
#[should_panic(expected = "the children are not siblings")]
fn reject_a_swapped_pair_by_position() {
    start();
    let a = t::Cv::at(1, 1, [0; 32]);
    let b = t::Cv::at(1, 0, [0; 32]);
    t::TreeHasher::new(Mode::Plain).parent_cv(&a, &b);
}

#[test]
#[should_panic(expected = "the root's children hold")]
fn reject_a_truncated_root_by_length() {
    start();
    let left = t::Cv::at(0, 0, [1; 32]);
    let right = t::LastCv::at(1, 1, [2; 32]);
    t::TreeHasher::new(Mode::Plain).root_hash(&left, &right, 1026);
}

#[test]
fn a_worker_can_report_a_failure_without_the_stream_lock() {
    const WHY: &str = "worker stopped with a borrowed buffer\n";
    const CHILD: &str = "ACCORD_FAILURE_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let _guard = std::io::stderr().lock();
        a::__private::fail_stop(WHY);
    }
    use std::os::unix::process::ExitStatusExt;
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "a_worker_can_report_a_failure_without_the_stream_lock",
            "--nocapture",
        ])
        .env(CHILD, "yes")
        .output()
        .unwrap();
    assert_eq!(child.status.signal(), Some(6));
    assert_eq!(child.stderr, WHY.as_bytes());
}
