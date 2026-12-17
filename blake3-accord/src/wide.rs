//! One or two groups of sixteen independent compressions.
//! Rows belong to messages. A column holds the same word of each message.
//! Enter the AVX-512 functions only after CPU and OS feature checks.
use crate::tree::Node;
use crate::{BLOCK_LEN, CHUNK_LEN, Domain, END, Message, PARENT, ROOT, START, Value, native};
use core::arch::x86_64::{__cpuid, __cpuid_count, _xgetbv};
use core::mem::MaybeUninit;

const LANES: usize = 16;
const PAIR: usize = 2 * LANES;
const CHUNK_GROUP: usize = PAIR * CHUNK_LEN;
const TILE: usize = LANES * BLOCK_LEN;
const STRIPE: usize = (LANES - 1) * CHUNK_LEN + BLOCK_LEN;
const LEAVES: usize = LANES * LANES;
pub(super) const GROUP_BYTES: usize = LEAVES * CHUNK_LEN;

type Column = [u32; LANES];
#[repr(C, align(64))]
struct Columns<const N: usize, const WIDTH: usize = LANES>([[u32; WIDTH]; N]);
type Matrix = Columns<16>;
// Pass the destination to the kernel. Returning a Matrix by value moves
// 1024 bytes, even when the next operation only needs a pointer to it.
type Slot = MaybeUninit<Matrix>;
type Key = Columns<8>;
type Control = Columns<4>;
type Counters<const WIDTH: usize> = Columns<2, WIDTH>;

impl<const N: usize, const WIDTH: usize> Columns<N, WIDTH> {
    /// Broadcast one little-endian word at a time into a whole column.
    #[inline]
    fn repeated(bytes: &[u8]) -> Self {
        assert_eq!(bytes.len(), N * 4);
        Self(core::array::from_fn(|i| {
            [u32::from_le_bytes(bytes[4 * i..][..4].try_into().unwrap()); WIDTH]
        }))
    }

    #[inline]
    fn counters(&mut self, counter: impl Fn(usize) -> u64) {
        for i in 0..WIDTH {
            let n = counter(i);
            self.0[0][i] = n as u32;
            self.0[1][i] = (n >> 32) as u32;
        }
    }
}

impl Matrix {
    #[inline]
    fn bytes(&self) -> &[u8; TILE] {
        // SAFETY: sixteen contiguous 64-byte columns, no padding. On x86
        // their u32 words are stored in little-endian order.
        unsafe { &*self.0.as_ptr().cast() }
    }
}

impl Control {
    #[inline]
    fn new(len: u32, flags: u32, counter: impl Fn(usize) -> u64) -> Self {
        let mut ctl = Self([[0; LANES], [0; LANES], [len; LANES], [flags; LANES]]);
        ctl.counters(counter);
        ctl
    }
}

/// Only detect() and get() construct this token. The latter requires that
/// initialize() has also tested the native entry points on this machine.
#[derive(Clone, Copy)]
pub(super) struct Wide(());

impl Wide {
    pub(super) fn detect() -> Option<Self> {
        let caps = __cpuid(1).ecx;
        // The AVX order also covers SSSE3 and SSE4.1. Require XSAVE,
        // OSXSAVE and AVX before executing XGETBV.
        const BASE: u32 = (1 << 9) | (1 << 19) | (7 << 26);
        assert!(caps & BASE == BASE, "BLAKE3 Accord requires AVX");
        // SAFETY: the processor and OS report XSAVE support above.
        let saved = unsafe { _xgetbv(0) };
        assert!(
            saved & 6 == 6,
            "BLAKE3 Accord requires OS support for AVX state"
        );
        if saved & 0xe6 != 0xe6 || __cpuid(0).eax < 7 {
            return None;
        }
        // AVX2, AVX-512F and AVX-512VL. The last enables the short rotates.
        const MASK: u32 = (1 << 5) | (1 << 16) | (1 << 31);
        (__cpuid_count(7, 0).ebx & MASK == MASK).then_some(Self(()))
    }

    #[inline]
    pub(super) fn get() -> Option<Self> {
        (crate::lanes() == LANES).then_some(Self(()))
    }

    #[inline(always)]
    fn transpose<'a>(self, src: &[u8; TILE], out: &'a mut Slot) -> &'a mut Matrix {
        // SAFETY: the token permits AVX-512. The transpose contract reads
        // exactly sixteen rows and writes all bytes of a fresh matrix.
        unsafe {
            native::transpose(out.as_mut_ptr().cast(), src.as_ptr());
            out.assume_init_mut()
        }
    }

    #[inline(always)]
    fn stripes<'a>(self, src: &[u8; STRIPE], out: &'a mut Slot) -> &'a mut Matrix {
        // SAFETY: the last read ends at byte 15 * 1024 + 64. As above,
        // the output is disjoint and the kernel initializes every word.
        unsafe {
            native::stripes(out.as_mut_ptr().cast(), src.as_ptr());
            out.assume_init_mut()
        }
    }

    #[inline(always)]
    fn compress<'a>(
        self,
        cv: &[Column; 8],
        msg: &Matrix,
        meta: &Control,
        out: &'a mut Slot,
    ) -> &'a Matrix {
        // SAFETY: the inputs occupy 8, 16 and 4 contiguous columns. The
        // parallel order fills a disjoint matrix and retains no pointers.
        unsafe {
            native::parallel(
                out.as_mut_ptr().cast(),
                cv.as_ptr().cast(),
                msg.0.as_ptr().cast(),
                meta.0.as_ptr().cast(),
            );
            out.assume_init_ref()
        }
    }

    #[inline]
    fn write<const N: usize>(self, result: &Matrix, dst: &mut [[u8; N]; LANES]) {
        if N == BLOCK_LEN {
            // SAFETY: a full group is exactly one matrix. The destination
            // cannot alias the result, and transpose allows any alignment.
            unsafe { native::transpose(dst.as_mut_ptr().cast(), result.bytes().as_ptr()) };
            return;
        }
        let mut storage = Slot::uninit();
        let rows = self.transpose(result.bytes(), &mut storage);
        for (hash, block) in dst.iter_mut().zip(rows.bytes().as_chunks::<BLOCK_LEN>().0) {
            hash.copy_from_slice(&block[..N]);
        }
    }

    /// Select by message count, total input bytes and bytes per result.
    #[inline]
    fn packed<const N: usize, const WIDTH: usize>(
        self,
        domain: &Domain,
        slots: &[u8],
        counters: &Counters<WIDTH>,
        dst: &mut [[u8; N]; WIDTH],
    ) {
        let kernel = match (WIDTH, slots.len(), N) {
            (LANES, 256, 32) => native::packed16,
            (LANES, 512, 32) => native::packed32,
            (LANES, 1024, 32) => native::packed64,
            (LANES, 256, 16) => native::nodes16,
            (LANES, 512, 16) => native::nodes32,
            (LANES, 1024, 16) => native::nodes64,
            (PAIR, 512, 16) => native::nodes16x2,
            (PAIR, 1024, 32) => native::packed32x2,
            (PAIR, 1024, 16) => native::nodes32x2,
            (PAIR, 2048, 32) => native::packed64x2,
            (PAIR, 2048, 16) => native::nodes64x2,
            _ => panic!("invalid BLAKE3 block group"),
        };
        // SAFETY: the token covers the ISA. The match above establishes
        // both byte counts. The 32-byte key and aligned counter columns
        // are read-only and separate from the destination. The flags fit
        // in 32 bits and travel in a full C argument register.
        unsafe {
            kernel(
                dst.as_mut_ptr().cast(),
                domain.key.as_ptr(),
                slots.as_ptr(),
                counters.0.as_ptr().cast(),
                u64::from(domain.flags | START | END | ROOT),
            );
        }
    }

    /// Each chunk is a separate message. The native entry supplies the
    /// zero counters and all sixteen blocks' boundary and root flags.
    #[inline]
    fn roots(self, domain: &Domain, src: &[u8; CHUNK_GROUP], dst: &mut [Value; PAIR]) {
        assert!(domain.flags <= 64);
        // SAFETY: the token covers AVX-512. The array types supply all
        // 32 inputs and outputs. The output cannot alias either input.
        unsafe {
            native::chunks32(
                dst.as_mut_ptr().cast(),
                domain.key.as_ptr(),
                src.as_ptr(),
                u64::from(domain.flags),
            );
        }
    }

    /// Vary both halves of the counter and compare every result with
    /// the baseline. A step of 32 chains has only the 16-byte output.
    fn check_packed<const WIDTH: usize>(self, src: &[u8], len: usize) {
        let count = |i: usize| ((i as u64) << 32) | (23 + i as u64);
        let mut counters = Columns([[0; WIDTH]; 2]);
        counters.counters(count);
        let inputs = &src[..WIDTH * len];
        let mut full = [[0; 32]; WIDTH];
        let mut short = [[0; 16]; WIDTH];
        let has_full = WIDTH == LANES || len != 16;
        if has_full {
            self.packed(&Domain::PLAIN, inputs, &counters, &mut full);
        }
        self.packed(&Domain::PLAIN, inputs, &counters, &mut short);
        for (i, input) in inputs.chunks_exact(len).enumerate() {
            let block = crate::tree::padded(input);
            // SAFETY: detect() also established the baseline ISA.
            let answer = unsafe {
                crate::invoke::<false>(&crate::IV, &block, count(i), len as u32, START | END | ROOT)
            };
            if (has_full && full[i] != answer[..32]) || short[i] != answer[..16] {
                crate::__private::fail_stop("BLAKE3 packed startup test failed");
            }
        }
    }

    /// Compare the stripe load, both compressors and the inverse transpose
    /// to the baseline on different blocks and counters in every lane.
    #[cold]
    pub(super) fn check(self) {
        let mut src = [0; CHUNK_GROUP];
        for (i, byte) in src.iter_mut().enumerate() {
            *byte = (i % 251) as u8;
        }
        // SAFETY: detect() established both feature sets. Use four full
        // chunks to exercise a parallel reduction, not just a short block.
        let message = &src[..4 * CHUNK_LEN];
        let baseline = unsafe { crate::digest::<false>(message) };
        if unsafe { crate::digest::<true>(message) } != baseline {
            crate::__private::fail_stop("BLAKE3 parallel digest startup test failed");
        }
        let count = |i: usize| ((i as u64) << 32) | (23 + i as u64);
        for len in [16, 32, 64] {
            self.check_packed::<LANES>(&src, len);
            self.check_packed::<PAIR>(&src, len);
        }
        let mut roots = [[0; 32]; PAIR];
        self.roots(&Domain::PLAIN, &src, &mut roots);
        for (input, got) in src.as_chunks::<CHUNK_LEN>().0.iter().zip(&roots) {
            // SAFETY: detect() checked the baseline ISA.
            if unsafe { crate::digest::<false>(input) } != *got {
                crate::__private::fail_stop("BLAKE3 chunk batch startup test failed");
            }
        }
        let key = Key::repeated(&crate::IV);
        let meta = Control::new(64, START, count);
        let mut data = Slot::uninit();
        let mut output = Slot::uninit();
        let stripes = self.stripes(src.first_chunk().unwrap(), &mut data);
        let mixed = self.compress(&key.0, stripes, &meta, &mut output);
        let rows = self.transpose(mixed.bytes(), &mut data);
        for (i, answer) in rows.bytes().as_chunks::<BLOCK_LEN>().0.iter().enumerate() {
            let block = src[i * CHUNK_LEN..].first_chunk().unwrap();
            // SAFETY: detect() checked both the AVX and AVX-512 orders.
            let a = unsafe { crate::invoke::<false>(&crate::IV, block, count(i), 64, START) };
            let b = unsafe { crate::invoke::<true>(&crate::IV, block, count(i), 64, START) };
            if a != b || a != *answer {
                crate::__private::fail_stop("BLAKE3 parallel startup test failed");
            }
        }
    }

    /// One block at the same offset in each padded slot. A short group
    /// has fewer than sixteen active rows.
    #[inline]
    fn load<'a>(
        self,
        slots: &[u8],
        stride: usize,
        offset: usize,
        out: &'a mut Slot,
    ) -> &'a mut Matrix {
        if slots.len() == TILE && stride == BLOCK_LEN {
            return self.transpose(slots.try_into().unwrap(), out);
        }
        if slots.len() == LANES * CHUNK_LEN && stride == CHUNK_LEN {
            return self.stripes(slots[offset..].first_chunk().unwrap(), out);
        }
        let mut rows = [[0; BLOCK_LEN]; LANES];
        for (row, slot) in rows.iter_mut().zip(slots.chunks_exact(stride)) {
            row.copy_from_slice(&slot[offset..offset + BLOCK_LEN]);
        }
        self.transpose(rows.as_flattened().try_into().unwrap(), out)
    }

    /// Compress one chunk per lane. At a tree leaf the counter identifies
    /// the chunk; for a batch each lane is a whole message at counter zero.
    #[allow(clippy::too_many_arguments)]
    fn chunks(
        self,
        domain: &Domain,
        key: &Key,
        slots: &[u8],
        stride: usize,
        len: usize,
        first: Option<u64>,
        dst: &mut [Value; LANES],
    ) {
        let mut meta = Control::new(64, domain.flags | START, |i| {
            first.map_or(0, |base| base + i as u64)
        });
        let mut input = Slot::uninit();
        let mut even = Slot::uninit();
        let mut odd = Slot::uninit();
        let mut offset = 0;
        let mut cv = &key.0;
        // Alternate the two work areas. Each invocation reads a different
        // matrix from the one it fills, as the native contract requires.
        while len - offset > BLOCK_LEN {
            let msg = self.load(slots, stride, offset, &mut input);
            let a = self.compress(cv, msg, &meta, &mut even);
            offset += BLOCK_LEN;
            meta.0[3].fill(domain.flags);
            cv = a.0.first_chunk().unwrap();
            if len - offset <= BLOCK_LEN {
                break;
            }
            let msg = self.load(slots, stride, offset, &mut input);
            let b = self.compress(cv, msg, &meta, &mut odd);
            offset += BLOCK_LEN;
            cv = b.0.first_chunk().unwrap();
        }
        let root = if first.is_none() { ROOT } else { 0 };
        let flags = meta.0[3][0] | END | root;
        meta.0[2].fill((len - offset) as u32);
        meta.0[3].fill(flags);
        let msg = if len == 0 {
            &Columns([[0; LANES]; 16])
        } else {
            &*self.load(slots, stride, offset, &mut input)
        };
        self.write(self.compress(cv, msg, &meta, &mut Slot::uninit()), dst);
    }

    /// One complete power-of-two subtree of 4 through 256 chunks. At each
    /// level consume all siblings in pairs. The compact output overwrites
    /// only rows already read. Extra lanes never contribute to the tree.
    #[inline(never)]
    pub(super) fn subtree(self, domain: &Domain, bytes: &[u8], first: u64) -> Node {
        let mut count = bytes.len() / CHUNK_LEN;
        assert!((4..=LEAVES).contains(&count) && bytes.len().is_power_of_two());
        let key = Key::repeated(&domain.key);
        let mut cvs = [[0; 32]; LEAVES];
        for (i, group) in bytes.chunks(LANES * CHUNK_LEN).enumerate() {
            let base = first + (i * LANES) as u64;
            self.chunks(
                domain,
                &key,
                group,
                CHUNK_LEN,
                CHUNK_LEN,
                Some(base),
                cvs[i * LANES..].first_chunk_mut().unwrap(),
            );
        }
        let parent = Control::new(64, domain.flags | PARENT, |_| 0);
        while count > 2 {
            count /= 2;
            for i in (0..count).step_by(LANES) {
                // Each pair of 32-byte values is a 64-byte parent block.
                let pairs = cvs[2 * i..].as_flattened().first_chunk().unwrap();
                let mut input = Slot::uninit();
                let mut output = Slot::uninit();
                let result = self.compress(
                    &key.0,
                    self.transpose(pairs, &mut input),
                    &parent,
                    &mut output,
                );
                self.write(result, cvs[i..].first_chunk_mut().unwrap());
            }
        }
        // Keep the final pair, so a caller can still choose ROOT or a CV.
        domain.parent(cvs[0], cvs[1])
    }

    /// Each message is a root at counter zero. Return the number consumed.
    #[inline]
    fn packed_many<const WIDTH: usize>(
        self,
        domain: &Domain,
        bytes: &[u8],
        len: usize,
        out: &mut [Value],
    ) -> usize {
        let groups = out.as_chunks_mut::<WIDTH>().0;
        let zero = &Columns([[0; WIDTH]; 2]);
        for (dst, items) in groups.iter_mut().zip(bytes.chunks_exact(WIDTH * len)) {
            self.packed(domain, items, zero, dst);
        }
        groups.len() * WIDTH
    }

    /// Process only complete groups. The caller handles the tail.
    pub(super) fn many(
        self,
        domain: &Domain,
        bytes: &[u8],
        len: usize,
        stride: usize,
        out: &mut [Value],
    ) -> usize {
        if len == stride && len <= BLOCK_LEN {
            let done = if len == 32 || len == BLOCK_LEN {
                self.packed_many::<PAIR>(domain, bytes, len, out)
            } else {
                0
            };
            return done
                + self.packed_many::<LANES>(domain, &bytes[done * len..], len, &mut out[done..]);
        }
        let done = if len == CHUNK_LEN && stride == CHUNK_LEN {
            let groups = out.as_chunks_mut::<PAIR>().0;
            for (dst, rows) in groups.iter_mut().zip(bytes.as_chunks::<CHUNK_GROUP>().0) {
                self.roots(domain, rows, dst);
            }
            groups.len() * PAIR
        } else {
            0
        };
        let groups = out[done..].as_chunks_mut::<LANES>().0;
        if groups.is_empty() {
            return done;
        }
        let slots = bytes[done * stride..].chunks_exact(LANES * stride);
        let key = Key::repeated(&domain.key);
        for (dst, items) in groups.iter_mut().zip(slots) {
            self.chunks(domain, &key, items, stride, len, None, dst);
        }
        done + groups.len() * LANES
    }

    /// One root, consecutive output blocks. The counter API wraps; the XOF
    /// caller has already checked its narrower bound in bytes.
    pub(super) fn output<const N: usize>(
        self,
        cv: &Value,
        block: &Message,
        len: u32,
        flags: u32,
        mut first: u64,
        out: &mut [[u8; N]],
    ) -> usize {
        let key = Key::repeated(cv);
        let msg = Matrix::repeated(block);
        let groups = out.as_chunks_mut::<LANES>().0;
        for dst in &mut *groups {
            let ctl = Control::new(len, flags, |i| first.wrapping_add(i as u64));
            self.write(self.compress(&key.0, &msg, &ctl, &mut Slot::uninit()), dst);
            first = first.wrapping_add(LANES as u64);
        }
        groups.len() * LANES
    }

    /// Take two groups at a time before the single group. Only a
    /// 16-byte input can take more than one step.
    pub(super) fn truncated<const N: usize>(
        self,
        domain: &Domain,
        initial: &[[u8; N]],
        counter: &impl Fn(usize) -> u64,
        steps: u32,
        out: &mut [[u8; 16]],
    ) -> usize {
        assert!(steps == 1 || (N == 16 && steps != 0));
        let done = self.steps::<N, PAIR>(domain, initial, counter, steps, out);
        done + self.steps::<N, LANES>(
            domain,
            &initial[done..],
            &|i| counter(done + i),
            steps,
            &mut out[done..],
        )
    }

    /// Choose the first destination by parity so the last step writes
    /// the caller's buffer. Each lane increments its own 64-bit counter.
    #[inline]
    fn steps<const N: usize, const WIDTH: usize>(
        self,
        domain: &Domain,
        initial: &[[u8; N]],
        counter: &impl Fn(usize) -> u64,
        steps: u32,
        out: &mut [[u8; 16]],
    ) -> usize {
        let groups = out.as_chunks_mut::<WIDTH>().0;
        let mut ct = Columns([[0; WIDTH]; 2]);
        for (g, dst) in groups.iter_mut().enumerate() {
            let start = g * WIDTH;
            let src = initial[start..start + WIDTH].as_flattened();
            ct.counters(|i| counter(start + i));
            if steps == 1 {
                self.packed(domain, src, &ct, dst);
                continue;
            }
            let mut work = [[0; 16]; WIDTH];
            let (mut last, mut next) = if steps & 1 == 0 {
                (&mut work, dst)
            } else {
                (dst, &mut work)
            };
            self.packed(domain, src, &ct, last);
            for _ in 1..steps {
                for i in 0..WIDTH {
                    let (lo, carry) = ct.0[0][i].overflowing_add(1);
                    ct.0[0][i] = lo;
                    ct.0[1][i] = ct.0[1][i].wrapping_add(carry as u32);
                }
                self.packed(domain, last.as_flattened(), &ct, next);
                core::mem::swap(&mut last, &mut next);
            }
        }
        groups.len() * WIDTH
    }

    /// Walk sixteen paths level by level. The caller has checked the last
    /// record, the number of counters, and the destination length.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn paths(
        self,
        domain: &Domain,
        record: impl Fn(usize, usize) -> [u8; 16],
        height: usize,
        indices: &[u32],
        leaves: Option<&[u64]>,
        bases: &[u64],
        stride: u64,
        out: &mut [[u8; 16]],
    ) -> usize {
        let groups = out.as_chunks_mut::<LANES>().0;
        let mut ct = Columns([[0; LANES]; 2]);
        for (g, dst) in groups.iter_mut().enumerate() {
            let start = g * LANES;
            let mut index: [u32; LANES] = indices[start..][..LANES].try_into().unwrap();
            let mut rows = [[0; 32]; LANES];
            let mut nodes = core::array::from_fn(|i| record(start + i, 0));
            if let Some(cs) = leaves {
                let initial = nodes;
                ct.counters(|i| cs[start + i]);
                self.packed(domain, initial.as_flattened(), &ct, &mut nodes);
            }
            let mut level = 0u64;
            for j in 0..height {
                for i in 0..LANES {
                    let sibling = record(start + i, j + 1);
                    let (x, y) = if index[i] & 1 == 0 {
                        (nodes[i], sibling)
                    } else {
                        (sibling, nodes[i])
                    };
                    rows[i][..16].copy_from_slice(&x);
                    rows[i][16..32].copy_from_slice(&y);
                    index[i] >>= 1;
                }
                ct.counters(|i| {
                    bases[start + i]
                        .wrapping_add(level)
                        .wrapping_add(index[i] as u64)
                });
                self.packed(domain, rows.as_flattened(), &ct, &mut nodes);
                level = level.wrapping_add(stride);
            }
            *dst = nodes;
        }
        groups.len() * LANES
    }

    pub(super) fn parents(
        self,
        domain: &Domain,
        values: impl Fn(usize) -> Value,
        groups: usize,
        mut save: impl FnMut(usize, Value),
    ) {
        let key = Key::repeated(&domain.key);
        let ctl = Control::new(64, domain.flags | PARENT, |_| 0);
        for g in 0..groups {
            let pairs: [Value; 2 * LANES] = core::array::from_fn(|i| values(2 * LANES * g + i));
            let mut input = Slot::uninit();
            let msg = self.transpose(pairs.as_flattened().try_into().unwrap(), &mut input);
            let mut hashes = [[0; 32]; LANES];
            self.write(
                self.compress(&key.0, msg, &ctl, &mut Slot::uninit()),
                &mut hashes,
            );
            for (i, value) in hashes.into_iter().enumerate() {
                save(g * LANES + i, value);
            }
        }
    }
}
