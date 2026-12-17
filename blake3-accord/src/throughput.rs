//! Batched inputs, BLAKE3 subtrees and counter-addressed compressions.
//! `Cv` is a whole subtree. Only the right edge of a message may use a
//! shorter subtree (`LastCv`). Neither type is a root digest.
pub use crate::batch::{
    Batch, Block, Part, Prepared, finalize_each, hash_blocks, hash_each, hash_many, update_each,
};
use crate::{BLOCK_LEN, CHUNK_LEN, CONTEXT, ContextKey, Domain, Hash, IV, Mode, OUT_LEN, Value};
use core::fmt;

/// Hash a derivation context once for use with [`Mode::DeriveKeyWith`].
pub fn context_key(context: &str) -> ContextKey {
    ContextKey(
        Domain {
            key: IV,
            flags: CONTEXT,
        }
        .hash(context.as_bytes())
        .into(),
    )
}

const CHUNK: u64 = CHUNK_LEN as u64;

/// For a whole, nonempty power of two of chunks, return its tree level.
pub const fn level_of(len: u64) -> u32 {
    assert!(
        len >= CHUNK && len.is_power_of_two(),
        "expected a power of two of whole chunks"
    );
    len.ilog2() - CHUNK.ilog2()
}

/// Size of the left child, for an input that exceeds one chunk.
pub const fn left_len(len: u64) -> u64 {
    assert!(len > CHUNK, "a chunk has no children");
    1 << (len - 1).ilog2()
}

/// A chaining value tagged with its level and index. Zero coordinates
/// represent an empty slot, so the stored level is one more than the level.
#[derive(Clone, Copy)]
pub struct Cv {
    bytes: Value,
    tag: u64,
}
impl Cv {
    pub const fn unset() -> Self {
        Self {
            bytes: [0; OUT_LEN],
            tag: 0,
        }
    }
    /// The named subtree must fit entirely within a BLAKE3 message.
    pub const fn at(level: u32, index: u64, bytes: [u8; OUT_LEN]) -> Self {
        assert!(
            level <= 53 && index < (u64::MAX >> (10 + level)),
            "invalid whole subtree"
        );
        Self {
            bytes,
            tag: ((level as u64 + 1) << 56) | index,
        }
    }
    pub const fn as_bytes(&self) -> &[u8; OUT_LEN] {
        &self.bytes
    }
    pub const fn level(&self) -> u32 {
        assert!(self.tag != 0, "a value is required");
        (self.tag >> 56) as u32 - 1
    }
    pub const fn index(&self) -> u64 {
        assert!(self.tag != 0, "a value is required");
        self.tag & ((1 << 56) - 1)
    }
}
impl PartialEq for Cv {
    fn eq(&self, other: &Self) -> bool {
        (self.tag == other.tag) & crate::digest::equal(&self.bytes, &other.bytes)
    }
}
impl Eq for Cv {}
impl fmt::Debug for Cv {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.tag == 0 {
            return f.write_str("a value never set");
        }
        write!(
            f,
            "the whole subtree at level {} index {}",
            self.level(),
            self.index()
        )
    }
}

/// A chaining value on the right edge, with its position and byte length.
#[derive(Clone, Copy)]
pub struct LastCv {
    bytes: Value,
    first: u64,
    len: u64,
}
impl LastCv {
    /// A nonempty final subtree must fit both the message and the largest
    /// power of two of chunks aligned at its start.
    pub const fn at(first_chunk: u64, len: u64, bytes: [u8; OUT_LEN]) -> Self {
        assert!(
            first_chunk <= u64::MAX / CHUNK && len != 0,
            "invalid final subtree"
        );
        assert!(
            len <= u64::MAX - first_chunk * CHUNK,
            "message length overflow"
        );
        assert!(
            first_chunk == 0 || len <= CHUNK << first_chunk.trailing_zeros(),
            "misaligned final subtree"
        );
        Self {
            bytes,
            first: first_chunk,
            len,
        }
    }
    pub const fn as_bytes(&self) -> &[u8; OUT_LEN] {
        &self.bytes
    }
    pub const fn first_chunk(&self) -> u64 {
        self.first
    }
    #[allow(clippy::len_without_is_empty)]
    pub const fn len(&self) -> u64 {
        self.len
    }
}
impl From<Cv> for LastCv {
    fn from(cv: Cv) -> Self {
        Self::at(cv.index() << cv.level(), CHUNK << cv.level(), cv.bytes)
    }
}
impl PartialEq for LastCv {
    fn eq(&self, other: &Self) -> bool {
        (self.first == other.first)
            & (self.len == other.len)
            & crate::digest::equal(&self.bytes, &other.bytes)
    }
}
impl Eq for LastCv {}
impl fmt::Debug for LastCv {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the last subtree, {} bytes from chunk {}",
            self.len, self.first
        )
    }
}

/// Prepare the domain once, then hash whole messages or work on subtrees.
#[derive(Clone)]
pub struct TreeHasher {
    pub(crate) domain: Domain,
}

fn truncate(x: Value) -> [u8; 16] {
    x[..16].try_into().unwrap()
}

impl TreeHasher {
    pub fn new(mode: Mode<'_>) -> Self {
        Self {
            domain: Domain::new(mode),
        }
    }
    /// Every kernel in this implementation executes on the calling core.
    #[must_use]
    pub fn on_this_core(self) -> Self {
        self
    }
    pub fn hash(&self, input: &[u8]) -> Hash {
        self.domain.hash(input)
    }
    pub fn hash_many<P: Prepared + ?Sized>(&self, batch: &P, out: &mut [[u8; OUT_LEN]]) {
        self.domain.many(batch, out)
    }
    pub fn hash_each(&self, items: &[(&[Block], usize)], out: &mut [[u8; OUT_LEN]]) {
        self.domain.each(items, out)
    }

    /// Exactly 2^level chunks at the given index among subtrees of this size.
    pub fn subtree_cv(&self, level: u32, index: u64, input: &[u8]) -> Cv {
        let mut result = Cv::at(level, index, [0; OUT_LEN]);
        assert_eq!(
            input.len() as u64,
            CHUNK << level,
            "incorrect subtree length"
        );
        result.bytes = self.domain.node(input, index << level).value();
        result
    }

    /// The message ends at the end of this input. See [`LastCv::at`].
    pub fn last_cv(&self, first_chunk: u64, input: &[u8]) -> LastCv {
        let mut result = LastCv::at(first_chunk, input.len() as u64, [0; OUT_LEN]);
        result.bytes = self.domain.node(input, first_chunk).value();
        result
    }

    /// Join siblings of one size in left-to-right order.
    pub fn parent_cv(&self, left: &Cv, right: &Cv) -> Cv {
        let (level, i) = (left.level(), left.index());
        assert!(
            i & 1 == 0 && level == right.level() && i + 1 == right.index(),
            "the children are not siblings: {left:?} and {right:?}"
        );
        Cv::at(
            level + 1,
            i / 2,
            self.domain.parent(left.bytes, right.bytes).value(),
        )
    }

    /// Join a whole left child with its adjacent, possibly short, right child.
    pub fn last_parent_cv(&self, left: &Cv, right: &LastCv) -> LastCv {
        let (level, i) = (left.level(), left.index());
        assert!(
            i & 1 == 0 && right.first == (i + 1) << level,
            "the children are not siblings: {left:?} and {right:?}"
        );
        LastCv::at(
            i << level,
            (CHUNK << level) + right.len,
            self.domain.parent(left.bytes, right.bytes).value(),
        )
    }

    /// One parent per pair of consecutive children, starting at an even index.
    pub fn parent_cvs(&self, children: &[Cv], out: &mut [Cv]) {
        assert!(
            children.len().is_multiple_of(2) && children.len() / 2 == out.len(),
            "one parent per pair"
        );
        let Some(first) = children.first() else {
            return;
        };
        let (level, base) = (first.level(), first.index());
        assert!(
            base & 1 == 0,
            "the first child is at an odd index: {first:?}"
        );
        for (i, cv) in children.iter().enumerate() {
            assert!(
                cv.level() == level && cv.index() == base + i as u64,
                "expected consecutive subtrees"
            );
        }
        #[cfg(target_arch = "x86_64")]
        let (out, children) = if out.len() >= 16
            && let Some(wide) = crate::wide::Wide::get()
        {
            let groups = out.len() / 16;
            wide.parents(
                &self.domain,
                |i| children[i].bytes,
                groups,
                |i, value| {
                    out[i] = Cv::at(level + 1, base / 2 + i as u64, value);
                },
            );
            (&mut out[groups * 16..], &children[groups * 32..])
        } else {
            (out, children)
        };
        for (dst, pair) in out.iter_mut().zip(children.as_chunks::<2>().0) {
            *dst = self.parent_cv(&pair[0], &pair[1]);
        }
    }

    /// Apply the root flag only after checking both coordinates and the total length.
    pub fn root_hash(&self, left: &Cv, right: &LastCv, len: u64) -> Hash {
        let level = left.level();
        assert!(
            left.index() == 0 && right.first == 1 << level,
            "expected root children"
        );
        let held = (CHUNK << level) + right.len;
        assert!(
            held == len,
            "the root's children hold {held} bytes, and the message {len}"
        );
        self.domain.parent(left.bytes, right.bytes).hash()
    }

    /// One message of at most 64 bytes. The counter addresses a root block,
    /// not a byte. All 64 bits are used.
    pub fn compress_at(&self, input: &[u8], counter: u64) -> Hash {
        assert!(input.len() <= BLOCK_LEN);
        Hash::from_bytes(self.domain.single(input, counter))
    }

    /// The first 16 output bytes for each message at its own counter.
    pub fn compress_many_at_trunc16<const N: usize>(
        &self,
        inputs: &[[u8; N]],
        counters: &[u64],
        out: &mut [[u8; 16]],
    ) {
        const {
            assert!(N == 16 || N == 32 || N == 64);
        }
        assert_eq!(counters.len(), out.len());
        self.truncated(inputs, |i| counters[i], 1, out);
    }

    /// Use consecutive wrapping counters, starting with `start_counter`.
    pub fn compress_many_32_sequential_trunc16(
        &self,
        inputs: &[[u8; 32]],
        start_counter: u64,
        out: &mut [[u8; 16]],
    ) {
        self.truncated(inputs, |i| start_counter.wrapping_add(i as u64), 1, out);
    }

    /// One message of at most 64 bytes, at consecutive wrapping counters.
    pub fn compress_counter_range(
        &self,
        input: &[u8],
        start_counter: u64,
        out: &mut [[u8; OUT_LEN]],
    ) {
        crate::ready();
        assert!(input.len() <= BLOCK_LEN);
        #[cfg(target_arch = "x86_64")]
        let done = if out.len() >= 16
            && let Some(wide) = crate::wide::Wide::get()
        {
            wide.output(
                &self.domain.key,
                &crate::tree::padded(input),
                input.len() as u32,
                self.domain.flags | crate::START | crate::END | crate::ROOT,
                start_counter,
                out,
            )
        } else {
            0
        };
        #[cfg(target_arch = "aarch64")]
        let done = 0;
        for (i, dst) in out.iter_mut().enumerate().skip(done) {
            *dst = self
                .domain
                .single(input, start_counter.wrapping_add(i as u64));
        }
    }

    fn truncated<const N: usize>(
        &self,
        init: &[[u8; N]],
        counter: impl Fn(usize) -> u64,
        steps: u32,
        out: &mut [[u8; 16]],
    ) {
        crate::ready();
        assert_eq!(init.len(), out.len());
        if steps == 0 {
            assert_eq!(N, 16);
            out.as_flattened_mut().copy_from_slice(init.as_flattened());
            return;
        }
        #[cfg(target_arch = "x86_64")]
        let done = if out.len() >= 16
            && let Some(wide) = crate::wide::Wide::get()
        {
            wide.truncated(&self.domain, init, &counter, steps, out)
        } else {
            0
        };
        #[cfg(target_arch = "aarch64")]
        let done = 0;
        for (i, (initial, dst)) in init.iter().zip(out).enumerate().skip(done) {
            let base = counter(i);
            let mut node = truncate(self.domain.single(initial, base));
            for step in 1..steps {
                node = truncate(
                    self.domain
                        .single(&node, base.wrapping_add(u64::from(step))),
                );
            }
            *dst = node;
        }
    }

    /// At each step feed back 16 bytes and advance the lane counter by one.
    pub fn compress_chains_16_trunc16(
        &self,
        init: &[[u8; 16]],
        base_counters: &[u64],
        steps: u32,
        out: &mut [[u8; 16]],
    ) {
        assert_eq!(init.len(), base_counters.len());
        self.truncated(init, |i| base_counters[i], steps, out)
    }
    /// The initial counter of lane `i` is `start_counter + i * lane_stride`, modulo 2^64.
    pub fn compress_chains_16_strided_trunc16(
        &self,
        init: &[[u8; 16]],
        start_counter: u64,
        lane_stride: u32,
        steps: u32,
        out: &mut [[u8; 16]],
    ) {
        self.truncated(
            init,
            |i| start_counter.wrapping_add((i as u64).wrapping_mul(u64::from(lane_stride))),
            steps,
            out,
        )
    }

    /// Walk a Merkle path of 16-byte nodes. Each index bit decides which
    /// side the sibling occupies. The parent index contributes to the counter.
    pub fn compress_merkle_path_trunc16(
        &self,
        leaf: &[u8; 16],
        auth_path: &[[u8; 16]],
        leaf_index: u32,
        base_counter: u64,
        level_stride: u64,
    ) -> [u8; 16] {
        crate::ready();
        let mut node = *leaf;
        let mut index = leaf_index;
        let mut base = base_counter;
        for sibling in auth_path {
            let pair = if index & 1 == 0 {
                [node, *sibling]
            } else {
                [*sibling, node]
            };
            index >>= 1;
            node = truncate(
                self.domain
                    .single(pair.as_flattened(), base.wrapping_add(u64::from(index))),
            );
            base = base.wrapping_add(level_stride);
        }
        node
    }

    /// Each record has a leaf followed by `height` siblings. Stride is
    /// measured in 16-byte slots. Check the last accessed slot before writing.
    #[allow(clippy::too_many_arguments)]
    pub fn compress_merkle_paths_trunc16(
        &self,
        records: &[[u8; 16]],
        record_stride: usize,
        height: usize,
        indices: &[u32],
        leaf_counters: Option<&[u64]>,
        node_base_counters: &[u64],
        level_stride: u64,
        out: &mut [[u8; 16]],
    ) {
        crate::ready();
        let n = out.len();
        assert_eq!(indices.len(), n);
        assert_eq!(node_base_counters.len(), n);
        if let Some(cs) = leaf_counters {
            assert_eq!(cs.len(), n);
        }
        if n == 0 {
            return;
        }
        assert!(record_stride > height, "the record must contain the path");
        let end = (n - 1)
            .checked_mul(record_stride)
            .and_then(|x| x.checked_add(height + 1));
        assert!(
            end.is_some_and(|end| end <= records.len()),
            "incomplete path records"
        );
        #[cfg(target_arch = "x86_64")]
        let done = if n >= 16
            && let Some(wide) = crate::wide::Wide::get()
        {
            wide.paths(
                &self.domain,
                |i, j| records[record_stride * i + j],
                height,
                indices,
                leaf_counters,
                node_base_counters,
                level_stride,
                out,
            )
        } else {
            0
        };
        #[cfg(target_arch = "aarch64")]
        let done = 0;
        for (i, dst) in out.iter_mut().enumerate().skip(done) {
            let p = record_stride * i;
            let mut leaf = records[p];
            if let Some(cs) = leaf_counters {
                leaf = truncate(self.domain.single(&leaf, cs[i]));
            }
            *dst = self.compress_merkle_path_trunc16(
                &leaf,
                &records[p + 1..p + 1 + height],
                indices[i],
                node_base_counters[i],
                level_stride,
            );
        }
    }
}
