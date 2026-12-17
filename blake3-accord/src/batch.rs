use crate::convenience::Hasher;
use crate::{__private::PreparedSealed, BLOCK_LEN, Domain, Mode, OUT_LEN};
use core::fmt;
use core::ops::Range;

/// A block occupies and starts on a 64-byte boundary.
#[repr(C, align(64))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Block(pub [u8; BLOCK_LEN]);

impl Block {
    pub const ZERO: Block = Block([0; BLOCK_LEN]);
    pub fn bytes(blocks: &[Block]) -> &[u8] {
        // SAFETY: each block contains exactly 64 initialized bytes and no padding.
        unsafe {
            core::slice::from_raw_parts(blocks.as_ptr().cast(), core::mem::size_of_val(blocks))
        }
    }
    pub fn bytes_mut(blocks: &mut [Block]) -> &mut [u8] {
        // SAFETY: same layout as bytes(), with an exclusive borrow.
        unsafe {
            core::slice::from_raw_parts_mut(
                blocks.as_mut_ptr().cast(),
                core::mem::size_of_val(blocks),
            )
        }
    }
    pub fn from_bytes(bytes: &[u8]) -> Option<&[Block]> {
        if bytes.is_empty() {
            return Some(&[]);
        }
        if !bytes.len().is_multiple_of(BLOCK_LEN) || !bytes.as_ptr().cast::<Block>().is_aligned() {
            return None;
        }
        // SAFETY: a whole number of aligned blocks, and all byte patterns are valid.
        Some(unsafe { core::slice::from_raw_parts(bytes.as_ptr().cast(), bytes.len() / BLOCK_LEN) })
    }
}
impl fmt::Debug for Block {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Block({:02x?})", self.0)
    }
}

pub(crate) fn stride(len: usize) -> usize {
    len.checked_next_multiple_of(BLOCK_LEN)
        .expect("batch slot overflow")
        .max(BLOCK_LEN)
}

/// Fixed-length messages. Each occupies whole blocks with zero fill. An
/// empty message takes one block, whose bytes are ignored.
#[derive(Clone, Copy)]
pub struct Batch<'a> {
    storage: &'a [Block],
    len: usize,
}
impl<'a> Batch<'a> {
    pub fn from_blocks(blocks: &'a [Block], message_len: usize) -> Self {
        assert!(
            message_len.is_multiple_of(BLOCK_LEN),
            "messages must fill whole blocks"
        );
        assert!(
            core::mem::size_of_val(blocks).is_multiple_of(stride(message_len)),
            "incomplete batch"
        );
        Self {
            storage: blocks,
            len: message_len,
        }
    }
    /// The callback can write the message but not its trailing padding.
    pub fn from_blocks_with(
        blocks: &'a mut [Block],
        message_len: usize,
        mut write_message: impl FnMut(usize, &mut [u8]),
    ) -> Self {
        let slot = stride(message_len);
        let bytes = Block::bytes_mut(blocks);
        assert!(bytes.len().is_multiple_of(slot), "incomplete batch");
        for (i, entry) in bytes.chunks_exact_mut(slot).enumerate() {
            let (msg, pad) = entry.split_at_mut(message_len);
            if message_len != 0 {
                pad.fill(0);
            }
            write_message(i, msg);
        }
        Self {
            storage: blocks,
            len: message_len,
        }
    }
    pub fn message_len(&self) -> usize {
        self.len
    }
    pub fn len(&self) -> usize {
        self.storage.len() / crate::__private::blocks_per(self.len)
    }
    pub fn is_empty(&self) -> bool {
        self.storage.is_empty()
    }
    pub fn blocks(&self) -> &'a [Block] {
        self.storage
    }
}

/// A batch, a range of messages in one, or a packed slice of 16-, 32- or
/// 64-byte messages. `part` uses message indices rather than byte indices.
pub trait Prepared: PreparedSealed {
    #[doc(hidden)]
    fn bytes(&self) -> &[u8];
    #[doc(hidden)]
    fn message_len(&self) -> usize;
    #[doc(hidden)]
    fn slot(&self) -> usize;
    fn part(&self, messages: Range<usize>) -> Part<'_> {
        let slot = self.slot();
        let bytes = self.bytes();
        assert!(
            messages.start <= messages.end && messages.end <= bytes.len() / slot,
            "invalid batch range"
        );
        Part {
            bytes: &bytes[messages.start * slot..messages.end * slot],
            len: self.message_len(),
            slot,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Part<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) len: usize,
    pub(crate) slot: usize,
}
// SAFETY: constructors accept whole slots only; Part preserves their layout.
unsafe impl PreparedSealed for Batch<'_> {}
unsafe impl PreparedSealed for Part<'_> {}
impl Prepared for Batch<'_> {
    fn bytes(&self) -> &[u8] {
        Block::bytes(self.storage)
    }
    fn message_len(&self) -> usize {
        self.len
    }
    fn slot(&self) -> usize {
        stride(self.len)
    }
}
impl Prepared for Part<'_> {
    fn bytes(&self) -> &[u8] {
        self.bytes
    }
    fn message_len(&self) -> usize {
        self.len
    }
    fn slot(&self) -> usize {
        self.slot
    }
}
macro_rules! packed {
    ($n:literal) => {
        // SAFETY: arrays in a slice are contiguous and contain no padding.
        unsafe impl PreparedSealed for [[u8; $n]] {}
        impl Prepared for [[u8; $n]] {
            fn bytes(&self) -> &[u8] {
                self.as_flattened()
            }
            fn message_len(&self) -> usize {
                $n
            }
            fn slot(&self) -> usize {
                $n
            }
        }
    };
}
packed!(16);
packed!(32);
packed!(64);

/// Hash `len` bytes at the start of `input`. Ignore bytes beyond the end.
pub fn hash_blocks(mode: Mode<'_>, input: &[Block], len: usize) -> crate::Hash {
    Domain::new(mode).hash(&Block::bytes(input)[..len])
}

/// Write exactly one digest per message, preserving the batch order.
pub fn hash_many<P: Prepared + ?Sized>(mode: Mode<'_>, batch: &P, out: &mut [[u8; OUT_LEN]]) {
    Domain::new(mode).many(batch, out);
}

/// Hash a collection whose messages can have different lengths.
pub fn hash_each(mode: Mode<'_>, items: &[(&[Block], usize)], out: &mut [[u8; OUT_LEN]]) {
    Domain::new(mode).each(items, out);
}

impl Domain {
    pub(crate) fn many<P: Prepared + ?Sized>(&self, batch: &P, out: &mut [[u8; OUT_LEN]]) {
        crate::ready();
        let (bytes, n, stride) = (batch.bytes(), batch.message_len(), batch.slot());
        crate::__private::assert_slots(bytes, n, stride, out.len());
        #[cfg(target_arch = "x86_64")]
        let (bytes, out) = if out.len() >= 16
            && n <= crate::CHUNK_LEN
            && let Some(wide) = crate::wide::Wide::get()
        {
            let done = wide.many(self, bytes, n, stride, out);
            (&bytes[done * stride..], &mut out[done..])
        } else {
            (bytes, out)
        };
        for (dst, slot) in out.iter_mut().zip(bytes.chunks_exact(stride)) {
            *dst = self.hash(&slot[..n]).into();
        }
    }
    pub(crate) fn each(&self, items: &[(&[Block], usize)], out: &mut [[u8; OUT_LEN]]) {
        crate::ready();
        assert_eq!(items.len(), out.len(), "one digest per input");
        for &(blocks, len) in items {
            assert!(len <= core::mem::size_of_val(blocks));
        }
        for (&(blocks, n), dst) in items.iter().zip(out) {
            *dst = self.hash(&Block::bytes(blocks)[..n]).into();
        }
    }
}

/// Repeated indices are allowed. Append each piece in the order given.
pub fn update_each(hashers: &mut [Hasher], pieces: &[(usize, &[u8])]) {
    for &(i, _) in pieces {
        hashers[i].check();
    }
    for &(i, data) in pieces {
        hashers[i].update(data);
    }
}

/// Each selected index must be distinct. Finish and reset those states
/// only, retaining their modes. Validate all indices before any reset.
pub fn finalize_each(hashers: &mut [Hasher], which: &[usize], out: &mut [[u8; OUT_LEN]]) {
    assert_eq!(which.len(), out.len(), "one digest per selected index");
    for &i in which {
        hashers[i].check();
    }
    for (k, &i) in which.iter().enumerate() {
        if hashers[i].selected {
            for &j in &which[..k] {
                hashers[j].selected = false;
            }
            panic!("each finalized index must be distinct");
        }
        hashers[i].selected = true;
    }
    for (&i, dst) in which.iter().zip(out) {
        *dst = hashers[i].finalize().into();
        hashers[i].reset();
    }
}
