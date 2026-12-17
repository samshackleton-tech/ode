//! The companion crate's interface. This implementation uses per-core
//! kernels only. A turn therefore grants no shared matrix resources.
use crate::convenience::Hasher;
use crate::throughput::{Cv, Part, TreeHasher};
use crate::{BLOCK_LEN, CHUNK_LEN, OUT_LEN};

/// # Safety
/// A batch must keep its bytes, shape and message boundaries stable for
/// the duration of every shared borrow. Slots are packed 16 or 32 byte
/// messages or whole blocks padded with zeros after nonempty messages.
/// An owning batch passed across worker threads must keep its backing
/// storage at the same address across moves.
pub unsafe trait PreparedSealed {}

pub fn blocks_per(message_len: usize) -> usize {
    message_len.div_ceil(BLOCK_LEN).max(1)
}

pub fn assert_slots(input: &[u8], len: usize, slot: usize, count: usize) {
    assert!(slot == crate::batch::stride(len) || (len == slot && matches!(len, 16 | 32)));
    assert_eq!(
        slot.checked_mul(count),
        Some(input.len()),
        "one slot per output"
    );
}

/// # Safety
/// The bytes must be whole slots from a validated batch, at a slot
/// boundary. The caller is responsible for the original padding invariant.
pub unsafe fn part_from_checked_slots(bytes: &[u8], message_len: usize, slot: usize) -> Part<'_> {
    assert!(slot > 0);
    assert_slots(bytes, message_len, slot, bytes.len() / slot);
    Part {
        bytes,
        len: message_len,
        slot,
    }
}

#[must_use]
pub struct Sme2Turn {
    lanes: usize,
}
impl Sme2Turn {
    pub fn acquire() -> Self {
        Self {
            lanes: crate::lanes(),
        }
    }
    pub fn is_sme2(&self) -> bool {
        false
    }
    pub fn simd_degree(&self) -> usize {
        self.lanes
    }
}
impl Drop for Sme2Turn {
    fn drop(&mut self) { /* The per-core turn owns no shared resource. */
    }
}
pub fn has_sme2() -> bool {
    crate::ready();
    false
}
#[cfg(target_arch = "aarch64")]
pub fn prepare_sme2_scratch() { /* NEON uses registers, not shared scratch. */
}

pub fn tree_subtree_cv_under(
    tree: &TreeHasher,
    _turn: &Sme2Turn,
    level: u32,
    index: u64,
    input: &[u8],
) -> Cv {
    tree.subtree_cv(level, index, input)
}

type Subtree = [u8];
type Children = [Cv; 2];

pub fn tree_subtree_halves(tree: &TreeHasher, level: u32, index: u64, input: &Subtree) -> Children {
    let _ = Cv::at(level, index, [0; OUT_LEN]);
    assert!(
        level > 0 && input.len() as u64 == (CHUNK_LEN as u64) << level,
        "expected a whole subtree above level zero"
    );
    let (a, b) = input.split_at(input.len() / 2);
    [
        tree.subtree_cv(level - 1, index * 2, a),
        tree.subtree_cv(level - 1, index * 2 + 1, b),
    ]
}

pub fn hasher_update_with<'h>(
    hasher: &'h mut Hasher,
    input: &[u8],
    min_len: usize,
    halves: &dyn Fn(&TreeHasher, u32, u64, &Subtree) -> Children,
) -> &'h mut Hasher {
    hasher.feed(input, Some((min_len, halves)))
}

pub fn tree_try_hash_group<'a>(
    tree: &TreeHasher,
    count: usize,
    input: impl Fn(usize) -> &'a [u8],
    mut output: impl FnMut(usize, [u8; crate::OUT_LEN]),
) -> bool {
    crate::ready();
    if !(2..=128).contains(&count) {
        return false;
    }
    let width = input(0).len();
    if !matches!(width, 64 | 128 | 256 | 512 | CHUNK_LEN) {
        return false;
    }
    let mut data: [&[u8]; 128] = [&[]; 128];
    for (i, item) in data[..count].iter_mut().enumerate() {
        *item = input(i);
        if item.len() != width {
            return false;
        }
    }
    for (i, item) in data[..count].iter().enumerate() {
        output(i, tree.hash(item).into());
    }
    true
}

pub fn hasher_length_hint(hasher: &Hasher) -> Option<u64> {
    hasher.hint
}

/// A worker may be failing while another thread holds the standard error
/// lock. Ask the descriptor directly whether it can take a short message.
/// There is no wait for readiness, buffered stream or process-wide alarm.
#[cold]
pub fn fail_stop(why: &str) -> ! {
    #[repr(C)]
    struct Descriptor {
        fd: i32,
        events: i16,
        ready: i16,
    }
    #[cfg(target_os = "linux")]
    type Count = usize;
    #[cfg(target_os = "macos")]
    type Count = u32;
    unsafe extern "C" {
        fn poll(set: *mut Descriptor, count: Count, wait: i32) -> i32;
        fn write(fd: i32, bytes: *const core::ffi::c_void, len: usize) -> isize;
        fn abort() -> !;
    }
    const WRITABLE: i16 = 4;
    let mut stderr = Descriptor {
        fd: 2,
        events: WRITABLE,
        ready: 0,
    };
    // SAFETY: poll reads and writes exactly one descriptor. A zero wait is
    // a readiness query. Request at most the POSIX minimum atomic pipe write.
    // A diagnostic is best effort: another writer or a closing reader can
    // race it. Report neither a full pipe nor a hangup as writable.
    unsafe {
        if poll(&mut stderr, 1, 0) == 1 && stderr.ready == WRITABLE {
            let _ = write(2, why.as_ptr().cast(), why.len().min(512));
        }
        abort()
    }
}
