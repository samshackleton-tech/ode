//! Run in its own process so that no other test can initialize the library.
use blake3_accord::{
    Mode,
    convenience::{Hasher, hash},
    throughput::TreeHasher,
};
use std::panic::catch_unwind;

#[test]
fn startup_is_required_and_concurrent() {
    let tree = TreeHasher::new(Mode::Plain);
    tree.parent_cvs(&[], &mut []);
    assert!(catch_unwind(|| hash(b"abc")).is_err());
    assert!(catch_unwind(|| Hasher::new(Mode::Plain, None)).is_err());
    assert!(catch_unwind(|| tree.hash(b"abc")).is_err());
    let start = std::sync::Barrier::new(8);
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                start.wait();
                blake3_accord::initialize();
                assert_eq!(hash(b"abc"), *blake3::hash(b"abc").as_bytes());
            });
        }
    });
    blake3_accord::initialize();
    assert_eq!(tree.hash(b"abc"), hash(b"abc"));
}
