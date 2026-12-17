//! A client whose two-stage derivation can be checked in the linked program.
use blake3_accord::{Mode, convenience::hash_with, initialize};

fn main() {
    initialize();
    let context = "BLAKE3 2019-12-27 16:29:52 test vectors context";
    let hash = hash_with(Mode::DeriveKey(context), b"");
    assert_eq!(
        hash.to_hex().as_str(),
        "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"
    );
    println!("{hash}");
}
