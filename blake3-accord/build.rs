use std::{env, process::Command};

fn main() {
    // A supplied archive avoids proof discovery. Verification is mandatory
    // in either case. Cargo runs the same step in tests and release builds.
    println!("cargo:rerun-if-env-changed=BLAKE3_ACCORD_ARCHIVE");
    println!("cargo:rerun-if-changed=kernels");
    for file in [
        "lang",
        "kcheck",
        "core",
        "arm64",
        "proof-core/statement.py",
        "proof-core/.lake/build/bin/odeverify",
        "proof-core/verify2-rs/target/release/ode-verify2",
    ] {
        println!("cargo:rerun-if-changed=../{file}");
    }
    if let Ok(path) = env::var("BLAKE3_ACCORD_ARCHIVE") {
        println!("cargo:rerun-if-changed={path}");
    } else {
        println!("cargo:rerun-if-changed=../std/vec.ode");
        println!("cargo:rerun-if-changed=../proof-core/.lake/build/bin/odeprove");
    }
    let status = Command::new("python3")
        .args(["-B", "-I", "kernels/prepare.py"])
        .status()
        .expect("Python 3 is required to audit the Ode code");
    assert!(status.success(), "Ode kernel build or receipt failed");
}
