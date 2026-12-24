#!/usr/bin/env python3
"""Makes `./ode-verify`, a static Linux program without libc, for x86-64 or AArch64.

    python3 examples/verifier/core/build_ode_verify.py OUT [--target arm64]

`fn_verify.ode` is packed, and linked with code that reads standard input and writes standard output. Both verifiers of this
repository check each part, and then the whole program.
"""
import argparse
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "proof-core", "arm64", "core"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))
import ode_audit  # noqa: E402
import ode_canon  # noqa: E402
import ode_exec  # noqa: E402
import ode_exec_prove  # noqa: E402
import ode_link  # noqa: E402

MOST_READ = 1048576                                                    # bytes of standard input
STACK = MOST_READ + 32 + 16 + 65536                                    # they are read to the stack; `ode_verify` is called, and needs 65536; a multiple of 16


def pack(arch, out):
    """The object of `ode_verify`, and its contract's name."""
    r = ode_audit.pack_verified(str(HERE / "fn_verify.ode"), str(out), fn_name="ode_verify", target=arch, stores=[ROOT / "examples/gate"], verifier="both")
    if r["verdict"] != "shown":
        raise SystemExit("\n".join(r["errors"]))
    return Path(out).read_bytes(), r["contract_b32"]


def contract_of(packed):
    """What the program does, from what `ode_verify` does: it writes `f0` of what it reads."""
    text = ode_audit.parse_elf64(packed)["by_name"][".accord"][0]["body"].decode()
    return (text[:text.rindex("\ncontract (")] + f"\n\nexecutable {{\n    requires stdin.len <= {MOST_READ}\n"
            f"    ensures stdout == f0(stdin)\n    stack({STACK})\n}}\n").encode()


def link(arch, packed, out):
    """Links the program and says what an audit of it gives."""
    library = ode_audit.parse_elf64(packed)["by_name"][".accord"][0]["body"]
    whole = contract_of(packed)
    with tempfile.TemporaryDirectory() as td:
        (Path(td) / f"{ode_canon.blake3_b32(library)}.acc").write_bytes(library)
        needs = ode_link.orders(Path(td))
        accord = Path(td) / "whole.acc"
        accord.write_bytes(whole)
        runner = ode_exec_prove.filter_runner(arch.replace("_", "-"), needs, whole)
        ode_link.link(ode_link.archive([packed]), runner, needs, whole, str(out), verifier="both")
        return ode_exec.audit_executable(str(out), expect_ocl_path=str(accord), verifier="both")


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("out")
    a.add_argument("--target", choices=("x86_64", "arm64"), default="x86_64")
    a = a.parse_args()
    with tempfile.TemporaryDirectory() as td:
        packed, name = pack(a.target, Path(td) / "ode_verify.o")
        r = link(a.target, packed, a.out)
    print(f"{r['verdict']}: {a.out} ({os.path.getsize(a.out)} bytes). `ode_verify` keeps {name}")
    return 0 if r["verdict"] == "shown" else 1


if __name__ == "__main__":
    sys.exit(main())
