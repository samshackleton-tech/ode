#!/usr/bin/env python3
"""Makes `./accord-verify-ode`, a static Linux program without libc, for x86-64 or AArch64.

    python3 examples/verifier/core/build_accord_verify_ode.py OUT [--target arm64]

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
import delivered  # noqa: E402
import ode_audit  # noqa: E402
import ode_canon  # noqa: E402
import ode_exec_prove  # noqa: E402
import ode_link  # noqa: E402


def pack(arch, out):
    """The object of `ode_verify`, and its contract's name."""
    r = ode_audit.pack_verified(str(HERE / "fn_verify.ode"), str(out), fn_name="ode_verify", target=arch, stores=[ROOT / "examples/gate"], verifier="both")
    if r["verdict"] != "shown":
        raise SystemExit("\n".join(r["errors"]))
    return Path(out).read_bytes(), r["contract_b32"]


def link(arch, packed, out):
    """Makes the program and says what an audit of it gives: it writes what `ode_verify` answers to what it reads."""
    contract = delivered.contract_of(packed)
    program = ode_canon.exec_contract_from_lib(contract.decode())["canonical"].encode()
    runner = ode_exec_prove.filter_runner(arch.replace("_", "-"), {ode_exec_prove.symbol_of(packed): contract}, program)
    return ode_link.join([runner.bytes(), packed], out)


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
