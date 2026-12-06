"""Causal tests for Part A: SFact.definedNat (c : SCall) (hi : Option Nat)."""
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
import ode_audit  # noqa: E402
import ode_unified  # noqa: E402
import odec  # noqa: E402
import prove  # noqa: E402
import statement  # noqa: E402
from statement import table_for  # noqa: E402

ODEVERIFY = ROOT / "proof-core" / ".lake" / "build" / "bin" / "odeverify"
VERIFY2 = ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "ode-verify2"


def _run_verifier(bin_path: pathlib.Path, stmt: str, proof: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as td:
        sp = pathlib.Path(td) / "t.stmt"
        pp = pathlib.Path(td) / "t.proof"
        sp.write_text(stmt, encoding="utf-8")
        pp.write_text(proof, encoding="utf-8")
        return subprocess.run(
            [str(bin_path), table_for(str(sp)), str(sp), str(pp)],
            capture_output=True,
            text=True,
        )


class TestDefinedNat(unittest.TestCase):
    def _pack(self, src: str, arch: str):
        with tempfile.TemporaryDirectory() as td:
            ode_p = pathlib.Path(td) / "t.ode"
            obj_p = pathlib.Path(td) / "t.o"
            proof_p = pathlib.Path(td) / "t.proof"
            ode_p.write_text(src, encoding="utf-8")
            return ode_audit.pack_verified(
                str(ode_p),
                out_obj=str(obj_p),
                out_proof=str(proof_p),
                target=arch,
                verifier="both",
            )

    def test_01_dual_isa_retbelow_and_compound_returns_hold(self):
        src = """
def inner(x) {
    if x == 0 then 0 else inner(x - 1)
}

def wrap(x) {
    inner(x)
}

fn callee_small(x: u64) -> u64
    requires x < 100
    returns wrap(x) below 200
    trace depends on x
{
    var i: u64 := x
    while i > 0
        maintains i <= x
        maintains inner(i) == inner(x)
        decreases i
    {
        i := i - 1
    }
    return 0
}

fn caller_uses_bound(x: u64) -> u64
    requires x < 100
    returns wrap(x) + 1 below 201
    trace depends on x
{
    var y: u64 := callee_small(x)
    return y + 1
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                res = self._pack(src, arch)
                self.assertEqual(res.get("verdict"), "shown", f"{arch}: {res}")

    def test_02_dual_isa_frame_run_byte_bound(self):
        src = """
def byte_at(a, i) {
    a[i]
}
def copy8_spec(a) {
    [byte_at(a, i) for i in 0..8]
}

fn copy_eight(out: 8 bytes, inp: 8 bytes)
    ensures out = copy8_spec(inp)
    trace depends on nothing
{
    out[0] := inp[0]
    out[1] := inp[1]
    out[2] := inp[2]
    out[3] := inp[3]
    out[4] := inp[4]
    out[5] := inp[5]
    out[6] := inp[6]
    out[7] := inp[7]
}

fn sum_two_bytes(inp: 8 bytes) -> u64
    returns byte_at(inp, 0) + byte_at(inp, 1) below 512
    trace depends on nothing
{
    buf tmp[8] align 8
    copy_eight(tmp, inp)
    var a: u64 := tmp[0]
    var b: u64 := tmp[1]
    return a + b
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                res = self._pack(src, arch)
                self.assertEqual(res.get("verdict"), "shown", f"{arch}: {res}")

    def test_03_direct_verifier_refuses_hold_without_defined_nat(self):
        stmt = "\n".join([
            "def f x = (call f (name x))",
            "fn bad",
            "arg x number",
            "below x 100",
            "returns (bin + (call f (name x)) (num 1))",
            "stack 0",
            "i 0 1 .ret",
            "",
        ])
        proof = "\n".join([
            "for bad",
            "t hold",
            "",
        ])
        for name, bin_p in (("odeverify", ODEVERIFY), ("verify2", VERIFY2)):
            with self.subTest(verifier=name):
                cp = _run_verifier(bin_p, stmt, proof)
                self.assertNotEqual(cp.returncode, 0, f"{name} unexpectedly accepted hold without definedNat")
                combined = cp.stdout + cp.stderr
                self.assertIn("cannot hold", combined, f"{name}: {combined}")

    def test_04_direct_verifier_defined_nat_propagates_retbelow_across_open(self):
        # End-to-end dual-ISA + dual-verifier causal test for SFact.definedNat (c : SCall) (hi : Option Nat):
        # 1. `callee_small` returns `wrap(x)` with `below 200` (`retbelow 200`), where `wrap(x) = inner(x)`.
        # 2. `caller_propagates` calls `callee_small(x)`, so `symCallPlain` records
        #    `value (wrap x) y` and `definedNat (wrap x) (some 200)`.
        # 3. At the loop entry's sequential `maintains` checks:
        #    - `maintains y == inner(x)` runs `specGoal` -> `t open 0` on `wrap(x)`, propagating
        #      `same (wrap x) (inner x)` and `definedNat (inner x) (some 200)` into `s.spec`,
        #      while `knownValue (inner x)` stays `none`.
        #    - `maintains (199 - inner(x)) + inner(x) == 199` evaluates `199 - inner(x)` with
        #      `holdOk = false`, `hi = none`, `knownValue = none`, and
        #      `knownDefinedNat = some (some 200)` — allowing `t hold` to discharge `199 - v >= 0`!
        # 4. Verify on BOTH `x86_64` and `arm64`, and in BOTH `odeverify` (Lean) and `ode-verify2` (Rust):
        #    - `199 - inner(x)` with `t open 0` + `t hold` is accepted (`shown`, rc=0).
        #    - Tightening `199` -> `198` (`198 - inner(x)`) is refused by both verifiers AND
        #      produces a `need entail` with `refutation(...) is None`, proving the exact `< 200`
        #      bound propagated across `openCallWith` into `SFact.definedNat` -> `t hold`.
        src = """
def inner(x) {
    if x == 0 then 0 else inner(x - 1)
}
def wrap(x) {
    inner(x)
}

fn callee_small(x: u64) -> u64
    requires x < 100
    returns wrap(x) below 200
    trace depends on x
{
    var i: u64 := x
    while i > 0
        maintains i <= x
        maintains inner(i) == inner(x)
        decreases i
    {
        i := i - 1
    }
    return 0
}

fn caller_propagates(x: u64) -> u64
    requires x < 100
    returns 199
    trace depends on x
{
    var y: u64 := callee_small(x)
    var i: u64 := 0
    while i < 1
        maintains i <= 1
        maintains y < 200
        maintains y == inner(x)
        maintains (199 - inner(x)) + inner(x) == 199
        decreases 1 - i
    {
        y := callee_small(x)
        i := i + 1
    }
    return 199
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                with tempfile.TemporaryDirectory() as td:
                    ode_p = pathlib.Path(td) / "t.ode"
                    ode_p.write_text(src, encoding="utf-8")
                    parsed = ode_unified.parse_unified(src)
                    spec_txt, _ = ode_unified.extract_spec(
                        parsed,
                        target_key=arch,
                        fn_name=None,
                        include_calling=True,
                        src=str(ode_p),
                        fn_names=["callee_small", "caller_propagates"],
                    )
                    o1 = pathlib.Path(td) / "callee.o"
                    o2 = pathlib.Path(td) / "caller.o"
                    odec.build(str(ode_p), "callee_small", str(o1), target=arch)
                    odec.build(str(ode_p), "caller_propagates", str(o2), target=arch)
                    sf = pathlib.Path(td) / "t.spec"
                    sf.write_text(spec_txt, encoding="utf-8")
                    pl1 = pathlib.Path(td) / "p1"
                    pl1.write_text(odec.places(str(ode_p), "callee_small", target=arch), encoding="utf-8")
                    pl2_txt = odec.places(str(ode_p), "caller_propagates", target=arch)
                    st = pathlib.Path(td) / "t.stmt"
                    pr = pathlib.Path(td) / "t.proof"
                    subprocess.run(
                        [
                            sys.executable,
                            str(ROOT / "proof-core" / "prove.py"),
                            str(sf),
                            str(st),
                            str(pr),
                            f"{o1}:callee_small:{pl1}",
                        ],
                        check=True,
                        capture_output=True,
                        text=True,
                    )
                    base_proof = pr.read_text(encoding="utf-8")
                    stmt_txt = "\n".join(
                        statement.statement(
                            spec_txt,
                            [(str(o1), "callee_small"), (str(o2), "caller_propagates")],
                        )
                    ) + "\n"
                    spec_parsed = prove.ode.Spec(spec_txt)
                    seqs = prove.sequences(spec_parsed)
                    reg_list = prove.REGISTERS_ARM if arch == "arm64" else prove.REGISTERS
                    keep_map = {}
                    while True:
                        caller_places = prove.places(pl2_txt, keep=keep_map, seqs=seqs, regs=reg_list)
                        cur = [base_proof.rstrip(), "for caller_propagates"] + caller_places
                        retry_keep = False
                        for _ in range(30):
                            cp = _run_verifier(ODEVERIFY, stmt_txt, "\n".join(cur) + "\n")
                            out = (cp.stdout + cp.stderr).strip()
                            if cp.returncode == 0:
                                break
                            m = re.search(r"at the place (\d+) register (\d+) does not hold", out)
                            if m:
                                pc, rnum = int(m.group(1)), int(m.group(2))
                                cur_k = list(keep_map.get(pc, reg_list))
                                cur_k.remove(reg_list[rnum])
                                keep_map[pc] = cur_k
                                retry_keep = True
                                break
                            if out.startswith("need spec"):
                                cur.append("t open 0")
                            elif out.startswith("need held"):
                                cur.append("t hold")
                            elif out.startswith("need branch"):
                                cur.append("t live")
                            elif out.startswith("need entail"):
                                rep = prove.parse_reply(out)
                                nf = [prove.parse_row(s, rep.sparse_rows) for s in rep.raw_facts]
                                ng = [prove.parse_row(s, rep.sparse_rows) for s in rep.raw_goals]
                                rp = prove.refutation(nf + [prove.negation(ng[0])])
                                self.assertIsNotNone(rp, f"{arch} entail failed: {out}")
                                cur.extend(prove.proof_text(rp, [prove.negation(ng[0])] + nf))
                            else:
                                self.fail(f"{arch} unexpected verifier reply: {out}")
                        if not retry_keep:
                            break

                    self.assertIn("t open 0", cur)
                    self.assertIn("t hold", cur)
                    proof_ok = "\n".join(cur) + "\n"
                    bad_proof = proof_ok.replace("(bin - (num 199) (call ", "(bin - (num 198) (call ")
                    self.assertNotEqual(bad_proof, proof_ok)

                    for name, bin_p in (("odeverify", ODEVERIFY), ("verify2", VERIFY2)):
                        with self.subTest(arch=arch, verifier=name, case="accept_199"):
                            cp = _run_verifier(bin_p, stmt_txt, proof_ok)
                            self.assertEqual(cp.returncode, 0, f"{arch} {name} failed on 199:\n{cp.stdout}\n{cp.stderr}")
                        with self.subTest(arch=arch, verifier=name, case="refuse_198"):
                            cp = _run_verifier(bin_p, stmt_txt, bad_proof)
                            self.assertNotEqual(cp.returncode, 0, f"{arch} {name} unexpectedly accepted 198")

                    # At the prefix immediately after `t open 0` + `t hold`, `198 - inner(x) >= 0`
                    # must request `need entail` with no valid arithmetic refutation.
                    idx_hold = cur.index("t hold")
                    bad_prefix = "\n".join(cur[: idx_hold + 1]).replace(
                        "(bin - (num 199) (call ", "(bin - (num 198) (call "
                    ) + "\n"
                    cp3 = _run_verifier(ODEVERIFY, stmt_txt, bad_prefix)
                    out3 = (cp3.stdout + cp3.stderr).strip()
                    self.assertTrue(out3.startswith("need entail"), f"{arch}: expected need entail, got:\n{out3}")
                    rep3 = prove.parse_reply(out3)
                    nf3 = [prove.parse_row(s, rep3.sparse_rows) for s in rep3.raw_facts]
                    ng3 = [prove.parse_row(s, rep3.sparse_rows) for s in rep3.raw_goals]
                    self.assertIsNone(
                        prove.refutation(nf3 + [prove.negation(ng3[0])]),
                        f"{arch}: 198 - inner(x) >= 0 was unexpectedly provable!",
                    )


if __name__ == "__main__":
    unittest.main()
