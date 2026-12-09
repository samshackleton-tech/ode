"""Dual-ISA (`x86_64` + `arm64`) and dual-verifier (`odeverify` + `ode-verify2`)
tests for `paper/PROPOSALS/prefix-plus-tail-ensures.md`:
prefix range (`writes out[.. i]`) completed by bounded explicit tail bytes in `s.wrote`,
and symmetric explicit head bytes plus suffix range (`writes out[i ..]`).
"""

import os
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
sys.path.insert(0, str(ROOT / "kcheck"))

import ode_audit


PREFIX_TAIL_256_ODE = """
def body_at(x, i) { if i == 255 then x else (i & 15) }

def full_out(x) { [body_at(x, i) for i in 0..256] }

fn fill_prefix_tail(out: 256 bytes, x: number)
    requires x < 256
    ensures out[0..256] = full_out(x)
    trace depends on x
{
    for i in 0..255
        writes out[..i] = full_out(x)
    {
        out[i] := i & 15
    }
    out[255] := x
    return
}
"""

MULTI_TAIL_16_ODE = """
def elem16(a, b, i) {
    if i >= 12 then ((a + (i - 12)) & 255)
    else ((b + i) & 255)
}

def list16(a, b) { [elem16(a, b, i) for i in 0..16] }

fn fill_multi_tail(out: 16 bytes, a: number, b: number)
    requires a < 200, b < 200
    ensures out[0..16] = list16(a, b)
    trace depends on a, b
{
    for i in 0..12
        writes out[..i] = list16(a, b)
    {
        out[i] := b + i
    }
    out[12] := a
    out[13] := a + 1
    out[14] := a + 2
    out[15] := a + 3
    return
}
"""

HEAD_PLUS_SUFFIX_ODE = """
def elem_back(a, i) { if i < 2 then ((a + i) & 255) else (i & 31) }

def list_back(a) { [elem_back(a, i) for i in 0..16] }

fn fill_head_suffix(out: 16 bytes, a: number)
    requires a < 200
    ensures out[0..16] = list_back(a)
    trace depends on a
{
    var i: u64 := 16
    while i > 2
        maintains 2 <= i, i <= 16
        decreases i
        writes out[i..] = list_back(a)
    {
        i := i - 1
        out[i] := i & 31
    }
    out[0] := a
    out[1] := a + 1
    return
}
"""

NEG_MISSING_TAIL_ODE = PREFIX_TAIL_256_ODE.replace("    out[255] := x\n", "")

NEG_WRONG_TAIL_ODE = PREFIX_TAIL_256_ODE.replace(
    "    out[255] := x\n",
    "    let bad := (x + 1) & 255\n    out[255] := bad\n",
)

NEG_OVERWRITE_PREFIX_ODE = PREFIX_TAIL_256_ODE.replace(
    "    out[255] := x\n",
    "    out[0] := 0\n    out[255] := x\n",
)


def _pack_and_verify_both(src: str, fn_name: str, target: str) -> tuple[pathlib.Path, pathlib.Path, str]:
    td = pathlib.Path(tempfile.mkdtemp(prefix="ode_pt_"))
    p_src = td / f"{fn_name}.ode"
    p_obj = td / f"{fn_name}.o"
    p_prf = td / f"{fn_name}.proof"
    p_src.write_text(src, encoding="utf-8")
    ode_audit.pack_verified(
        str(p_src),
        out_obj=str(p_obj),
        out_proof=str(p_prf),
        fn_name=fn_name,
        target=target,
        c_abi=True,
        verifier="odeverify",
    )
    # Audit independently with BOTH Lean (`odeverify`) and Rust (`verify2`)
    for ver in ("odeverify", "verify2"):
        r = ode_audit.audit_binary(str(p_obj), str(p_prf), verifier=ver)
        if r.get("verdict") != "shown":
            raise AssertionError(f"{ver} failed on {fn_name}/{target}: {r}")
    return p_obj, p_prf, str(td)


class PrefixPlusTailTests(unittest.TestCase):
    def test_01_positive_prefix_plus_single_tail_both_isas(self):
        for target in ("x86_64", "arm64"):
            p_obj, p_prf, _ = _pack_and_verify_both(PREFIX_TAIL_256_ODE, "fill_prefix_tail", target)
            # Negative tamper: dropping proof tail lines must fail BOTH verifiers
            orig = p_prf.read_text(encoding="utf-8")
            lines = orig.splitlines()
            tampered = "\n".join(lines[:-2]) + "\n"
            p_bad = p_prf.with_suffix(".bad.proof")
            p_bad.write_text(tampered, encoding="utf-8")
            for ver in ("odeverify", "verify2"):
                r = ode_audit.audit_binary(str(p_obj), str(p_bad), verifier=ver)
                self.assertNotEqual(r.get("verdict"), "shown", f"{ver} unexpectedly accepted tampered proof on {target}")

    def test_02_positive_prefix_plus_multi_tail_both_isas(self):
        for target in ("x86_64", "arm64"):
            _pack_and_verify_both(MULTI_TAIL_16_ODE, "fill_multi_tail", target)

    def test_03_positive_head_plus_suffix_both_isas(self):
        for target in ("x86_64", "arm64"):
            _pack_and_verify_both(HEAD_PLUS_SUFFIX_ODE, "fill_head_suffix", target)

    def test_04_negative_cases_refused_both_isas(self):
        cases = [
            ("missing_tail", NEG_MISSING_TAIL_ODE),
            ("wrong_tail", NEG_WRONG_TAIL_ODE),
            ("overwrite_prefix", NEG_OVERWRITE_PREFIX_ODE),
        ]
        for label, src in cases:
            for target in ("x86_64", "arm64"):
                with tempfile.TemporaryDirectory(prefix=f"ode_pt_neg_{label}_") as td:
                    p_src = pathlib.Path(td) / f"{label}.ode"
                    p_src.write_text(src, encoding="utf-8")
                    with self.assertRaises(ode_audit.PackProofError, msg=f"{label}/{target} unexpectedly proved"):
                        ode_audit.pack_verified(
                            str(p_src),
                            out_obj=os.path.join(td, "a.o"),
                            out_proof=os.path.join(td, "a.proof"),
                            fn_name="fill_prefix_tail",
                            target=target,
                            c_abi=True,
                            verifier="odeverify",
                        )


    def test_05_wrong_tail_object_with_valid_prefix_proof_refused_by_both_verifiers(self):
        # Compile two programs with identical instruction counts/PCs on arm64 (strb w1 vs strb w2):
        # proves BOTH verifiers execute the `filled` tail check (not just `rg.lo >= hi - tailK`).
        import odec, ode_unified
        good_ode = """
def body_at2(x, i) { if i == 255 then x else (i & 15) }
def full_out2(x) { [body_at2(x, i) for i in 0..256] }
fn fill_pair(out: 256 bytes, x: number, y: number)
    requires x < 256, y < 256
    ensures out[0..256] = full_out2(x)
    trace depends on x, y
{
    for i in 0..255
        writes out[..i] = full_out2(x)
    {
        out[i] := i & 15
    }
    out[255] := x
    return
}
"""
        wrong_ode = good_ode.replace("    out[255] := x\n", "    out[255] := y\n")
        p_obj, p_prf, td = _pack_and_verify_both(good_ode, "fill_pair", "arm64")
        r_ok = ode_audit.audit_binary(str(p_obj), str(p_prf), verifier="odeverify")
        p_ocl = pathlib.Path(td) / f"{r_ok['contract_b32']}.ocl"
        p_ocl.write_text(r_ok["canonical_ocl"], encoding="utf-8")
        p_wrong_src = pathlib.Path(td) / "wrong_pair.ode"
        p_wrong_obj = pathlib.Path(td) / "wrong_pair.o"
        p_wrong_src.write_text(wrong_ode, encoding="utf-8")
        parsed = ode_unified.parse_unified(wrong_ode, str(p_wrong_src), c_abi_fn="fill_pair")
        inf = odec.compile_info(str(p_wrong_src), "fill_pair", symbol=r_ok["symbol"], target="arm64", parsed=parsed)
        p_wrong_obj.write_bytes(inf["elf"])
        # Also craft a prefix-only proof (dropping the final `t open` for byte 255):
        # a broken verifier that skips `filled_bytes` would wrongly accept `wrong_pair.o`!
        p_prf_prefix = pathlib.Path(td) / "prefix_only.proof"
        p_prf_prefix.write_text(
            "\n".join(p_prf.read_text(encoding="utf-8").splitlines()[:-1]) + "\n",
            encoding="utf-8",
        )
        for ver in ("odeverify", "verify2"):
            for pf in (p_prf, p_prf_prefix):
                r = ode_audit.audit_binary(str(p_wrong_obj), str(pf), contract_path=str(p_ocl), verifier=ver)
                self.assertNotEqual(
                    r.get("verdict"), "shown",
                    f"{ver} accepted wrong tail byte in arm64 object ({pf.name})!",
                )


if __name__ == "__main__":
    unittest.main()
