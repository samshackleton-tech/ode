#!/usr/bin/env python3
"""Causal tests for held/opened definition calls as elements of a `writes` list (#1a)."""
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]

import ode_audit

VERIFY2_BIN = ROOT / "proof-core/verify2-rs/target/release/ode-verify2"
ODEVERIFY_BIN = ROOT / "proof-core/.lake/build/bin/odeverify"
VERIFIER = "both" if VERIFY2_BIN.exists() else "odeverify"

# Exact pattern from HELD-LIST-THING-PROPOSAL-20261130.md: bare `op(...)` and `dst(...)`
# inside a `writes` list comprehension (no dummy `% 256` workaround).
BARE_HELD_SRC = """\
def u32_le(text, off) {
    text[off] + 256 * text[off + 1] + 65536 * text[off + 2] + 16777216 * text[off + 3]
}
def op(w)  { if w / 2097152 == 1684 then 1 else 0 }
def dst(w) { w % 32 }
def decode(text) {
    [ if j % 2 == 0 then op(u32_le(text, 4 * (j / 2))) else dst(u32_le(text, 4 * (j / 2))) for j in 0..8 ]
}

fn op_of(w: u64) -> u64
    requires w <= 4294967295
    returns op(w) below 2
    trace depends on w
    stack 0
{
    let top: u64 := w >> 21
    if top == 1684 { return 1 }
    return 0
}

fn dst_of(w: u64) -> u64
    requires w <= 4294967295
    returns dst(w) below 32
    trace depends on w
    stack 0
{
    return w & 31
}

fn decode_entry(out: 8 bytes, text: n bytes, n: number)
    requires disjoint(out, text, 1)
    requires n == 16
    ensures out = decode(text)
    trace depends on text, n
    stack 64
{
    for i in 0..4
        writes out[.. 2 * i] = decode(text)
    {
        let w: u64 := text.u32(4 * i)
        out[2 * i] := op_of(w)
        out[2 * i + 1] := dst_of(w)
    }
}
"""

# Bare `def` call in a `writes` list computed inline (so `numberV` opens the definition via `t open`).
BARE_OPEN_SRC = """\
def low5(x) { x % 32 }
def mask_all(src) { [ low5(src[j]) for j in 0..4 ] }

fn mask_entry(out: 4 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n == 4
    ensures out = mask_all(src)
    trace depends on src, n
    stack 0
{
    for i in 0..4
        writes out[.. i] = mask_all(src)
    {
        let b: u64 := src[i]
        out[i] := b & 31
    }
}
"""

# Swapped stores: wrong code must still be refused.
WRONG_SWAPPED_SRC = BARE_HELD_SRC.replace(
    "        out[2 * i] := op_of(w)\n        out[2 * i + 1] := dst_of(w)",
    "        out[2 * i] := dst_of(w)\n        out[2 * i + 1] := op_of(w)",
)

# List element is a slice (not a number or scalar def): must still be refused by both verifiers.
NON_NUM_ELEM_SRC = """\
def bad_list(src) { [ src[0..2] for j in 0..4 ] }

fn bad_entry(out: 4 bytes, src: n bytes, n: number)
    requires disjoint(out, src, 1)
    requires n == 4
    ensures out = bad_list(src)
    trace depends on src, n
    stack 0
{
    for i in 0..4
        writes out[.. i] = bad_list(src)
    {
        out[i] := 0
    }
}
"""


def _pack(src, fn_name, target="x86_64", out_dir=None):
    if out_dir is None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "t.ode"
            p.write_text(src)
            return ode_audit.pack_verified(
                str(p), out_obj=td + "/a.o", out_proof=td + "/a.p",
                fn_name=fn_name, target=target, c_abi=True, verifier=VERIFIER,
            )
    p = Path(out_dir) / "t.ode"
    p.write_text(src)
    return ode_audit.pack_verified(
        str(p), out_obj=str(Path(out_dir) / "a.o"), out_proof=str(Path(out_dir) / "a.p"),
        fn_name=fn_name, target=target, c_abi=True, verifier=VERIFIER,
    )


class TestHeldListWrites(unittest.TestCase):
    def test_01_bare_held_def_in_writes_shown_both_arches_both_verifiers(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(BARE_HELD_SRC, "decode_entry", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_02_bare_opened_def_in_writes_shown_both_arches_both_verifiers(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                res = _pack(BARE_OPEN_SRC, "mask_entry", target=tgt)
                self.assertEqual(res["verdict"], "shown")

    def test_03_swapped_stores_still_refused(self):
        for tgt in ("x86_64", "arm64"):
            with self.subTest(target=tgt):
                with self.assertRaises((Exception, SystemExit)):
                    _pack(WRONG_SWAPPED_SRC, "decode_entry", target=tgt)

    def test_04_non_number_list_element_refused_both_verifiers(self):
        with self.assertRaises((Exception, SystemExit)) as cm:
            _pack(NON_NUM_ELEM_SRC, "bad_entry", target="x86_64")
        msg = str(cm.exception)
        self.assertIn("a number is expected", msg)

    def test_05_tampered_held_proof_record_refused_both_verifiers(self):
        # Use a zero-valued parameter `delta` (`requires delta == 0`) so the spec call argument
        # `u32_le(...) + delta` is provably equal to `w` via `sameUse` (`t held K`) rather than
        # syntactically identical after `symSplit` simplifies `(2 * i) / 2` to `i`.
        held_tamper_src = BARE_HELD_SRC.replace(
            "def decode(text) {\n"
            "    [ if j % 2 == 0 then op(u32_le(text, 4 * (j / 2))) else dst(u32_le(text, 4 * (j / 2))) for j in 0..8 ]\n"
            "}",
            "def decode(text, delta) {\n"
            "    [ if j % 2 == 0 then op(u32_le(text, 4 * (j / 2)) + delta) else dst(u32_le(text, 4 * (j / 2)) + delta) for j in 0..8 ]\n"
            "}",
        ).replace(
            "fn decode_entry(out: 8 bytes, text: n bytes, n: number)\n"
            "    requires disjoint(out, text, 1)\n"
            "    requires n == 16\n"
            "    ensures out = decode(text)\n"
            "    trace depends on text, n",
            "fn decode_entry(out: 8 bytes, text: n bytes, n: number, delta: number)\n"
            "    requires disjoint(out, text, 1)\n"
            "    requires n == 16, delta == 0\n"
            "    ensures out = decode(text, delta)\n"
            "    trace depends on text, n, delta",
        ).replace(
            "writes out[.. 2 * i] = decode(text)",
            "writes out[.. 2 * i] = decode(text, delta)",
        )
        with tempfile.TemporaryDirectory() as td:
            res = _pack(held_tamper_src, "decode_entry", target="x86_64", out_dir=td)
            self.assertEqual(res["verdict"], "shown")
            proof_path = Path(td) / "a.p"
            obj_path = Path(td) / "a.o"
            ptxt = proof_path.read_text()
            # Swap `t held 0` -> `t held 1` (or `t held 1` -> `t held 0`) in the exported fn proof
            m = re.search(r"(?m)^t held (\d+)$", ptxt)
            self.assertIsNotNone(m, f"expected `t held K` in generated proof:\n{ptxt}")
            old_k = int(m.group(1))
            new_k = 1 if old_k == 0 else 0
            bad_proof = ptxt[:m.start()] + f"t held {new_k}" + ptxt[m.end():]
            bad_path = Path(td) / "bad.p"
            bad_path.write_text(bad_proof)
            for vname in ("odeverify", "verify2"):
                if vname == "verify2" and not VERIFY2_BIN.exists():
                    continue
                with self.subTest(verifier=vname):
                    aud = ode_audit.audit_binary(str(obj_path), str(bad_path), verifier=vname)
                    self.assertNotEqual(aud["verdict"], "shown", f"{vname} accepted tampered held index: {aud}")

    def test_06_wrong_byte_value_refused_by_both_verifiers(self):
        # Compile a binary with identical code layout whose stored byte is wrong (`b & 15` instead of
        # `b & 31`) under the valid contract and audit it directly with both verifiers against the
        # valid proof: both verifiers must reject the mismatched byte equality in `filled`.
        wrong_open = BARE_OPEN_SRC.replace("out[i] := b & 31", "out[i] := b & 15")
        with tempfile.TemporaryDirectory() as td:
            res = _pack(BARE_OPEN_SRC, "mask_entry", target="x86_64", out_dir=td)
            self.assertEqual(res["verdict"], "shown")
            ocl_bytes = ode_audit.parse_elf64((Path(td) / "a.o").read_bytes())["by_name"][".ode.ocl"][0]["body"]
            sym = res["symbol"]
            import odec, ode_unified
            wp = Path(td) / "wrong.ode"
            wp.write_text(wrong_open)
            parsed = ode_unified.parse_unified(wrong_open, str(wp), c_abi_fn="mask_entry")
            inf = odec.compile_info(str(wp), "mask_entry", target="x86_64", parsed=parsed)
            bad_obj = ode_audit.merge_elf_objects(
                [inf["elf"]], "x86-64", {"mask_entry": sym}, sym,
                embedded_ocl_bytes=ocl_bytes,
            )
            bad_obj_path = Path(td) / "bad.o"
            bad_obj_path.write_bytes(bad_obj)
            for vname in ("odeverify", "verify2"):
                if vname == "verify2" and not VERIFY2_BIN.exists():
                    continue
                with self.subTest(verifier=vname):
                    aud = ode_audit.audit_binary(str(bad_obj_path), str(Path(td) / "a.p"), verifier=vname)
                    self.assertNotEqual(aud["verdict"], "shown", f"{vname} accepted wrong byte value: {aud}")


if __name__ == "__main__":
    unittest.main()
