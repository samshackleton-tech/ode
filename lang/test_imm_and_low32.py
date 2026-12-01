#!/usr/bin/env python3
"""Causal tests for B3: 1-insn x86-64 64-bit immediates (`mov64_ri` `iq`),
1-insn AArch64 32-bit zero-extension (`mov32_rr`), and AArch64 `movk_ri` (`set16`)."""
import importlib.util, os, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64"), os.path.join(ROOT, "proof-core")):
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit, ode_unified, table
import asm as x86_asm
import decode as x86_decode
import encode as x86_encode


def _load_mod(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


arm_word = _load_mod("_b3_arm_word", os.path.join(ROOT, "arm64", "word.py"))
arm_asm = _load_mod("_b3_arm_asm", os.path.join(ROOT, "arm64", "asm.py"))

X86_TAB = os.path.join(ROOT, "core", "x86.tab")
ARM_TAB = os.path.join(ROOT, "arm64", "arm64.tab")
ODEVERIFY = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
ODEPROVE = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeprove")
VERIFY2 = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")


def _have_bins():
    return os.path.exists(ODEVERIFY) and os.path.exists(ODEPROVE) and os.path.exists(VERIFY2)


def _hl_asm_lines(src, fn_name, target):
    u = ode_unified.parse_unified(src, "t.ode", c_abi_fn=fn_name)
    f = next(x for x in u["fns"] if x["name"] == fn_name)
    im = f["impls"][target]
    assert "hl_err" not in im, im.get("hl_err")
    return [ln.strip() for ln in im["lines"] if ln.strip() and not ln.strip().endswith(":")]


def _pack(src, fn_name, target):
    with tempfile.TemporaryDirectory() as d:
        sp = os.path.join(d, "t.ode")
        op = os.path.join(d, "t.o")
        pp = os.path.join(d, "t.proof")
        with open(sp, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            sp, None, op, pp, fn_name=fn_name, target=target, c_abi=True, verifier="both",
        )


class TestImmAndLow32Encoding(unittest.TestCase):
    def test_01_x86_mov64_ri_iq_encode_decode_roundtrip(self):
        rows = table.read(X86_TAB)
        mov_row = next(r for r in rows if r.name == "mov64_ri")
        ways = [x86_encode.Way(mov_row, t) for t in mov_row.bytes]
        self.assertTrue(any(w.imm == "iq" for w in ways), "mov64_ri must have an `iq` 8-byte immediate way")

        # Signed 32-bit immediate picks the compact 7-byte sd encoding.
        kind, raw_small = x86_asm.instruction("mov rax, 42")
        self.assertEqual(kind, "fixed")
        self.assertEqual(len(raw_small), 7)

        # Full 64-bit immediates pick the 1-insn 10-byte REX.W B8+r iq encoding.
        for reg in ("rax", "rcx", "r8", "r15"):
            for val in (0xFFFFFFFF, 0x123456789ABCDEF0, 0x8000000000000000, 0xDEADBEEFCAFEBABE):
                kind, raw = x86_asm.instruction(f"mov {reg}, {hex(val)}")
                self.assertEqual(kind, "fixed")
                self.assertEqual(len(raw), 10, (reg, hex(val), raw.hex()))
                got = x86_decode.decode_with_need(raw, 0, 0, lambda *_: ())
                self.assertIsNotNone(got, (reg, hex(val), raw.hex()))
                n, text, need = got
                self.assertEqual(n, 10)
                self.assertIsNone(need)
                self.assertEqual(text, f".mov 64 (.reg .{reg}) (.imm 0x{val:X})")

    def test_02_arm64_mov32_rr_and_movk_ri_encode_decode_roundtrip(self):
        rows = table.read(ARM_TAB)
        by_name = {r.name: r for r in rows}
        self.assertIn("mov32_rr", by_name)
        self.assertIn("movk_ri", by_name)
        all_ways = arm_word.ways(rows)

        # mov w0, w1 == 0x2a0103e0
        kind, raw, row, bind = arm_asm.instruction("mov w0, w1")
        self.assertEqual(kind, "fixed")
        self.assertEqual(row.name, "mov32_rr")
        self.assertEqual(int.from_bytes(raw, "little"), 0x2A0103E0)
        dec = arm_word.decode(all_ways, raw)
        self.assertEqual((dec[0].name, dec[1]), ("mov32_rr", {"D": "x0", "S": "x1"}))

        # movk x0, 1234, lsl {0, 16, 32, 48}
        expected = {0: 0xF2809A40, 16: 0xF2A09A40, 32: 0xF2C09A40, 48: 0xF2E09A40}
        for sh, want_word in expected.items():
            kind, raw, row, bind = arm_asm.instruction(f"movk x0, 1234, lsl {sh}")
            self.assertEqual(kind, "fixed")
            self.assertEqual(row.name, "movk_ri")
            self.assertEqual(int.from_bytes(raw, "little"), want_word)
            dec = arm_word.decode(all_ways, raw)
            self.assertEqual((dec[0].name, dec[1]), ("movk_ri", {"D": "x0", "I": 1234, "K": sh}))

        # Invalid shifts and x31/w31 must be refused.
        for bad in ("mov w31, w0", "mov w0, w31", "movk x0, 1, lsl 8", "movk x0, 1, lsl 64", "movk x0, 70000, lsl 0"):
            with self.assertRaises(ValueError, msg=bad):
                arm_asm.instruction(bad)


class TestImmAndLow32HLAndVerifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not _have_bins():
            raise unittest.SkipTest("odeverify, odeprove, and ode-verify2 required")

    def test_03_hl_x86_64_large_imm_is_one_instruction(self):
        src = (
            "fn big_const() -> u64\n"
            "  returns 1311768467463790320\n"
            "  stack 0\n"
            "{\n"
            "  let a: u64 := 1311768467463790320\n"
            "  return a\n"
            "}\n"
        )
        insns = _hl_asm_lines(src, "big_const", "x86_64")
        self.assertFalse(any(ln.startswith(("shl ", "or ")) for ln in insns), insns)
        self.assertIn("mov rax, 1311768467463790320", insns)
        res = _pack(src, "big_const", "x86_64")
        self.assertEqual(res["verdict"], "shown")

    def test_04_hl_arm64_low32_is_one_instruction_zero_scratch(self):
        src = (
            "fn mask32(x: u64) -> u64\n"
            "  returns x % 4294967296\n"
            "  stack 0\n"
            "{\n"
            "  return x & 4294967295\n"
            "}\n"
        )
        insns = _hl_asm_lines(src, "mask32", "arm64")
        self.assertEqual([ln for ln in insns if ln != "ret"], ["mov w0, w0"], insns)
        res = _pack(src, "mask32", "arm64")
        self.assertEqual(res["verdict"], "shown")

        src_let = (
            "fn mask32_let(x: u64) -> u64\n"
            "  returns x % 4294967296\n"
            "  stack 0\n"
            "{\n"
            "  let y: u64 := x & 4294967295\n"
            "  return y\n"
            "}\n"
        )
        insns_let = _hl_asm_lines(src_let, "mask32_let", "arm64")
        self.assertTrue(any(ln.startswith("mov w") for ln in insns_let), insns_let)
        self.assertFalse(any(ln.startswith(("and ", "movk ", "lsl ")) for ln in insns_let), insns_let)
        self.assertEqual(_pack(src_let, "mask32_let", "arm64")["verdict"], "shown")

        # Stress test: high register pressure — x & 0xFFFFFFFF compiles with 0 scratch regs.
        stress = (
            "fn mask32_tight(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64\n"
            "  requires a < 1000, b < 1000, c < 1000, d < 1000, e < 1000, f < 1000\n"
            "  returns a + b + c + d + e + f\n"
            "  stack 0\n"
            "{\n"
            "  let t1: u64 := a + b\n"
            "  let t2: u64 := c + d\n"
            "  let t3: u64 := e + f\n"
            "  let u1: u64 := a & 4294967295\n"
            "  let u2: u64 := b & 4294967295\n"
            "  let u3: u64 := c & 4294967295\n"
            "  let z1: u64 := t1 - t1\n"
            "  let z2: u64 := t2 - t2\n"
            "  let z3: u64 := t3 - t3\n"
            "  let s1: u64 := u1 + u2 + u3 + d + e + f\n"
            "  return s1 + z1 + z2 + z3\n"
            "}\n"
        )
        res2 = _pack(stress, "mask32_tight", "arm64")
        self.assertEqual(res2["verdict"], "shown")

    def test_05_hl_arm64_large_imm_uses_movk_not_lsl_add(self):
        cases = [
            (0x123456789ABCDEF0, 4),   # 4 non-zero 16-bit chunks: 1 mov + 3 movk
            (0xFFFFFFFF, 2),           # 2 non-zero 16-bit chunks: 1 mov + 1 movk
            (0xD65F03C0, 2),           # ARM64 ret opcode word: 1 mov + 1 movk
            (0x0000123400000000, 2),   # single high chunk: mov 0 + movk lsl 32
            (0x8000000000000001, 2),   # low + top chunks: mov 1 + movk lsl 48
        ]
        for val, max_insns in cases:
            with self.subTest(val=hex(val)):
                src = (
                    "fn big_const() -> u64\n"
                    f"  returns {val}\n"
                    "  stack 0\n"
                    "{\n"
                    f"  let a: u64 := {val}\n"
                    "  return a\n"
                    "}\n"
                )
                body = [ln for ln in _hl_asm_lines(src, "big_const", "arm64") if ln != "ret"]
                self.assertLessEqual(len(body), max_insns, body)
                self.assertFalse(any(ln.startswith(("lsl ", "add ")) for ln in body), body)
                self.assertTrue(any(ln.startswith("movk ") for ln in body), body)
                res = _pack(src, "big_const", "arm64")
                self.assertEqual(res["verdict"], "shown")

    def test_06_negative_controls_both_verifiers_refuse(self):
        # 1. Wrong constant after movk must be refused.
        bad_const = (
            "fn bad_movk() -> u64\n"
            "  returns 1311768467463790321\n"
            "  stack 0\n"
            "for arm64 {\n"
            "  mov x0, 57072\n"
            "  movk x0, 39612, lsl 16\n"
            "  movk x0, 22136, lsl 32\n"
            "  movk x0, 4660, lsl 48\n"
            "  ret\n"
            "}\n"
        )
        with self.assertRaises(ode_audit.PackProofError):
            _pack(bad_const, "bad_movk", "arm64")

        # 2. movk on a symbolic (non-constant) register must be refused cleanly.
        bad_sym = (
            "fn bad_movk_sym(x: u64) -> u64\n"
            "  returns x\n"
            "  stack 0\n"
            "for arm64 {\n"
            "  movk x0, 0, lsl 16\n"
            "  ret\n"
            "}\n"
        )
        with self.assertRaises(ode_audit.PackProofError):
            _pack(bad_sym, "bad_movk_sym", "arm64")

        # 3. mov w0, w0 drops upper 32 bits: claiming result == x for arbitrary u64 must be refused.
        bad_low32 = (
            "fn bad_low32(x: u64) -> u64\n"
            "  returns x\n"
            "  stack 0\n"
            "for arm64 {\n"
            "  mov w0, w0\n"
            "  ret\n"
            "}\n"
        )
        with self.assertRaises(ode_audit.PackProofError):
            _pack(bad_low32, "bad_low32", "arm64")


if __name__ == "__main__":
    unittest.main()
