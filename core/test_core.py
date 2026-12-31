#!/usr/bin/env python3
"""Checks of the x86-64 instruction table (`core/x86.tab`), processor cross-check (`core/cross.py`),
and decoder round-trip (`core/decoder.py`), each with mutation controls.

    python3 core/test_core.py
"""
import importlib.util, os, platform, shutil, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import table

NATIVE = (
    platform.system() == "Linux"
    and platform.machine() == "x86_64"
    and shutil.which("clang")
    and "avx512vl" in open("/proc/cpuinfo").read()
)
WRONG = [
    ("X = lanes(Y.2, Z.2, Y.3, Z.3)", "X = lanes(Y.2, Z.2, Z.3, Y.3)", "unpckhdq"),
    ("D = shr64(D, I); zf", "D = shl64(D, I); zf", "shr64_ri"),
    ("zf = equal(D, S); cf = below(D, S)", "zf = equal(D, S); cf = below(S, D)", "cmp64_rr"),
    ("X = blend4(Y, Z, I)", "X = blend4(Z, Y, I)", "pblendd128"),
    ("D = low8(S)", "D = S", "movzx8_rr"),
    ("| D = mem16(B, N)", "| D = mem8(B, N)", "movzx16_rm"),
    ("mem16(B, N) = and64(S, 65535)", "mem32(B, N) = low32(S)", "mov16_mr"),
    ("| jump I if not cf", "| jump I if cf", "jae"),
    ("mem64(rsp, 0) = P", "mem64(rsp, 8) = P", "push"),
    ("in_quarters(Y512, Z512, 2, 3, 6, 7)", "in_quarters(Y512, Z512, 2, 3, 7, 6)", "unpckhqdq512"),
    ("| D = at(B, N)", "| D = at(B, N); zf = equal(D, 0)", "lea"),
    ("choose16(M, each32(add32, Y512, Z512), X512)", "choose16(M, X512, each32(add32, Y512, Z512))", "paddd512k"),
]
WAYS = [
    ("= REX.W 29 /r ; rm=D reg=S", "= REX.W 2B /r ; rm=D reg=S", "sub64_rr"),
    ("= REX.W 81 /4 sd ; rm=D imm=I", "= REX.W 81 /1 sd ; rm=D imm=I", "and64_ri"),
    ("= EVEX.512.66.0F.W0 62 /r ; reg=X vvvv=Y rm=Z needs=avx512", "= EVEX.512.66.0F.W0 6A /r ; reg=X vvvv=Y rm=Z needs=avx512", "unpckldq512"),
    ("= 50+r ; r=P", "= 58+r ; r=P", "push"),
    ("= 0F B7 /r ; reg=D mem=B+N", "= 0F BF /r ; reg=D mem=B+N", "movzx16_rm"),
    ("= 74 rel8 ; rel=I", "= 75 rel8 ; rel=I", "je"),
    ("= VEX.128.66.0F38.W0 00 /r ; reg=X vvvv=Y rm=Z needs=avx", "= VEX.128.66.0F38.W0 00 /r ; reg=X vvvv=Z rm=Y needs=avx", "pshufb128"),
    ("= VEX.128.0F.W0 C6 /r cb ; reg=X vvvv=Y rm=Z imm=I needs=avx", "= VEX.128.0F.W0 C6 /r cb ; reg=X vvvv=Z rm=Y imm=I needs=avx", "shufps128"),
]


class Core(unittest.TestCase):
    def test_shuffle_bytes_reads_the_mask_last(self):
        import conc, decode
        spec = importlib.util.spec_from_file_location("ode_x86_asm", os.path.join(HERE, "asm.py"))      # arm64/ has an `asm` too
        asm = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(asm)
        for line, hex_bytes, operands, need in [
            ('pshufb xmm9, xmm13', '66450f3800cd', '9 9 13', 'sse41'),
            ('vpshufb xmm9, xmm2, xmm13', 'c4426900cd', '9 2 13', 'avx'),
            ('vpshufb xmm9, xmm13, xmm2', 'c4621100ca', '9 13 2', 'avx'),
            ('vpshufb xmm13, xmm2, xmm13', 'c4426900ed', '13 2 13', 'avx'),
        ]:
            with self.subTest(line=line):
                raw = bytes.fromhex(hex_bytes)
                self.assertEqual(asm.instruction(line), ('fixed', raw))
                self.assertEqual(decode.decode_with_need(raw, 0, 0, None),
                                 (len(raw), '.xpshufb ' + operands, need))
        # Ignored bits 4..6 must not change an index. Bit 7 gives zero,
        # not byte zero. Include cross-word selections in both directions.
        data = (0x04030201, 0x08070605, 0x0c0b0a09, 0x100f0e0d)
        mask = (0xff107f82, 0x03020100, 0x11111111, 0x0c0d0e0f)
        self.assertEqual(conc.shuffle_bytes(data, mask), (0x00011000, 0x04030201, 0x02020202, 0x0d0e0f10))

    def test_table_parses_cleanly(self):
        rows = table.read(os.path.join(HERE, "x86.tab"))
        self.assertGreaterEqual(len(rows), 118)

    @unittest.skipUnless(NATIVE, "no x86-64 Linux with AVX-512 and clang: the rows are not run on a processor")
    def test_every_row_is_what_this_processor_does(self):
        with tempfile.TemporaryDirectory() as d:
            r = subprocess.run([sys.executable, os.path.join(HERE, "cross.py"), "--cases", "100", "--work", d], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-500:])
            self.assertIn("every row and way run is what the processor does", r.stdout)
            self.assertNotIn("ways not run: " + "nop", r.stdout)

    @unittest.skipUnless(NATIVE, "no x86-64 Linux with AVX-512 and clang: the rows are not run on a processor")
    def test_rows_made_wrong_are_each_reported(self):
        with open(os.path.join(HERE, "x86.tab")) as f:
            text = f.read()
        for old, new, _ in WRONG + WAYS:
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "wrong.tab")
            with open(path, "w") as f:
                f.write(text)
            r = subprocess.run([sys.executable, os.path.join(HERE, "cross.py"), "--cases", "60", "--work", d, "--table", path], capture_output=True, text=True)
            self.assertEqual(r.returncode, 1, r.stdout[-1500:])
            for _, _, name in WRONG:
                self.assertIn(f"DIFFERS {name}:", r.stdout)
            for _, new, name in WAYS:
                self.assertIn(f"DIFFERS {name} {new}:", r.stdout)

    @unittest.skipUnless(shutil.which("clang"), "no clang: the rows' instances are not assembled")
    def test_the_decoder_reads_each_rows_instances_as_that_row(self):
        r = subprocess.run([sys.executable, os.path.join(HERE, "decoder.py"), "--cases", "30"], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-500:])
        self.assertIn(", 0 otherwise than as their row; it stops at 0 ", r.stdout)


if __name__ == "__main__":
    unittest.main()
