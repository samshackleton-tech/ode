"""Causal tests for ARMv8.2-A+SHA3 `xar_2d` (`xar vX.2d, vY.2d, vZ.2d, I`).

Verifies:
1. Dup-layout BLAKE3 G-step (`rotr32(d ^ a, 16/8)` and `rotr32(b ^ c, 12/7)`)
   using single-instruction `xar` in `arm64` assembly dual-verifies under BOTH
   `odeverify` (Lean 4) and `ode-verify2` (Rust).
2. Feature-flag soundness: omitting `needs sha3` from a function executing `xar`
   is refused by BOTH `odeverify` and `ode-verify2`.
3. Runtime dispatch: `needs sha3 if plat == 1` allows `xar` on the `plat == 1`
   branch and baseline NEON on the `plat == 0` branch (dual-verified).
4. General 64-bit `xar` (non-duplicated 32-bit lanes across `I = 0, 7, 16, 32, 45`)
   encodes/decodes round-trip cleanly in `arm64/word.py` and matches 64-bit
   `rotr64(y ^ z, I)` in `core/conc.py`.
"""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [
    str(ROOT / "lang"),
    str(ROOT / "proof-core"),
    str(ROOT / "kcheck"),
    str(ROOT / "core"),
    str(ROOT / "arm64"),
    str(ROOT / "paper" / "EXPERIMENTS"),
]

import conc  # noqa: E402
import ode_audit  # noqa: E402
import run_suite  # noqa: E402
import table  # noqa: E402
import word  # noqa: E402


DUP_XAR_SRC = """\
def g_dup_spec(v) {
    let a1 = v[0] + v[1]
    let d1 = (v[3] ^ a1) >>> 16
    let c1 = v[2] + d1
    let b1 = (v[1] ^ c1) >>> 12
    let a2 = a1 + b1
    let d2 = (d1 ^ a2) >>> 8
    let c2 = c1 + d2
    let b2 = (b1 ^ c2) >>> 7
    [a2, b2, c2, d2]
}

fn xar_g_dup(out: 4 u32, inp: 4 u32)
    requires disjoint(out, inp, 1)
    ensures out = g_dup_spec(inp)
    needs sha3
    stack 0
{
    for arm64 {
        // inp holds [a, b, c, d]; duplicate each lane into 64-bit dup-layout vectors
        // v0 = [a, a, c, c] (wait: put each scalar in its own vector [w, w, w, w])
        ldr q16, [x1, 0]
        zip1 v17.4s, v16.4s, v16.4s    // [a, a, b, b]
        zip2 v18.4s, v16.4s, v16.4s    // [c, c, d, d]
        zip1 v0.2d, v17.2d, v17.2d     // [a, a, a, a]
        zip2 v1.2d, v17.2d, v17.2d     // [b, b, b, b]
        zip1 v2.2d, v18.2d, v18.2d     // [c, c, c, c]
        zip2 v3.2d, v18.2d, v18.2d     // [d, d, d, d]

        add v0.4s, v0.4s, v1.4s
        xar v3.2d, v3.2d, v0.2d, 16
        add v2.4s, v2.4s, v3.4s
        xar v1.2d, v1.2d, v2.2d, 12
        add v0.4s, v0.4s, v1.4s
        xar v3.2d, v3.2d, v0.2d, 8
        add v2.4s, v2.4s, v3.4s
        xar v1.2d, v1.2d, v2.2d, 7

        // Pack lane 0 of (v0, v1, v2, v3) into v4 = [a2, b2, c2, d2]
        uzp1 v5.4s, v0.4s, v1.4s       // [a2, a2, b2, b2]
        uzp1 v6.4s, v2.4s, v3.4s       // [c2, c2, d2, d2]
        uzp1 v4.4s, v5.4s, v6.4s       // [a2, b2, c2, d2]
        str q4, [x0, 0]
        ret
    }
}
"""

COND_XAR_SRC = """\
def xor_rot12_spec(a, b) {
    [(a[0] ^ b[0]) >>> 12, (a[1] ^ b[1]) >>> 12,
     (a[2] ^ b[2]) >>> 12, (a[3] ^ b[3]) >>> 12]
}

fn xor_rot12_dispatch(out: 4 u32, a: 4 u32, b: 4 u32, plat: number)
    requires disjoint(out, a, b, 1)
    ensures out = xor_rot12_spec(a, b)
    needs sha3 if plat == 1
    trace depends on plat
    stack 0
{
    for arm64 {
        ldr q0, [x1, 0]
        ldr q1, [x2, 0]
        cmp x3, 1
        b.ne @fallback
        // Dup-layout pair for lanes (0,1) and (2,3)
        zip1 v2.4s, v0.4s, v0.4s
        zip2 v3.4s, v0.4s, v0.4s
        zip1 v4.4s, v1.4s, v1.4s
        zip2 v5.4s, v1.4s, v1.4s
        xar v2.2d, v2.2d, v4.2d, 12
        xar v3.2d, v3.2d, v5.2d, 12
        uzp1 v0.4s, v2.4s, v3.4s
        str q0, [x0, 0]
        ret
      @fallback:
        eor v0.16b, v0.16b, v1.16b
        ushr v2.4s, v0.4s, 12
        shl v0.4s, v0.4s, 20
        orr v0.16b, v0.16b, v2.16b
        str q0, [x0, 0]
        ret
    }
}
"""


class TestArm64Xar(unittest.TestCase):
    def test_1_arm64_tab_and_conc_xar64(self):
        rows = table.read(word.TABLE)
        by_name = {r.name: r for r in rows}
        self.assertIn("xar_2d", by_name)
        row = by_name["xar_2d"]
        way = word.Way(row, row.bytes[0])
        self.assertEqual(way.need, "sha3")
        self.assertIn("xar64", conc.CONC)
        # Check exact 64-bit rotation across I = 0, 7, 16, 32, 45
        y = (0x12345678, 0x9ABCDEF0, 0xCAFEBABE, 0xDEADBEEF)
        z = (0x0F0F0F0F, 0xF0F0F0F0, 0x11223344, 0x55667788)
        for imm in (0, 7, 12, 16, 32, 45, 63):
            raw = word.encode(way, {"X": 3, "Y": 5, "Z": 7, "I": imm})
            dec_row, dec_bind = word.decode(word.ways(rows), raw)
            self.assertEqual(dec_row.name, "xar_2d")
            self.assertEqual(dec_bind, {"X": 3, "Y": 5, "Z": 7, "I": imm})
            got = conc.CONC["xar64"](y, z, imm)
            want = []
            for lo_y, hi_y, lo_z, hi_z in ((y[0], y[1], z[0], z[1]), (y[2], y[3], z[2], z[3])):
                u = (lo_y ^ lo_z) | ((hi_y ^ hi_z) << 32)
                r = u if imm == 0 else ((u >> imm) | (u << (64 - imm))) & ((1 << 64) - 1)
                want.extend((r & 0xFFFFFFFF, (r >> 32) & 0xFFFFFFFF))
            self.assertEqual(got, tuple(want), f"xar64 mismatch at imm={imm}")

    def test_2_dup_layout_blake3_g_dual_verified(self):
        with tempfile.TemporaryDirectory(prefix="ode_xar_g_") as td:
            src = Path(td) / "xar_g.ode"
            out_o = Path(td) / "xar_g.o"
            out_p = Path(td) / "xar_g.proof"
            src.write_text(DUP_XAR_SRC, encoding="utf-8")
            res = ode_audit.pack_verified(
                str(src), None, str(out_o), str(out_p),
                fn_name="xar_g_dup", target="arm64", verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            ok, detail, _ = run_suite.run_verify2_on_bundle(out_o, out_p, "arm64")
            self.assertTrue(ok, f"ode-verify2 disagreed: {detail}")

    def test_3_missing_needs_sha3_refused_both_verifiers(self):
        no_needs = DUP_XAR_SRC.replace("    needs sha3\n", "")
        with tempfile.TemporaryDirectory(prefix="ode_xar_no_needs_") as td:
            src = Path(td) / "xar_no_needs.ode"
            out_o = Path(td) / "out.o"
            out_p = Path(td) / "out.proof"
            src.write_text(no_needs, encoding="utf-8")
            with self.assertRaises((SystemExit, Exception)) as ctx:
                ode_audit.pack_verified(
                    str(src), None, str(out_o), str(out_p),
                    fn_name="xar_g_dup", target="arm64", verifier="both",
                )
            self.assertIn("sha3", str(ctx.exception))

    def test_4_conditional_needs_sha3_dispatch_dual_verified(self):
        with tempfile.TemporaryDirectory(prefix="ode_xar_cond_") as td:
            src = Path(td) / "xar_cond.ode"
            out_o = Path(td) / "xar_cond.o"
            out_p = Path(td) / "xar_cond.proof"
            src.write_text(COND_XAR_SRC, encoding="utf-8")
            res = ode_audit.pack_verified(
                str(src), None, str(out_o), str(out_p),
                fn_name="xor_rot12_dispatch", target="arm64", verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            ok, detail, _ = run_suite.run_verify2_on_bundle(out_o, out_p, "arm64")
            self.assertTrue(ok, f"ode-verify2 disagreed: {detail}")


if __name__ == "__main__":
    unittest.main()
