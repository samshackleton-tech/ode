"""Dual-ISA verification and end-to-end native differential tests for the
1-pass streaming pure-Ode `arm64.tab` parser (`arm64_tab_parse_spec.ode`,
`arm64_tab_parse.ode`) composed directly with `arm64_decode_word`."""
import ctypes
import os
import platform
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "core", "arm64", str(HERE)):
    p = str(ROOT / d) if not os.path.isabs(d) else d
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import ode_tool  # noqa: E402
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402
import test_arm64_tab_decode as dec_mod  # noqa: E402

EXPECTED_CID = "px7vzjiz6o3kvernqzs5cxb7s3h5yykgmdnsver3cxbf4t3dagtq"


def _pack(src_name: str, fn_name: str, arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / src_name), str(out_obj),
            fn_name=fn_name, target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestArm64TabParse(unittest.TestCase):
    def test_01_cold_dual_isa_pack_and_audit(self):
        with tempfile.TemporaryDirectory(prefix="ode_a64_parse_") as td:
            cids = {}
            for arch in ("x86_64", "arm64"):
                res = _pack("arm64_tab_parse.ode", "arm64_tab_parse", arch, Path(td) / f"parse_{arch}.o")
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
                self.assertEqual(res["obligations"]["needs"], [], res)
                cov = res["coverage"]
                self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
                self.assertEqual(cov["undef_symbols"], 0, cov)
                self.assertEqual(cov["hooks"], 0, cov)
                cids[arch] = res["contract_b32"]
            self.assertEqual(cids["x86_64"], cids["arm64"])

    @unittest.skipUnless(platform.system() == "Linux" and platform.machine() == "x86_64", "native x86-64 Linux only")
    def test_02_native_parse_real_arm64_tab_and_decode_all_83_rows(self):
        raw_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        rows = tab_mod.read(str(ROOT / "arm64" / "arm64.tab"))
        all_ways = arm64_word.ways(rows)
        expected_packed = dec_mod.pack_arm64_table(all_ways)

        with tempfile.TemporaryDirectory(prefix="ode_a64_e2e_") as td:
            tdp = Path(td)
            p_obj, p_so = tdp / "parse.o", tdp / "parse.so"
            d_obj, d_so = tdp / "dec.o", tdp / "dec.so"
            self.assertEqual(_pack("arm64_tab_parse.ode", "arm64_tab_parse", "x86_64", p_obj)["verdict"], "shown")
            self.assertEqual(_pack("arm64_tab_decode.ode", "arm64_decode_word", "x86_64", d_obj)["verdict"], "shown")
            for o, s in ((p_obj, p_so), (d_obj, d_so)):
                lk = subprocess.run(
                    ["gcc", "-shared", "-Wl,-z,noexecstack", str(o), "-o", str(s)],
                    capture_output=True, text=True,
                )
                self.assertEqual(lk.returncode, 0, lk.stderr)

            parse_fn = getattr(ctypes.CDLL(str(p_so)), f"accord_{EXPECTED_CID}")
            parse_fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
            parse_fn.restype = None

            dec_fn = getattr(ctypes.CDLL(str(d_so)), f"accord_{dec_mod.EXPECTED_CID}")
            dec_fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint32]
            dec_fn.restype = None

            # 1. Parse raw arm64/arm64.tab directly in verified native Ode code
            tab_buf = (ctypes.c_ubyte * 8192)()
            src_buf = (ctypes.c_ubyte * len(raw_tab)).from_buffer_copy(raw_tab)
            parse_fn(tab_buf, src_buf, len(raw_tab))
            nways = tab_buf[8129]
            self.assertEqual(nways, len(all_ways), f"phase={tab_buf[8128]} nways={nways}")
            self.assertEqual(bytes(tab_buf)[:nways * 64], expected_packed[:nways * 64])

            # 2. Feed the natively-parsed table directly into native arm64_decode_word
            res_buf = (ctypes.c_ubyte * 96)()
            rng = random.Random(20261222)
            for w in all_ways:
                for _ in range(100):
                    bind = dec_mod._random_bind(rng, w)
                    wb = arm64_word.encode(w, bind)
                    insn = int.from_bytes(wb, "little")
                    ref = arm64_word.decode(all_ways, wb)
                    dec_fn(res_buf, tab_buf, nways, insn)
                    got = dec_mod.decode_res(bytes(res_buf), nways)
                    self.assertIsNotNone(ref)
                    self.assertIsNotNone(got)
                    self.assertEqual(all_ways[got[0]].row.name, ref[0].name)
                    self.assertEqual(got[1], dec_mod._normalize_bind(all_ways[got[0]], ref[1]))

            for _ in range(2000):
                insn = rng.getrandbits(32)
                ref = arm64_word.decode(all_ways, insn.to_bytes(4, "little"))
                dec_fn(res_buf, tab_buf, nways, insn)
                got = dec_mod.decode_res(bytes(res_buf), nways)
                if ref is None:
                    self.assertIsNone(got)
                else:
                    self.assertIsNotNone(got)
                    self.assertEqual(all_ways[got[0]].row.name, ref[0].name)
                    self.assertEqual(got[1], dec_mod._normalize_bind(all_ways[got[0]], ref[1]))

            # 3. Adversarial malformed `.tab` inputs must all yield error (tab[8129] == 255)
            bad_cases = [
                b"= 0000000000000000000000000000000\n",                 # 31 bits
                b"= 000000000000000000000000000000000\n",               # 33 bits
                b"= 00000000000000000000000000000002\n",                # invalid char '2'
                b"= SS 00 SS 00000000000000000000000000\n",             # non-contiguous field
                b"= 00000000000000000000000000000000 ; foo=bar\n",      # unknown note
                b"= 000000000000000000000000000000kk ; K=k*999\n",      # k > 255
                b"= A B C D E F G 0000000000000000000000000\n",         # 7 fields (> 6)
                b"= 0000000000000000000000000000aaaa ; A=a B=a C=a D=a E=a\n",  # 5 rules (> 4)
                b"= 00000000000000000000000000000000\n" * 128,          # > 127 ways
            ]
            for idx, bad in enumerate(bad_cases):
                t2 = (ctypes.c_ubyte * 8192)()
                s2 = (ctypes.c_ubyte * len(bad)).from_buffer_copy(bad)
                parse_fn(t2, s2, len(bad))
                self.assertEqual(t2[8129], 255, f"bad case #{idx} was not rejected: phase={t2[8128]} nways={t2[8129]}")

    def test_03_negative_contract_mutation_refused(self):
        src = (HERE / "arm64_tab_parse.ode").read_text(encoding="utf-8")
        bad = src.replace(
            "ensures tab == sp.parse_all(old(tab), src)",
            "ensures tab == sp.scan_prefix(old(tab), src, src.len)",
            1,
        )
        self.assertNotEqual(bad, src)
        with tempfile.TemporaryDirectory(prefix="ode_a64_pneg_") as td:
            tdp = Path(td)
            (tdp / "arm64_tab_parse_spec.ode").write_text(
                (HERE / "arm64_tab_parse_spec.ode").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            bad_path = tdp / "arm64_tab_parse.ode"
            bad_path.write_text(bad, encoding="utf-8")
            old = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                r = ode_tool.run_check(str(bad_path), fn_names=["arm64_tab_parse"], target="arm64", verifier="both")
            finally:
                if old is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old
            self.assertNotEqual(r["verdict"], "shown", r)

    def test_04_mut_vartime_dynamic_index_cleanliness(self):
        """Dynamic index read of `mut [N]vartime u8` stays `vartime` after a `vartime` write,
        and is still rejected after a non-`vartime` write (`ode2_type._mut_slot_clean`)."""
        good_src = """spec fn f(a: [8]u8, i: nat) -> [8]u8 {
    let a1 = a with [0: 1]
    a1 with [1: a1[i]]
}
fn g(mut a: [8]vartime u8, i: vartime u64 in 1..8)
    ensures a == f(old(a), i)
    stack(0)
{
    a[0] := 1
    let v: vartime u8 = a[i]
    a[1] := v
}
"""
        bad_src = """spec fn f(a: [8]u8, s: u8, i: nat) -> [8]u8 {
    let a1 = a with [0: s]
    a1 with [1: a1[i]]
}
fn g(mut a: [8]vartime u8, s: u8, i: vartime u64 in 1..8)
    ensures a == f(old(a), s, i)
    stack(0)
{
    a[0] := s
    let v: vartime u8 = a[i]
    a[1] := v
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_mut_vt_") as td:
            tdp = Path(td)
            gp, bp = tdp / "good.ode", tdp / "bad.ode"
            gp.write_text(good_src, encoding="utf-8")
            bp.write_text(bad_src, encoding="utf-8")
            old = os.environ.get("ODE_PROOF_CACHE")
            os.environ["ODE_PROOF_CACHE"] = "0"
            try:
                r = ode_tool.run_check(str(gp), fn_names=["g"], target="arm64", verifier="both")
                self.assertEqual(r["verdict"], "shown", r)
                with self.assertRaises(Exception) as cm:
                    ode_tool.run_check(str(bp), fn_names=["g"], target="arm64", verifier="both")
                self.assertIn("cannot relabel value kept out of the trace as `vartime`", str(cm.exception))
            finally:
                if old is None:
                    os.environ.pop("ODE_PROOF_CACHE", None)
                else:
                    os.environ["ODE_PROOF_CACHE"] = old


if __name__ == "__main__":
    unittest.main()
