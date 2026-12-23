"""Dual-ISA verification and native execution tests for `elf_carol_verify.ode`:
5-layer pure-Ode (`needs=[]`, O(1) stack, `2 >> 1`) ELF64 `.o` symbolic verifier
composing `elf_gate` + `acc_cid_gate` (BLAKE3-256) + `proof_row_gate` (live 254-bit
Farkas `q`) + `acc_eval_bridge` (`acc_lex` + `acc_parse` + `seval_core`) +
`carol_fn_verify` (`x86_cfg_verify` / `arm64_cfg_verify` + `cfg_verify`).

Verifies ALL 5 layers directly on compiled ELF64 `ET_REL` `.o` bytes for BOTH
`EM_X86_64` (`62`) and `EM_AARCH64` (`183`): ELF64 structure & symbols, BLAKE3-256
contract-ID binding of `.accord`, `.accord.proof` bundle & live 254-bit Farkas `q`
rows, `.accord` AST parsing & `seval_core` evaluation, raw `.tab` decoding of `.text`,
and symbolic CFG + Farkas dead-branch + trace noninterference + exact postcondition
equality (`rax`/`x0 == want_val`)."""
import ctypes
import os
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "arm64", "core", "examples/verifier/core"):
    p = str(ROOT / d)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit  # noqa: E402
import ode_canon  # noqa: E402
import table as tab_mod  # noqa: E402
import word as arm64_word  # noqa: E402
import test_row  # noqa: E402

EXPECTED_CID = "jc6gmxbhxq7hl7vqjdobqnvd33ykbtk5v4torsga4dyqqq55ea5a"

REAL_DEMO_ODE = """spec fn want() -> u64 { (10 + 32) + (50 - 8) }

extern "C" fn calc() -> vartime u64 in 0..4294967296
    ensures result == want()
    stack(0)
{
    let a: vartime u64 = 40
    let b: vartime u64 = 44
    return a + b
}
"""


def _pack_real_demo(td: Path, arch: str) -> tuple[bytes, str, int]:
    src = td / f"real_demo_{arch}.ode"
    obj = td / f"real_demo_{arch}.o"
    src.write_text(REAL_DEMO_ODE)
    res = ode_audit.pack_verified(str(src), str(obj), fn_name="calc", target=arch, verifier="both")
    assert res["verdict"] == "shown", res
    raw = obj.read_bytes()
    elf = ode_audit.parse_elf64(raw)
    t_off = elf["by_name"][".text"][0]["offset"]
    return raw, res["contract_b32"], t_off


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "elf_carol_verify.ode"), str(out_obj),
            fn_name="elf_carol_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


def _env_entry(name: str, kind: int, lo: int, hi: int = 0) -> bytes:
    nb = name.encode("ascii")
    return bytes([len(nb)]) + nb.ljust(15, b"\x00") + struct.pack("<4I", kind, lo & 0xFFFFFFFF, hi & 0xFFFFFFFF, 0)


def _pbuf(clean_mask: int, loop_pc: int, dec_reg: int, pops: bytes, farkas: bytes = b"") -> bytes:
    return struct.pack("<4I", clean_mask, loop_pc, dec_reg, len(pops)) + pops + farkas


def _req(want_cid: str, env: bytes, pbuf: bytes) -> bytes:
    wb = want_cid.encode("ascii")
    assert len(wb) == 52
    return wb + struct.pack("<I", len(env)) + env + pbuf


def _make_elf_rel(machine: int, text: bytes, acc: bytes, prf: bytes) -> tuple[bytes, str]:
    cid = ode_canon.blake3_b32(acc)
    sym_name = f"accord_{cid}".encode("ascii")
    strtab = b"\x00" + sym_name + b"\x00"
    # sym 0: null; sym 1: global FUNC in section 1 (.text)
    symtab = bytes(24) + struct.pack("<IBBHQQ", 1, (1 << 4) | 2, 0, 1, 0, len(text))
    names = [b"", b".text", b".accord", b".accord.proof", b".symtab", b".strtab", b".shstrtab"]
    shstr = bytearray(b"\x00")
    sh_name_offs = [0]
    for nm in names[1:]:
        sh_name_offs.append(len(shstr))
        shstr += nm + b"\x00"
    sections = [
        {"sh_name": 0, "type": 0, "flags": 0, "addr": 0, "body": b"", "size": 0, "link": 0, "info": 0, "align": 0, "entsize": 0},
        {"sh_name": sh_name_offs[1], "type": 1, "flags": 6, "addr": 0, "body": text, "size": len(text), "link": 0, "info": 0, "align": 16, "entsize": 0},
        {"sh_name": sh_name_offs[2], "type": 1, "flags": 0, "addr": 0, "body": acc, "size": len(acc), "link": 0, "info": 0, "align": 1, "entsize": 0},
        {"sh_name": sh_name_offs[3], "type": 1, "flags": 0, "addr": 0, "body": prf, "size": len(prf), "link": 0, "info": 0, "align": 1, "entsize": 0},
        {"sh_name": sh_name_offs[4], "type": 2, "flags": 0, "addr": 0, "body": symtab, "size": len(symtab), "link": 5, "info": 1, "align": 8, "entsize": 24},
        {"sh_name": sh_name_offs[5], "type": 3, "flags": 0, "addr": 0, "body": strtab, "size": len(strtab), "link": 0, "info": 0, "align": 1, "entsize": 0},
        {"sh_name": sh_name_offs[6], "type": 3, "flags": 0, "addr": 0, "body": bytes(shstr), "size": len(shstr), "link": 0, "info": 0, "align": 1, "entsize": 0},
    ]
    return ode_audit._rebuild_elf64(machine, 6, sections), cid


class TestElfCarolVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_elfcarol_")
        tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = tdp / f"elfcarol_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(arch, p)

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_cold_dual_isa_pack_and_audit(self):
        cids = {}
        for arch in ("x86_64", "arm64"):
            res = self.res[arch]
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
    def test_02_native_5_layer_elf64_symbolic_verification_both_isas(self):
        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        a64_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}

        def asm_a64(seq):
            return b"".join(arm64_word.encode(ways[mn], ops) for mn, ops in seq)

        with tempfile.TemporaryDirectory(prefix="ode_elfcarolnat_") as td:
            so = Path(td) / "elfcarol.so"
            lk = subprocess.run(
                ["gcc", "-shared", "-Wl,-z,noexecstack", str(self.objs["x86_64"]), "-o", str(so)],
                capture_output=True, text=True,
            )
            self.assertEqual(lk.returncode, 0, lk.stderr)

            # Extract a small genuine `.accord.proof` bundle with live 254-bit Farkas `q` rows
            small_obj = Path(td) / "small.o"
            r_sm = ode_audit.pack_verified(
                str(HERE / "arm64_tab_decode.ode"), str(small_obj),
                fn_name="arm64_decode_word", target="x86_64", verifier="both",
            )
            self.assertEqual(r_sm["verdict"], "shown")
            sm_elf = ode_audit.parse_elf64(small_obj.read_bytes())
            real_prf = sm_elf["by_name"][".accord.proof"][0]["body"]
            good_farkas, n_grp = test_row._pack_stream_batches(
                test_row._extract_proof_groups(real_prf.decode("utf-8"))[:1]
            )[0]
            self.assertGreater(n_grp, 0)

            fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
            fn.argtypes = [
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
                ctypes.c_void_p, ctypes.c_uint64,
            ]
            fn.restype = ctypes.c_uint64

            def run(elf_b: bytes, tab_b: bytes, req_b: bytes) -> int:
                eb = (ctypes.c_ubyte * len(elf_b)).from_buffer_copy(elf_b)
                tb = (ctypes.c_ubyte * len(tab_b)).from_buffer_copy(tab_b)
                rb = (ctypes.c_ubyte * len(req_b)).from_buffer_copy(req_b)
                return int(fn(eb, len(elf_b), tb, len(tab_b), rb, len(req_b)))

            # 1. Real x86-64 ELF64 `.o`: Carol's `.accord` `(10 + 32) + (50 - 8) == 84` + sound Farkas dead branch (`cmp rax, rax; jne`)
            acc_84 = b"executable {\n  stack(4096)\n  ensures stdout == (10 + 32) + (50 - 8)\n}\n"
            x86_text = (
                bytes([0x48, 0x39, 0xC0, 0x75, 0x08, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 84)
                + bytes([0xC3, 0x48, 0xC7, 0xC0]) + struct.pack("<I", 99) + bytes([0xC3])
            )
            elf_x86, cid_84 = _make_elf_rel(62, x86_text, acc_84, real_prf)
            ok_req = _req(cid_84, b"", _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))
            self.assertEqual(run(elf_x86, x86_tab, ok_req), 0)

            # Adversarial Layer 5 negative: reachable `cmp rax, rcx; je` paired with foreign Farkas proof -> 10!
            elf_reach, _ = _make_elf_rel(62, bytes([0x48, 0x39, 0xC8, 0x74, 0x08]) + x86_text[5:], acc_84, real_prf)
            self.assertEqual(run(elf_reach, x86_tab, _req(cid_84, b"", _pbuf(0b11, 999, 0, bytes([0, 1]), good_farkas))), 10)

            # Layer 1 negative: bad `e_machine` -> 1
            bad_mach = bytearray(elf_x86)
            bad_mach[18] = 99
            self.assertEqual(run(bytes(bad_mach), x86_tab, ok_req), 1)

            # Layer 2 negative: flip 1 char of Carol's `want` (BLAKE3 mismatch) -> 1 (sym) / 2 (cid)
            bad_want = ("a" if cid_84[0] != "a" else "b") + cid_84[1:]
            self.assertIn(run(elf_x86, x86_tab, _req(bad_want, b"", _pbuf(0b1, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), (1, 2))

            # Layer 3 negative: corrupt `.accord.proof` -> 3
            bad_prf = bytearray(real_prf)
            bad_prf[len(bad_prf) // 2] ^= 0xFF
            elf_bad_prf, _ = _make_elf_rel(62, x86_text, acc_84, bytes(bad_prf))
            self.assertEqual(run(elf_bad_prf, x86_tab, ok_req), 3)

            # Layer 4/5 negatives: trace leak -> 4; missing Farkas -> 10
            self.assertEqual(run(elf_x86, x86_tab, _req(cid_84, b"", _pbuf(0, 999, 0, bytes([0, 1]), b"q 0\nq 0\n"))), 4)
            self.assertEqual(run(elf_x86, x86_tab, _req(cid_84, b"", _pbuf(0b1, 999, 0, bytes([0, 1]), b""))), 10)

            # 2. Real AArch64 ELF64 `.o`: Carol's `.accord` `(buf with [2: 77, 5: 84])[5]`
            acc_with = b"executable {\n  stack(4096)\n  ensures stdout == (buf with [2: 77, 5: 84])[5]\n}\n"
            env_buf = _env_entry("buf", 2, 0)
            a64_ok = asm_a64([("mov_ri", {"D": "x0", "I": 40}), ("mov_ri", {"D": "x1", "I": 44}), ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}), ("ret", {})])
            a64_bad = asm_a64([("mov_ri", {"D": "x0", "I": 40}), ("mov_ri", {"D": "x1", "I": 43}), ("add_rrr", {"D": "x0", "S": "x0", "P": "x1"}), ("ret", {})])
            elf_a64_ok, cid_w = _make_elf_rel(183, a64_ok, acc_with, real_prf)
            elf_a64_bad, _ = _make_elf_rel(183, a64_bad, acc_with, real_prf)
            self.assertEqual(run(elf_a64_ok, a64_tab, _req(cid_w, env_buf, _pbuf(0, 999, 0, b""))), 0)
            # Layer 5 postcondition mismatch (`83 != 84`, while ELF/BLAKE3/proof are 100% intact!) -> 11!
            self.assertEqual(run(elf_a64_bad, a64_tab, _req(cid_w, env_buf, _pbuf(0, 999, 0, b""))), 11)

            # 3. GENUINE `ode_audit.pack_verified`-compiled ELF64 `.o` files (BOTH x86-64 & AArch64!)
            #    Zero hand-crafted ELF headers: raw compiler output checked end-to-end across all 5 layers!
            for arch, tab_b, imm_delta in (
                ("x86_64", x86_tab, (3, -1)),   # `48 c7 c0 54 00 00 00` -> `53` (`mov rax, 83`)
                ("arm64", a64_tab, (0, -0x20)), # `80 0a 80 d2` -> `60 0a 80 d2` (`movz x0, #83`)
            ):
                raw_o, cid_o, t_off = _pack_real_demo(Path(td), arch)
                req_o = _req(cid_o, b"", _pbuf(0, 999, 0, b""))
                self.assertEqual(run(raw_o, tab_b, req_o), 0, f"real compiled {arch} .o failed")
                mut_o = bytearray(raw_o)
                mut_o[t_off + imm_delta[0]] = (mut_o[t_off + imm_delta[0]] + imm_delta[1]) & 0xFF
                self.assertEqual(run(bytes(mut_o), tab_b, req_o), 11, f"real {arch} .text flip not refused")


if __name__ == "__main__":
    unittest.main()
