"""Dual-ISA verification and native execution tests for `compose_verify.ode`:
pure-Ode (`needs=[]`, O(1) stack, `2 >> 1`) two-object Bob-before-Alice ELF64 `.o`
composition verifier implementing `ElfCarolModel.bob_alice_compose_sound`.

Independently verifies a genuine `ode_audit.pack_verified`-compiled Alice `.o`
against Carol's `want_alice`, verifies Bob's `.o` ELF64 structure + single global
export `"accord_" ++ want_bob` + single `SHN_UNDEF` import `"accord_" ++ want_alice`
+ `.rela.text` relocation targeting ONLY `"accord_" ++ want_alice` at an actual
`CALL`/`BL` opcode + Bob's BLAKE3 CID + `.accord.proof` + `.accord` AST + symbolic
CFG with `CALL`/`BL` bound to Alice's verified return constant (`op = 23`), while
refusing Alice tampering, Bob tampering, wrong `want_alice`, foreign relocation
targets, cross-ISA linking, and non-clean arguments at the call site."""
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
import test_elf_carol_verify as ecv_t  # noqa: E402

EXPECTED_CID = "njyp5mvmpaabqwa7a5sz6gpecxrdie7narztc3xluk64xenyzrwq"

REAL_ALICE_ODE = """spec fn alice_want() -> u64 { 3 + 5 }

extern "C" fn alice_fn() -> vartime u64 in 0..4294967296
    ensures result == alice_want()
    stack(0)
{
    let a: vartime u64 = 3
    let b: vartime u64 = 5
    return a + b
}
"""


def _pack_real_alice(td: Path, arch: str) -> tuple[bytes, str, int]:
    src = td / f"real_alice_{arch}.ode"
    obj = td / f"real_alice_{arch}.o"
    src.write_text(REAL_ALICE_ODE)
    res = ode_audit.pack_verified(str(src), str(obj), fn_name="alice_fn", target=arch, verifier="both")
    assert res["verdict"] == "shown", res
    raw = obj.read_bytes()
    elf = ode_audit.parse_elf64(raw)
    t_off = elf["by_name"][".text"][0]["offset"]
    return raw, res["contract_b32"], t_off


def _make_bob_elf_rel(
    machine: int, text: bytes, acc: bytes, prf: bytes,
    alice_cid: str, rela_off: int, rela_type: int,
    extra_undef: str | None = None, rela_sym_idx: int = 2,
) -> tuple[bytes, str]:
    bob_cid = ode_canon.blake3_b32(acc)
    bob_sym = f"accord_{bob_cid}".encode("ascii")
    alice_sym = f"accord_{alice_cid}".encode("ascii")
    strtab = bytearray(b"\x00")
    bob_no = len(strtab)
    strtab += bob_sym + b"\x00"
    alice_no = len(strtab)
    strtab += alice_sym + b"\x00"
    extra_no = 0
    if extra_undef is not None:
        extra_no = len(strtab)
        strtab += extra_undef.encode("ascii") + b"\x00"

    # sym 0: null; sym 1: global FUNC bob in .text (shndx=1); sym 2: global UNDEF alice (shndx=0)
    symtab = bytearray(24)
    symtab += struct.pack("<IBBHQQ", bob_no, (1 << 4) | 2, 0, 1, 0, len(text))
    symtab += struct.pack("<IBBHQQ", alice_no, (1 << 4) | 0, 0, 0, 0, 0)
    if extra_undef is not None:
        symtab += struct.pack("<IBBHQQ", extra_no, (1 << 4) | 0, 0, 0, 0, 0)

    # .rela.text: 1 Elf64_Rela entry (24 B): r_offset, r_info = (sym << 32) | type, r_addend
    rela = struct.pack("<QQq", rela_off, (rela_sym_idx << 32) | rela_type, -4 if machine == 62 else 0)

    names = [b"", b".text", b".accord", b".accord.proof", b".rela.text", b".symtab", b".strtab", b".shstrtab"]
    shstr = bytearray(b"\x00")
    sh_offs = [0]
    for nm in names[1:]:
        sh_offs.append(len(shstr))
        shstr += nm + b"\x00"
    sections = [
        {"sh_name": 0, "type": 0, "flags": 0, "addr": 0, "body": b"", "size": 0, "link": 0, "info": 0, "align": 0, "entsize": 0},
        {"sh_name": sh_offs[1], "type": 1, "flags": 6, "addr": 0, "body": text, "size": len(text), "link": 0, "info": 0, "align": 16, "entsize": 0},
        {"sh_name": sh_offs[2], "type": 1, "flags": 0, "addr": 0, "body": acc, "size": len(acc), "link": 0, "info": 0, "align": 1, "entsize": 0},
        {"sh_name": sh_offs[3], "type": 1, "flags": 0, "addr": 0, "body": prf, "size": len(prf), "link": 0, "info": 0, "align": 1, "entsize": 0},
        {"sh_name": sh_offs[4], "type": 4, "flags": 0, "addr": 0, "body": rela, "size": len(rela), "link": 5, "info": 1, "align": 8, "entsize": 24},
        {"sh_name": sh_offs[5], "type": 2, "flags": 0, "addr": 0, "body": bytes(symtab), "size": len(symtab), "link": 6, "info": 1, "align": 8, "entsize": 24},
        {"sh_name": sh_offs[6], "type": 3, "flags": 0, "addr": 0, "body": bytes(strtab), "size": len(strtab), "link": 0, "info": 0, "align": 1, "entsize": 0},
        {"sh_name": sh_offs[7], "type": 3, "flags": 0, "addr": 0, "body": bytes(shstr), "size": len(shstr), "link": 0, "info": 0, "align": 1, "entsize": 0},
    ]
    return ode_audit._rebuild_elf64(machine, 7, sections), bob_cid


def _bundle(
    want_bob: str, want_alice: str, tab_b: bytes,
    alice_req: bytes, bob_env: bytes, bob_pbuf: bytes,
) -> bytes:
    wb = want_bob.encode("ascii")
    wa = want_alice.encode("ascii")
    assert len(wb) == 52 and len(wa) == 52
    return (
        wb + wa
        + struct.pack("<3I", len(tab_b), len(alice_req), len(bob_env))
        + tab_b + alice_req + bob_env + bob_pbuf
    )


def _pack(arch: str, out_obj: Path) -> dict:
    old = os.environ.get("ODE_PROOF_CACHE")
    os.environ["ODE_PROOF_CACHE"] = "0"
    try:
        return ode_audit.pack_verified(
            str(HERE / "compose_verify.ode"), str(out_obj),
            fn_name="compose_verify_check", target=arch, verifier="both",
        )
    finally:
        if old is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = old


class TestComposeVerify(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._td = tempfile.TemporaryDirectory(prefix="ode_compose_")
        cls.tdp = Path(cls._td.name)
        cls.objs = {}
        cls.res = {}
        for arch in ("x86_64", "arm64"):
            p = cls.tdp / f"compose_{arch}.o"
            cls.objs[arch] = p
            cls.res[arch] = _pack(arch, p)

    @classmethod
    def tearDownClass(cls):
        cls._td.cleanup()

    def test_01_dual_isa_both_verifiers_and_contract_id(self):
        for arch in ("x86_64", "arm64"):
            res = self.res[arch]
            self.assertEqual(res["verdict"], "shown", (arch, res))
            self.assertEqual(res["contract_b32"], EXPECTED_CID, res)
            self.assertEqual(res["obligations"]["needs"], [], res)
            cov = res["coverage"]
            self.assertEqual(cov["code_bytes"], cov["text_bytes"], cov)
            self.assertEqual(cov["undef_symbols"], 0, cov)
            self.assertEqual(cov["hooks"], 0, cov)

    def test_02_native_bob_calls_real_compiled_alice_both_isas_and_negatives(self):
        host = platform.machine().lower()
        if host in ("x86_64", "amd64"):
            arch = "x86_64"
        elif host in ("arm64", "aarch64"):
            arch = "arm64"
        else:
            self.skipTest(f"unknown host arch {host}")
        if platform.system() != "Linux":
            self.skipTest("Linux ELF64 .so dlopen test")

        so = self.tdp / f"compose_{arch}.so"
        subprocess.run(["cc", "-shared", "-o", str(so), str(self.objs[arch])], check=True)
        fn = getattr(ctypes.CDLL(str(so)), f"accord_{EXPECTED_CID}")
        fn.argtypes = [
            ctypes.c_char_p, ctypes.c_uint64,
            ctypes.c_char_p, ctypes.c_uint64,
            ctypes.c_char_p, ctypes.c_uint64,
        ]
        fn.restype = ctypes.c_uint64

        def run(bob_elf: bytes, alice_elf: bytes, bnd: bytes) -> int:
            return int(fn(bob_elf, len(bob_elf), alice_elf, len(alice_elf), bnd, len(bnd)))

        x86_tab = (ROOT / "core" / "x86.tab").read_bytes()
        arm_tab = (ROOT / "arm64" / "arm64.tab").read_bytes()
        bob_acc = b"executable {\n  stack(0)\n  ensures stdout == 10 + 8\n}\n"

        # --- 1. x86-64: REAL compiled Alice (returns 8) + Bob (`mov rax,5; mov r12,10; call Alice; add rax,r12; ret` == 18)! ---
        alice_x86, alice_x86_cid, alice_x86_toff = _pack_real_alice(self.tdp, "x86_64")
        good_prf = ode_audit.parse_elf64(alice_x86)["by_name"][".accord.proof"][0]["body"]
        alice_x86_req = ecv_t._req(alice_x86_cid, b"", ecv_t._pbuf(0, 999, 0, b""))
        # Bob x86-64:
        #   0..7:   mov rax, 5       (48 C7 C0 05 00 00 00)
        #   7..14:  mov r12, 10      (49 C7 C4 0A 00 00 00)  callee-saved!
        #   14..19: call rel32       (E8 00 00 00 00)        reloc at offset 15 (R_X86_64_PLT32 = 4)
        #   19..22: add rax, r12     (4C 01 E0)              rex=0x4C (W=1,R=1), 01, modrm=0xE0 (reg=r12, rm=rax)
        #   22..23: ret              (C3)
        bob_x86_text = (
            bytes([0x48, 0xC7, 0xC0]) + struct.pack("<I", 5)
            + bytes([0x49, 0xC7, 0xC4]) + struct.pack("<I", 10)
            + bytes([0xE8, 0x00, 0x00, 0x00, 0x00])
            + bytes([0x4C, 0x01, 0xE0])
            + bytes([0xC3])
        )
        bob_x86, bob_x86_cid = _make_bob_elf_rel(62, bob_x86_text, bob_acc, good_prf, alice_x86_cid, 15, 4)
        bob_pbuf = ecv_t._pbuf(0, 999, 0, b"")
        bnd_x86 = _bundle(bob_x86_cid, alice_x86_cid, x86_tab, alice_x86_req, b"", bob_pbuf)
        self.assertEqual(run(bob_x86, alice_x86, bnd_x86), 0)

        # --- 2. AArch64: REAL compiled Alice (returns 8) + Bob (`mov x0,#5; mov x5,#10; bl #0; add x0,x0,x5; ret` == 18)! ---
        alice_arm, alice_arm_cid, alice_arm_toff = _pack_real_alice(self.tdp, "arm64")
        alice_arm_req = ecv_t._req(alice_arm_cid, b"", ecv_t._pbuf(0, 999, 0, b""))
        ways = {w.row.name: w for w in arm64_word.ways(tab_mod.read(str(ROOT / "arm64" / "arm64.tab")))}
        bob_arm_text = b"".join(
            arm64_word.encode(ways[nm], ops)
            for nm, ops in [
                ("mov_ri", {"D": "x0", "I": 5}),
                ("mov_ri", {"D": "x5", "I": 10}),
                ("bl", {"I": 0}),                      # offset 8, R_AARCH64_CALL26 = 283
                ("add_rrr", {"D": "x0", "S": "x0", "P": "x5"}),
                ("ret", {}),
            ]
        )
        bob_arm, bob_arm_cid = _make_bob_elf_rel(183, bob_arm_text, bob_acc, good_prf, alice_arm_cid, 8, 283)
        bnd_arm = _bundle(bob_arm_cid, alice_arm_cid, arm_tab, alice_arm_req, b"", bob_pbuf)
        self.assertEqual(run(bob_arm, alice_arm, bnd_arm), 0)

        # --- Adversarial negative 1: 1-byte flip in Alice's `.text` -> refused (!= 0)! ---
        bad_alice = bytearray(alice_x86)
        bad_alice[alice_x86_toff + 3] ^= 1
        self.assertNotEqual(run(bob_x86, bytes(bad_alice), bnd_x86), 0)

        # --- Adversarial negative 2: 1-byte flip in Bob's `.text` (`10 -> 11`, returns 19 != 18) -> refused (11)! ---
        bob_dec = ode_audit.parse_elf64(bob_x86)
        bt_off = bob_dec["by_name"][".text"][0]["offset"]
        bad_bob = bytearray(bob_x86)
        bad_bob[bt_off + 10] ^= 1
        self.assertEqual(run(bytes(bad_bob), alice_x86, bnd_x86), 11)

        # --- Adversarial negative 3: swapped `want_alice` -> refused! ---
        wrong_alice = ("a" if alice_x86_cid[0] != "a" else "b") + alice_x86_cid[1:]
        bad_bnd_cid = _bundle(bob_x86_cid, wrong_alice, x86_tab, alice_x86_req, b"", bob_pbuf)
        self.assertNotEqual(run(bob_x86, alice_x86, bad_bnd_cid), 0)

        # --- Adversarial negative 4: foreign `SHN_UNDEF` symbol / relocation target in Bob -> refused (1)! ---
        foreign_bob, foreign_cid = _make_bob_elf_rel(
            62, bob_x86_text, bob_acc, good_prf, alice_x86_cid, 15, 4,
            extra_undef="evil_fn", rela_sym_idx=3,
        )
        bnd_foreign = _bundle(foreign_cid, alice_x86_cid, x86_tab, alice_x86_req, b"", bob_pbuf)
        self.assertEqual(run(foreign_bob, alice_x86, bnd_foreign), 1)

        # --- Adversarial negative 5: cross-ISA link (x86 Bob + ARM64 Alice) -> refused (1)! ---
        bnd_cross = _bundle(bob_x86_cid, alice_arm_cid, arm_tab, alice_arm_req, b"", bob_pbuf)
        self.assertEqual(run(bob_x86, alice_arm, bnd_cross), 1)

        # --- Adversarial negative 6: Bob passes non-clean `x0` into `BL` (trace leak) -> refused (4)! ---
        leak_arm_text = b"".join(
            arm64_word.encode(ways[nm], ops)
            for nm, ops in [
                ("mov_ri", {"D": "x5", "I": 10}),
                ("bl", {"I": 0}),                      # offset 4, x0 is clean=0!
                ("add_rrr", {"D": "x0", "S": "x0", "P": "x5"}),
                ("ret", {}),
            ]
        )
        leak_bob, leak_cid = _make_bob_elf_rel(183, leak_arm_text, bob_acc, good_prf, alice_arm_cid, 4, 283)
        bnd_leak = _bundle(leak_cid, alice_arm_cid, arm_tab, alice_arm_req, b"", bob_pbuf)
        self.assertEqual(run(leak_bob, alice_arm, bnd_leak), 4)


if __name__ == "__main__":
    unittest.main()
