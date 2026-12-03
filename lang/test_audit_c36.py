#!/usr/bin/env python3
"""Causal tests for Commit 36: compiler, inliner, allocator, prover, and audit fixes
from independent fresh-context audits (`audit_03_compiler_opus55` & `audit_06_compiler_gpt56`)."""
import os
import struct
import sys
import tempfile
import unittest
from unittest import mock

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "lang"))
sys.path.insert(0, os.path.join(ROOT, "core"))
sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import hl_ast
import ode_audit
import ode_hl
import ode_tool
import ode_unified
import prove

ODEVERIFY = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
VERIFY2 = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")
HAVE_BINS = os.path.isfile(ODEVERIFY) and os.path.isfile(VERIFY2)


def _pack(src, entry, arch="x86_64"):
    with tempfile.TemporaryDirectory() as td:
        p = os.path.join(td, f"{entry}.ode")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        return ode_audit.pack_verified(
            p,
            out_obj=os.path.join(td, f"{entry}.o"),
            out_proof=os.path.join(td, f"{entry}.proof"),
            fn_name=entry,
            target=arch,
            c_abi=True,
            verifier="both",
        )


class TestAuditC36(unittest.TestCase):
    @unittest.skipUnless(HAVE_BINS, "requires built verifiers")
    def test_01_call_arg_cycle_buffer_base_and_select_cond(self):
        """Arg cycles reading a parked register as `IndexLoad.buf` or `Select.cond` compile & verify cleanly."""
        src = """
fn pick(a: u64, b: u64) -> u64
    requires a < 1000
    requires b < 1000
    returns a + b
    trace depends on a, b
{
    return a + b
}

fn cycle_buf_and_select(p: n bytes, b: u64, n: u64) -> u64
    requires n >= 4
    requires b < 500
    returns b + p[0] + (if n < 10 then 1 else 2)
    trace depends on p, n, b
{
    let x: u64 := pick(b, p[0])
    let y: u64 := pick(x, select(n < 10, 1, 2))
    return y
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src, "cycle_buf_and_select", arch)
            self.assertEqual(res["verdict"], "shown", arch)

    @unittest.skipUnless(HAVE_BINS, "requires built verifiers")
    def test_02_inline_param_shadowing_and_by_value_mutation(self):
        """Inline fn local shadowing a param uses the local; mutating a by-value param never leaks to caller."""
        src = """
inline fn shadow_inc(x: u64) -> u64 {
    let x := x + 1
    return x
}

inline fn mut_byval(x: u64) -> u64 {
    x += 5
    return x
}

fn test_inl(a: u64) -> u64
    requires a < 100
    returns (a + 1) + (a + 5) + a
    trace depends on a
{
    let r1: u64 := shadow_inc(a)
    let r2: u64 := mut_byval(a)
    return r1 + r2 + a
}
"""
        res = _pack(src, "test_inl", "x86_64")
        self.assertEqual(res["verdict"], "shown")

    @unittest.skipUnless(HAVE_BINS, "requires built verifiers")
    def test_03_inline_early_return_inside_block_skips_outer_continuation(self):
        """Early `return` inside a `BlockStmt` inside `inline fn` MUST skip statements after the block."""
        src = """
inline fn blk_ret(x: u64) -> u64 {
    {
        if x == 0 {
            return 10
        }
    }
    return 20
}

fn test_blk_ret(x: u64) -> u64
    requires x < 10
    returns if x == 0 then 10 else 20
    trace depends on x
{
    return blk_ret(x)
}
"""
        res = _pack(src, "test_blk_ret", "x86_64")
        self.assertEqual(res["verdict"], "shown")

    def test_04_tail_call_with_local_buf_never_frees_frame_first(self):
        """`return helper(local_buf, 16)` MUST NOT emit epilogue + `jmp` (which frees `local_buf` first)."""
        body = """\
buf tmp[16] align 8
tmp.u64(0) := 7
return helper(tmp, 16)
"""
        res = ode_hl.lower_hl_block(
            "caller", "x: u64", body.splitlines(), 1, "x86_64",
            fn_names={"helper", "caller"},
        )
        asm = "\n".join(res["lines"])
        self.assertIn("call helper", asm)
        self.assertNotIn("jmp helper", asm)

    @unittest.skipUnless(HAVE_BINS, "requires built verifiers")
    def test_05_stepped_for_loop_and_break_exit_facts(self):
        """Strided `for i in 0..10 step 4` verifies (`i <= 13`), and `break` omits false `i == n` exit fact."""
        src_step = """
fn sum_step4(n: u64) -> u64
    requires n == 10
    returns 12
    trace depends on n
{
    var acc: u64 := 0
    for i in 0..n step 4
        maintains acc == i
    {
        acc := acc + 4
    }
    return acc
}
"""
        for arch in ("x86_64", "arm64"):
            res = _pack(src_step, "sum_step4", arch)
            self.assertEqual(res["verdict"], "shown", arch)

        # Also check lowered `place` of a loop with `break` + subsequent `join`: must NOT carry `i == n`!
        body_brk = """\
var found: u64 := 0
for i in 0..n
    maintains found <= 1
    writes out[.. i] = zero_seq(n)
{
    if a[i] == 1 {
        found := 1
        break
    }
    out[i] := 0
}
join maintains found <= 1
return found
"""
        low = ode_hl.lower_hl_block(
            "f_brk", "out: n bytes, a: n bytes, n: u64", body_brk.splitlines(), 1, "x86_64",
            writable_bufs={"out"},
        )
        asm = "\n".join(low["lines"])
        self.assertNotIn("== n", asm)

    def test_06_const_if_and_select_folded_eliminating_dead_arm(self):
        """Constant `if` and `select` fold away the dead arm cleanly during `_fold_const_lets`."""
        body = """\
let MODE := 1
var r: u64 := 0
if MODE == 1 {
    r := select(MODE == 1, 42, 99)
} else {
    r := rev32_16(r)
}
return r
"""
        res = ode_hl.lower_hl_block("f_const", "x: u64", body.splitlines(), 1, "x86_64")
        asm = "\n".join(res["lines"])
        self.assertIn("42", asm)
        self.assertNotIn("99", asm)
        self.assertNotIn("cmp", asm)

    def test_07_mutated_param_not_given_false_returns_below(self):
        """Reassigning a `u8` param (`x := x + 1000`) MUST NOT infer false `returns ... below 256`."""
        body = [
            "if x > 0 {",
            "    x := x + 1000",
            "}",
            "return x",
        ]
        ub = ode_unified._infer_fn_ret_below(body, 1, "x: u8", "returns x", {})
        self.assertNotEqual(ub, 256)

    def test_08_regex_dollar_alpha_rename_and_dot_field_preserved(self):
        """`_fold_const_lets` must not corrupt `x$1` -> `5$1`; `_subst_spec_vars` must not corrupt `hdr.len`."""
        stmts = [
            hl_ast.LetStmt("x", "u64", hl_ast.Num(5, 1), False, 1),
            hl_ast.JoinStmt(["x$1 == 7", "x == 5"], 2),
        ]
        folded, _ = hl_ast._fold_const_lets(stmts, arch="x86_64")
        self.assertEqual(folded[0].facts, ["x$1 == 7", "5 == 5"])

        body = """\
let len: u64 := a + 1
join maintains hdr.len <= len
return len
"""
        low = ode_hl.lower_hl_block("f_dot", "a: u64", body.splitlines(), 1, "x86_64")
        asm = "\n".join(low["lines"])
        self.assertIn("hdr.len <=", asm)
        self.assertNotIn("hdr.r", asm)

    def test_09_call_crossing_colored_before_non_crossing_and_r11_retry(self):
        """Call-crossing scalars color before non-crossing locals on x86_64; r11 scratch exhaustion retries."""
        # Non-leaf private helper with 6 non-crossing temps declared BEFORE a call-crossing live var.
        body = """\
let t0: u64 := a + 1
let t1: u64 := a + 2
let t2: u64 := a + 3
let t3: u64 := a + 4
let t4: u64 := a + 5
let t5: u64 := a + 6
let keep: u64 := t0 + t1 + t2 + t3 + t4 + t5
let c: u64 := callee(a)
return keep + c
"""
        res = ode_hl.lower_hl_block(
            "priv_h", "a: u64", body.splitlines(), 1, "x86_64",
            fn_names={"callee", "priv_h"},
            allow_private_args=True,
        )
        self.assertEqual(res["spills"], 0)

        # Force `_temp_reg` exhaustion when `r11` is allocated to a variable -> retry with r11 reserved!
        # 12 simultaneously live variables (so r11 is taken when x86_can_use_r11=True) + a 3-scratch expression
        # (`p[a + b]` inside `select` / `a * 3`) would exhaust `{r10, rax}` unless retried or estimated.
        body_r11 = """\
let v0: u64 := a + 1
let v1: u64 := a + 2
let v2: u64 := a + 3
let v3: u64 := a + 4
let v4: u64 := a + 5
let v5: u64 := a + 6
let v6: u64 := a + 7
let v7: u64 := a + 8
let v8: u64 := a + 9
let v9: u64 := a + 10
let v10: u64 := a + 11
let z: u64 := (v0 + v1) * 5 + (v2 + v3) * 7
return z + v4 + v5 + v6 + v7 + v8 + v9 + v10
"""
        res_r11 = ode_hl.lower_hl_block("f_r11", "a: u64", body_r11.splitlines(), 1, "x86_64")
        self.assertEqual(res_r11["spills"], 0)

    def test_10_x86_vector_live_across_call_refused_loudly(self):
        """A `u32x4` register variable live across a call on x86_64 MUST be refused instead of clobbered."""
        body = """\
let v: u32x4 := inp.u32x4(0)
let k: u64 := callee(n)
out.u32x4(0) := v
return k
"""
        with self.assertRaises(hl_ast.HLErr) as ctx:
            ode_hl.lower_hl_block(
                "vec_call", "out: 16 bytes, inp: 16 bytes, n: u64", body.splitlines(), 1, "x86_64",
                fn_names={"callee", "vec_call"}, writable_bufs={"out"},
            )
        self.assertIn("stack(x86_64)", str(ctx.exception))

    def test_11_audit_rejects_wx_text_and_cli_catches_hlerr_and_min_survives_gaveup(self):
        """`audit_binary` rejects writable `.text`; `_cli` catches `HLErr`; minimization survives `GaveUp`."""
        # 1. `_cli` catches HLErr cleanly with exit code 2 (no traceback)
        with mock.patch.object(ode_tool, "main", side_effect=hl_ast.HLErr("synthetic hl error")):
            rc = ode_tool._cli()
            self.assertEqual(rc, 2)

        # 2. `audit_binary` rejects ELF with writable executable `.text` (SHF_WRITE | SHF_ALLOC | SHF_EXECINSTR)
        if HAVE_BINS:
            src = """
fn id1(x: u64) -> u64
    requires x < 10
    returns x
    trace depends on x
{
    return x
}
"""
            with tempfile.TemporaryDirectory() as td:
                p = os.path.join(td, "id1.ode")
                obj = os.path.join(td, "id1.o")
                pf = os.path.join(td, "id1.proof")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                res = ode_audit.pack_verified(p, out_obj=obj, out_proof=pf, fn_name="id1", target="x86_64", c_abi=True)
                self.assertEqual(res["verdict"], "shown")
                # Flip SHF_WRITE (0x1) on `.text` section header's `sh_flags` in a copy
                with open(obj, "rb") as rf:
                    raw = bytearray(rf.read())
                elf = ode_audit.parse_elf64(bytes(raw))
                shoff = struct.unpack_from("<Q", raw, 40)[0]
                shentsize = struct.unpack_from("<H", raw, 58)[0]
                text_idx = elf["by_name"][".text"][0]["idx"]
                flags_off = shoff + text_idx * shentsize + 8
                old_flags = struct.unpack_from("<Q", raw, flags_off)[0]
                struct.pack_into("<Q", raw, flags_off, old_flags | ode_audit.SHF_WRITE)
                wx_obj = os.path.join(td, "id1_wx.o")
                with open(wx_obj, "wb") as f:
                    f.write(raw)
                rep = ode_audit.audit_binary(wx_obj, proof_path=pf, verifier="odeverify")
                self.assertEqual(rep["verdict"], "refused")
                self.assertTrue(any("writable" in e.lower() for e in rep["errors"]), rep["errors"])

                # 2b. `audit_binary` rejects exotic ELF symbol bindings outside LOCAL/GLOBAL/WEAK (e.g. STB_GNU_UNIQUE=10)
                with open(obj, "rb") as rf:
                    raw_b = bytearray(rf.read())
                symtab_sec = [s for s in elf["sections"] if s["type"] == ode_audit.SHT_SYMTAB][0]
                exp_sym = [s for s in elf["symbols"] if s["bind"] == ode_audit.STB_GLOBAL][0]
                st_info_off = symtab_sec["offset"] + exp_sym["index"] * 24 + 4
                raw_b[st_info_off] = (10 << 4) | (raw_b[st_info_off] & 0x0F)
                ex_obj = os.path.join(td, "id1_exotic_bind.o")
                with open(ex_obj, "wb") as f:
                    f.write(raw_b)
                rep_b = ode_audit.audit_binary(ex_obj, proof_path=pf, verifier="odeverify")
                self.assertEqual(rep_b["verdict"], "refused")
                self.assertTrue(any("binding" in e.lower() for e in rep_b["errors"]), rep_b["errors"])

        # 3. `prove._minimize_proof` keeps the already-found valid proof when `ask()` raises `GaveUp`
        class _FakeProver:
            def ask(self, _pf):
                raise prove.GaveUp("budget exhausted during minimization")
            def finished(self, _s):
                return True

        kept = prove._minimize_proof(_FakeProver(), ["t open 0", "t live"])
        self.assertEqual(kept, ["t open 0", "t live"])

    def test_12_audit_rejects_bad_plt32_addend_and_sht_rel(self):
        """`audit_binary` refuses R_X86_64_PLT32 addend != -4 (entry hijack) and SHT_REL targeting `.text`."""
        if not HAVE_BINS:
            return
        src = """
fn helper(x: u64) -> u64
    requires x < 100
    returns x + 1
    trace depends on nothing
{
    return x + 1
}

fn caller(x: u64) -> u64
    requires x < 100
    returns x + 2
    trace depends on nothing
{
    let y: u64 := helper(x)
    return y + 1
}
"""
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "call2.ode")
            obj = os.path.join(td, "call2.o")
            pf = os.path.join(td, "call2.proof")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            res = ode_audit.pack_verified(p, out_obj=obj, out_proof=pf, fn_name="caller", target="x86_64", c_abi=True)
            self.assertEqual(res["verdict"], "shown")
            with open(obj, "rb") as rf:
                orig = rf.read()
            elf = ode_audit.parse_elf64(orig)
            text_idx = elf["by_name"][".text"][0]["idx"]
            rela_sec = [s for s in elf["sections"] if s["type"] == ode_audit.SHT_RELA and s["info"] == text_idx][0]

            # Attack A: mutate R_X86_64_PLT32 r_addend from -4 to +12 (would jump into helper+16 at link time!)
            raw_a = bytearray(orig)
            r_off, r_info, r_addend = struct.unpack_from("<QQq", raw_a, rela_sec["offset"])
            self.assertEqual(r_addend, -4)
            struct.pack_into("<q", raw_a, rela_sec["offset"] + 16, 12)
            bad_add = os.path.join(td, "bad_addend.o")
            with open(bad_add, "wb") as f:
                f.write(raw_a)
            rep_a = ode_audit.audit_binary(bad_add, proof_path=pf, verifier="odeverify")
            self.assertEqual(rep_a["verdict"], "refused")
            self.assertTrue(any("addend" in e.lower() for e in rep_a["errors"]), rep_a["errors"])

            # Attack B: flip `.rela.text` sh_type from SHT_RELA (4) to SHT_REL (9)
            raw_b = bytearray(orig)
            shoff = struct.unpack_from("<Q", raw_b, 40)[0]
            shentsize = struct.unpack_from("<H", raw_b, 58)[0]
            sh_type_off = shoff + rela_sec["idx"] * shentsize + 4
            struct.pack_into("<I", raw_b, sh_type_off, ode_audit.SHT_REL)
            bad_rel = os.path.join(td, "bad_rel.o")
            with open(bad_rel, "wb") as f:
                f.write(raw_b)
            rep_b = ode_audit.audit_binary(bad_rel, proof_path=pf, verifier="odeverify")
            self.assertEqual(rep_b["verdict"], "refused")
            self.assertTrue(any("sht_rel" in e.lower() for e in rep_b["errors"]), rep_b["errors"])

            # Attack C: tail-jump (`return helper(x)`) R_X86_64_PLT32 addend != -4 MUST be refused!
            tail_src = """
fn helper(x: u64) -> u64
    requires x < 100
    returns x + 1
    trace depends on nothing
{
    return x + 1
}

fn tail_caller(x: u64) -> u64
    requires x < 100
    returns x + 1
    trace depends on nothing
{
    return helper(x)
}
"""
            tp = os.path.join(td, "tail2.ode")
            tobj = os.path.join(td, "tail2.o")
            tpf = os.path.join(td, "tail2.proof")
            with open(tp, "w", encoding="utf-8") as f:
                f.write(tail_src)
            tres = ode_audit.pack_verified(tp, out_obj=tobj, out_proof=tpf, fn_name="tail_caller", target="x86_64", c_abi=True)
            self.assertEqual(tres["verdict"], "shown")
            with open(tobj, "rb") as rf:
                torig = rf.read()
            telf = ode_audit.parse_elf64(torig)
            t_tidx = telf["by_name"][".text"][0]["idx"]
            t_rela = [s for s in telf["sections"] if s["type"] == ode_audit.SHT_RELA and s["info"] == t_tidx][0]
            raw_c = bytearray(torig)
            struct.pack_into("<q", raw_c, t_rela["offset"] + 16, 8)
            bad_tail = os.path.join(td, "bad_tail.o")
            with open(bad_tail, "wb") as f:
                f.write(raw_c)
            rep_c = ode_audit.audit_binary(bad_tail, proof_path=tpf, verifier="odeverify")
            self.assertEqual(rep_c["verdict"], "refused")
            self.assertTrue(any("addend" in e.lower() for e in rep_c["errors"]), rep_c["errors"])

            # Attack D: extra relocation targeting byte 0 of `helper` while keeping `caller`'s real call relocation!
            raw_d = bytearray(orig)
            _dro, dri, _dra = struct.unpack_from("<QQq", raw_d, rela_sec["offset"])
            extra_rel = struct.pack("<QQq", 0, dri, -4)
            new_off = len(raw_d)
            raw_d.extend(raw_d[rela_sec["offset"]:rela_sec["offset"] + rela_sec["size"]] + extra_rel)
            shoff_d = struct.unpack_from("<Q", raw_d, 40)[0]
            struct.pack_into("<QQ", raw_d, shoff_d + rela_sec["idx"] * 64 + 24, new_off, rela_sec["size"] + 24)
            bad_mid = os.path.join(td, "bad_mid.o")
            with open(bad_mid, "wb") as f:
                f.write(raw_d)
            rep_d = ode_audit.audit_binary(bad_mid, proof_path=pf, verifier="odeverify")
            self.assertEqual(rep_d["verdict"], "refused")
            self.assertTrue(any("extra relocation" in e.lower() for e in rep_d["errors"]), rep_d["errors"])


if __name__ == "__main__":
    unittest.main()
