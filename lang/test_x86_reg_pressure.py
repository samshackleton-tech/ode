#!/usr/bin/env python3
"""Tests for x86-64 register-pressure levers (3.1, 3.2, 3.3):
  3.1: `stack` / `stack(x86_64)` / `stack(arm64)` directly on `bytes` buffer parameters
       (1-to-1 reload, invisible to nameless `.ocl` contract ID, works across loops & `join`).
  3.2: Parameter-aware checked stack plans (`without_a_register`, `overflow_params`, and
       `ode_tool.with_declarations_on_the_stack` lookahead — eliminating `plan=False` gaps).
  3.3: Leaf private helpers on x86-64 allocate scratch/low caller-saved registers first
       (`r11`, `r10`, entry arg regs), preserving `r9, r8, rcx, rdx` for callers.
"""
import ctypes
import mmap
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for sub in ("lang", "core", "kcheck", "proof-core"):
    p = os.path.join(ROOT, sub)
    if p not in sys.path:
        sys.path.insert(0, p)

import ode_audit
import ode_hl
import ode_tool
import ode_unified


def _has_verifiers():
    v1 = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
    v2 = os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")
    return os.path.isfile(v1) and os.path.isfile(v2)


def _host_arch():
    sys_name = platform.system()
    m = platform.machine().lower()
    if sys_name == "Linux" and m in ("x86_64", "amd64"):
        return "x86_64"
    if sys_name == "Darwin" and m in ("arm64", "aarch64"):
        return "arm64"
    return None


def _run_native_x86_or_arm64(obj_path, sym_name, target, call_cb):
    """Link/load compiled `.o` on matching host silicon and invoke `call_cb(fn_ptr)`."""
    host = _host_arch()
    if host is None or target != host:
        return None
    if platform.system() == "Linux":
        with tempfile.TemporaryDirectory(prefix="ode_reg_nat_") as td:
            so = os.path.join(td, "mod.so")
            subprocess.run(["cc", "-shared", "-o", so, obj_path], check=True)
            lib = ctypes.CDLL(so)
            return call_cb(getattr(lib, sym_name))
    # macOS Apple Silicon MAP_JIT
    with open(obj_path, "rb") as f:
        parsed = ode_audit.parse_elf64(f.read())
    tbuf = bytearray(parsed["by_name"][".text"][0]["body"])
    sym_by_idx = {s["index"]: s for s in parsed["symbols"]}
    entry = next(s["value"] for s in parsed["symbols"] if s["name"] == sym_name)
    for sec in parsed["sections"]:
        if sec["name"] == ".rela.text":
            for off in range(0, len(sec["body"]), 24):
                r_off, r_info, r_add = struct.unpack_from("<QQq", sec["body"], off)
                rtype = r_info & 0xFFFFFFFF
                sidx = r_info >> 32
                if rtype in (282, 283):
                    tgt = sym_by_idx[sidx]["value"] + r_add
                    disp = (tgt - r_off) >> 2
                    w = struct.unpack_from("<I", tbuf, r_off)[0]
                    struct.pack_into("<I", tbuf, r_off, (w & 0xFC000000) | (disp & 0x03FFFFFF))
                else:
                    raise RuntimeError(f"unsupported relocation type {rtype} at offset {r_off}")
    ps = os.sysconf("SC_PAGESIZE")
    sz = ((len(tbuf) + ps - 1) // ps) * ps or ps
    libc = ctypes.CDLL("libSystem.B.dylib")
    libc.mmap.restype = ctypes.c_void_p
    libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_longlong]
    libc.munmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    libc.pthread_jit_write_protect_np.argtypes = [ctypes.c_int]
    libc.sys_icache_invalidate.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    mem = libc.mmap(None, sz, 7, 0x1000 | 0x0002 | 0x0800, -1, 0)
    assert mem and mem != ctypes.c_void_p(-1).value
    try:
        libc.pthread_jit_write_protect_np(0)
        ctypes.memmove(mem, bytes(tbuf), len(tbuf))
        libc.pthread_jit_write_protect_np(1)
        libc.sys_icache_invalidate(mem, len(tbuf))
        return call_cb(mem + entry)
    finally:
        libc.munmap(mem, sz)


class TestX86RegPressure(unittest.TestCase):
    @unittest.skipUnless(_has_verifiers(), "odeverify + ode-verify2 required")
    def test_01_stack_bytes_param_dual_verified_and_contract_invariant(self):
        """3.1: `stack(x86_64)` on `bytes` buffer params (reads, writes, dynamic idx, helper call, join)
        dual-verifies on both arches, keeps identical contract ID, and executes natively."""
        def make_src(with_stack):
            p_out = "stack(x86_64) out: 16 bytes" if with_stack else "out: 16 bytes"
            p_a = "stack(x86_64) a: n bytes" if with_stack else "a: n bytes"
            p_b = "stack(x86_64) b: n bytes" if with_stack else "b: n bytes"
            return f"""
def xor_mix(a, b) {{
    [(a[j] ^ b[j]) for j in 0..16]
}}

fn helper_xor(a: n bytes, b: n bytes, n: number, idx: u64) -> u64
    requires n >= 16, n <= 16, idx < 16
    returns a[idx] ^ b[idx]
    trace depends on n, idx
    stack 64
{{
    let x: u64 := a[idx]
    let y: u64 := b[idx]
    return x ^ y
}}

fn mix16({p_out}, {p_a}, {p_b}, n: number)
    requires disjoint(out, a, 1), disjoint(out, b, 1)
    requires n >= 16, n <= 16
    ensures out = xor_mix(a, b)
    trace depends on n
    stack 128
{{
    for k in 0..8
        writes out[.. 2 * k] = xor_mix(a, b)
    {{
        let v0: u64 := helper_xor(a, b, n, 2 * k)
        var v1: u64 := 0
        if k < 4 {{
            v1 := a[2 * k + 1] ^ b[2 * k + 1]
        }} else {{
            v1 := a[2 * k + 1] ^ b[2 * k + 1]
        }}
        join
            maintains v1 == (a[2 * k + 1] ^ b[2 * k + 1])
            maintains v1 <= 255
        out[2 * k] := v0
        out[2 * k + 1] := v1
    }}
}}
"""
        with tempfile.TemporaryDirectory(prefix="ode_s31_") as td:
            p_plain = os.path.join(td, "plain.ode")
            p_stack = os.path.join(td, "stack.ode")
            with open(p_plain, "w", encoding="utf-8") as f:
                f.write(make_src(False))
            with open(p_stack, "w", encoding="utf-8") as f:
                f.write(make_src(True))

            # Canonical contract ID MUST be identical regardless of `stack(x86_64)` on `bytes` params.
            cids = {}
            for label, path in (("plain", p_plain), ("stack", p_stack)):
                for tgt in ("x86_64", "arm64"):
                    out_o = os.path.join(td, f"{label}_{tgt}.o")
                    out_p = os.path.join(td, f"{label}_{tgt}.proof")
                    res = ode_audit.pack_verified(
                        path, None, out_o, out_p, fn_name="mix16", target=tgt, c_abi=True, verifier="both"
                    )
                    self.assertEqual(res["verdict"], "shown")
                    self.assertTrue(res["verifiers"]["odeverify"]["ok"])
                    self.assertTrue(res["verifiers"]["verify2"]["ok"])
                    cids[(label, tgt)] = res["contract_b32"]
                    if label == "stack" and tgt == _host_arch():
                        a_in = bytes((i * 17 + 3) & 0xFF for i in range(16))
                        b_in = bytes((i * 5 + 0xA1) & 0xFF for i in range(16))
                        want = bytes(x ^ y for x, y in zip(a_in, b_in))
                        self.assertEqual(len(set(want)), 16, "oracle must have 16 distinct lane values")
                        out_buf = (ctypes.c_uint8 * 16)()
                        a_buf = (ctypes.c_uint8 * 16)(*a_in)
                        b_buf = (ctypes.c_uint8 * 16)(*b_in)
                        def _call(fn_or_addr):
                            if callable(fn_or_addr):
                                fn_or_addr.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
                                fn_or_addr.restype = None
                                fn_or_addr(out_buf, a_buf, b_buf, 16)
                            else:
                                fty = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64)
                                fty(fn_or_addr)(out_buf, a_buf, b_buf, 16)
                            return bytes(out_buf)
                        got = _run_native_x86_or_arm64(out_o, f"ode_{res['contract_b32']}", tgt, _call)
                        self.assertEqual(got, want)
            self.assertEqual(len(set(cids.values())), 1, cids)

    @unittest.skipUnless(_has_verifiers(), "odeverify + ode-verify2 required")
    def test_02_stack_bytes_and_scalar_param_on_arm64(self):
        """3.1 cross-arch: `stack(arm64)` on both `bytes` buffer and scalar `n` used in loop clauses."""
        src = """
def sum_b(a, n) {
    if n == 0 then 0 else a[n - 1] + sum_b(a, n - 1)
}
fn sum_stk(stack(arm64) a: n bytes, stack(arm64) n: number) -> u64
    requires n <= 256
    returns sum_b(a, n)
    trace depends on n
    stack 64
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc <= 255 * i
        maintains acc == sum_b(a, i)
    {
        acc += a[i]
    }
    return acc
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_s31a_") as td:
            p = os.path.join(td, "sum_stk.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for tgt in ("arm64", "x86_64"):
                res = ode_audit.pack_verified(
                    p, None, os.path.join(td, f"{tgt}.o"), os.path.join(td, f"{tgt}.proof"),
                    fn_name="sum_stk", target=tgt, c_abi=True, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown")
                self.assertTrue(res["verifiers"]["verify2"]["ok"])

    @unittest.skipUnless(_has_verifiers(), "odeverify + ode-verify2 required")
    def test_03_param_only_pressure_emits_checked_plan_and_lookahead_applies(self):
        """3.2: Parameter-heavy function with zero movable locals emits a checked `stack(x86_64)`
        parameter plan (no `plan=False`), and `with_declarations_on_the_stack` patches it cleanly."""
        src = """
def step_v(a, b, c, d, e, f) {
    a + b + c + d + e + f
}
fn clobber_all(x: u64) -> u64
    requires x <= 1000
    returns x + 1
    stack 64
{
    for x86_64 {
        mov r8, rdi
        mov r9, rdi
        mov rcx, rdi
        mov rdx, rdi
        mov rsi, rdi
        lea rax, [rdi + 1]
        ret
    }
    for arm64 {
        add x0, x0, 1
        ret
    }
}
fn seven_live(out: 8 bytes, a: n bytes, b: n bytes, n: number, p4: u64, p5: u64) -> u64
    requires disjoint(out, a, 1), disjoint(out, b, 1)
    requires n >= 8, n <= 8, p4 <= 100, p5 <= 100
    returns a[0] + b[0] + p4 + p5 + 1
    trace depends on n
    stack 160
{
    for i in 0..8
        maintains i <= 8
    {
        out[i] := 0
    }
    let t: u64 := clobber_all(p4)
    return a[0] + b[0] + t + p5
}
"""
        # Part A: Overflow during parameter copying (7 call-live params in a private helper on x86_64)
        src_overflow = """
def fill_spec(p0, p1, n, p3, p4) {
    [(p0[j] + p1[j] + n + p3 + 1 + p4) % 256 for j in 0..4]
}
fn clobber_all(x: u64) -> u64
    requires x <= 1000
    returns x + 1
    stack 64
{
    for x86_64 {
        mov r8, rdi
        mov r9, rdi
        mov rcx, rdi
        mov rdx, rdi
        mov rsi, rdi
        lea rax, [rdi + 1]
        ret
    }
    for arm64 {
        add x0, x0, 1
        ret
    }
}
fn many_params(out: 4 bytes, p0: n bytes, p1: n bytes, n: number, p3: u64, p4: u64)
    requires disjoint(out, p0, 1), disjoint(out, p1, 1)
    requires n >= 4, n <= 4, p3 <= 100, p4 <= 100
    ensures out = fill_spec(p0, p1, n, p3, p4)
    trace depends on n
    stack 160
{
    for i in 0..4
        writes out[.. i] = fill_spec(p0, p1, n, p3, p4)
    {
        out[i] := (p0[i] + p1[i] + n + clobber_all(p3) + p4) & 255
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_s32_") as td:
            p = os.path.join(td, "many.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src_overflow)
            parsed = ode_unified.parse_unified(src_overflow, src=p, c_abi_fn="many_params")
            with self.assertRaises(Exception) as ctx:
                ode_unified.target_source_view(parsed, "x86_64", src=p)
            report = str(ctx.exception)
            self.assertIn("(checked by lowering it so):", report)
            self.assertIn("stack(x86_64)", report)
            patched = ode_tool.with_declarations_on_the_stack(src_overflow, report)
            self.assertIsNotNone(patched, f"with_declarations_on_the_stack returned None for:\n{report}")
            self.assertIn("stack(x86_64)", patched)
            p2 = os.path.join(td, "many_patched.ode")
            with open(p2, "w", encoding="utf-8") as f:
                f.write(patched)
            res = ode_audit.pack_verified(
                p2, None, os.path.join(td, "many.o"), os.path.join(td, "many.proof"),
                fn_name="many_params", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            self.assertTrue(res["verifiers"]["verify2"]["ok"])

    @unittest.skipUnless(_has_verifiers(), "odeverify + ode-verify2 required")
    def test_04_leaf_private_helper_preserves_high_caller_regs_on_x86_64(self):
        """3.3: Leaf private helper on x86-64 allocates scratch/low regs first, preserving
        `r9, r8, rcx, rdx` so a caller holds 8 scalars across the call with zero spills."""
        src = """
def mix2(a, b) {
    ((a ^ b) + (a & 255)) % 256
}
fn leaf_mix(a: u64, b: u64) -> u64
    requires a <= 255, b <= 255
    returns mix2(a, b)
    stack 32
{
    let t1: u64 := a ^ b
    let t2: u64 := a & 255
    let s: u64 := t1 + t2
    return s & 255
}
fn caller8(x0: u64, x1: u64, x2: u64, x3: u64, x4: u64, x5: u64) -> u64
    requires x0 <= 255, x1 <= 255, x2 <= 255, x3 <= 255, x4 <= 255, x5 <= 255
    returns mix2(x0, x1) + x0 + x1 + x2 + x3 + x4 + x5 + (x0 + x1) + (x2 + x3)
    stack 128
{
    let a: u64 := x0 + x1
    let b: u64 := x2 + x3
    let m: u64 := leaf_mix(x0, x1)
    return m + x0 + x1 + x2 + x3 + x4 + x5 + a + b
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_s33_") as td:
            p = os.path.join(td, "leaf8.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            parsed = ode_unified.parse_unified(src, src=p, c_abi_fn="caller8")
            # Leaf helper must preserve r9, r8, rcx, rdx for callers!
            leaf_fn = parsed["fns_by_name"]["leaf_mix"]
            leaf_calling = leaf_fn["impls"]["x86_64"]["hl_meta"]["auto_calling"]
            for reg in ("r9", "r8", "rcx", "rdx"):
                self.assertIn(reg, leaf_calling, f"leaf_mix should preserve {reg}: {leaf_calling}")
            # Caller holds 8 scalars across `leaf_mix` with ZERO stack-var slots and ZERO `[rsp` traffic!
            caller_impl = parsed["fns_by_name"]["caller8"]["impls"]["x86_64"]
            caller_meta = caller_impl["hl_meta"]
            self.assertEqual(caller_meta["stack_breakdown"]["stack_var_bytes"], 0)
            self.assertNotIn("[rsp", "\n".join(caller_impl["lines"]))
            res = ode_audit.pack_verified(
                p, None, os.path.join(td, "leaf8.o"), os.path.join(td, "leaf8.proof"),
                fn_name="caller8", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            self.assertTrue(res["verifiers"]["verify2"]["ok"])

    @unittest.skipUnless(_has_verifiers(), "odeverify + ode-verify2 required")
    def test_05_x86_precall_stack_alignment_two_stack_bytes_params(self):
        """Audit 16 #2: x86-64 SysV caller with 2 stacked `bytes` params (16B), 0 callee-saves,
        and a non-tail call MUST pad frame so `(push_bytes + frame_bytes) % 16 == 8` (rsp % 16 == 0 at `call`)."""
        src = """
fn aligned_callee(a: n bytes, b: n bytes, n: number) -> u64
    requires n >= 16, n <= 16
    returns a[0] ^ b[0]
    trace depends on n
    stack 64
{
    buf tmp[16] align 16
    tmp.u64(0) := a[0] ^ b[0]
    return tmp.u64(0)
}

fn align_caller(stack(x86_64) a: n bytes, stack(x86_64) b: n bytes, n: number) -> u64
    requires n >= 16, n <= 16
    returns (a[0] ^ b[0]) + 1
    trace depends on n
    stack 128
{
    let t: u64 := aligned_callee(a, b, n)
    return t + 1
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_align_") as td:
            p = os.path.join(td, "align.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            parsed = ode_unified.parse_unified(src, src=p, c_abi_fn="align_caller")
            meta = parsed["fns_by_name"]["align_caller"]["impls"]["x86_64"]["hl_meta"]
            push_bytes = meta["stack_breakdown"]["callee_saved_bytes"]
            frame_bytes = meta["frame_bytes"]
            self.assertEqual(
                (push_bytes + frame_bytes) % 16, 8,
                f"SysV pre-call alignment broken: push_bytes={push_bytes}, frame_bytes={frame_bytes}",
            )
            out_o = os.path.join(td, "align.o")
            res = ode_audit.pack_verified(
                p, None, out_o, os.path.join(td, "align.proof"),
                fn_name="align_caller", target="x86_64", c_abi=True, verifier="both",
            )
            self.assertEqual(res["verdict"], "shown")
            self.assertTrue(res["verifiers"]["verify2"]["ok"])
            if _host_arch() == "x86_64":
                a_buf = (ctypes.c_uint8 * 16)(*([0x5A] + [0] * 15))
                b_buf = (ctypes.c_uint8 * 16)(*([0x3C] + [0] * 15))
                def _call(fn):
                    fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
                    fn.restype = ctypes.c_uint64
                    return fn(a_buf, b_buf, 16)
                got = _run_native_x86_or_arm64(out_o, f"ode_{res['contract_b32']}", "x86_64", _call)
                self.assertEqual(got, (0x5A ^ 0x3C) + 1)

    def test_06_with_declarations_on_the_stack_unions_and_scopes_to_fn(self):
        """Audit 16 #5: `with_declarations_on_the_stack` unions other-arch `stack(arch)` qualifiers
        and strictly scopes parameter edits to the target function's `(...)` header (skipping comments)."""
        # (a) Union `stack(arm64)` + `stack(x86_64)` -> bare `stack`
        src_union = "fn f(stack(arm64) b1: 16 bytes, x: u64) -> u64\n{\n  return x\n}\n"
        rep_union = (
            "in fn `f`:\n"
            "  place these declarations on the stack (checked by lowering it so):\n"
            "    line 1: `stack(x86_64) b1: 16 bytes`\n"
        )
        out_union = ode_tool.with_declarations_on_the_stack(src_union, rep_union)
        self.assertIsNotNone(out_union)
        self.assertIn("fn f(stack b1: 16 bytes, x: u64)", out_union)

        # (b) Stale recipe for `p` on line 1 (`fn f(q: u64)`) must NOT mutate later `fn g(p: u64)`!
        src_two = (
            "fn f(q: u64) -> u64\n{\n  return q\n}\n"
            "fn g(p: u64) -> u64\n{\n  return p\n}\n"
        )
        rep_stale = (
            "in fn `f`:\n"
            "  place these declarations on the stack (checked by lowering it so):\n"
            "    line 1: `stack(x86_64) p: u64`\n"
        )
        self.assertIsNone(ode_tool.with_declarations_on_the_stack(src_two, rep_stale))

        # (c) Comment `// p: u64` inside signature is skipped; real param `p: u64` is patched
        src_cmt = (
            "fn f(\n"
            "  // p: u64 comment\n"
            "  p: u64\n"
            ") -> u64\n{\n  return p\n}\n"
        )
        out_cmt = ode_tool.with_declarations_on_the_stack(src_cmt, rep_stale)
        self.assertIsNotNone(out_cmt)
        self.assertIn("// p: u64 comment\n  stack(x86_64) p: u64", out_cmt)

        # (d) Stale `in fn f` recipe pointing directly at `fn g(p: u64)` or a preceding comment line -> None!
        src_wrong_fn = "fn g(p: u64) -> u64\n{\n  return p\n}\n"
        self.assertIsNone(ode_tool.with_declarations_on_the_stack(src_wrong_fn, rep_stale))
        src_cmt_before_g = "// header comment\nfn g(p: u64) -> u64\n{\n  return p\n}\n"
        self.assertIsNone(ode_tool.with_declarations_on_the_stack(src_cmt_before_g, rep_stale))

    def test_07_spilled_ptr_addr_legalization_and_bounds(self):
        """Audit 16 #6: x86-64 never folds out-of-disp32 `+ 2147483648` into `lea`, and arm64
        rejects spilled pointer stack slot offsets > 32760 instead of emitting unencodable `ldr`."""
        src_x86 = """
fn big_disp(stack(x86_64) p: n bytes, n: number, i: u64) -> u64
    requires n >= 2147483649, i == 0
    returns p[i + 2147483648]
    trace depends on n, i
    stack 64
{
    return p[i + 2147483648]
}
"""
        parsed_x = ode_unified.parse_unified(src_x86, src="big_disp.ode", c_abi_fn="big_disp")
        asm_x = "\n".join(parsed_x["fns_by_name"]["big_disp"]["impls"]["x86_64"]["lines"])
        self.assertNotIn("+ 2147483648]", asm_x, f"unencodable disp32 leaked into lea:\n{asm_x}")

        src_arm = """
fn huge_frame(stack(arm64) p: n bytes, n: number) -> u64
    requires n >= 16
    returns p[0]
    trace depends on n
    stack 40000
{
    buf scratch[32768] align 16
    scratch[0] := 1
    return p[0]
}
"""
        parsed_a = ode_unified.parse_unified(src_arm, src="huge_frame.ode", c_abi_fn="huge_frame")
        impl_a = parsed_a["fns_by_name"]["huge_frame"]["impls"]["arm64"]
        self.assertIsNotNone(impl_a.get("hl_err"), "expected HLErr for arm64 stack slot > 32760")
        self.assertIn("32760", impl_a["hl_err"])

    def test_08_compute_clobbered_regs_one_op_mul_div(self):
        """Audit 16 #7 + Audit 17: one-operand x86-64 `mul`/`div` (register or memory) clobbers
        `rax` and `rdx` (or `rax` alone for 8-bit operands), NOT its explicit source."""
        import hl_alloc
        self.assertEqual(hl_alloc._compute_clobbered_regs(["mul rsi"], "x86_64", [], {}), {"rax", "rdx"})
        self.assertEqual(hl_alloc._compute_clobbered_regs(["div rcx"], "x86_64", [], {}), {"rax", "rdx"})
        self.assertEqual(hl_alloc._compute_clobbered_regs(["div qword ptr [rsi]"], "x86_64", [], {}), {"rax", "rdx"})
        self.assertEqual(hl_alloc._compute_clobbered_regs(["mul bl"], "x86_64", [], {}), {"rax"})
        self.assertEqual(hl_alloc._compute_clobbered_regs(["imul r8, r9, 3"], "x86_64", [], {}), {"rax", "r8"})


if __name__ == "__main__":
    unittest.main()
