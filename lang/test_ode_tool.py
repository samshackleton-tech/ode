#!/usr/bin/env python3
"""Offline tests for lang/ode_tool.py `advise` and `compare` on both x86-64 and AArch64.
Runs under CPython and PyPy without Lean. End-to-end `check` tests live in proof-core/test_ode_tool.py."""
import os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
TOOL = os.path.join(HERE, "ode_tool.py")
MIX_ODE = os.path.join(ROOT, "proof-core", "examples", "arm64", "mix.ode")
MIX_SPEC = os.path.join(ROOT, "proof-core", "examples", "arm64", "mix.spec")
ADLER_ODE = os.path.join(ROOT, "kcheck", "programs", "adler32", "adler32.ode")
ADLER_SPEC = os.path.join(ROOT, "kcheck", "programs", "adler32", "adler32.spec")


def _run_tool(args):
    return subprocess.run([sys.executable, TOOL] + args, capture_output=True, text=True)


class OfflineTests(unittest.TestCase):
    def test_advise_arm64_aligned_vs_misaligned_budget(self):
        r_ok = _run_tool(["advise", MIX_ODE, "--fn", "mix16_6", "--spec", MIX_SPEC,
                          "--arch", "ampere1", "--trace", "--max-line-splits", "0"])
        self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)
        self.assertIn("0 line split(s)", r_ok.stdout)

        r_bad = _run_tool(["advise", MIX_ODE, "--fn", "mix16_6", "--spec", MIX_SPEC,
                           "--arch", "ampere1", "--trace", "--align", "7", "--max-line-splits", "0"])
        self.assertEqual(r_bad.returncode, 2, r_bad.stdout + r_bad.stderr)
        self.assertIn("4 line split(s)", r_bad.stdout)
        self.assertIn("FAIL:", r_bad.stdout)

    def test_advise_x86_adler32_loop_alignment(self):
        r = _run_tool(["advise", ADLER_ODE, "--spec", ADLER_SPEC, "--arch", "zen5", "--trace"])
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("aligning loop top saves 1 i-cache line(s)", r.stdout)
        self.assertIn("returned=True", r.stdout)

    def test_compare_two_variants_offline(self):
        src_a = """target arm64
fn f as "f_sym" {
  sub sp, sp, 16
  str x0, [sp, 0]
  ldr x1, [sp, 0]
  add sp, sp, 16
  ret
}
"""
        src_b = """target arm64
fn f as "f_sym" {
  sub sp, sp, 16
  str x0, [sp, 0]
  str x1, [sp, 8]
  add x2, sp, 0
  ld1 {v0.4s}, [x2]
  add sp, sp, 16
  ret
}
"""
        with tempfile.TemporaryDirectory() as d:
            pa, pb = os.path.join(d, "a.ode"), os.path.join(d, "b.ode")
            with open(pa, "w") as f: f.write(src_a)
            with open(pb, "w") as f: f.write(src_b)
            r = _run_tool(["compare", pa, pb, "--arch", "apple_m", "--trace"])
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("partial STLF stalls", r.stdout)
            self.assertIn("+1", r.stdout)

    def test_refute_clean_and_planted_bugs_both_targets(self):
        vdir = os.path.join(ROOT, "proof-core", "examples", "verifier")
        zero_ode, zero_spec = os.path.join(vdir, "zero_x86.ode"), os.path.join(vdir, "zero_x86.spec")
        tag_ode, tag_spec = os.path.join(vdir, "tag_arm64.ode"), os.path.join(vdir, "tag_arm64.spec")

        # Clean functions: none refuted
        for ode_p, spec_p in ((MIX_ODE, MIX_SPEC), (tag_ode, tag_spec), (zero_ode, zero_spec), (ADLER_ODE, ADLER_SPEC)):
            r = _run_tool(["refute", ode_p, spec_p])
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("none found", r.stdout)

        with tempfile.TemporaryDirectory() as d:
            # 1. AArch64 wrong math (drop rev32) -> FALSE with differing output word
            with open(MIX_ODE) as f: m = f.read()
            p1 = os.path.join(d, "bad_math.ode")
            with open(p1, "w") as f: f.write(m.replace("  rev32 d.8h, d.8h\n", ""))
            r1 = _run_tool(["refute", p1, MIX_SPEC])
            self.assertEqual(r1.returncode, 1)
            self.assertIn("FALSE on probe", r1.stdout)
            self.assertIn("output `out[0]` disagrees", r1.stdout)

            # 2. AArch64 wrong callee-saved restore -> FALSE naming x19
            p2 = os.path.join(d, "bad_x19.ode")
            with open(p2, "w") as f: f.write(m.replace("x19 := saved_out[0]", "x19 := saved_a[0]"))
            r2 = _run_tool(["refute", p2, MIX_SPEC])
            self.assertEqual(r2.returncode, 1)
            self.assertIn("callee-saved register x19 changed", r2.stdout)

            # 3. x86-64 off-by-one step (add idx, 2) -> FALSE counterexample with expected 0 vs actual 1
            with open(zero_ode) as f: z = f.read()
            p3 = os.path.join(d, "bad_step.ode")
            with open(p3, "w") as f: f.write(z.replace("add idx, 1", "add idx, 2"))
            r3 = _run_tool(["refute", p3, zero_spec])
            self.assertEqual(r3.returncode, 1)
            self.assertIn("FALSE on probe", r3.stdout)
            self.assertIn("expected: 0", r3.stdout)
            self.assertIn("actual:   1", r3.stdout)

            # 4. Read-only input modified on AArch64 (even when `out` is right!) -> FALSE naming read-only input `a`
            with open(tag_ode) as f: tg = f.read()
            p4 = os.path.join(d, "bad_ro.ode")
            with open(p4, "w") as f: f.write(tg.replace("st1 {va.4s}, [out]", "st1 {va.4s}, [out]\n  st1 {va.4s}, [ap]", 1))
            r4 = _run_tool(["refute", p4, tag_spec, "--fn", "xor64"])
            self.assertEqual(r4.returncode, 1)
            self.assertIn("read-only input `a` modified", r4.stdout)

    def test_table_driven_compile_hints_and_empty_source(self):
        import ode_tool
        h_x86 = ode_tool._compile_error_hint("s.ode: line 3: `cmp edx, 0`: instruction not in x86.tab")
        self.assertIsNotNone(h_x86)
        self.assertIn("cmp D64, I", h_x86)
        h_arm = ode_tool._compile_error_hint("s.ode: line 4: `ldr x6, [x1, x3]`: not an instance of a row in arm64.tab")
        self.assertIsNotNone(h_arm)
        self.assertIn("ldr D64, [B64, N]", h_arm)
        with tempfile.TemporaryDirectory() as d:
            empty = os.path.join(d, "empty.ode")
            with open(empty, "w") as f: f.write("// no fn\n")
            resp = ode_tool.handle_request({"cmd": "check", "source": empty, "spec": MIX_SPEC})
            self.assertFalse(resp["ok"])
            self.assertIn("no `fn` definitions", resp["error"])
            self.assertIn("hint:", resp.get("hint", ""))

    def test_zero_boilerplate_place_and_suite_v5_diagnostics(self):
        """Zero-boilerplate `place { ... }` auto-binds `reg` aliases & 64-bit GPRs without shadowing contract
        params, accepts comma-separated `keep`, and `need below`/`stack` diagnostics give concrete guidance."""
        import ode_tool
        src = """
def sum_from(a, i, acc) {
    if i >= len(a) then acc
    else sum_from(a, i + 1, acc + a[i])
}
def total(a) { sum_from(a, 0, 0) }

fn sum_clean(a: n bytes, n: number)
    requires n <= 1000
    returns total(a)
    trace depends on n
    stack 0
{
    for x86_64 {
        reg n = rsi, idx = rcx, acc = rax
        idx := 0
        acc := 0
        place {
            keep rdi, n
            fact 0 <= idx
            fact idx <= n
            fact 0 <= acc
            fact acc <= idx * 255
            fact total(a) == sum_from(a, idx, acc)
            decreases n - idx
        }
    @loop:
        cmp idx, n
        jae @done
        mov rdx, rdi
        add rdx, idx
        movzx r8d, byte ptr [rdx]
        add acc, r8
        add idx, 1
        jmp @loop
    @done:
        ret
    }
    for arm64 {
        x2 := 0
        x3 := 0
        place {
            keep x0, x1
            fact 0 <= x2
            fact x2 <= n
            fact 0 <= x3
            fact x3 <= x2 * 255
            fact total(a) == sum_from(a, x2, x3)
            decreases n - x2
        }
    @loop:
        cmp x2, x1
        b.hs @done
        add x4, x0, x2
        ldrb w5, [x4, 0]
        add x3, x3, x5
        add x2, x2, 1
        b @loop
    @done:
        mov x0, x3
        ret
    }
}
"""
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "sum_clean.ode")
            with open(p, "w", encoding="utf-8") as f:
                f.write(src)
            for tgt in ("x86_64", "arm64"):
                res = ode_tool.run_check(p, target=tgt)
                self.assertEqual(res["verdict"], "shown", res.get("diagnostic"))

            # `need below` diagnostic names the matching spec condition and hints at branch + join-point `place`
            bad = os.path.join(d, "bad_below.ode")
            with open(bad, "w", encoding="utf-8") as f:
                f.write("""
def r0(x) { if x >= 128 then 17 else 0 }
fn f(a: n bytes, n: number)
    requires n == 1
    returns r0(a[0])
    trace depends on a, n
    stack 0
{
    for x86_64 {
        movzx eax, byte ptr [rdi]
        shr rax, 7
        ret
    }
}
""")
            res_b = ode_tool.run_check(bad, target="x86_64")
            self.assertNotEqual(res_b["verdict"], "shown")
            self.assertIn("counterexample (f, FALSE on probe", res_b["diagnostic"])
            self.assertIn("expected: 17", res_b["diagnostic"])
            self.assertIn("actual:   1", res_b["diagnostic"])
            h_below = ode_tool._diagnostic_hint(
                "need below\nf 0 1\ng -128 1",
                target="x86_64", info={"frame": None}, contract=None, row=None,
            )
            self.assertIsNotNone(h_below)
            self.assertIn("join-point", h_below)

            # `stack 0` calling helper gives concrete stack-slot hint even when frame is None
            h_st = ode_tool._diagnostic_hint(
                "refused: a call needs more stack than this function's contract allows",
                target="x86_64", info={"frame": None}, contract=None, row=None,
            )
            self.assertIsNotNone(h_st)
            self.assertIn("local frame is 0 B", h_st)
            self.assertIn("tail-call", h_st)

            # Duplicate `stack` compile error hint
            h_dup = ode_tool._compile_error_hint("ode: line 12: a contract says `stack` once")
            self.assertIsNotNone(h_dup)
            self.assertIn("declare `stack N` in only one place", h_dup)

            # Deep recursive unfolding limit (`need spec` + `o 14`) hints at mid-loop join-point `place`
            h_spec = ode_tool._diagnostic_hint(
                "need spec\nc 19\no 14\nh 0",
                target="x86_64", info={"frame": None}, contract=None, row=None,
            )
            self.assertIsNotNone(h_spec)
            self.assertIn("mid-loop join point", h_spec)
            self.assertIn("without `decreases`", h_spec)

            # `bytes`-writing callee passed a local stack `buf` explains alignment/multiple-of-8 & `bytes_of`
            h_callb = ode_tool._diagnostic_hint(
                "refused: a called function is given to write what is not whole words of a run this function may read and write, each of them known",
                target="x86_64", info={"frame": None}, contract=None, row=None,
            )
            self.assertIsNotNone(h_callb)
            self.assertIn("bytes_of", h_callb)
            self.assertIn("local stack `buf`", h_callb)

            # Read-only `bytes` refusal explains fixed-size `N bytes` local `buf` rule (disjoint & byte-ensuring)
            h_readb = ode_tool._diagnostic_hint(
                "refused: a called function is given a run of bytes that is no part of a run of bytes this function was given",
                target="x86_64", info={"frame": None}, contract=None, row=None,
            )
            self.assertIsNotNone(h_readb)
            self.assertIn("fixed-size `N bytes`", h_readb)
            self.assertIn("disjoint", h_readb)

            # Secondary fast-fail `need ...` on imported `m\d+__` module fns is filtered,
            # while user-file failures and hard `refused:` entries are preserved.
            only_imp = ode_tool.format_also_proof_failures(
                [{"fn_sym": "m3__mul_limb_fn", "pc": 16, "reason": "need spec\nc 4", "info": None, "contract": None}],
                target="arm64",
            )
            self.assertEqual(only_imp, "")
            mixed = ode_tool.format_also_proof_failures(
                [
                    {"fn_sym": "m3__mul_limb_fn", "pc": 16, "reason": "need spec\nc 4", "info": None, "contract": None},
                    {"fn_sym": "user_helper", "pc": 24, "reason": "need entail\ng 0 1", "info": None, "contract": None},
                    {"fn_sym": "m3__bad_hard", "pc": 32, "reason": "refused: bad stack", "info": None, "contract": None},
                ],
                target="arm64",
            )
            self.assertNotIn("mul_limb_fn", mixed)
            self.assertIn("user_helper", mixed)
            self.assertIn("bad_hard", mixed)

    def test_multiline_bitwise_contract_header(self):
        """Multiline bitwise (`&`, `|`, `^`) contract expressions must parse without false clause errors."""
        import ode_unified
        src = (
            "fn mask_or(x: u64, y: u64) -> u64\n"
            "  returns (x\n"
            "    & 255)\n"
            "    | (y\n"
            "    ^ 0)\n"
            "{\n"
            "  var a: u64 := x & 255\n"
            "  var b: u64 := y ^ 0\n"
            "  return a | b\n"
            "}\n"
        )
        mod = ode_unified.parse_unified(src, src="bit.ode")
        self.assertEqual([f["name"] for f in mod["fns"]], ["mask_or"])

    def test_c11_step8_diagnostics(self):
        """Crucible 11 Step 8 diagnostic improvements: return-bound hint, lt-or-ge hint, stack var hint, inline param hint, missing-contract hint."""
        import hl_alloc, hl_inline, ode_tool, ode_unified
        h_below = ode_tool._returns_below_mismatch_hint(
            {"asm": "ret"},
            {"ret_below": 258},
            {"kind": "entail", "goals": ["x0 <= 257"]},
            {},
        )
        self.assertIsNotNone(h_below)
        self.assertIn("tighten the bound", h_below)
        self.assertIn("never a fixed entry contract", h_below)

        h_ltge = ode_tool._diagnostic_hint(
            "refused: lt or ge is expected",
            target="arm64", info={"frame": None}, contract=None, row=None,
        )
        self.assertIsNotNone(h_ltge)
        self.assertIn("proof-item mismatch", h_ltge)
        self.assertNotIn("while last < 1", h_ltge)

        with self.assertRaises(hl_inline.HLErr) as c_in:
            hl_inline.parse_hl_inline_params("add_w", "a: u64, w", 10, "<t>")
        self.assertIn("w: u64", str(c_in.exception))

        src_no_c = "fn bare(x: u64) -> u64 {\n  return x\n}\n"
        with self.assertRaises(ode_unified.UnifiedErr) as c_nc:
            ode_unified.parse_unified(src_no_c, src="<t>")
        self.assertIn("inferred", str(c_nc.exception))

    def test_c12_step78_hl_detection_and_diagnostics(self):
        import hl_ast, ode_tool, ode_unified
        # Multiline `join maintains` line starting with `b == ...` must stay High-Level Ode (never raw arm64 `b`)
        hl_lines = [
            "buf p[16] align 16",
            "let a := 1",
            "let b := 2",
            "join maintains a == 1,",
            "               b == 2",
            "return a",
        ]
        self.assertTrue(hl_ast.is_hl_body(hl_lines))
        # `bl = bl - len` must NOT be treated as an AArch64 `bl` instruction
        self.assertIsNone(hl_ast.instruction_word("bl = bl - len"))
        # Bare `=` on `var` initializer or assignment gives targeted `:=` diagnostic
        src_var = "fn f(x: u64) -> u64\n  returns x\n  trace depends on x\n{\n  var q: u64 = x\n  return q\n}\n"
        with self.assertRaises(ode_unified.UnifiedErr) as c_var:
            ode_unified.target_source_view(ode_unified.parse_unified(src_var, src="<v>", c_abi_fn="f"), "x86_64", "<v>")
        self.assertIn("use `:=` to initialize `var q`", str(c_var.exception))
        src_asg = "fn f(x: u64) -> u64\n  returns x\n  trace depends on x\n{\n  var bl: u64 := x\n  bl = bl + 1\n  return bl\n}\n"
        with self.assertRaises(ode_unified.UnifiedErr) as c_asg:
            ode_unified.target_source_view(ode_unified.parse_unified(src_asg, src="<a>", c_abi_fn="f"), "x86_64", "<a>")
        self.assertIn("use `:=` to assign `bl`", str(c_asg.exception))
        # Malformed `writes` missing `[` gives full `writes out[.. i] = f(args)` form
        src_wr = "def z() { [0 for i in 0..4] }\nfn f(out: 4 bytes)\n  ensures out = z()\n{\n  for i in 0..4\n    writes out\n  {\n    out[i] := 0\n  }\n}\n"
        with self.assertRaises(ode_unified.UnifiedErr) as c_wr:
            ode_unified.target_source_view(ode_unified.parse_unified(src_wr, src="<w>", c_abi_fn="f"), "x86_64", "<w>")
        self.assertIn("writes out[.. i] = f(args)", str(c_wr.exception))
        # `_unwritten_list_hint` without any preceding loop must NOT prescribe moving a loop
        h_noloop = ode_tool._unwritten_list_hint(
            {"hl_meta": {"loops": []}},
            {"leaves": [{"name": "out"}]},
            {"line": 10},
            is_hl=True,
        )
        self.assertIn("explicit stores", h_noloop)
        self.assertNotIn("Let the loop that writes", h_noloop)
        h_loop = ode_tool._unwritten_list_hint(
            {"hl_meta": {"loops": [{"line": 3, "end_line": 7, "writes": False}]}},
            {"leaves": [{"name": "out"}]},
            {"line": 10},
            is_hl=True,
        )
        self.assertIn("tail byte stores", h_loop)
        self.assertIn("writes out[j ..]", h_loop)

    def test_c13_step78_diagnostics_and_parser_fixes(self):
        import ode_hl, ode_tool, ode_unified
        # 1. `kind` works as a runtime/spec parameter & variable name while top-level `kind NAME: cv` still works
        src_kind = (
            "def f_list(kind) { [kind % 256 for i in 0..4] }\n"
            "fn write_k(out: 4 bytes, kind: u64)\n"
            "  requires kind < 256\n"
            "  ensures out = f_list(kind)\n"
            "{\n"
            "  for i in 0..4\n"
            "    writes out[.. i] = f_list(kind)\n"
            "  {\n"
            "    out[i] := kind\n"
            "  }\n"
            "}\n"
        )
        p_kind = ode_unified.parse_unified(src_kind, src="<kind>")
        ode_unified.target_source_view(p_kind, "x86_64", "<kind>")
        # 2. Misplaced `writes` keyword in parameter list rejected at signature line
        src_bad_param = (
            "def z() { [0 for i in 0..8] }\n"
            "fn bad_p(writes r: 8 bytes)\n"
            "  ensures r = z()\n"
            "{\n"
            "  return\n"
            "}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_bp:
            ode_unified.parse_unified(src_bad_param, src="<bp>")
        self.assertIn("cannot start with `writes`", str(c_bp.exception))
        self.assertIn("line 2", str(c_bp.exception))
        # 3. Variable-length writable byte output rejected at fn signature with source line
        src_dyn_out = (
            "def z(n) { [0 for i in 0..4] }\n"
            "fn clear_bytes(dst: n bytes, n: number)\n"
            "  ensures dst = z(n)\n"
            "{\n"
            "  return\n"
            "}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_do:
            ode_unified.parse_unified(src_dyn_out, src="<do>")
        self.assertIn("fixed literal byte count", str(c_do.exception))
        self.assertIn("line 2", str(c_do.exception))
        # 4. Phase-aware `a byte of the run is not known written` hints
        h_wide = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run out, offset 0, phase ensures-return)",
            target="arm64",
            info={"hl_meta": {"loops": []}, "line_map": [{"hl_src": "out.u64(0) := v"}]},
            contract={"leaves": [{"name": "out"}]},
            row={"line": 10, "hl_src": "out.u64(0) := v"},
        )
        self.assertIn("cover offset 0", h_wide)
        self.assertIn("in-out", h_wide)
        self.assertNotIn("off-by-one loop strides", h_wide)
        h_empty = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run out, offset 0, phase ensures-return)",
            target="x86_64",
            info={"hl_meta": {"loops": []}, "line_map": [{"hl_src": "return"}]},
            contract={"leaves": [{"name": "out"}]},
            row={"line": 5, "hl_src": "return"},
        )
        self.assertIn("no store or byte-ensuring call", h_empty)
        h_loop_cl = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run dst, offset 0, phase ensures-return)",
            target="x86_64",
            info={"hl_meta": {"loops": [{"line": 3, "end_line": 6, "writes": []}]}, "line_map": [{"hl_src": "dst[0] := 1"}]},
            contract={"leaves": [{"name": "dst"}]},
            row={"line": 8, "hl_src": "dst[2] := 0"},
        )
        self.assertIn("read-only loops preserve prior output writes", h_loop_cl)
        self.assertNotIn("runtime loops clear earlier individual byte writes", h_loop_cl)
        # 5. `_matching_spec_comparisons(..., goal_vars=...)` suppresses other constant-only hits
        spec_txt = "def header_sz(fcs_sz) {\n  if fcs_sz == 8 then 10 else 2\n}\ndef check_sn(sn) {\n  if sn < 8 then 0 else 1\n}\n"
        hits = ode_tool._matching_spec_comparisons(spec_txt, [[-8, 1]], goal_vars=["sn"])
        self.assertTrue(any("sn < 8" in h for h in hits), hits)
        self.assertFalse(any("fcs_sz == 8" in h for h in hits), hits)
        # 5b. Contextual `kind` declaration stops cleanly on same-line `kind A: cv kind B: cv`
        import sys as _sys
        if os.path.join(ROOT, "kcheck") not in _sys.path:
            _sys.path.insert(0, os.path.join(ROOT, "kcheck"))
        import ode as _ode
        sp_same = _ode.Spec("kind A: cv kind B: cv\n")
        self.assertEqual(sp_same.kinds.get("A"), "cv")
        self.assertEqual(sp_same.kinds.get("B"), "cv")
        # 6. Implicit epilogue `ret` without loops emits function-exit site note
        notes = ode_tool._obligation_site_notes(
            "need same", "arm64",
            {"hl_meta": {"loops": []}},
            {"asm": "ret", "hl_src": "out[31] := 0", "line": 46},
            {"kind": "same", "goals": ["v0 >= v1"]},
        )
        self.assertTrue(any("function exit" in n for n in notes), notes)
        # 7. `spec_fact_form` names exact offending `maintains` clause
        h_sf = ode_tool._diagnostic_hint(
            "refused: a use of a definition can only be said to be equal to a number",
            target="arm64",
            info={"hl_meta": {"loops": [{"line": 30, "maintains": ["i <= 256", "i >= spec.zhl_sym_off(i)"]}]}},
            contract=None,
            row={"line": 30},
        )
        self.assertIn("i >= spec.zhl_sym_off(i)", h_sf)
        # 8. `a list is expected` on inline comprehension gives named-def repair
        h_list = ode_tool._diagnostic_hint(
            "refused: a list is expected",
            target="x86_64",
            info={"hl_meta": {"loops": []}},
            contract={"leaves": [{"name": "dst", "expr": ("each", ("num", 0), "i", ("num", 0), ("num", 32))}]},
            row={"line": 20},
        )
        self.assertIn("named list-producing specification `def`", h_list)
        # 9. Allocator never suggests invalid `var result of ...` for `__call_` temporaries, and trial wording is honest
        src_nest = (
            "def f(a) { a }\n"
            "fn g(x: u64) -> u64\n  returns f(x)\n  trace depends on x\n{\n  return x\n}\n"
            "fn h(a: u64, b: u64, c: u64, d: u64, e: u64, p: u64, q: u64, r: u64) -> u64\n"
            "  returns a\n  trace depends on a, b, c, d, e, p, q, r\n{\n  return a\n}\n"
            "fn caller(a: u64) -> u64\n"
            "  returns f(a)\n"
            "  requires a < 10\n"
            "  trace depends on a\n"
            "{\n"
            "  return h(g(a), g(a + 1), g(a + 2), g(a + 3), g(a + 4), g(a + 5), g(a + 6), g(a + 7))\n"
            "}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_al:
            ode_unified.target_source_view(ode_unified.parse_unified(src_nest, src="<al>", c_abi_fn="g"), "x86_64", "<al>")
        al_msg = str(c_al.exception)
        self.assertNotIn("var result of g(", al_msg)
        self.assertNotIn("make room for it", al_msg)
        self.assertIn("trial:", al_msg)

    def test_crucible14_step78_consts_and_diagnostics(self):
        import ode_tool, ode_unified
        # 1. File-level scalar `const` folds via kcheck/ode.py (with shadowing; >u64, bignum chain, nat underflow, Python `**` skipped)
        src_const = (
            "const SH = 4\n"
            "const MASK = 16 - 1\n"
            "const HUGE = 18446744073709551616 + 7\n"
            "def f(x) { (x / 16) + (x % 16) }\n"
            "fn use_c(x: u64) -> u64\n"
            "  returns f(x)\n"
            "  trace depends on x\n"
            "{\n"
            "  return (x >> SH) + (x & MASK)\n"
            "}\n"
            "fn shadow_param(SH: u64) -> u64\n"
            "  returns SH\n"
            "  trace depends on SH\n"
            "{\n"
            "  return SH\n"
            "}\n"
            "fn shadow_local(x: u64) -> u64\n"
            "  returns x\n"
            "  trace depends on x\n"
            "{\n"
            "  var MASK: u64 := x\n"
            "  return MASK\n"
            "}\n"
        )
        p_c = ode_unified.parse_unified(src_const, src="<const>")
        ode_unified.extract_spec(p_c, target_key="x86_64", src="<const>")
        for arch in ("x86_64", "arm64"):
            _, _, _, fns_v = ode_unified.target_source_view(p_c, arch, "<const>")
            self.assertEqual(len(fns_v), 3)
        # Bignum chain (`C0=2, C1=C0*C0, ... C34`) and intermediate-overflow (`(2^64-1)*2/4`) stay bounded
        bignum_defs = ["const C0 = 2"] + [f"const C{i} = C{i-1} * C{i-1}" for i in range(1, 35)]
        bc = ode_unified._extract_scalar_consts(bignum_defs)
        self.assertEqual(bc.get("C5"), 1 << 32)
        self.assertNotIn("C6", bc)
        self.assertNotIn("C34", bc)
        ov = ode_unified._extract_scalar_consts(["const OVER = 18446744073709551615 * 2 / 4"])
        self.assertNotIn("OVER", ov)
        # Exact-nat underflow (`1 - 2 + 2`) and non-Ode Python syntax (`2 ** 3`) must not fold
        bad_c = ode_unified._extract_scalar_consts(["const BAD_SUB = 1 - 2 + 2", "const BAD_POW = 2 ** 3"])
        self.assertEqual(bad_c, {})
        # Non-constant and out-of-range shifts report exact expression and valid `0..63` range
        src_sh_var = (
            "fn bad_sh(x: u64, k: u64) -> u64\n  returns x\n  trace depends on x, k\n{\n  return x >> k\n}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_sh1:
            ode_unified.target_source_view(ode_unified.parse_unified(src_sh_var, src="<sh>"), "x86_64", "<sh>")
        self.assertIn("`k`", str(c_sh1.exception))
        self.assertIn("0..63", str(c_sh1.exception))
        src_sh_oor = (
            "fn bad_sh2(x: u64) -> u64\n  returns x\n  trace depends on x\n{\n  return x >> 64\n}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_sh2:
            ode_unified.target_source_view(ode_unified.parse_unified(src_sh_oor, src="<sh2>"), "x86_64", "<sh2>")
        self.assertIn("`64`", str(c_sh2.exception))
        self.assertIn("0..63", str(c_sh2.exception))

        # 2. Multi-word return type `-> 4 u64` captures full span & suggests caller output buffer
        src_mw = (
            "fn bad_mw(x: u64) -> 4 u64\n  returns x\n  trace depends on x\n{\n  return x\n}\n"
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_mw:
            ode_unified.parse_unified(src_mw, src="<mw>")
        self.assertIn("`4 u64`", str(c_mw.exception))
        self.assertIn("ensures out =", str(c_mw.exception))

        # 3. Generated spec parse errors clearly label generated spec line number & snippet
        import ode as kspec_ode
        with self.assertRaises(kspec_ode.Err) as c_gs:
            ode_unified._validate_generated_spec("const A = 1\ndef broken(x) { @ }\n", src="foo.ode")
        self.assertIn("generated spec line 2", str(c_gs.exception))
        self.assertIn("def broken(x)", str(c_gs.exception))

        # 4. `need compare` passes goal_vars so constant-only spec `if`s (`tag == 5`) do NOT pollute
        spec_cmp = (
            "def helper(tag, q) {\n"
            "  if tag == 5 then 0\n"
            "  else if q == 5 then 1\n"
            "  else 2\n"
            "}\n"
        )
        contract_cmp = {"args": [("tag", "u64"), ("q", "u64")], "returns": ("call", "helper", [("var", "tag"), ("var", "q")])}
        compiled_cmp = {
            "f": {
                "name": "f", "line_map": [{"pc": 0, "file": "<cmp>", "line": 10, "asm": "ret", "hl_src": "return r"}],
                "hl_meta": {"loops": []}, "regs": {}, "frame": 0, "src": "<cmp>",
            }
        }
        diag_cmp, _ = ode_tool.format_source_diagnostic(
            compiled_cmp, 0, "f",
            "need compare\ng -5 0 0 0 0 0 0 1\n",
            target="x86_64", contract=contract_cmp, spec_text=spec_cmp,
        )
        self.assertIn("cannot decide:", diag_cmp)
        self.assertIn("q == 5", diag_cmp)
        self.assertNotIn("tag == 5", diag_cmp)

        # 5. `ensures-return` maps verifier run `a0` -> source param `out` and suppresses scalar `returns` noise
        h_er = ode_tool._diagnostic_hint(
            "refused: a byte of the run is not known written (run a0, offset 0, phase ensures-return)",
            target="x86_64",
            info={"hl_meta": {"loops": [{"line": 12, "maintains": ["i <= 4"], "writes": []}]}, "line_map": [{"hl_src": "out[i] := 0"}]},
            contract={"args": [("out", "4 bytes"), ("src", "4 bytes")]},
            row={"line": 20, "asm": "ret", "hl_src": "return"},
        )
        self.assertIn("`out`", h_er)
        self.assertNotIn("`a0`", h_er)
        notes_er = ode_tool._obligation_site_notes(
            "refused: a byte of the run is not known written (run a0, offset 0, phase ensures-return)",
            "x86_64",
            {"hl_meta": {"loops": [{"line": 12, "end_line": 16, "maintains": ["i <= 4"], "writes": []}]}},
            {"line": 20, "asm": "ret", "hl_src": "return"},
            None,
        )
        self.assertFalse(any("missing progress relation" in n for n in notes_er), notes_er)

        # 6. `join maintains` fact-form quotes the exact offending `join` clause
        h_jm = ode_tool._diagnostic_hint(
            "refused: a use of a definition can only be said to be equal to a number",
            target="x86_64",
            info={"hl_meta": {"loops": []}},
            contract=None,
            row={"line": 42, "hl_src": "join maintains i <= 8, spec.zhl_w_valid(a, n) > 0"},
        )
        self.assertIn("spec.zhl_w_valid(a, n) > 0", h_jm)

    def test_crucible15_compiler_and_diagnostic_fixes(self):
        """Crucible 15 regressions: `_infer_fn_ret_below` inline `var` param mutation, unknown callee
        before ABI limit, inline formal names, fused `use`/`step`/bare `false`, scalar `-> u64`
        missing `returns`, operand-level spec comparison matching, and writes-only loop diagnostics."""
        import ode_tool, ode_unified
        # 1. `_infer_fn_ret_below` must NOT infer `below 2` when an `inline fn` `var` param mutates `p`
        src_inl_mut = """
def f_big(a) { a + 100 }
inline fn bump(var p: u64, x: u64) {
    p := p + x
}
fn acc_fn(a: u64) -> u64
    requires a <= 1000
    returns f_big(a)
{
    var p: u64 := 1
    for i in 0..4
        maintains p <= 1 + 1000 * i
    {
        bump(p, a)
    }
    return p
}
fn small_bit(x: u64) -> u64
    returns x % 2
{
    buf tmp[16] align 8
    tmp[0] := x & 1
    return x & 1
}
fn main_e(a: u64) -> u64
    requires a <= 1000
    returns f_big(a)
{
    return acc_fn(a)
}
"""
        parsed_mut = ode_unified.parse_unified(src_inl_mut, "<inl_mut>", target="arm64", c_abi_fn="main_e")
        acc_rec = parsed_mut["fns_by_name"]["acc_fn"]
        self.assertNotIn("below 2", acc_rec["clauses_text"])
        bit_rec = parsed_mut["fns_by_name"]["small_bit"]
        self.assertIn("below 2", bit_rec["clauses_text"])

        # 2. Unknown function reports `unknown function` + suggestion BEFORE ABI arg-count limit
        src_unk = """
fn field_mul(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, k: u64) -> u64
    returns a
{ return a }
fn caller(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, k: u64) -> u64
    returns a
{
    return _mul(a, b, c, d, e, f, g, h, k)
}
fn entry(a: u64) -> u64
    returns a
{
    return caller(a, a, a, a, a, a, a, a, a)
}
"""
        parsed_unk = ode_unified.parse_unified(src_unk, "<unk>", target="arm64", c_abi_fn="entry")
        err_unk = parsed_unk["fns_by_name"]["caller"]["impls"]["arm64"].get("hl_err", "")
        self.assertIn("unknown function `_mul`", err_unk)
        self.assertIn("field_mul", err_unk)
        self.assertNotIn("too many arguments", err_unk)

        # 3. Inline arity mismatch lists formal parameter names
        src_ia = """
inline fn quad(var x: u64, y: u64, z: u64) { x := y + z }
fn f(a: u64) -> u64
    returns a
{
    var r: u64 := a
    quad(r, a)
    return r
}
"""
        parsed_ia = ode_unified.parse_unified(src_ia, "<ia>", target="x86_64")
        err_ia = parsed_ia["fns_by_name"]["f"]["impls"]["x86_64"].get("hl_err", "")
        self.assertIn("var x, y, z", err_ia)

        # 4. Fused `usefoo =`, fused `step8`, bare `false`, and scalar `-> u64` missing `returns`
        with self.assertRaises(ode_unified.UnifiedErr) as c_uf:
            ode_unified.parse_unified('usexxh_lib = "a"\n', "<uf>")
        self.assertIn("missing space after `use`", str(c_uf.exception))

        parsed_st = ode_unified.parse_unified(
            "fn f(n: u64) -> u64\n  returns 0\n{\n  for i in 0..16 step8 { }\n  return 0\n}\n",
            "<st>", target="x86_64",
        )
        self.assertIn("step 8", parsed_st["fns_by_name"]["f"]["impls"]["x86_64"].get("hl_err", ""))

        parsed_bf = ode_unified.parse_unified(
            "fn f(n: u64) -> u64\n  returns 0\n{\n  if n > 0 && false { return 1 }\n  return 0\n}\n",
            "<bf>", target="x86_64",
        )
        self.assertIn("not bare `false`", parsed_bf["fns_by_name"]["f"]["impls"]["x86_64"].get("hl_err", ""))

        parsed_mr = ode_unified.parse_unified(
            "fn a(x: u64) -> u64\n  requires x <= 10\n{ return x }\n"
            "fn b(x: u64) -> u64\n  requires x <= 10\n{ return x }\n",
            "<mr>", target="x86_64",
        )
        with self.assertRaises(ode_unified.UnifiedErr) as c_mr:
            ode_unified.extract_spec(parsed_mr, target_key="x86_64", src="<mr>")
        self.assertIn("declares `-> u64` without a postcondition (add `returns <spec_expr>`)", str(c_mr.exception))
        self.assertIn("also, in fn `b`", str(c_mr.exception))

        # 5. `_matching_spec_comparisons` requires operand match (`nw <= 0` must NOT match `rem_k == 0`)
        spec_op = (
            "def zhl_kth_sym(src, nw, rem_k, s) {\n"
            "  if rem_k == 0 then s else zhl_kth_sym(src, nw, rem_k - 1, s + 1)\n"
            "}\n"
        )
        hits_no = ode_tool._matching_spec_comparisons(spec_op, [[0, -1]], contract=None, goal_vars=["nw"])
        self.assertEqual(hits_no, [])
        hits_yes = ode_tool._matching_spec_comparisons(spec_op, [[0, -1]], contract=None, goal_vars=["rem_k"])
        self.assertEqual(len(hits_yes), 1)
        self.assertIn("rem_k == 0", hits_yes[0])

        # 6. Writes-only loop with `need below` + inner loop reports `writes` clauses & nested-loop note
        notes_wo = ode_tool._obligation_site_notes(
            "need below\ng 0 -1\n",
            "x86_64",
            {
                "hl_meta": {
                    "loops": [
                        {"kind": "for", "line": 30, "end_line": 50, "maintains": [], "writes": ["dst[.. i] = ord(src)"]},
                        {"kind": "for", "line": 35, "end_line": 45, "maintains": ["s <= 256"], "writes": []},
                    ]
                }
            },
            {"line": 30, "asm": "cmp rbx, 256", "hl_src": "for i in 0..256"},
            {"kind": "below", "goals": ["r8(nw) <= 0"], "facts": []},
        )
        joined_wo = "\n".join(notes_wo)
        self.assertIn("writes dst[.. i] = ord(src)", joined_wo)
        self.assertIn("nested-loop note:", joined_wo)
        self.assertNotIn("a `maintains` fact is not established", joined_wo)

        # 7. `_returns_below_mismatch_hint` distinguishes inferred vs explicit `below N`
        h_inf = ode_tool._returns_below_mismatch_hint(
            {"line": 10, "asm": "ret"},
            {"ret_below": 2},
            {"kind": "entail", "goals": ["v0 <= 1"]},
            contracts=None,
            info={"hl_meta": {"inferred_ret_below": 2}},
        )
        self.assertIn("from inferred `returns ... below 2`", h_inf)

        # 8. Dual-target parse propagates `inferred_ret_below` to BOTH x86_64 and arm64 `hl_meta`
        parsed_both = ode_unified.parse_unified(src_inl_mut, "<inl_both>", c_abi_fn="main_e")
        sb_both = parsed_both["fns_by_name"]["small_bit"]
        for arch in ("x86_64", "arm64"):
            self.assertEqual(sb_both["impls"][arch]["hl_meta"].get("inferred_ret_below"), 2, arch)

        # 9. `_matching_spec_comparisons` rejects subexpression hits (`x + nw == 0`, `nw <= 0 + k`)
        spec_sub = (
            "def f_sub(x, nw, k) {\n"
            "  if x + nw == 0 then 1 else if nw <= 0 + k then 2 else 3\n"
            "}\n"
        )
        self.assertEqual(
            ode_tool._matching_spec_comparisons(spec_sub, [[0, -1]], contract=None, goal_vars=["nw"]),
            [],
        )

    def test_crucible16_step78_diagnostics_and_parser_fixes(self):
        import tempfile, ode_audit, ode_hl, ode_tool, ode_unified
        # 1. Bogus "input is always valid" loop-entry hint is REMOVED for `(i % 8) == 0` and `frame_valid(...) == 0`
        notes_lp = ode_tool._obligation_site_notes(
            "need below",
            "arm64",
            {
                "hl_meta": {
                    "loops": [
                        {"kind": "while", "line": 40, "end_line": 55,
                         "maintains": ["(i % 8) == 0", "spec.frame_valid(src, sn) == 0"], "writes": []},
                    ]
                }
            },
            {"line": 40, "asm": "cmp x0, #0", "hl_src": "while i < 8"},
            {"kind": "below", "goals": ["x2(sn) >= 8"], "facts": []},
        )
        j_lp = "\n".join(notes_lp)
        self.assertNotIn("input is always valid", j_lp)
        self.assertIn("check entry and back-edge of every clause below on all incoming paths", j_lp)

        # 2. Loop back-edge heading includes `writes` when present
        notes_be = ode_tool._obligation_site_notes(
            "need compare",
            "x86_64",
            {
                "hl_meta": {
                    "loops": [
                        {"kind": "for", "line": 12, "end_line": 20, "head_lbl": "@for_1",
                         "maintains": ["i <= 32"], "writes": ["out[.. i] = z()"]},
                    ]
                }
            },
            {"line": 20, "asm": "jmp @for_1", "hl_src": "}"},
            {"kind": "compare", "goals": [], "facts": []},
        )
        self.assertIn("preserve `maintains`/`writes`", "\n".join(notes_be))

        # 3. `ensures-return` later loop writing a DIFFERENT run points to the offending loop line
        h_later = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run out, offset 0, phase ensures-return)",
            target="arm64",
            info={
                "hl_meta": {
                    "loops": [
                        {"line": 10, "end_line": 16, "writes": ["out[.. i] = z()"]},
                        {"line": 24, "end_line": 30, "writes": ["other[.. i] = w()"]},
                    ]
                },
                "line_map": [{"hl_src": "out[i] := 0"}],
            },
            contract={"leaves": [{"name": "out"}, {"name": "other"}]},
            row={"line": 32, "hl_src": "return"},
        )
        self.assertIn("inspect loop at line 24", h_later)
        self.assertIn("replaces the active `out` output range", h_later)

        # 4. Vector symbolic-offset refusal does NOT tell byte-run author to declare a byte run
        h_vec = ode_tool._diagnostic_hint(
            "refused: sixteen bytes at a place of a run that is no number",
            target="arm64",
        )
        self.assertIn("constant byte offset", h_vec)
        self.assertIn("scalar `.u64`", h_vec)
        self.assertNotIn("declare a byte run", h_vec)

        # 5. Callee non-multiple-of-8 extent & spec product-of-two-unknowns hints
        h_cw = ode_tool._diagnostic_hint(
            "refused: a called function is given to write what is not whole words of a run this function may write",
            target="arm64",
        )
        self.assertIn("multiple of 8 bytes", h_cw)
        self.assertIn("pad both", h_cw)
        h_prod = ode_tool._diagnostic_hint(
            "refused: a product of two unknowns: not here yet",
            target="arm64",
        )
        self.assertIn("specification expression", h_prod)
        self.assertIn("piecewise specification", h_prod)

        # 6. Multi-module `use` preserves `ret_ty` so `fn foo(x: u64) -> u64` without `returns` gets scalar message
        with tempfile.TemporaryDirectory() as td:
            sp_p = os.path.join(td, "sp.ode")
            with open(sp_p, "w", encoding="utf-8") as f:
                f.write("def id(x) { x }\n")
            import ode_canon
            with open(sp_p, "rb") as f:
                sp_h = ode_canon.blake3_256(f.read()).hex()
            import base64
            sp_b32 = base64.b32encode(bytes.fromhex(sp_h)).decode("ascii").rstrip("=").lower()
            cand_p = os.path.join(td, "cand.ode")
            with open(cand_p, "w", encoding="utf-8") as f:
                f.write(
                    f'use sp = "{sp_b32}"\n'
                    "fn shl_var(x: u64) -> u64\n"
                    "  requires x <= 10\n"
                    "{\n"
                    "  return x\n"
                    "}\n"
                )
            with open(cand_p, "r", encoding="utf-8") as f:
                cand_txt = f.read()
            with self.assertRaises(ode_unified.UnifiedErr) as c_rt:
                parsed_m = ode_unified.parse_unified(cand_txt, src=cand_p, stores=[td], target="arm64")
                ode_unified.extract_spec(parsed_m, target_key="arm64", fn_name="shl_var", src=cand_p)
            self.assertIn("declares `-> u64` without a postcondition", str(c_rt.exception))

            # 7. `ode_audit.pack_verified` missing entry includes `(have: ...)`
            ok_p = os.path.join(td, "ok.ode")
            with open(ok_p, "w", encoding="utf-8") as f:
                f.write("fn my_helper(x: u64) -> u64\n  returns x\n{\n  return x\n}\n")
            with self.assertRaises(ValueError) as c_me:
                ode_audit.pack_verified(
                    ok_p,
                    out_obj=os.path.join(td, "o.o"), out_proof=os.path.join(td, "o.proof"),
                    fn_name="missing_fn", target="x86_64",
                )
            self.assertIn("(have: my_helper)", str(c_me.exception))

        # 8. `stack var x2: 40 bytes` suggests `buf x2[40]`
        src_buf_ty = "fn f(x: u64) -> u64\n  returns x\n{\n  stack var x2: 40 bytes\n  return x\n}\n"
        with self.assertRaises((ode_unified.UnifiedErr, ode_hl.HLErr)) as c_bt:
            p_bt = ode_unified.parse_unified(src_buf_ty, src="<bt>")
            ode_unified.target_source_view(p_bt, "arm64", "<bt>")
        self.assertIn("buf x2[40]", str(c_bt.exception))

        # 9. Code memory accessor `.u64(` inside `maintains` gets targeted hint
        src_acc = (
            "fn g(a: 8 bytes) -> u64\n"
            "  returns 0\n"
            "{\n"
            "  for i in 0..1\n"
            "    maintains a.u64(0) == 0\n"
            "  {\n"
            "    let t := a[0]\n"
            "  }\n"
            "  return 0\n"
            "}\n"
        )
        with self.assertRaises((ode_unified.UnifiedErr, ode_hl.HLErr)) as c_ac:
            p_ac = ode_unified.parse_unified(src_acc, src="<ac>")
            ode_unified.target_source_view(p_ac, "arm64", "<ac>")
        self.assertIn("code memory accessors, not specification syntax", str(c_ac.exception))

    def test_exact_obligation_phase_and_clause_diagnostics(self):
        import subprocess, tempfile, ode_tool
        # 1. `_parse_obligation_meta` extracts phase/kind/idx/pc/run/offset and strips the metadata line
        raw = "at +12\nneed entail\nobligation loop-back-edge maintains idx=2 pc=12\nin f\n"
        cleaned, ob = ode_tool._parse_obligation_meta(raw)
        self.assertNotIn("obligation ", cleaned)
        self.assertEqual(ob, {"phase": "loop-back-edge", "kind": "maintains", "idx": 2, "pc": 12})

        _, ob_sym = ode_tool._parse_obligation_meta(
            "need entail\nobligation loop-back-edge byte run=dst offset=symbolic pc=20\n"
        )
        self.assertEqual(ob_sym, {"phase": "loop-back-edge", "kind": "byte", "run": "dst", "offset": "symbolic", "pc": 20})

        info = {
            "line_map": [{"pc": 12, "line": 40}, {"pc": 20, "line": 60}, {"pc": 30, "line": 75}],
            "hl_meta": {
                "loops": [
                    {
                        "kind": "for", "line": 40, "end_line": 55,
                        "maintains": ["acc <= i * 10", "acc == f(i)"],
                        "writes": [], "decreases": "n - i",
                        "place_facts": [
                            ("for_bound", "0 <= i"),
                            ("for_bound", "i <= n"),
                            ("maintains", "acc <= i * 10"),
                            ("maintains", "acc == f(i)"),
                        ],
                    },
                    {
                        "kind": "for", "line": 44, "end_line": 50,
                        "maintains": [], "writes": [], "place_facts": [],
                    },
                    {
                        "kind": "for", "line": 60, "end_line": 68,
                        "maintains": [], "writes": ["dst[.. i] = vals(src)"],
                        "decreases": "n - i", "place_facts": [],
                    },
                ],
                "joins": [
                    {
                        "line": 75, "maintains": ["y <= 10"],
                        "place_facts": [("maintains", "y <= 10")],
                    }
                ],
            },
        }
        # 2. Exact loop-entry maintains clause
        n_ent = "\n".join(ode_tool._obligation_site_notes(
            "need entail", "x86_64", info, {"line": 40}, None,
            obligation={"phase": "loop-entry", "kind": "maintains", "idx": 3, "pc": 12},
        ))
        self.assertIn("loop entry (before iteration 0)", n_ent)
        self.assertIn("failed on `maintains` `acc == f(i)`", n_ent)
        self.assertNotIn("nested-loop note:", n_ent)

        # 3. Exact loop-back-edge maintains clause + nested-loop note
        n_be = "\n".join(ode_tool._obligation_site_notes(
            "need entail", "x86_64", info, {"line": 40}, None,
            obligation={"phase": "loop-back-edge", "kind": "maintains", "idx": 2, "pc": 12},
        ))
        self.assertIn("loop back-edge (after one iteration)", n_be)
        self.assertIn("failed on `maintains` `acc <= i * 10`", n_be)
        self.assertIn("nested-loop note:", n_be)

        # 4. Symbolic-offset writes check prints `symbolic offset` (never `offset 0`)
        n_wr = "\n".join(ode_tool._obligation_site_notes(
            "need entail", "arm64", info, {"line": 60}, None,
            obligation={"phase": "loop-back-edge", "kind": "byte", "run": "dst", "offset": "symbolic", "pc": 20},
        ))
        self.assertIn("(run `dst`, symbolic offset)", n_wr)
        self.assertNotIn("offset 0", n_wr)
        self.assertIn("writes dst[.. i] = vals(src)", n_wr)

        # 5. `lanes` on finishPlace is never mislabeled as `writes`
        n_ln = "\n".join(ode_tool._obligation_site_notes(
            "vector registers are not shown", "x86_64", info, {"line": 40}, None,
            obligation={"phase": "loop-back-edge", "kind": "lanes", "pc": 12},
        ))
        self.assertIn("vector-register check", n_ln)
        self.assertNotIn("`writes` check", n_ln)

        # 6. `join-merge` names exact join `maintains` clause
        n_jn = "\n".join(ode_tool._obligation_site_notes(
            "need entail", "x86_64", info, {"line": 75}, None,
            obligation={"phase": "join-merge", "kind": "maintains", "idx": 0, "pc": 30},
        ))
        self.assertIn("branch merge into `join` at line 75", n_jn)
        self.assertIn("failed on `maintains` `y <= 10`", n_jn)

        # 7. `ensures-return` maps `a0` -> parameter name and formats constant byte offset
        n_er = "\n".join(ode_tool._obligation_site_notes(
            "need entail", "arm64", info, {"line": 70}, None,
            contract={"args": [("dst", "32 bytes")]},
            obligation={"phase": "ensures-return", "kind": "byte", "run": "a0", "offset": "4"},
        ))
        self.assertIn("`ensures dst = ...` at function return (run `dst`, byte offset 4)", n_er)

        # 8. End-to-end live `odeprove --locate` check (runs on build hosts where `odeprove` is built)
        odeprove_bin = os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeprove")
        if os.path.isfile(odeprove_bin):
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", ODE_PROOF_CACHE="0")
            with tempfile.TemporaryDirectory() as td:
                # 8a. Entry failure on second `maintains` clause
                p_ent = os.path.join(td, "entry_fail.ode")
                with open(p_ent, "w", encoding="utf-8") as f:
                    f.write(
                        "fn f(n: u64) -> u64\n"
                        "  requires n <= 10\n"
                        "  returns n\n"
                        "  trace depends on n\n"
                        "{\n"
                        "  var a: u64 := 0\n"
                        "  var b: u64 := 5\n"
                        "  for i in 0..n\n"
                        "    maintains a == i\n"
                        "    maintains b == i\n"
                        "  {\n"
                        "    a += 1\n"
                        "    b += 1\n"
                        "  }\n"
                        "  return a\n"
                        "}\n"
                    )
                r_ent = subprocess.run(
                    [sys.executable, TOOL, "check", p_ent, "--target", "x86_64"],
                    capture_output=True, text=True, env=env,
                )
                out_ent = r_ent.stdout + r_ent.stderr
                self.assertNotEqual(r_ent.returncode, 0)
                self.assertIn("loop entry (before iteration 0)", out_ent)
                self.assertIn("failed on `maintains` `b == i`", out_ent)

                # 8b. Back-edge failure on second `maintains` clause
                p_be = os.path.join(td, "backedge_fail.ode")
                with open(p_be, "w", encoding="utf-8") as f:
                    f.write(
                        "fn g(n: u64) -> u64\n"
                        "  requires n <= 10\n"
                        "  returns n\n"
                        "  trace depends on n\n"
                        "{\n"
                        "  var a: u64 := 0\n"
                        "  var b: u64 := 0\n"
                        "  for i in 0..n\n"
                        "    maintains a == i\n"
                        "    maintains b == i\n"
                        "  {\n"
                        "    a += 1\n"
                        "    b += 2\n"
                        "  }\n"
                        "  return a\n"
                        "}\n"
                    )
                r_be = subprocess.run(
                    [sys.executable, TOOL, "check", p_be, "--target", "x86_64"],
                    capture_output=True, text=True, env=env,
                )
                out_be = r_be.stdout + r_be.stderr
                self.assertNotEqual(r_be.returncode, 0)
                self.assertIn("loop back-edge (after one iteration)", out_be)
                self.assertIn("failed on `maintains` `b == i`", out_be)

                # 8c. Back-edge `writes` failure on symbolic offset (never `offset 0`)
                p_wr = os.path.join(td, "writes_fail.ode")
                with open(p_wr, "w", encoding="utf-8") as f:
                    f.write(
                        "def fill_one() { [1 for i in 0..16] }\n"
                        "fn h(dst: 16 bytes)\n"
                        "  ensures dst = fill_one()\n"
                        "{\n"
                        "  for i in 0..16\n"
                        "    writes dst[.. i] = fill_one()\n"
                        "  {\n"
                        "    dst[i] := 2\n"
                        "  }\n"
                        "}\n"
                    )
                r_wr = subprocess.run(
                    [sys.executable, TOOL, "check", p_wr, "--target", "x86_64"],
                    capture_output=True, text=True, env=env,
                )
                out_wr = r_wr.stdout + r_wr.stderr
                self.assertNotEqual(r_wr.returncode, 0)
                self.assertIn("loop back-edge (after one iteration) `writes` check", out_wr)
                self.assertIn("(run `dst`, symbolic offset)", out_wr)
                self.assertNotIn("offset 0", out_wr)

                # 8d. Live `join-merge` failure where `join` is on line 8 and next instruction is on line 9
                p_jn = os.path.join(td, "join_fail.ode")
                with open(p_jn, "w", encoding="utf-8") as f:
                    f.write(
                        "fn j(x: u64) -> u64\n"
                        "  requires x <= 10\n"
                        "  returns 0\n"
                        "  trace depends on x\n"
                        "{\n"
                        "  var y: u64 := 0\n"
                        "  if x == 0 { y := 1 } else { y := 20 }\n"
                        "  join maintains y <= 10\n"
                        "  return 0\n"
                        "}\n"
                    )
                r_jn = subprocess.run(
                    [sys.executable, TOOL, "check", p_jn, "--target", "x86_64"],
                    capture_output=True, text=True, env=env,
                )
                out_jn = r_jn.stdout + r_jn.stderr
                self.assertNotEqual(r_jn.returncode, 0)
                self.assertIn("branch merge into `join` at line 8", out_jn)
                self.assertIn("failed on `maintains` `y <= 10`", out_jn)

        # 9. `join` mapped to following instruction line (`inst_line: 76` for `join` at line 75) still names line 75 + clause
        info_j = {
            "line_map": [{"pc": 30, "line": 76}],
            "hl_meta": {
                "loops": [],
                "joins": [{"line": 75, "inst_line": 76, "maintains": ["y <= 10"], "place_facts": [("maintains", "y <= 10")]}],
            },
        }
        n_jn2 = "\n".join(ode_tool._obligation_site_notes(
            "need entail", "x86_64", info_j, {"line": 76}, None,
            obligation={"phase": "join-merge", "kind": "maintains", "idx": 0, "pc": 30},
        ))
        self.assertIn("branch merge into `join` at line 75", n_jn2)
        self.assertIn("failed on `maintains` `y <= 10`", n_jn2)

        # 10. `ensures-return` missing-writes hint must NOT blame an earlier loop before `writes out[...]`,
        #     and MUST blame a later loop that writes only a different run (`other[...]`).
        h_early = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run out, offset 0, phase ensures-return)",
            contract={"leaves": [{"name": "out"}]},
            info={
                "hl_meta": {"loops": [
                    {"kind": "for", "line": 10, "writes": []},
                    {"kind": "for", "line": 24, "writes": ["out[.. i] = z()"]},
                ]},
                "line_map": [{"hl_src": "out[i] := 0"}],
            },
            target="x86_64",
        )
        self.assertNotIn("line 10", h_early)
        h_diff = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run out, offset 0, phase ensures-return)",
            contract={"leaves": [{"name": "out"}, {"name": "other"}]},
            info={
                "hl_meta": {"loops": [
                    {"kind": "for", "line": 10, "writes": ["out[.. i] = z()"]},
                    {"kind": "for", "line": 36, "writes": ["other[.. i] = w()"]},
                ]},
                "line_map": [{"hl_src": "out[i] := 0"}],
            },
            target="x86_64",
        )
        self.assertIn("inspect loop at line 36", h_diff)

    def test_crucible17_c280_diagnostics_and_refuter_fixes(self):
        """Commit 280 regressions from Crucible 17 post-mortem (Steps 4–9)."""
        import ode_hl
        import ode_tool
        import ode_unified
        import refute_conc

        # 1. Missing `:=` on `var` points at the declaration line, not the next token
        with self.assertRaises(ode_hl.HLErr) as cm_var:
            ode_hl.lower_hl_block(
                "f", "a: u64",
                ["var x: u64", "return a"],
                first_line=10, arch="x86_64", src="t.ode",
            )
        self.assertIn("line 10", str(cm_var.exception))
        self.assertIn("requires an initial value", str(cm_var.exception))

        # 2. Specification `if ... then ... else ...` in executable expr gives `if`/`select` guidance
        with self.assertRaises(ode_hl.HLErr) as cm_if:
            ode_hl.lower_hl_block(
                "f", "a: u64",
                ["let x := if a < 3 then 1 else 0", "return x"],
                first_line=20, arch="x86_64", src="t.ode",
            )
        self.assertIn("specification `if ... then ... else ...`", str(cm_if.exception))
        self.assertIn("select(", str(cm_if.exception))

        # 3. Calling a spec `def` with >8 args (arm64) or >6 args (x86_64) reports `specification def`
        src_def_call = (
            "def my_spec(a, b, c, d, e, f, g, h, i) { a + b + c + d + e + f + g + h + i }\n"
            "fn caller(a: u64) -> u64\n"
            "  requires a < 10\n"
            "  returns a\n"
            "{\n"
            "  let r := my_spec(a, 1, 2, 3, 4, 5, 6, 7, 8)\n"
            "  return r\n"
            "}\n"
        )
        p_dc = ode_unified.parse_unified(src_def_call, src="dc.ode")
        for arch_k in ("x86_64", "arm64"):
            err_dc = str(p_dc["fns"][0]["impls"][arch_k].get("hl_err") or "")
            self.assertIn("line 6", err_dc, arch_k)
            self.assertIn("specification `def`", err_dc, arch_k)
            self.assertNotIn("too many arguments", err_dc, arch_k)

        # 4. Sliced `writes out[.. n]` in fn header & unknown `alias.member` caught at source boundary
        src_sw = (
            "fn bad_w(out: 8 bytes)\n"
            "  writes out[.. 8] = zero()\n"
            "{ out[0] := 0 }\n"
        )
        p_sw = ode_unified.parse_unified(src_sw, src="sw.ode", resolve_uses=False)
        with self.assertRaises(ode_unified.UnifiedErr) as cm_sw:
            ode_unified.extract_spec(p_sw, target_key="x86_64", fn_name="bad_w", src="sw.ode")
        self.assertIn("whole buffer name (`writes out`)", str(cm_sw.exception))

        src_alias = (
            "fn bad_a(x: u64) -> u64\n"
            "  requires x < 10\n"
            "  returns spec.missing_def(x)\n"
            "{ return x }\n"
        )
        p_al = ode_unified.parse_unified(src_alias, src="al.ode", resolve_uses=False)
        with self.assertRaises(ode_unified.UnifiedErr) as cm_al:
            ode_unified.extract_spec(p_al, target_key="x86_64", fn_name="bad_a", src="al.ode")
        self.assertIn("unknown module alias `spec`", str(cm_al.exception))

        # 5. `_fmt_exports_hint` bounds >12 exports to 6 closest + remaining count
        big_exports = {f"fe_op_{i}" for i in range(25)} | {"fe_add_limb"}
        hint_exp = ode_unified._fmt_exports_hint("fe_add_lim", big_exports)
        self.assertIn("fe_add_limb", hint_exp)
        self.assertIn("(+20 more exports)", hint_exp)

        # 6. `refute_conc` skips cleanly (NOT `FALSE`) when selected fn calls/tail-calls an omitted callee
        progs_missing = {"payload": [(0, 4, "bl missing_helper"), (4, 8, "ret")]}
        self.assertEqual(refute_conc._missing_callees(progs_missing, "payload"), ["missing_helper"])
        spec_min = "contract payload(x: number) { stack 0 requires x < 10 returns x }"
        ref_res = refute_conc.refute_function(progs_missing, "payload", spec_min, "arm64")
        self.assertEqual(ref_res["status"], "skipped")
        self.assertIn("missing_helper", ref_res["reason"])

        # 7. `spec_fact_form` quotes exact `place_facts[idx]` (picking idx=1 over idx=0) and never falsely quotes `(nw + 1) / 2`
        h_sff = ode_tool._diagnostic_hint(
            "refused: a use of a definition can only be said to be equal to a number",
            target="x86_64",
            row={"line": 50},
            info={"hl_meta": {"loops": [{
                "line": 50,
                "maintains": ["spec.first(i) < 5", "spec.bad(i) < 10"],
                "place_facts": [("maintains", "spec.first(i) < 5"), ("maintains", "spec.bad(i) < 10")],
            }]}},
            obligation={"phase": "loop-entry", "kind": "fact", "idx": 1},
        )
        self.assertIn("spec.bad(i) < 10", h_sff)
        self.assertNotIn("spec.first(i) < 5", h_sff)

        h_sff_fb = ode_tool._diagnostic_hint(
            "refused: a use of a definition can only be said to be equal to a number",
            target="x86_64",
            row={"line": 50},
            info={"hl_meta": {"loops": [{
                "line": 50,
                "maintains": ["k <= (nw + 1) / 2"],
            }]}},
        )
        self.assertNotIn("(nw + 1) / 2", h_sff_fb)

        # 8. `a list is expected` detects scalar non-list `def` in `ensures` (and does not warn on forwarding `def`s)
        h_scalar = ode_tool._diagnostic_hint(
            "refused: a list is expected",
            target="x86_64",
            contract={"leaves": [{"name": "out", "expr": ("call", "scalar_out", [])}]},
            spec_text="def scalar_out(a) { a + 1 }\n",
        )
        self.assertIn("not a scalar expression", h_scalar)
        h_fwd = ode_tool._diagnostic_hint(
            "refused: a list is expected",
            target="x86_64",
            contract={"leaves": [{"name": "out", "expr": ("call", "wrap_out", [])}]},
            spec_text="def wrap_out(a) { inner_list(a) }\n",
        )
        self.assertNotIn("not a scalar expression", h_fwd)

        # 9. `ode_audit` search-budget note omits branch-split boilerplate when `n_splits < 6` and keeps it at `>= 6`
        import ode_audit
        low_info = {
            "f": {"line_map": [{"pc": 0, "file": "t.ode", "line": 1, "typed": "ret", "asm": "ret"}],
                  "regs": {}, "frame": None, "hl_meta": {"loops": []}},
        }
        with self.assertRaises(ode_audit.PackProofError) as cm_low:
            ode_audit._raise_pack_proof_error(
                RuntimeError("no proof of f found (search budget exceeded after 500 asks)"),
                None, None, {"f": "f"}, low_info, None, "x86_64",
            )
        self.assertNotIn("Many `select`s or branches", cm_low.exception.extra_note)
        self.assertIn("last open obligation above", cm_low.exception.extra_note)
        hi_lines = [{"pc": i * 4, "file": "t.ode", "line": i + 1, "typed": "cmovl rax, rbx", "asm": "cmovl rax, rbx"} for i in range(7)]
        hi_info = {"f": {"line_map": hi_lines, "regs": {}, "frame": None, "hl_meta": {"loops": []}}}
        with self.assertRaises(ode_audit.PackProofError) as cm_hi:
            ode_audit._raise_pack_proof_error(
                RuntimeError("no proof of f found (search budget exceeded after 500 asks)"),
                None, None, {"f": "f"}, hi_info, None, "x86_64",
            )
        self.assertIn("Many `select`s or branches", cm_hi.exception.extra_note)

    def test_crucible18_c288_compiler_and_diagnostic_fixes(self):
        """Commit 288 regressions from Crucible 18 postmortem (Steps 4–9)."""
        import re
        import hl_ast
        import hl_inline
        import ode_tool
        import ode_unified

        # 1. `ode_hl.py` loop-invariant `keep` keeps outer cursor even when `fact r == ...` is inherited
        src_keep = (
            "def f(s, k) { if k == 4 then 0 else f(s, k + 1) }\n"
            "def tbl(s) { [f(s, 0) for i in 0..8] }\n"
            "fn g(dst: 8 bytes, s: 4 bytes)\n"
            "  requires disjoint(dst, s, 1)\n"
            "  ensures dst = tbl(s)\n"
            "  trace depends on s\n"
            "{\n"
            "  var w: u64 := 0\n"
            "  for j in 0..8 step 2 maintains w <= 4, j == w * 2 writes dst[.. j] = tbl(s) {\n"
            "    for k in 0..4 maintains f(s, k) == f(s, 0) { }\n"
            "    dst[j] := 0\n"
            "    dst[j + 1] := 0\n"
            "    w += 1\n"
            "  }\n"
            "}\n"
        )
        for arch in ("x86_64", "arm64"):
            pu = ode_unified.parse_unified(src_keep, "t.ode", target=arch)
            impl = ode_unified._select_impl(pu["fns_by_name"]["g"], arch, "t.ode")
            asm_txt = "\n".join(impl["lines"])
            places = [m.group(0) for m in re.finditer(r"place \{[^}]+\}", asm_txt)]
            self.assertGreaterEqual(len(places), 2, places)
            inner_place = places[1]
            m_fact = re.search(r"fact (\w+) == (\w+) \* 2", inner_place)
            self.assertIsNotNone(m_fact, inner_place)
            m_keep = re.search(r"keep ([^\n;]+)", inner_place)
            self.assertIsNotNone(m_keep, inner_place)
            self.assertIn(m_fact.group(1), m_keep.group(1).split(), inner_place)

        # 2. `hl_ast.py` quotes offending token and suggests `if <ident>` for fused `ifx < 4 {`
        with self.assertRaises(Exception) as cm_if:
            pu_if = ode_unified.parse_unified(
                "fn f(x: u64) -> u64 returns x {\n  ifx < 4 { return 0 }\n  return x\n}\n",
                "t.ode",
                target="x86_64",
            )
            ode_unified._select_impl(pu_if["fns_by_name"]["f"], "x86_64", "t.ode")
        self.assertIn("`ifx`", str(cm_if.exception))
        self.assertIn("`if x ...`", str(cm_if.exception))

        # 3. `hl_inline.py` `var` param hint mentions binding expression to mutable local
        with self.assertRaises(Exception) as cm_var:
            src_v = (
                "inline fn bump(var x: u64) { x += 1 }\n"
                "fn f(a: u64) -> u64 returns a {\n"
                "  bump(a + 1)\n"
                "  return a\n"
                "}\n"
            )
            pu_v = ode_unified.parse_unified(src_v, "t.ode", target="x86_64")
            ode_unified._select_impl(pu_v["fns_by_name"]["f"], "x86_64", "t.ode")
        self.assertIn("mutable local", str(cm_var.exception))

        # 4. `_local_wrapper_def_hint` must NOT hijack an unrelated `need entail` bound (`sn >= 8`)
        h_unrel = ode_tool._diagnostic_hint(
            "refused: need entail",
            target="x86_64",
            info={"hl_meta": {"loops": []}, "line_map": [{"pc": 4, "asm": "call read_lane", "hl_src": "let lane := read_lane(a)"}]},
            contract={"returns": ("call", "main_spec", [])},
            contracts={"read_lane": {"returns": ("call", "local_lane", [])}},
            spec_text="def main_spec(sn) { if sn < 8 then 0 else 1 }\ndef local_lane(a) { a[0] }\n",
            row={"pc": 16, "hl_src": "if sn >= 8 {"},
            arith={"kind": "entail", "goals": ["sn >= 8"], "var_origins": ["sn: param sn"], "facts": []},
        )
        self.assertNotIn("read_lane", h_unrel)
        self.assertIn("how do I know this bound holds", h_unrel)

        # 5. Read-only loop after `writes dst[.. i]` must NOT trigger stale clearing warning
        h_ro = ode_tool._diagnostic_hint(
            "refused: a place: a byte of the run is not known written (run dst, offset 0, phase ensures-return)",
            target="x86_64",
            contract={"leaves": [{"name": "dst"}]},
            info={
                "hl_meta": {"loops": [
                    {"kind": "for", "line": 10, "writes": ["dst[.. i] = z()"]},
                    {"kind": "for", "line": 22, "writes": []},
                ]},
                "line_map": [{"hl_src": "dst[i] := 0"}],
            },
        )
        self.assertNotIn("inspect loop at line 22", h_ro)
        self.assertNotIn("loop without `writes` clearing earlier stores", h_ro)

        # 6. `where the written places begin` parses `prev`/`now` and mentions cursor equality
        h_prev = ode_tool._diagnostic_hint(
            "refused: a place: where the written places begin is not known by a number from where they began before (prev=r12, now=v7)",
            target="x86_64",
            info={"hl_meta": {"loops": []}},
        )
        self.assertIn("`r12`", h_prev)
        self.assertIn("`v7`", h_prev)
        self.assertIn("inner loop", h_prev)

        # 7. `a byte of what is no run of bytes` explains `f(...)[i]`
        h_norun = ode_tool._diagnostic_hint("refused: a byte of what is no run of bytes", target="arm64")
        self.assertIn("f(...)[i]", h_norun)

        # 8. `no rule for >>` notes `word` vs exact number distinction
        h_sh = ode_tool._diagnostic_hint("refused: no rule for >>", target="x86_64")
        self.assertIn("`word`", h_sh)
        self.assertIn("/ 2^k", h_sh)

        # 9. `need compare` against 0 when `a >= 0` already holds says "equal to 0 or above it" (not "below it")
        diag_cmp, _ = ode_tool.format_source_diagnostic(
            {}, 0, "f",
            "need compare\ng 0 -1\nf 0 1\nf 3 -1\n",
            target="x86_64",
        )
        self.assertIn("equal to 0 or above it", diag_cmp)
        self.assertNotIn("below it, or above it", diag_cmp)

        # 10. `_matching_spec_comparisons` matches multi-variable linear goals when `goal_vars` overlaps
        spec_mv = "def f(sn, off) {\n  if sn - off < 8 then 0 else 1\n}\n"
        hits_mv = ode_tool._matching_spec_comparisons(spec_mv, [[-8, 1, -1]], goal_vars=["sn", "off"])
        self.assertTrue(any("sn - off < 8" in h for h in hits_mv), hits_mv)


if __name__ == "__main__":
    unittest.main()
