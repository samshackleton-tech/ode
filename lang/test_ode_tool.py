#!/usr/bin/env python3
"""Offline tests for lang/ode_tool.py `advise` and `compare` on both x86-64 and AArch64.
Runs under CPython and PyPy without Lean. End-to-end `check` tests live in proof-core/test_ode_tool.py."""
import os, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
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


if __name__ == "__main__":
    unittest.main()
