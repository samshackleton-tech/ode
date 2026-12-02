"""Causal tests for Commit 31 compiler and diagnostic improvements.

Tests cover:
1. Dynamic `pure_aliases` inside loops: calling two `inline fn`s with `returns`
   contracts in a `for` loop preserves the first result's spec fact even when the
   second result reuses the dead register of the first call's argument.
2. `_clobber_sensitive_vars`: vector `^` and 3-operand vector binary ops allow
   reusing dead operand registers (e.g. 14-live-XMM SHA-256 round with `r6 ^ r11`).
3. `_clobber_sensitive_vars`: `select(cond, then_e, else_e)` allows reusing a dead
   `else_e` register not read in `cond` or `then_e`.
4. Compile-time folding of pure integer literal ops (e.g. `4096 * 6 -> 24576`)
   avoids burning an x86-64 scratch register on constant expressions.
5. Loop diagnostics: show >4 `maintains` clauses, avoid falsely blaming only `r0`
   when multiple clauses share a bound constant, and explain loop-entry `spec(...) == 1`.
6. Local-wrapper-`def` hint (helper returning a local `def` not called by caller's
   contract spec) and `branch/select splits` note on `BOTH_SEARCHES` refusals.
"""

import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (ROOT, HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "core")):
    if p not in sys.path:
        sys.path.insert(0, p)

import hl_ast
import ode_audit
import ode_tool
import ode_unified

HAVE_LEAN = os.path.isfile(os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify"))


class TestWirthC31(unittest.TestCase):
    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify binary")
    def test_01_loop_inline_fn_preserves_pure_alias_across_second_inline_fn(self):
        """Two sequential `inline fn` calls inside a `for` loop preserve the first `returns` fact."""
        src = """\
def scale_w(v, w) {
    if w == 1 then v
    else if w == 2 then (v * 2) % 4294967296
    else (v * 3) % 4294967296
}

def row_ok_from(rows, ab, wa, bb, wb, k) {
    if k >= 4 then 1
    else if (rows[k * 4] + 256 * rows[k * 4 + 1] + 65536 * rows[k * 4 + 2] + 16777216 * rows[k * 4 + 3])
            != (scale_w(rows[ab + k * 4] + 256 * rows[ab + k * 4 + 1] + 65536 * rows[ab + k * 4 + 2] + 16777216 * rows[ab + k * 4 + 3], wa)
                + scale_w(rows[bb + k * 4] + 256 * rows[bb + k * 4 + 1] + 65536 * rows[bb + k * 4 + 2] + 16777216 * rows[bb + k * 4 + 3], wb)) % 4294967296
         then 0
    else row_ok_from(rows, ab, wa, bb, wb, k + 1)
}

inline fn scale_fn(v: u32, w: u64) -> u32
    requires 1 <= w, w <= 3
    returns scale_w(v, w)
{
    if w == 1 { return v }
    if w == 2 { return (v + v) & 4294967295 }
    return (v + v + v) & 4294967295
}

fn lanes_ok(rows: n bytes, n: number, ab: number, wa: u64, bb: number, wb: u64) -> u64
    requires 16 <= n, ab + 16 <= n, bb + 16 <= n, 1 <= wa, wa <= 3, 1 <= wb, wb <= 3
    returns row_ok_from(rows, ab, wa, bb, wb, 0)
    trace depends on rows, n, ab, wa, bb, wb
{
    for k in 0..4
        maintains row_ok_from(rows, ab, wa, bb, wb, 0) == row_ok_from(rows, ab, wa, bb, wb, k)
    {
        let dv := rows.u32(k * 4)
        let av := rows.u32(ab + k * 4)
        let bv := rows.u32(bb + k * 4)
        let x := scale_fn(av, wa)
        let y := scale_fn(bv, wb)
        join maintains row_ok_from(rows, ab, wa, bb, wb, 0) == row_ok_from(rows, ab, wa, bb, wb, k)
        if dv != ((x +% y) & 4294967295) { return 0 }
    }
    return 1
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix=f"c31_alias_{arch}_") as td:
                sp = os.path.join(td, "m.ode")
                with open(sp, "w", encoding="utf-8") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    sp, None, os.path.join(td, "m.o"), os.path.join(td, "m.proof"),
                    fn_name="lanes_ok", target=arch, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

    def test_02_vec_xor_and_3op_reuses_dead_operand_register(self):
        """14 live `u32x4` vars + `let t := r6 ^ r11` (both dead) must fit in 14 XMM regs on x86-64."""
        src = """\
def xor_mix(x) {
    [x[0] ^ x[1] ^ x[2], x[1], x[2], x[3]]
}

fn tight_vec(out: 16 bytes, inp: 16 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(xor_mix(words(inp)))
for x86_64 needs avx {
    let v1: u32x4 := inp.u32x4(0)
    let v2: u32x4 := inp.u32x4(0)
    let v3: u32x4 := inp.u32x4(0)
    let v4: u32x4 := inp.u32x4(0)
    let v5: u32x4 := inp.u32x4(0)
    let v6: u32x4 := inp.u32x4(0)
    let v7: u32x4 := inp.u32x4(0)
    let v8: u32x4 := inp.u32x4(0)
    let v9: u32x4 := inp.u32x4(0)
    let v10: u32x4 := inp.u32x4(0)
    let v11: u32x4 := inp.u32x4(0)
    let r6: u32x4 := v1 ^ v2
    let r11: u32x4 := v3 ^ v4
    let r25: u32x4 := v5 ^ v6
    // All 14 XMM regs (xmm1..xmm14) are live here; r6 and r11 die at `let t := r6 ^ r11`.
    let t: u32x4 := r6 ^ r11
    let res: u32x4 := t ^ r25 ^ v1 ^ v2 ^ v3 ^ v4 ^ v5 ^ v6 ^ v7 ^ v8 ^ v9 ^ v10 ^ v11
    out.u32x4(0) := res
}
"""
        parsed = ode_unified.parse_unified(src, src="tight.ode", c_abi_fn="tight_vec")
        im = parsed["fns_by_name"]["tight_vec"]["impls"]["x86_64"]
        self.assertIsNone(im.get("hl_err"), f"unexpected reg-alloc error: {im.get('hl_err')}")

    def test_03_select_reuses_dead_else_register(self):
        """`let res := select(cond, v1, tmp)` reuses dead `tmp`'s register when `tmp` is unused in `cond`/`v1`."""
        e = hl_ast.Select(
            hl_ast.Cmp("==", hl_ast.Var("c", 1), hl_ast.Num(1, 1), 1),
            hl_ast.Var("v1", 1),
            hl_ast.Var("tmp", 1),
            1,
        )
        cs = hl_ast._clobber_sensitive_vars(e)
        self.assertNotIn("tmp", cs, f"dead else_e `tmp` should not be clobber-sensitive: {cs}")
        self.assertIn("c", cs)
        self.assertIn("v1", cs)
        # When `tmp` IS also read in `cond`, it MUST remain clobber-sensitive!
        e_shared = hl_ast.Select(
            hl_ast.Cmp("==", hl_ast.Var("tmp", 1), hl_ast.Num(1, 1), 1),
            hl_ast.Var("v1", 1),
            hl_ast.Var("tmp", 1),
            1,
        )
        self.assertIn("tmp", hl_ast._clobber_sensitive_vars(e_shared))

    @unittest.skipUnless(HAVE_LEAN, "requires built proof-core odeverify binary")
    def test_04_const_fold_literal_binop_avoids_scratch_exhaustion(self):
        """Pure literal ops like `4096 * 6` fold at compile time without consuming a scratch reg."""
        src = """\
def pack_val(rd, rn) {
    2 + 16 * rd + 256 * rn + 4096 * 6
}

fn pack_it(rd: u64, rn: u64) -> u64
    requires rd < 16, rn < 16
    returns pack_val(rd, rn)
    trace depends on rd, rn
{
    return (2 + 16 * rd + 256 * rn) + (4096 * 6)
}
"""
        for arch in ("x86_64", "arm64"):
            with tempfile.TemporaryDirectory(prefix=f"c31_fold_{arch}_") as td:
                sp = os.path.join(td, "m.ode")
                with open(sp, "w", encoding="utf-8") as f:
                    f.write(src)
                res = ode_audit.pack_verified(
                    sp, None, os.path.join(td, "m.o"), os.path.join(td, "m.proof"),
                    fn_name="pack_it", target=arch, verifier="both",
                )
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")

    def test_05_diag_loop_clauses_untruncated_and_entry_spec_eq_1_hint(self):
        """Loop diagnostics show >4 `maintains` clauses, list all matching clauses, and flag loop-entry `== 1`."""
        info = {
            "hl_meta": {
                "loops": [{
                    "kind": "while", "line": 92, "end_line": 150,
                    "head_lbl": "@while_1", "end_lbl": "@endwhile_1",
                    "maintains": [
                        "fr <= fuel",
                        "r0 < 4294967296",
                        "r1 < 4294967296",
                        "r2 < 4294967296",
                        "r3 < 4294967296",
                        "pc < 4294967296",
                    ],
                    "decreases": "fr",
                    "writes": [],
                }],
            },
        }
        row = {"line": 92, "asm": "cmp x6, x11"}
        arith_be = {
            "kind": "entail",
            "goals": ["v40 (u32 0..2^32-1) <= 4294967294"],
            "raw_goals": [[4294967294] + [0] * 39 + [-1]],
        }
        notes_be = "\n".join(ode_tool._obligation_site_notes("need entail", "arm64", info, row, arith_be))
        clause_line = next(l for l in notes_be.splitlines() if "loop clauses" in l)
        self.assertIn("pc < 4294967296", clause_line, f"5th+ maintains clause was truncated:\n{clause_line}")
        self.assertIn("`pc < 4294967296`", notes_be, f"matching maintains missed pc:\n{notes_be}")

        # Loop entry with `maintains spec.row_comb_match_from(..., k) == 1`
        info_entry = {
            "hl_meta": {
                "loops": [{
                    "kind": "for", "line": 54, "end_line": 70,
                    "head_lbl": "@for_1", "end_lbl": "@endfor_1",
                    "maintains": ["spec.row_comb_match_from(rows, db, ab, wa, bb, wb, k) == 1"],
                    "decreases": "16 - k",
                    "writes": [],
                }],
            },
        }
        row_e = {"line": 54, "asm": "cmp x11, 16"}
        arith_e = {"kind": "compare", "goals": ["v33 >= v46"], "raw_goals": [[0, 1, -1]]}
        notes_e = "\n".join(ode_tool._obligation_site_notes("need compare", "arm64", info_entry, row_e, arith_e))
        self.assertIn("loop entry", notes_e, f"missing loop entry note:\n{notes_e}")
        self.assertIn("asserts the input is always valid", notes_e, f"missing == 1 hint:\n{notes_e}")

    def test_06_diag_local_wrapper_def_and_select_split_count_on_both_searches(self):
        """Warn when helper `returns` a local `def` unused by caller's spec, and show splits on `BOTH_SEARCHES`."""
        spec_text = """\
def m1__b32_ok(c) { if c >= 32 then 1 else 0 }
def m1__b32_valid_from(src, i, ok) { if i >= 160 then ok else m1__b32_valid_from(src, i + 1, if m1__b32_ok(src[i]) == 0 then 0 else ok) }
def m1__b32_valid(src) { m1__b32_valid_from(src, 0, 1) }
def b32_valid_step(c, ok) { if m1__b32_ok(c) == 0 then 0 else ok }
contract b32_valid_step_ct(c: number, ok: number) {
    returns b32_valid_step(c, ok)
    stack 0
}
contract ct_base32_decode(src: n bytes, n: number) {
    returns m1__b32_valid(src)
    trace depends on n
    stack 0
}
"""
        contracts = ode_tool._contracts_map(spec_text)
        info = {
            "hl_meta": {"loops": []},
            "line_map": [
                {"pc": 0, "line": 59, "asm": "bl b32_valid_step_ct", "hl_src": "ok := b32_valid_step_ct(src[s], ok)"},
            ],
        }
        hint = ode_tool._diagnostic_hint(
            "need below", "arm64", info, contracts["ct_base32_decode"], info["line_map"][0],
            contracts=contracts, spec_text=spec_text,
        )
        self.assertIsNotNone(hint)
        self.assertIn("b32_valid_step", hint, f"missing wrapper-def hint: {hint}")
        self.assertIn("inline fn", hint, f"missing inline fn advice: {hint}")

        # Also check `_count_cond_splits` note appears on `BOTH_SEARCHES` in `ode_audit`
        import prove
        dummy_info = {
            "line_map": [{"pc": i * 4, "line": i + 1, "asm": "csel x0, x1, x2, eq", "hl_src": "x := select(...)"} for i in range(8)],
            "hl_meta": {"loops": []},
            "regs": {}, "frame": None,
        }
        exc = RuntimeError(
            f"prove: no proof of ct_base32_decode found ({prove.BOTH_SEARCHES}).\n"
            "The verifier's last word:\nneed below\nin ct_base32_decode\n"
        )
        with self.assertRaises(ode_audit.PackProofError) as ctx:
            ode_audit._raise_pack_proof_error(
                exc, "", "", {}, {"ct_base32_decode": dummy_info}, spec_text, "arm64",
            )
        self.assertIn("8 branch/select splits", ctx.exception.extra_note)


if __name__ == "__main__":
    unittest.main()
