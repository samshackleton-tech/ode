"""Tests for (A) `prove.py` two-pass `need same` / `_iter_held_matches` fallback to `derive_eq`
and (B) call-live-aware register assignment & multi-param reporting for private >6/>8-param helpers."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ODE_TOOL = ROOT / "lang" / "ode_tool.py"
sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]
import ode_unified  # noqa: E402
import prove  # noqa: E402


def _pack(src_text, entry_fn, target, verifier="both"):
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "prog.ode"
        p.write_text(src_text, encoding="utf-8")
        cmd = [
            sys.executable, str(ODE_TOOL), "pack", str(p),
            "--fn", entry_fn, "--target", target, "--c-abi",
            "--verifier", verifier,
            "--out", str(Path(td) / "a.o"),
            "--proof", str(Path(td) / "a.proof"),
        ]
        return subprocess.run(cmd, capture_output=True, text=True)


# Fix B: 11-parameter private helper where 6 params (incl. 2 buffers `rows`, `steps`) cross a
# 6-arg call `leaf6`, while 5 params (`n`, `m`, `n1`, `s1`, `o1`) are dead before/at that call.
PROG_PRIV_11PARAMS = """
def leaf_spec(a, b, x, y) {
    (a[0] + b[0] + x + y) % 256
}

def both_spec(rows, n, steps, m, split_b, n1, s1, o1, n2, s2, o2) {
    if n < 16 || m < 16 || split_b >= n || o1 >= m || o2 >= m then 0
    else if leaf_spec(rows, steps, n1 + s1 + o1, split_b) == 0 then 0
    else leaf_spec(rows, steps, n2 + s2, 7)
}

fn leaf6(a: an bytes, an: u64, b: bm bytes, bm: u64, x: u64, y: u64) -> u64
    requires an >= 1, bm >= 1, x < 65536, y < 65536
    returns leaf_spec(a, b, x, y)
    trace depends on a, an, b, bm, x, y
{
    let v0 := a[0]
    let v1 := b[0]
    let t := v0 + v1 + x + y
    return t & 255
}

fn check_both(
    rows: n bytes, n: u64, steps: m bytes, m: u64, split_b: u64,
    n1: u64, s1: u64, o1: u64, n2: u64, s2: u64, o2: u64
) -> u64
    requires n <= 1024, m <= 1024, split_b >= 1
    requires n1 < 1000, s1 < 1000, o1 < 1000
    requires n2 < 1000, s2 < 1000, o2 < 1000
    returns both_spec(rows, n, steps, m, split_b, n1, s1, o1, n2, s2, o2)
    trace depends on rows, n, steps, m, split_b, n1, s1, o1, n2, s2, o2
{
    if n < 16 { return 0 }
    if m < 16 { return 0 }
    if split_b >= n { return 0 }
    if o1 >= m { return 0 }
    if o2 >= m { return 0 }
    let r1 := leaf6(rows, n, steps, m, n1 + s1 + o1, split_b)
    if r1 == 0 { return 0 }
    let r2 := leaf6(rows, n, steps, m, n2 + s2, 7)
    return r2
}

fn entry(rows: n bytes, n: u64, steps: m bytes, m: u64, split_b: u64) -> u64
    requires n <= 1024, m <= 1024, split_b >= 1
    returns both_spec(rows, n, steps, m, split_b, 1, 2, 3, 4, 5, 6)
    trace depends on rows, n, steps, m, split_b
    stack 256
{
    return check_both(rows, n, steps, m, split_b, 1, 2, 3, 4, 5, 6)
}
"""

# Fix B regression guard (mirrors `row_comb_match` in verifier_farkas_arena):
# 7-parameter private helper calling a 4-param leaf helper (`r8, r9` preserved on x86_64)
# while keeping multiple local variables live across the call.
PROG_PRIV_7PARAMS_SAFE_CALLER = """
def mix4(a, b, c, d) { (a + b + c + d) % 256 }

def seven_spec(buf, n, k0, k1, k2, k3, k4) {
    mix4(buf[0], k0, k1, k2) + mix4(buf[1], k2, k3, k4) + k0 + k1 + k3 + k4 + buf[0] + buf[1]
}

fn leaf4(a: u64, b: u64, c: u64, d: u64) -> u64
    requires a < 1000, b < 1000, c < 1000, d < 1000
    returns mix4(a, b, c, d)
    trace depends on a, b, c, d
{
    return (a + b + c + d) & 255
}

fn helper7(buf: n bytes, n: u64, k0: u64, k1: u64, k2: u64, k3: u64, k4: u64) -> u64
    requires n >= 2, k0 < 256, k1 < 256, k2 < 256, k3 < 256, k4 < 256
    returns seven_spec(buf, n, k0, k1, k2, k3, k4)
    trace depends on buf, n, k0, k1, k2, k3, k4
{
    let b0 := buf[0]
    let b1 := buf[1]
    let sum_a := k0 + k1
    let sum_b := k3 + k4
    let m1 := leaf4(b0, k0, k1, k2)
    let m2 := leaf4(b1, k2, k3, k4)
    return m1 + m2 + sum_a + sum_b + b0 + b1
}

fn entry(buf: n bytes, n: u64) -> u64
    requires n >= 2
    returns seven_spec(buf, n, 1, 2, 3, 4, 5)
    trace depends on buf, n
    stack 256
{
    return helper7(buf, n, 1, 2, 3, 4, 5)
}
"""

# Fix B: 10-param private helper where 8 params (2 buffers + 6 scalars) are live across a 6-arg call
# on x86_64: buffers MUST stay in callee-saved regs and BOTH overflowing scalar params are reported at once.
PROG_OVERFLOW_MULTI_PARAMS = """
def sum6(a, b, c, d, e, f) { (a[0] + b[0] + c + d + e + f) % 256 }

fn leaf6(a: an bytes, an: u64, b: bm bytes, bm: u64, x: u64, y: u64) -> u64
    requires an >= 1, bm >= 1, x < 1000, y < 1000
    returns sum6(a, b, an, bm, x, y)
    trace depends on a, an, b, bm, x, y
{
    return (a[0] + b[0] + an + bm + x + y) & 255
}

fn too_many_live(
    a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64,
    rows: n bytes, n: u64, steps: m bytes, m: u64
) -> u64
    requires n >= 1, m >= 1, n < 100, m < 100, a < 100, b < 100, c < 100, d < 100, e < 100, f < 100, g < 100
    returns sum6(rows, steps, n, m, a, b) + sum6(rows, steps, n, m, c + d + g, e + f)
    trace depends on rows, n, steps, m, a, b, c, d, e, f, g
{
    let r1 := leaf6(rows, n, steps, m, a, b)
    let r2 := leaf6(rows, n, steps, m, c + d + g, e + f)
    return r1 + r2
}

fn entry(rows: n bytes, n: u64, steps: m bytes, m: u64) -> u64
    requires n >= 1, m >= 1, n < 100, m < 100
    returns sum6(rows, steps, n, m, 1, 2) + sum6(rows, steps, n, m, 14, 11)
    trace depends on rows, n, steps, m
    stack 256
{
    return too_many_live(1, 2, 3, 4, 5, 6, 7, rows, n, steps, m)
}
"""


class HeldSameAndPrivArgsTests(unittest.TestCase):
    def test_01_iter_held_matches_falls_back_from_quick_to_full(self):
        """When a `t held k` candidate needs `quick=False` (`derive_eq`), `_iter_held_matches`
        must still yield it after the `quick=True` pass instead of dropping it."""
        search_cls = next(
            v for v in vars(prove).values()
            if isinstance(v, type) and hasattr(v, "_iter_held_matches")
        )
        calls = []

        class FakeSearch(search_cls):
            def __init__(self):
                self.session = None

            def ask(self, proof):
                calls.append(("ask", proof[-1]))
                if proof[-1] == "t held 1":
                    return "refused: the value held is of another use"
                return "need same\nf 0 1\ng 0 1\n"

            def _drain_need_same(self, trial, rep, quick=False, resume_out=None):
                calls.append(("drain", trial[-1], quick))
                if trial[-1] == "t held 2" and not quick:
                    return (trial + ["q"], prove.parse_reply("shown"))
                if resume_out is not None and trial[-1] == "t held 2":
                    resume_out.append((trial, rep))
                return None

        fs = FakeSearch()
        got = list(fs._iter_held_matches(["for h0"], [1, 2]))
        self.assertEqual(len(got), 1, f"expected 1 fallback match, calls={calls}")
        self.assertEqual(got[0][0], ["for h0", "t held 2", "q"])
        # Confirm quick=True was tried first, then quick=False fallback
        self.assertIn(("drain", "t held 2", True), calls)
        self.assertIn(("drain", "t held 2", False), calls)
        self.assertLess(
            calls.index(("drain", "t held 2", True)),
            calls.index(("drain", "t held 2", False)),
        )
        # Also confirm `stopped_text` handles synthetic `need spec (reached ...)` without crashing
        st = prove.stopped_text(
            "h0", "need spec (reached 1 specification definition opens without closing goal)", 42, ""
        )
        self.assertIn("search budget exceeded after 42", st)

        # Also verify direct `need same` in `solve()` falls back from quick=True to quick=False!
        orig_ref = prove.refutation
        ref_calls = []

        def fake_ref(system, seed=-1, quick=False):
            ref_calls.append(quick)
            if quick:
                return None
            return orig_ref(system, seed=seed, quick=False)

        class DirectSameSearch(search_cls):
            def __init__(self):
                self.session = None
                self.wrap_pcs = set()
                self.hard_refusal = False
                self.furthest_root = 0
                self.last = ""
                self.last_proof = []
                self.best_last = ""
                self.best_last_proof = None
                self.trace_exprs = []

            def finished(self, said):
                return False

            def ask(self, proof):
                if proof:
                    return "shown"
                return "need same\nf 0 1\nf 0 -1\ng 0 1\n"

        prove.refutation = fake_ref
        try:
            ds = DirectSameSearch()
            res = ds.solve([])
            self.assertIsNotNone(res)
            self.assertEqual(ref_calls, [True, False])
        finally:
            prove.refutation = orig_ref

    def test_02_need_same_quick_fallback_in_solve_path(self):
        """Direct end-to-end test: `word_at` helper + `for i in 0..8` `writes out[.. 32 * i]`
        matches `spec.u32_le(text, 4 * (j / 32))` even when `quick=True` is forced to return None."""
        src = """
def u32_le(t, off) { t[off] + 256 * t[off + 1] + 65536 * t[off + 2] + 16777216 * t[off + 3] }
def tag_of(w) { if w == 3596551104 then 12 else 1 }
def dec(t) { [if j % 32 == 0 then tag_of(u32_le(t, 4 * (j / 32))) % 256 else 0 for j in 0..256] }

fn word_at(text: n bytes, n: u64, i: u64) -> u64
    requires n >= 32, i < 8
    returns u32_le(text, 4 * i)
    trace depends on text, n, i
{
    return text[4 * i] + 256 * text[4 * i + 1] + 65536 * text[4 * i + 2] + 16777216 * text[4 * i + 3]
}

fn tag_fn(w: u64) -> u64
    returns tag_of(w) below 256
    trace depends on w
{
    if w == 3596551104 { return 12 }
    return 1
}

fn entry(out: 256 bytes, text: n bytes, n: u64) -> u64
    requires disjoint(out, text, 1), n >= 32, n <= 32
    ensures out = dec(text)
    returns 1
    trace depends on text, n
    stack 256
{
    for i in 0..8
        writes out[.. 32 * i] = dec(text)
    {
        let w := word_at(text, n, i)
        out[32 * i] := tag_fn(w)
        for k in 1..32 unroll {
            out[32 * i + k] := 0
        }
    }
    return 1
}
"""
        # Force `quick=True` refutation to always return None (simulating a >350-fact system where
        # 600-step FM fails while `derive_eq` succeeds) and verify `pack_verified` still proves `shown`!
        import ode_audit
        orig_ref = prove.refutation

        def fake_ref(system, seed=-1, quick=False):
            if quick:
                return None
            return orig_ref(system, seed=seed, quick=False)

        prove.refutation = fake_ref
        try:
            with tempfile.TemporaryDirectory() as td:
                sp = Path(td) / "t.ode"
                sp.write_text(src, encoding="utf-8")
                res = ode_audit.pack_verified(
                    str(sp), out_obj=str(Path(td) / "a.o"), out_proof=str(Path(td) / "a.p"),
                    fn_name="entry", target="arm64", c_abi=True, verifier="odeverify",
                )
                self.assertEqual(res["verdict"], "shown")
        finally:
            prove.refutation = orig_ref

    def test_03_private_11param_helper_call_live_arg_regs(self):
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                p = _pack(PROG_PRIV_11PARAMS, "entry", arch)
                self.assertEqual(p.returncode, 0, f"{arch} failed:\n{p.stdout}\n{p.stderr}")

    def test_04_private_7param_helper_preserves_callee_saved_for_locals(self):
        # Verify x86_64 places call-live params in preserved caller-saved regs (`r8`, `r9`) first
        # so callee-saved regs stay available for locals (prevents regression on `row_comb_match`).
        u = ode_unified.parse_unified(PROG_PRIV_7PARAMS_SAFE_CALLER, "h7.ode", c_abi_fn="entry")
        h7 = next(f for f in u["fns"] if f["name"] == "helper7")
        im_x = h7["impls"]["x86_64"]
        self.assertNotIn("hl_err", im_x, im_x.get("hl_err"))
        ct = im_x.get("calling_text") or ""
        self.assertIn("k2 = r8", ct)
        # 7-param helper must NOT claim extra callee-saved arg regs beyond `priv_regs[:7]` (`rbx` only),
        # even when 4+ params cross a 6-arg call (protects callers like Stage 8 `v_verify_sym_prog95`)!
        src_7_4live = """
def sum6(a, b, c, d, e, f) { (a + b + c + d + e + f) % 256 }
fn leaf6(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u64
    requires a < 100, b < 100, c < 100, d < 100, e < 100, f < 100
    returns sum6(a, b, c, d, e, f)
    trace depends on a, b, c, d, e, f
{ return (a + b + c + d + e + f) & 255 }
fn h7_4live(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64) -> u64
    requires a < 100, b < 100, c < 100, d < 100, e < 100, f < 100, g < 100
    returns sum6(a, b, c, d, e, f) + a + b + c + d
    trace depends on a, b, c, d, e, f, g
{
    let r := leaf6(a, b, c, d, e, f)
    return r + a + b + c + d
}
fn entry(a: u64) -> u64
    requires a < 100
    returns sum6(a, 1, 2, 3, 4, 5) + a + 1 + 2 + 3
    trace depends on a
    stack 256
{ return h7_4live(a, 1, 2, 3, 4, 5, 6) }
"""
        u2 = ode_unified.parse_unified(src_7_4live, "h74.ode", c_abi_fn="entry")
        h74 = next(f for f in u2["fns"] if f["name"] == "h7_4live")
        ct2 = h74["impls"]["x86_64"].get("calling_text") or ""
        for forbidden_cs in ("rbp", "r12", "r13", "r14", "r15"):
            self.assertNotIn(f"= {forbidden_cs}", ct2, f"7-param helper stole extra callee-saved arg reg {forbidden_cs}: {ct2}")
        # When an unsafe call-live param (at index 0 / `rdi`) has both a call-safe caller-saved donor (`r8`)
        # and a callee-saved donor (`rbx`), prefer the caller-saved slot `r8` to keep `rbx` free for locals!
        src_prefer_caller = """
def sum4(a, b, c, d) { (a + b + c + d) % 256 }
fn leaf4(a: u64, b: u64, c: u64, d: u64) -> u64
    requires a < 100, b < 100, c < 100, d < 100
    returns sum4(a, b, c, d)
    trace depends on a, b, c, d
    stack 0
{ return (a + b + c + d) & 255 }
fn h7_pref(keep0: u64, a: u64, b: u64, c: u64, d4: u64, d5: u64, d6: u64) -> u64
    requires keep0 < 100, a < 100, b < 100, c < 100, d4 < 100, d5 < 100, d6 < 100
    returns sum4(a, b, c, d4) + keep0
    trace depends on keep0, a, b, c, d4, d5, d6
    stack 64
{
    let r := leaf4(a, b, c, d4)
    return r + keep0
}
fn entry(x: u64) -> u64
    requires x < 100
    returns sum4(1, 2, 3, 4) + x
    trace depends on x
    stack 128
{ return h7_pref(x, 1, 2, 3, 4, 5, 6) }
"""
        u3 = ode_unified.parse_unified(src_prefer_caller, "h7p.ode", c_abi_fn="entry")
        h7p = next(f for f in u3["fns"] if f["name"] == "h7_pref")
        ct3 = h7p["impls"]["x86_64"].get("calling_text") or ""
        self.assertIn("keep0 = r8", ct3, f"expected keep0 in caller-saved r8 instead of callee-saved rbx: {ct3}")
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                p = _pack(PROG_PRIV_7PARAMS_SAFE_CALLER, "entry", arch)
                self.assertEqual(p.returncode, 0, f"{arch} failed:\n{p.stdout}\n{p.stderr}")

    def test_05_multi_overflow_call_live_params_reported_together(self):
        p = _pack(PROG_OVERFLOW_MULTI_PARAMS, "entry", "x86_64", verifier="odeverify")
        self.assertNotEqual(p.returncode, 0)
        out = p.stdout + "\n" + p.stderr
        # Buffer parameters (`rows`, `steps`) must stay in callee-saved regs, NOT be refused!
        self.assertNotIn("`rows`", out)
        self.assertNotIn("`steps`", out)
        # Multiple overflowing scalar call-live params are reported together in one refusal!
        self.assertIn("stack(x86_64) c: u64", out)
        self.assertIn("stack(x86_64) d: u64", out)
        self.assertIn("stack(x86_64) c, d, r1", out)

    def test_06_private_7param_preserves_callee_passthrough_regs(self):
        # Mirror Stage 7 `v_match_r_cols95`: a 7-param private helper forwarding `(txt, tn)`
        # to a 6-arg leaf that preserves `(rdi, rsi)` must keep `txt = rdi`, `tn = rsi` in place
        # so neither consumes a callee-saved register (leaving all 6 CS regs for other call-live vars).
        src = """
def sum6(a, b, c, d, e, f) { (a + b + c + d + e + f) % 256 }

fn leaf_pt(txt: tn bytes, tn: number, a: u64, b: u64, c: u64, d: u64) -> u64
    requires tn >= 1, tn <= 64, a <= 255, b <= 255, c <= 255, d <= 255
    returns (txt[0] + a + b + c + d) % 256
    trace depends on txt, tn, a, b, c, d
    stack 0
{
    let b0: u64 := txt[0]
    return (b0 + a + b + c + d) & 255
}

fn mid7(txt: tn bytes, tn: number, pos: u64, row: rsz bytes, rsz: number, meta: mn bytes, mn: number) -> u64
    requires tn >= 1, tn <= 64, pos <= 10, rsz == 16, mn == 16
    returns (txt[0] + row[0] + meta[0] + pos) % 256
    trace depends on txt, tn, pos, row, rsz, meta, mn
    stack 128
{
    let v1: u64 := row[0]
    let v2: u64 := meta[0]
    let v3: u64 := pos
    let v4: u64 := 1
    let r: u64 := leaf_pt(txt, tn, v1, v2, v3, v4)
    let x0: u64 := txt[0]
    let x1: u64 := row[0]
    let x2: u64 := meta[0]
    if tn == 0 { return r }
    return (x0 + x1 + x2 + v3) & 255
}

fn entry(txt: tn bytes, tn: number, row: rsz bytes, rsz: number, meta: mn bytes, mn: number) -> u64
    requires tn >= 1, tn <= 64, rsz == 16, mn == 16
    returns (txt[0] + row[0] + meta[0] + 3) % 256
    trace depends on txt, tn, row, rsz, meta, mn
    stack 256
{
    return mid7(txt, tn, 3, row, rsz, meta, mn)
}
"""
        u = ode_unified.parse_unified(src, "pt7.ode", c_abi_fn="entry")
        mid = next(f for f in u["fns"] if f["name"] == "mid7")
        im_x = mid["impls"]["x86_64"]
        self.assertNotIn("hl_err", im_x, im_x.get("hl_err"))
        ct = im_x.get("calling_text") or ""
        self.assertIn("txt = rdi", ct)
        self.assertIn("tn = rsi", ct)
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch):
                p = _pack(src, "entry", arch)
                self.assertEqual(p.returncode, 0, f"{arch} failed:\n{p.stdout}\n{p.stderr}")


if __name__ == "__main__":
    unittest.main()
