"""What a contract may ask and promise: any assertion, by one rule. Each is tried with a function that keeps it, with one word changed so that it is false by one, and
for a caller that relies on it."""
import os, sys, tempfile, unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / d) for d in ("lang", "core", "proof-core", "kcheck", "arm64")]
import ode_audit

ARCHES = ("x86_64", "arm64")
DEFINITIONS = """record Pair { lo: u64, hi: u64 }
spec fn halves(x: u64) -> [2]u64 { [x / 2, x / 4] }
spec fn twice(x: u64) -> nat { 2 * x }
spec fn common(a: [4]u8, n: nat) -> u64 decreases n { if n == 0 { 255 } else { common(a, n - 1) & u64(a[n - 1]) } }
"""
# (what is given; what else is promised, or ""; the body; the promise; the same, false by one)
PROMISES = [
    ("x: u64 in 0..8", "", "return x + 1", "result < 9", "result < 8"),
    ("x: u64 in 0..100, y: u64 in 0..100", "", "return x + y", "result <= x + y", "result < x + y"),
    ("x: vartime u64", "", "if x > 20 { return x }\n    return 5", "result < 9 || result == x", "result < 5 || result == x"),
    ("x: u64", "", "return x / 2", "result * 2 <= x", "result * 2 < x"),
    ("x: u64 in 0..100", "", "return (x / 4) * 4", "result % 4 == 0", "result % 4 == 1"),
    ("b: []u8", "b.len > 0", "return b.len - 1", "result < b.len", "result + 1 < b.len"),
    ("out d: [4]u32, x: u64 in 0..8", "d == [x + 1, 0, 0, 0]", "d[0] := x + 1\n    d[1] := 0\n    d[2] := 0\n    d[3] := 0", "d[0] < 9", "d[0] < 8"),
    ("mut m: [4]u32, x: u64 in 0..8", "m == old(m) with [1: x + 1]", "m[1] := x + 1", "m[1] < 9", "m[1] < 8"),
    ("b: []vartime u8", "b.len >= 2 && b[1] == 0", "return 1", "b[result] == 0", "b[result] == 1"),
    ("h: [8]u32", "", "let x: u32 = h[3]\n    return u64(x)", "result <= h[3]", "result < h[3]"),
    ("h: [8]u16", "", "let x: u16 = h[3]\n    return u64(x)", "result <= h[3]", "result < h[3]"),
    ("h: [8]u32", "", "let x: u32 = h[3]\n    let y: u32 = h[4]\n    return u64(x) + u64(y)", "result <= h[3] + h[4]", "result < h[3] + h[4]"),
    ("h: [32]u8", "", "let x: u64 = h.u64(8)\n    return x / 2", "2 * result <= h.u64(8)", "2 * result < h.u64(8)"),
    ("h: [8]vartime u32, x: vartime u64", "", "if x < 5 { return x }\n    let y: u32 = h[3]\n    return u64(y)", "result == x || result == h[3]", "result == x || result == h[2]"),
    ("h: [8]vartime u32, x: vartime u64", "", "if x < 5 { return x }\n    let y: u32 = h[3]\n    return u64(y)", "if x < 5 { result == x } else { result == h[3] }", "if x < 6 { result == x } else { result == h[3] }"),
    ("h: [8]u32", "", "let x: u32 = h[0]\n    let y: u64 = x\n    return y + y", "result <= twice(h[0])", "result < twice(h[0])"),
    ("h: [3]vartime u64, x: vartime u64", "", "return x", "h[0] != result || result <= h[0]", "h[0] != result || result < h[0]"),
    ("h: [3]vartime u64, x: vartime u64", "", "return x", "if h[1] < result { h[1] < x } else { h[1] >= result }", "if h[1] < result { h[1] < x } else { h[1] > result }"),
    ("a: [4]u8", "result == common(a, 4)", "var c: u64 := 255\n    for i in 0..4\n        invariant c == common(a, i)\n    {\n        let e: u64 = a[i]\n        c := c & e\n    }\n    return c",
     "twice(result) == 2 * result", "twice(result) == 2 * result + 1"),
    ("b: []u8", "", "return b.len / 4", "4 * result <= b.len", "4 * result < b.len"),
    ("out d: [2]u64, x: u64", "d == [x / 2, x / 4]", "d[0] := x / 2\n    d[1] := x / 4", "d[0] <= x", "d[0] < x"),
    ("out d: [2]u64, x: u64", "d == [x / 2, x / 4]", "d[0] := x / 2\n    d[1] := x / 4", "d[0] + d[1] <= x", "d[0] + d[1] < x"),
    ("out d: [2]u64, x: u64", "d == halves(x)", "d[0] := x / 2\n    d[1] := x / 4", "d[1] <= d[0]", "d[1] < d[0]"),
    ("out d: [2]u32, x: u64 in 0..65536", "d == [x, 7]", "d[0] := x\n    d[1] := 7", "d[0] <= x, 7 <= d[1]", "d[0] <= x, 8 <= d[1]"),
    ("out d: [4]u16, x: u64 in 0..65536", "d == [x, 7, x, x]", "d[0] := x\n    d[1] := 7\n    d[2] := x\n    d[3] := x", "d[3] <= x", "d[3] < x"),
    ("out d: [16]u8, x: u64", "d == le_bytes(8, [x, x / 2])", "d.u64(0) := x\n    d.u64(8) := x / 2", "2 * d.u64(8) <= x", "2 * d.u64(8) < x"),
    ("mut m: [2]u64", "m == [old(m)[0], old(m)[1] / 2]", "let v: u64 = m[1]\n    m[1] := v / 2", "m[1] <= old(m)[1]", "m[1] < old(m)[1]"),
    ("mut m: [2]u64", "m == [old(m)[0], old(m)[1] / 2]", "let v: u64 = m[1]\n    m[1] := v / 2", "m[0] == old(m)[0]", "m[0] == old(m)[1]"),
    ("out o: Pair, x: u64", "o.lo == x, o.hi == x / 2", "o.lo := x\n    o.hi := x / 2", "2 * o.hi <= o.lo", "2 * o.hi < o.lo"),
    ("out d: [2]u64, x: u64", "d == [x, 9]", "d[0] := x\n    d[1] := 9\n    return 9", "result <= d[1]", "result < d[1]"),
    ("out d: [2]u64, x: u64", "d == [x, 9]", "d[0] := x\n    d[1] := 9\n    return 9", "result == d[1]", "result == d[0]"),
]
# (the called function: what is given, what it promises, its body; the caller: what is given, what it promises, its body; the same, false by one)
CALLS = [
    ("x: vartime u64", "3 < 2 || x <= result", "return x", "x: vartime u64", "x <= result", "return f(x)", "x < result"),       # (of its two paths one cannot be)
    ("h: [8]u32", "result <= h[3]", "let x: u32 = h[3]\n    return u64(x)", "h: [8]u32", "result <= h[3] + 1", "let r: u64 = f(h)\n    return r + 1", "result <= h[3]"),
    ("h: [8]u32", "result <= h[3]", "let x: u32 = h[3]\n    return u64(x)", "h: [8]u32", "result <= h[3]", "return f(h)", "result < h[3]"),
    ("out d: [2]u64, x: u64", "d == halves(x), d[0] <= x", "d[0] := x / 2\n    d[1] := x / 4", "x: u64 in 0..100", "result <= x", "frame var d: [2]u64\n    f(d, x)\n    let r: u64 = d[0]\n    return r", "result < x"),
    ("out d: [2]u32, x: u64 in 0..100", "d == [x, x / 2], d[1] <= 50", "d[0] := x\n    d[1] := x / 2", "x: u64 in 0..100", "result <= 50", "frame var d: [2]u32\n    f(d, x)\n    let r: u32 = d[1]\n    return u64(r)", "result <= 48"),
    ("mut m: [2]u64", "m == [old(m)[0], old(m)[1] / 2], m[1] <= old(m)[1]", "let v: u64 = m[1]\n    m[1] := v / 2", "x: u64 in 0..100", "result <= x",
     "frame var d: [2]u64\n    d[0] := 1\n    d[1] := x\n    f(d)\n    let r: u64 = d[1]\n    return r", "result < x"),
    ("out o: Pair, x: u64", "o.lo == x, o.hi == x / 2, o.hi <= o.lo", "o.lo := x\n    o.hi := x / 2", "out o: Pair, x: u64", "o.lo == x, o.hi == x / 2, o.hi <= o.lo", "f(o, x)", "o.lo == x, o.hi == x / 2, o.hi < o.lo"),
    ("out o: Pair, x: u64", "o.lo == x, o.hi == x / 2, o.hi <= o.lo", "o.lo := x\n    o.hi := x / 2", "out o: Pair, x: u64", "o.lo == x, o.hi == x / 2, o.hi <= x", "return f(o, x)", "o.lo == x, o.hi == x / 2, o.hi < x"),
]

# Every `requires` line of `one-kind-of-assertion.md` Section 1 (plus `spec fn` and dynamic index):
# (given; requires; body; true ensures; false-by-1 ensures; caller given; good caller requires; bad-by-1 caller requires; call args)
ASKS = [
    ("x: u64", "x < 9", "return x + 1", "result < 10", "result < 9", "x: u64", "x < 9", "x < 10", "x"),
    ("x: u64", "x >= 3", "return x - 3", "result + 3 == x", "result + 4 == x", "x: u64", "x >= 3", "x >= 2", "x"),
    ("x: u64, y: u64", "x + 2 * y <= 100", "return x + y + y", "result <= 100", "result <= 99", "x: u64, y: u64", "x <= 50, y <= 25", "x <= 51, y <= 25", "x, y"),
    ("b: []u8", "b.len > 0", "return u64(b[0])", "result < 256", "result < 255", "b: []u8", "b.len >= 1", "b.len >= 0", "b"),
    ("a: [8]u32", "a[3] < 9", "let v: u32 = a[3]\n    return u64(v) + 1", "result < 10", "result < 9", "a: [8]u32", "a[3] < 9", "a[3] < 10", "a"),
    ("mut m: [4]u32", "m[1] < 9", "let v: u32 = m[1]\n    m[1] := v + 1", "m == old(m) with [1: old(m)[1] + 1], m[1] < 10", "m == old(m) with [1: old(m)[1] + 1], m[1] < 9",
     "mut m: [4]u32", "m[1] < 9", "m[1] < 10", "m"),
    ("x: u64", "x != 0", "return x - 1", "result + 1 == x", "result + 2 == x", "x: u64", "x != 0", "x >= 0", "x"),
    ("x: vartime u64, y: vartime u64", "x < 5 || y < 5", "if x < 5 { return x }\n    return y", "result < 5", "result < 4",
     "x: vartime u64, y: vartime u64", "x < 5 || y < 5", "x < 6 || y < 5", "x, y"),
    ("x: u64, y: u64", "x * y < 100", "return x *% y", "result < 100", "result < 99", "x: u64, y: u64", "x < 10, y < 10", "x <= 10, y <= 10", "x, y"),
    ("x: u64", "x % 4 == 0", "return x & 3", "result == 0", "result == 1", "x: u64 in 0..100", "x % 4 == 0", "x % 2 == 0", "x"),
    ("a: [8]u32, x: u64", "x < a[3]", "let v: u32 = a[3]\n    return u64(v) - x", "result >= 1", "result >= 2", "a: [8]u32, x: u64", "x + 1 <= a[3]", "x <= a[3]", "a, x"),
    ("a: [8]u32", "a[3] >= 2", "let v: u32 = a[3]\n    return u64(v) - 2", "result + 2 == a[3]", "result + 3 == a[3]", "a: [8]u32", "a[3] >= 2", "a[3] >= 1", "a"),
    ("a: [8]u32, x: u64", "a[3] < x", "let v: u32 = a[3]\n    return x - u64(v)", "result >= 1", "result >= 2", "a: [8]u32, x: u64", "a[3] + 1 <= x", "a[3] <= x", "a, x"),
    ("a: [8]u32", "a[3] + a[4] < 9", "let u: u32 = a[3]\n    let v: u32 = a[4]\n    return u64(u) + u64(v)", "result < 9", "result < 8", "a: [8]u32", "a[3] < 4, a[4] < 6", "a[3] < 4, a[4] < 7", "a"),
    ("a: [8]u32", "a[3] != 0", "let v: u32 = a[3]\n    return u64(v) - 1", "result + 1 == a[3]", "result + 2 == a[3]", "a: [8]u32", "a[3] != 0", "a[3] >= 0", "a"),
    ("b: []u8", "b[0] < 9", "return u64(b[0]) + 1", "result < 10", "result < 9", "b: []u8", "b[0] < 9", "b[0] < 10", "b"),
    ("mut m: [4]u32, x: u64 in 0..1000", "m[1] < x", "let v: u32 = m[1]\n    m[1] := v + 1", "m == old(m) with [1: old(m)[1] + 1], m[1] <= x", "m == old(m) with [1: old(m)[1] + 1], m[1] < x",
     "mut m: [4]u32, x: u64 in 0..1000", "m[1] + 1 <= x", "m[1] <= x", "m, x"),
    ("b: []u8", "b.u16(2) < 9", "let v: u16 = b.u16(2)\n    return u64(v) + 1", "result < 10", "result < 9", "b: []u8", "b.u16(2) < 9", "b.u16(2) < 10", "b"),
    ("a: [8]u32, x: u64", "x == a[1]", "return x", "result == a[1]", "result == a[0]", "a: [8]u32, x: u64", "x == a[1]", "x <= a[1]", "a, x"),
    ("x: vartime u64, y: vartime u64", "if x < 5 { y < 5 } else { y < 9 }", "if x < 5 { return y + 4 }\n    return y", "result < 9", "result < 8",
     "x: vartime u64, y: vartime u64", "if x < 5 { y < 5 } else { y < 9 }", "if x < 5 { y < 6 } else { y < 9 }", "x, y"),
    ("a: [8]u32, x: u64", "twice(x) <= a[0]", "return x + x", "result <= a[0]", "result < a[0]", "a: [8]u32, x: u64", "2 * x <= a[0]", "2 * x <= a[0] + 1", "a, x"),
    ("b: []vartime u8, x: vartime u64", "b[x] < 9", "return u64(b[x]) + 1", "result < 10", "result < 9", "b: []vartime u8, x: vartime u64", "b[x] < 9", "b[x] < 10", "b, x"),
]

INVARIANTS = [
    # `for` loop maintaining an element bound on a `mut` parameter array while modifying it (other elements stay as they were)
    ("mut m: [4]u32, n: vartime u64 in 0..9", "m[1] == 0",
     "for i in 0..n\n        invariant m[1] == i, m[1] < 9\n    {\n        let v: u32 = m[1]\n        m[1] := v + 1\n    }\n    let r: u32 = m[1]\n    return u64(r)",
     "m == old(m) with [1: n], result < 9", "m == old(m) with [1: n], result < 8", False),
    # `while` loop maintaining an element bound and using the written element in `decreases`
    ("mut m: [4]vartime u32", "m[1] < 9",
     "while m[1] > 0\n        invariant m[1] <= old(m)[1]\n        decreases m[1]\n    {\n        let v: vartime u32 = m[1]\n        m[1] := v - 1\n    }\n    let r: vartime u32 = m[1]\n    return u64(r)",
     "m == old(m) with [1: 0], result == 0", "m == old(m) with [1: 0], result == 1", True),
    # `mut` byte-array view `d.u64(8) <= x` across a loop
    ("mut d: [16]u8, x: u64 in 0..1000", "",
     "d.u64(8) := 0\n    for i in 0..4\n        invariant d.u64(8) <= x\n    {\n        d.u64(8) := x / 2\n    }\n    let r: u64 = d.u64(8)\n    d.u64(0) := x\n    d.u64(8) := 0\n    return r",
     "d == le_bytes(8, [x, 0]), result <= x", "d == le_bytes(8, [x, 0]), result < x", False),
    # Local stack buffer element invariant (`s[2] < 9`) on non-`vartime` data
    ("x: u64 in 0..4", "",
     "var s: [4]u32\n    s[0] := 0\n    s[1] := 0\n    s[2] := u32(x)\n    s[3] := 0\n    for i in 0..4\n        invariant s[2] <= x + i, s[2] < 9\n    {\n        let v: u32 = s[2]\n        s[2] := v + 1\n    }\n    let r: u32 = s[2]\n    return u64(r)",
     "result < 9", "result < 7", False),
    # `join invariant` over a written element on two branches
    ("c: vartime u64", "",
     "var d: [2]u64\n    d[1] := 0\n    if c == 0 {\n        d[0] := 3\n    } else {\n        d[0] := 7\n    }\n    join invariant d[0] < 8\n    return d[0]",
     "result < 8", "result < 7", False),
]


def function(head, given, says, body, stack=0, asks="", vartime_ret=None):
    vt = ("vartime" in given) if vartime_ret is None else vartime_ret
    back = "" if "result" not in says else " -> vartime u64" if vt else " -> u64"
    req = f"    requires {asks}\n" if asks else ""
    return f"{head}({given}){back}\n{req}    ensures {says}\n    stack({stack})\n{{\n    {body}\n}}\n"


class Assertions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.enterClassContext(mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"}))
        cls.dir = Path(cls.enterClassContext(tempfile.TemporaryDirectory(prefix="ode_assertions_")))

    def pack(self, text, name, arch):
        path = self.dir / "t.ode"
        path.write_text(text, encoding="utf-8")
        return ode_audit.pack_verified(str(path), str(self.dir / "t.o"), fn_name=name, target=arch, verifier="both")

    def tried(self, what, right, wrong, name):
        for arch in ARCHES:
            with self.subTest(what, arch=arch):
                self.assertEqual(self.pack(right, name, arch)["verdict"], "shown")
                with self.assertRaises(ode_audit.PackProofError): self.pack(wrong, name, arch)

    def test_what_a_function_promises(self):
        for given, req_or_eq, body, says, false in PROMISES:
            is_req = req_or_eq in ("b.len > 0", "b.len >= 2 && b[1] == 0")
            asks = req_or_eq if is_req else ""
            equal = "" if is_req else req_or_eq
            right, wrong = (DEFINITIONS + function('extern "C" fn f', given, ", ".join(filter(None, (equal, p))), body, asks=asks) for p in (says, false))
            self.tried(says, right, wrong, "f")

    def test_what_a_function_asks_and_a_caller_meets(self):
        import ode_tool
        # Opening example of Section 1 (`copied`)
        copied_ok = (
            'extern "C" fn copied(h: [8]u32, n: vartime u64) -> u64\n'
            '    requires n != 0\n'
            '    ensures result <= h[3]\n'
            '    stack(0)\n'
            '{\n'
            '    let bound: u32 = h[3]\n'
            '    return select(n <= u64(bound), n - 1, u64(bound))\n'
            '}\n'
        )
        self.tried("copied(n != 0, result <= h[3])", copied_ok, copied_ok.replace("result <= h[3]", "result < h[3]"), "copied")

        for given, asks, body, says, false, c_given, c_good, c_bad, c_args in ASKS:
            # 1. Callee relies on `asks` (true vs false-by-1)
            right, wrong = (DEFINITIONS + function('extern "C" fn f', given, p, body, asks=asks) for p in (says, false))
            self.tried(f"callee requires {asks}", right, wrong, "f")
            # Concrete execution check via `run_refute` on x86_64
            src_p = self.dir / "ref.ode"
            src_p.write_text(right, encoding="utf-8")
            _, ref_res = ode_tool.run_refute(str(src_p), ["f"], target="x86_64", cases=16)
            self.assertEqual([v["status"] for v in ref_res.values()], ["not refuted"], (asks, ref_res))
            # 2. Caller discharges `asks` at a call / tail call (good vs bad-by-1)
            ret_kw = "return " if "result" in says else ""
            callee = function("fn f", given, says, body, asks=asks)
            c_right = DEFINITIONS + callee + function('extern "C" fn g', c_given, says, f"{ret_kw}f({c_args})", 64, asks=c_good)
            c_wrong = DEFINITIONS + callee + function('extern "C" fn g', c_given, says, f"{ret_kw}f({c_args})", 64, asks=c_bad)
            self.tried(f"caller meets {asks}", c_right, c_wrong, "g")

    def test_what_an_invariant_says_of_a_written_array(self):
        for given, asks, body, says, false, vt_ret in INVARIANTS:
            right, wrong = (DEFINITIONS + function('extern "C" fn f', given, p, body, 64, asks=asks, vartime_ret=vt_ret) for p in (says, false))
            self.tried(f"invariant: {says}", right, wrong, "f")

    def test_trace_discipline_on_choices_and_written_places(self):
        # Under `a-choice-is-a-fact`, branchless `select` over a choice in `requires` holds even on values kept out of the trace,
        # whereas branching on them (`if x < 5`) or branching on a written local element carrying them after a loop is refused.
        ok_choice = function('extern "C" fn f', "x: u64, y: u64", "result < 5", "return select(x < y, x, y)", asks="x < 5 || y < 5")
        bad_choice_branch = function('extern "C" fn f', "x: u64, y: u64", "result < 5", "if x < 5 { return x }\n    return y", asks="x < 5 || y < 5")
        bad_place = (
            'extern "C" fn f(x: u64 in 0..4) -> u64\n'
            '    ensures result < 9\n'
            '    stack(64)\n'
            '{\n'
            '    var s: [4]u32\n'
            '    s[0] := u32(x)\n'
            '    s[1] := 0\n    s[2] := 0\n    s[3] := 0\n'
            '    for i in 0..2 invariant s[0] < 9 { let v: u32 = s[0]\n s[0] := v }\n'
            '    if s[0] == 0 { return 1 }\n'
            '    return 2\n'
            '}\n'
        )
        for arch in ARCHES:
            with self.subTest(label="ok_choice", arch=arch):
                self.assertEqual(self.pack(ok_choice, "f", arch)["verdict"], "shown")
            for label, code in (("choice_branch", bad_choice_branch), ("place", bad_place)):
                with self.subTest(label=label, arch=arch), self.assertRaisesRegex(Exception, "trace"):
                    self.pack(code, "f", arch)

    def test_what_a_caller_relies_on(self):
        for given, says, body, g2, s2, b2, false in CALLS:
            right, wrong = (DEFINITIONS + function("fn f", given, says, body) + function('extern "C" fn g', g2, p, b2, 128) for p in (s2, false))
            self.tried(f"{says} so {s2}", right, wrong, "g")

    def test_what_a_promise_cannot_speak_of(self):
        for given, equal, body, says, why in (
            ("out d: [2]u64, x: u64", "d == [x, x]", "d[0] := x\n    d[1] := x", "d[2] <= x", "exceeds buffer size"),
            ("out d: [2]u64, x: u64 in 0..2", "d == [x, x]", "d[0] := x\n    d[1] := x", "d[x] <= x", "named by its elements at numbers"),
            ("out d: [2]u64, x: u64", "d == [x, x]", "d[0] := x\n    d[1] := x", "old(d)[1] <= x", "can only refer to a `mut` parameter")):
            with self.subTest(says), self.assertRaisesRegex(Exception, why):
                self.pack(DEFINITIONS + function('extern "C" fn f', given, f"{equal}, {says}", body), "f", "x86_64")


if __name__ == "__main__":
    unittest.main()
