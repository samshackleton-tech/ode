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


def function(head, given, says, body, stack=0):
    back = "" if "result" not in says else " -> vartime u64" if "vartime" in given else " -> u64"
    return f"{head}({given}){back}\n    ensures {says}\n    stack({stack})\n{{\n    {body}\n}}\n"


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
        for given, equal, body, says, false in PROMISES:
            right, wrong = (DEFINITIONS + function('extern "C" fn f', given, ", ".join(filter(None, (equal, p))), body) for p in (says, false))
            self.tried(says, right, wrong, "f")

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
