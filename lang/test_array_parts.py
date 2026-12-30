#!/usr/bin/env python3
"""A word array promised in parts (`paper/PROPOSALS/word-arrays-in-parts.md`).

`ensures a[0..8] == f(...), a[8..16] == g(...)`. The front end asks that the clauses about one array, in the
order written, make up the whole array. Both verifiers check each clause where the function returns, and at a
call each clause gives the caller one fact about the words it speaks of."""
import ctypes
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in (HERE, ROOT / "proof-core", ROOT / "core", ROOT / "kcheck", ROOT / "arm64", ROOT / "advice"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode_audit
import ode_canon
import ode_tool
import ode_unified
import ode2_acc
import ode2_parse
import ode2_type
import prove
import statement

ARCHES = ("x86_64", "arm64")
TABLES = {"x86_64": ROOT / "core" / "x86.tab", "arm64": ROOT / "arm64" / "arm64.tab"}
VERIFIERS = {"lean": ROOT / "proof-core" / ".lake" / "build" / "bin" / "accord-verify-lean",
             "accord-verify-rust": ROOT / "proof-core" / "verify2-rs" / "target" / "release" / "accord-verify-rust"}

# One array in two parts, through two levels of calls: `chain` lends all of its own array to `both`, and `run`
# lends an array in its frame that it wrote just before, so `old(a)` is what the array held at the call.
TWO = """\
spec fn bump(a: [8]u32, k: nat) -> [8]u32 { [a[i] +% u32(k) for i in 0..8] }
spec fn twice(a: [8]u32, k: nat) -> [8]u32 {
    let x = bump(a, k)
    bump(x, 3)
}
spec fn low(a: [16]u32) -> [8]u32 { [a[i] for i in 0..8] }
spec fn high(a: [16]u32) -> [8]u32 { [a[8 + i] for i in 0..8] }

fn both(mut a: [16]u32, k: vartime u32)
    ensures a[0..8] == bump(low(old(a)), k), a[8..16] == bump(high(old(a)), k)
    stack(0)
{
    let kk: u64 = k | (k << 32)
    let v = unpacklo64(u64_to_vec(kk), u64_to_vec(kk))
    let a0 = a.u32x4(0)
    let a1 = a.u32x4(16)
    let a2 = a.u32x4(32)
    let a3 = a.u32x4(48)
    a.u32x4(0) := a0 +% v
    a.u32x4(16) := a1 +% v
    a.u32x4(32) := a2 +% v
    a.u32x4(48) := a3 +% v
}

fn chain(mut a: [16]u32, k: vartime u32)
    ensures a[0..8] == twice(low(old(a)), k), a[8..16] == twice(high(old(a)), k)
    stack(64)
{
    both(a, k)
    both(a, 3)
}

extern "C" fn run(out dst: [16]u32, src: [16]u32, k: vartime u64 in 0..4294967296)
    ensures dst[0..8] == twice(high(src), k), dst[8..16] == twice(low(src), k)
    needs(x86_64: avx)
    stack(256)
{
    var a: [16]u32 align(8)
    unroll i in 0..4 { a.u32x4(16 * i) := src.u32x4((16 * i + 32) % 64) }
    chain(mut a, k)
    unroll i in 0..4 { dst.u32x4(16 * i) := a.u32x4(16 * i) }
}
"""

# Four parts, two of which begin at an odd word: in the frame of `again` that is the middle of an 8-byte cell.
# `again` also lends pieces of its own arrays that do not begin at word 0.
FOUR = """\
spec fn three(a: [3]u32, k: nat) -> [3]u32 { [a[i] +% u32(k) for i in 0..3] }
spec fn five(a: [5]u32, k: nat) -> [5]u32 { [a[i] +% u32(k + 5) for i in 0..5] }

fn four(out dst: [16]u32, a: [16]u32, k: vartime u32)
    ensures dst[0..3] == three([a[i] for i in 0..3], k),
            dst[3..8] == five([a[3 + i] for i in 0..5], k),
            dst[8..13] == five([a[8 + i] for i in 0..5], k),
            dst[13..16] == three([a[13 + i] for i in 0..3], k)
    stack(0)
{
    unroll i in 0..3 { dst.u32(4 * i) := a.u32(4 * i) +% k }
    unroll i in 3..13 { dst.u32(4 * i) := a.u32(4 * i) +% k +% 5 }
    unroll i in 13..16 { dst.u32(4 * i) := a.u32(4 * i) +% k }
}

extern "C" fn again(out dst: [32]u32, a: [32]u32, k: vartime u64 in 0..4294967296)
    ensures dst[0..3] == three(three([a[i] for i in 0..3], k), 7),
            dst[3..8] == five(five([a[3 + i] for i in 0..5], k), 7),
            dst[8..13] == five(five([a[8 + i] for i in 0..5], k), 7),
            dst[13..16] == three(three([a[13 + i] for i in 0..3], k), 7),
            dst[16..19] == three([a[16 + i] for i in 0..3], 9),
            dst[19..24] == five([a[19 + i] for i in 0..5], 9),
            dst[24..29] == five([a[24 + i] for i in 0..5], 9),
            dst[29..32] == three([a[29 + i] for i in 0..3], 9)
    stack(256)
{
    var t: [32]u32 align(8)
    four(out t + 64, a, k)
    four(dst, t + 64, 7)
    four(dst + 64, a + 64, 9)
}
"""


def two_model(src, k):
    out = [(w + k + 3) % 2**32 for w in src]
    return out[8:] + out[:8]


def four_model(a, k):
    return [(w + k + (5 if 3 <= i < 13 else 0)) % 2**32 for i, w in enumerate(a)]


def again_model(a, k):
    return four_model(four_model(a[:16], k), 7) + four_model(a[16:], 9)


def pack(folder, source, fn, arch):
    path, obj = Path(folder) / "m.ode", Path(folder) / f"{fn}-{arch}.o"
    path.write_text(source, encoding="utf-8")
    return obj, ode_audit.pack_verified(str(path), str(obj), fn_name=fn, target=arch, verifier="both")


def verdicts(arch, rows, proof):
    """What each verifier says of a statement given as lines: {name: (accepted, its words)}."""
    out = {}
    with tempfile.TemporaryDirectory(prefix="ode_parts_") as td:
        st, pf = Path(td) / "s", Path(td) / "p"
        st.write_text("\n".join(rows) + "\n", encoding="utf-8")
        pf.write_text(proof, encoding="utf-8")
        for name, exe in VERIFIERS.items():
            r = subprocess.run([str(exe), "--statement", str(st), str(pf)], capture_output=True, text=True)
            out[name] = (r.returncode == 0, (r.stdout + r.stderr).strip())
    return out


def type_check(source):
    return ode2_type.check_module(ode2_parse.parse_ode2(source, src="m.ode"))


class TestArrayParts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cache = os.environ.get("ODE_PROOF_CACHE")
        os.environ["ODE_PROOF_CACHE"] = "0"

    @classmethod
    def tearDownClass(cls):
        if cls.cache is None:
            os.environ.pop("ODE_PROOF_CACHE", None)
        else:
            os.environ["ODE_PROOF_CACHE"] = cls.cache

    def test_01_shown_by_both_verifiers_and_run_on_the_machine(self):
        words = [(i * 0x9E3779B9 + 0xFFFFFFF0) % 2**32 for i in range(32)]
        for source, fn, count, model in ((TWO, "run", 16, two_model), (FOUR, "again", 32, again_model)):
            for arch in ARCHES:
                with self.subTest(fn=fn, arch=arch), tempfile.TemporaryDirectory(prefix="ode_parts_") as td:
                    obj, res = pack(td, source, fn, arch)
                    self.assertEqual(res["verdict"], "shown", res)
                    if platform.system() != "Linux" or arch != platform.machine():
                        continue
                    so = obj.with_suffix(".so")
                    subprocess.run(["gcc", "-shared", "-o", str(so), str(obj)], check=True)
                    call = getattr(ctypes.CDLL(str(so)), res["symbol"])
                    call.argtypes, call.restype = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64], None
                    array = ctypes.c_uint32 * count
                    for k in (0, 1, 0x80000000, 0xFFFFFFFF):
                        out, src = array(), array(*words[:count])
                        call(out, src, k)
                        self.assertEqual(list(out), model(words[:count], k), (fn, k))

    def test_02_one_contract_id_for_one_promise(self):
        head = "spec fn f(a: [8]u32) -> [8]u32 { [a[i] for i in 0..8] }\nspec fn g(a: [8]u32) -> [4]u32 { [a[i] for i in 0..4] }\n"
        body = "\n    stack(0)\n{\n    let v = a.u32x4(0)\n    let w = a.u32x4(16)\n    a.u32x4(0) := v\n    a.u32x4(16) := w\n}\n"
        def cid(ensures, before=""):
            return ode_canon.canonicalize_ode(before + head + "fn m(mut a: [8]u32)\n    " + ensures + body, fn_name="m")["contract_id"]
        whole = cid("ensures a == f(old(a))")
        for same in ("ensures a[0..8] == f(old(a))", "ensures a[..8] == f(old(a))", "ensures a[0..] == f(old(a))"):
            self.assertEqual(cid(same), whole, same)
        parts = cid("ensures a[0..4] == g(old(a)), a[4..8] == g(old(a))")
        self.assertNotEqual(parts, whole)
        for same in ("ensures a[..4] == g(old(a)), a[4..] == g(old(a))",
                     "ensures a[0..4] == g(old(a))\n    ensures a[4..8] == g(old(a))",
                     "ensures a[0..4] == g(old(a)) && a[4..8] == g(old(a))"):
            self.assertEqual(cid(same), parts, same)
        self.assertEqual(cid("ensures a[0..HALF] == g(old(a)), a[HALF..2 * HALF] == g(old(a))", "const HALF: u64 = 4\n"), parts)

    def test_03_a_canonical_contract_lists_the_parts_in_the_order_of_the_array(self):
        # As text, `a0[16..` comes before `a0[8..`; read back, that order would be refused.
        parts = ", ".join(f"a[{8 * i}..{8 * i + 8}] == f(old(a), {i})" for i in range(4))
        source = ("spec fn f(a: [32]u32, i: nat) -> [8]u32 { [a[8 * i + j] for j in 0..8] }\n"
                  f"fn m(mut a: [32]u32)\n    ensures {parts}\n    stack(0)\n{{\n"
                  "    unroll i in 0..8 { a.u32x4(16 * i) := a.u32x4(16 * i) }\n}\n")
        canon = ode_canon.canonicalize_ode(source, fn_name="m")["canonical"]
        self.assertEqual([int(n) for n in re.findall(r"ensures a0\[(\d+)\.\.", canon)], [0, 8, 16, 24])
        self.assertRegex(ode_canon.contract_id(canon.encode()), ode_canon.B32_RE)
        lines = canon.splitlines()
        first = next(i for i, ln in enumerate(lines) if "ensures a0[0.." in ln)
        lines[first], lines[first + 1] = lines[first + 1], lines[first]
        for read in (ode_canon.canonicalize, ode2_acc.parse_acc_file):
            with self.assertRaisesRegex((ValueError, ode2_acc.AccErr), r"no clause before this one speaks of the elements 0\.\.8 of `a0`"):
                read("\n".join(lines) + "\n")

    def test_04_the_front_end_says_which_words(self):
        head = ("spec fn f(a: [16]u32) -> [8]u32 { [a[i] for i in 0..8] }\n"
                "spec fn whole(a: [16]u32) -> [16]u32 { a }\n"
                "spec fn bytes8(a: [16]u8) -> [8]u8 { [a[i] for i in 0..8] }\n")
        def said(ensures, params="mut a: [16]u32, n: vartime u64"):
            with self.assertRaises(ode2_type.Ode2TypeErr, msg=ensures) as cm:
                type_check(head + f"fn m({params})\n    ensures {ensures}\n    stack(0)\n{{\n}}\n")
            return str(cm.exception)
        cases = {
            # a gap, at the end, in the middle, and at the start (which is also what a wrong order looks like)
            "a[0..8] == f(old(a))": "no clause speaks of the elements 8..16 of `a`",
            "a[0..8] == f(old(a)), a[12..16] == f(old(a))": "no clause before this one speaks of the elements 8..12 of `a`",
            "a[8..16] == f(old(a)), a[0..8] == f(old(a))": "no clause before this one speaks of the elements 0..8 of `a`",
            # an overlap, and all of it beside a part
            "a[0..8] == f(old(a)), a[4..16] == f(old(a))": "the elements 4..8 of `a` are promised twice (see line 5)",
            "a == whole(old(a)), a[0..8] == f(old(a)), a[8..16] == f(old(a))": "`a` is promised whole (line 5) and in parts",
            "a[0..8] == f(old(a)), a[8..16] == f(old(a)), a[0..16] == whole(old(a))": "`a` is promised whole (line 5) and in parts",
            # bounds
            "a[0..8] == f(old(a)), a[8..n] == f(old(a))": "`ensures a[LO..HI] == ...` needs constant bounds",
            "a[0..8] == f(old(a)), a[8..17] == f(old(a))": "`a[8..17]` is not a part of `a`, whose elements are 0..16",
            "a[0..0] == f(old(a)), a[0..16] == f(old(a))": "`a[0..0]` is not a part of `a`",
            # what the array held before the call is `old(a)`, as in a clause about all of it
            "a[0..8] == f(a), a[8..16] == f(old(a))": "write `old(a)`",
            # how many words a definition gives
            "a[0..12] == f(old(a)), a[12..16] == f(old(a))": "`a[0..12]` has 12 words, and `f` gives 8",
            "a == f(old(a))": "`a` has 16 words, and `f` gives 8",
        }
        for ensures, words in cases.items():
            with self.subTest(ensures=ensures):
                self.assertIn(words, said(ensures))
        self.assertIn("only an array of numbers can be", said("b[0..1] == f(a), b[1..2] == f(a)", "out b: [2][8]u32, a: [16]u32"))

    def test_05_changed_lines_are_refused_where_the_change_matters(self):
        """The statement of `both` and of `chain`, which calls it, with one change at a time and the proof as it was.
        Both verifiers refuse each, in the same function."""
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory(prefix="ode_parts_") as td:
                rows, proof = self.job(td, TWO, ["both", "chain"], arch)
                rows.append("def nothing a = (call le_bytes (num 4) (each (num 0) i (num 0) (num 0)))")
                for name, (ok, words) in verdicts(arch, rows, proof).items():
                    self.assertTrue(ok, (name, words))
                lent, mine = self.promises(rows, "both"), self.promises(rows, "chain")
                for at in (lent, mine):
                    self.assertEqual([self.part_of(rows[i])[1:3] for i in at], [(0, 32), (32, 64)])
                run, _, _, says = self.part_of(rows[lent[1]])
                def second(first, count, name=run, value=says):
                    new = f"ensures {name} (num {first}) (num {first + count}) {value}"
                    return rows[:lent[1]] + [new] + rows[lent[1] + 1:]
                swapped = list(rows)
                for i, j in (mine, mine[::-1]):
                    swapped[i] = self.saying(rows[i], rows[j])
                last = 2**64 - 4
                cases = {
                    "a size that is not whole words": ("both", second(32, 30)),
                    "a first byte that is not a word's": ("both", second(34, 28)),
                    "a part past the end": ("both", second(48, 32)),
                    "a first byte near the largest number": ("both", second(last, 32)),
                    "a size near the largest number": ("both", second(32, last)),
                    "another run's name": ("both", second(32, 32, "other")),
                    # true where `both` returns, and of no use to a caller
                    "an empty part": ("chain", second(32, 0, value=f"(call nothing (name {run}))")),
                    "the two parts taken for each other": ("chain", swapped),
                }
                for what, (where, lines) in cases.items():
                    with self.subTest(what=what):
                        for name, (ok, words) in verdicts(arch, lines, proof).items():
                            self.assertFalse(ok, (name, what))
                            self.assertTrue(words.startswith("refused"), (name, words))
                            self.assertRegex(words, rf"in `?{where}`?\)?$", (name, words))
                # (a promise less, and the line of the proof that says how it is shown)
                silent, shorter = rows[:lent[1]] + rows[lent[1] + 1:], self.without_last_promise(proof, "both")
                for name, (ok, words) in verdicts(arch, silent, shorter).items():
                    self.assertFalse(ok, name)
                    self.assertRegex(words, r"^refused(?s:.*)in `?chain`?\)?$", (name, words))
                # A gap is the front end's to refuse, not the verifiers': nothing false follows from it, and the
                # caller may still promise the words that a line does speak of.
                half = [r for i, r in enumerate(rows) if i not in (lent[1], mine[1])]
                for name, (ok, words) in verdicts(arch, half, self.without_last_promise(shorter, "chain")).items():
                    self.assertTrue(ok, (name, words))

    def test_06_a_wrong_value_in_the_second_part_at_the_return(self):
        for arch in ARCHES:
            with self.subTest(arch=arch), tempfile.TemporaryDirectory(prefix="ode_parts_") as td:
                rows, proof = self.job(td, TWO, ["both"], arch)
                self.assertTrue(all(ok for ok, _ in verdicts(arch, rows, proof).values()))
                first, second = self.promises(rows, "both")
                wrong = rows[:second] + [self.saying(rows[second], rows[first])] + rows[second + 1:]
                for name, (ok, words) in verdicts(arch, wrong, proof).items():
                    self.assertFalse(ok, name)
                    self.assertIn("the words that the array holds are not seen to be the ones that it says", words)

    def test_07_a_counterexample_names_the_part(self):
        wrong = TWO.replace("both(a, 3)\n}", "both(a, 4)\n}")
        self.assertNotEqual(wrong, TWO)
        with tempfile.TemporaryDirectory(prefix="ode_parts_") as td:
            path = Path(td) / "m.ode"
            path.write_text(wrong, encoding="utf-8")
            res = ode_tool.run_check(str(path), fn_names=["run"], target="x86_64")
        self.assertNotEqual(res["verdict"], "shown")
        self.assertIn("words of `a[0..8]` differ", str(res))

    # --- helpers

    def job(self, folder, source, fns, arch):
        """The statement and a proof of `fns` (called functions first), as the prover writes them."""
        path = Path(folder) / "m.ode"
        path.write_text(source, encoding="utf-8")
        parsed = ode_unified.parse_unified(source, str(path), target=arch)
        _, compiled = ode_tool.compile_source(str(path), fns, target=arch, parsed=parsed)
        self.assertEqual([c["symbol"] for c in compiled], fns)
        spec, _ = ode_unified.extract_spec(parsed, target_key=arch, include_calling=True, fn_names=fns, src=str(path))
        targets = []
        for c in compiled:
            obj = Path(folder) / f"{c['symbol']}.o"
            obj.write_bytes(c["elf"])
            targets.append((str(obj), c["symbol"], c["places"].get(c["symbol"], "")))
        st, pf = str(Path(folder) / "job.statement"), str(Path(folder) / "job.proof")
        prove.prove(spec, targets, st, pf)
        return Path(st).read_text().splitlines(), Path(pf).read_text()

    def without_last_promise(self, proof, fn):
        """The proof without the line that says how the last promise of `fn` is shown."""
        before, own = proof.split(f"for {fn}\n")
        own, *after = own.split("for ", 1)
        lines = own.splitlines()
        self.assertIn(lines[-1], ("t words", "t value"))
        return before + f"for {fn}\n" + "".join(x + "\n" for x in lines[:-1]) + "".join("for " + x for x in after)

    def part_of(self, row):
        """What a line of a promise says: the array, from which byte to before which, and what these are."""
        a, first, end, says = re.fullmatch(r"ensures (\S+) \(num (\d+)\) \(num (\d+)\) (.+)", row).groups()
        return a, int(first), int(end), says

    def saying(self, row, other):
        """The first line, with what the other one says."""
        a, first, end, _ = self.part_of(row)
        return f"ensures {a} (num {first}) (num {end}) {self.part_of(other)[3]}"

    def promises(self, rows, fn):
        """The numbers of the lines in which `fn` promises an array."""
        begins = [i for i, r in enumerate(rows) if r.startswith("fn ")] + [len(rows)]
        at = next(k for k, i in enumerate(begins[:-1]) if rows[i] == f"fn {fn}")
        return [i for i in range(begins[at], begins[at + 1]) if rows[i].startswith("ensures ")]


if __name__ == "__main__":
    unittest.main()
