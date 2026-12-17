#!/usr/bin/env python3
"""Compare the Lean arithmetic rule (Arithmetic.lean) with ../kcheck/varith.py
on generated proofs and variants. Also replay the guide's worked example.

    python3 test_arith.py        (skipped where Lean's `lake` is not installed)

A proof goes to the Lean program as text (ArithMain.lean says how). A step there also names the number it
divides by; here that is the greatest number dividing the step's multiples, which is what varith.py divides by."""
import json, os, random, shutil, subprocess, sys, time, unittest
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
KCHECK = os.path.join(HERE, "..", "kcheck")
sys.path.insert(0, KCHECK)
import klin, kprove, varith
import built

LAKE = shutil.which("lake") or (os.path.expanduser("~/.elan/bin/lake") if os.path.exists(os.path.expanduser("~/.elan/bin/lake")) else None)


def text(proof):
    """A proof (rows it starts from, steps) as the Lean program reads it."""
    starts, steps = proof
    names = sorted({n for c, _ in starts for n in c})
    out = [" ".join(["r", str(k)] + [str(c.get(n, 0)) for n in names]) for c, k in starts]
    rows = [(dict(c), k) for c, k in starts]
    for i, a, j, b in steps:
        d = 1
        if rows is not None and all(isinstance(x, int) for x in (i, a, j, b)) and a > 0 and b > 0 and 0 <= i < len(rows) and 0 <= j < len(rows):
            g = 0
            for n in set(rows[i][0]) | set(rows[j][0]): g = gcd(g, abs(a * rows[i][0].get(n, 0) + b * rows[j][0].get(n, 0)))
            d = max(g, 1)
            rows.append(varith.combine(rows[i], a, rows[j], b))
        else: rows = None                  # a step that is no step: whatever follows it is not reached
        out.append(f"s {i} {a} {j} {b} {d}")
    return "\n".join(out + ["q"]) + "\n"


def first_says(proof):
    starts, steps = proof
    try: return varith.refutes({varith.key(r) for r in starts}, proof)
    except Exception: return False


class ProofOrder(unittest.TestCase):
    def test_first_possible_derivation_does_not_depend_on_hash_order(self):
        # Each system has two contradictions. The first pair in input order wins,
        # including after the prover uses an equality to replace x with y.
        program = """
import json
import prove
from klin import sym
from kprove import derive
x, y = sym('x'), sym('y')
print(json.dumps([derive([x - 4, x - 5, 3 - x]),
                  prove.derive_eq([x - y, y - x, x - 4, y - 5, 3 - y])]))
"""
        expected = [
            [[[{'x': 1}, -4], [{'x': -1}, 3]], [[0, 1, 1, 1]]],
            [[[{'x': 1}, -4], [{'x': -1, 'y': 1}, 0], [{'y': -1}, 3]], [[0, 1, 1, 1], [3, 1, 2, 1]]],
        ]
        for seed in ("0", "1", "2", "3", "random"):
            with self.subTest(seed=seed):
                r = subprocess.run([sys.executable, "-c", program], cwd=HERE,
                                   env=dict(os.environ, PYTHONHASHSEED=seed),
                                   capture_output=True, text=True, check=True)
                self.assertEqual(json.loads(r.stdout), expected)


class Lean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exe = None
        if LAKE:
            env = dict(os.environ, PATH=os.path.dirname(LAKE) + os.pathsep + os.environ["PATH"])
            built.built("arith")
            cls.exe = os.path.join(HERE, ".lake", "build", "bin", "arith")

    def setUp(self):
        if self.exe is None: self.skipTest("no Lean (lake) here")

    def says(self, proofs):
        r = subprocess.run([self.exe], input="".join(text(p) for p in proofs), capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr[-500:])
        letters = r.stdout.split()
        self.assertEqual(len(letters), len(proofs))
        return letters

    def proofs(self):
        rng = random.Random(20261210)
        out = []
        for _ in range(300):
            a, b, c, d = [rng.randint(1, 5) for _ in range(4)]
            k = rng.randint(1, 30)
            sys_rows = [
                klin.Lin((("x0", a), ("x1", b)), -k),
                klin.Lin((("x0", -a), ("x2", c)), -rng.randint(1, 10)),
                klin.Lin((("x1", -b), ("x2", -c)), k - rng.randint(1, 5)),
            ]
            if rng.random() < 0.4:
                sys_rows.append(klin.Lin((("x3", d),), -1))
                sys_rows.append(klin.Lin((("x3", -d),), 1))
            pf = kprove.derive(sys_rows)
            if pf is not None:
                out.append(pf)
        return out

    def test_readme_refutation(self):
        with open(os.path.join(HERE, 'README.md'), encoding='utf-8') as f:
            example = f.read().split('```text\n', 1)[1].split('```', 1)[0]
        self.assertEqual(example.splitlines()[:3], ['r 0 1', 'r 0 0 1', 'r -1 -1 -1'])
        # With the strict inequality gone, x = y = 0 meets every premise.
        possible = example.replace('r -1 -1 -1', 'r 0 -1 -1')
        r = subprocess.run([self.exe], input=example + possible, capture_output=True, text=True, check=True)
        self.assertEqual(r.stdout.split(), ['y', 'n'])

    def test_isolated_integer_bounds(self):
        # The bounds on x admit a rational number but no integer.
        # Neither row can be dropped when looking for a contradiction.
        import prove
        x, y = klin.sym('x'), klin.sym('y')
        for k in (-7, -1, 1, 3, 13):
            with self.subTest(k=k):
                lo, hi = x.scale(2) - k, k - x.scale(2)
                given = [lo, hi, y]
                self.assertEqual(prove._strip_isolated_bounds(given), [lo, hi])
                self.assertIsNone(kprove.derive([lo, hi], limit=2))
                self.assertIsNotNone(kprove.derive([lo, hi], limit=3))
                # Where the endpoints already cross, a single addition
                # suffices. Never insert two extra steps into that proof.
                direct = kprove.derive([lo, hi-1], limit=1)
                self.assertEqual(len(direct[1]), 1)
                self.assertEqual(self.says([direct]), ['y'])
                for solve in (kprove.derive, prove.refutation):
                    proof = solve(given)
                    self.assertIsNotNone(proof)
                    self.assertTrue(varith.refutes({varith.key(kprove.row(r)) for r in given}, proof))
                    self.assertEqual(self.says([proof]), ['y'])
                    self.assertIsNone(solve([lo, hi+1, y]))
                    self.assertIsNone(solve([lo+1, hi, y]))

    def test_generated_linear_proofs(self):
        proofs = self.proofs()
        self.assertGreater(len(proofs), 150)
        letters = self.says(proofs)
        self.assertEqual(letters.count("y"), len(proofs))
        self.assertTrue(all(first_says(p) for p in proofs))

    def test_the_two_say_the_same_of_changed_proofs(self):
        rng = random.Random(20261118)
        proofs = self.proofs()
        changed, kinds = [], {}
        for _ in range(1000):
            starts, steps = rng.choice(proofs)
            starts = [(dict(c), k) for c, k in starts]; steps = [tuple(s) for s in steps]
            kind = rng.choice(["multiplier", "which", "number", "multiple", "left out", "another", "as it is", "zero", "name gone", "row gone"])
            if kind == "multiplier" and steps:
                s = rng.randrange(len(steps)); i, a, j, b = steps[s]; d = rng.choice([1, -1, 2, a])
                steps[s] = (i, a + d, j, b) if rng.random() < 0.5 else (i, a, j, b + d)
            elif kind == "zero" and steps:
                s = rng.randrange(len(steps)); i, a, j, b = steps[s]; steps[s] = rng.choice([(i, 0, j, b), (i, a, j, 0), (i, -a, j, b), (i, a, j, -b)])
            elif kind == "which" and steps:
                s = rng.randrange(len(steps)); i, a, j, b = steps[s]; n = len(starts) + len(steps)
                steps[s] = (rng.randrange(-1, n + 1), a, j, b) if rng.random() < 0.5 else (i, a, rng.randrange(-1, n + 1), b)
            elif kind == "number":
                r = rng.randrange(len(starts)); starts[r] = (starts[r][0], starts[r][1] + rng.choice([1, -1, 2, 255, -(1 << 64), 1 << 64]))
            elif kind == "multiple" and any(c for c, _ in starts):
                r = rng.choice([x for x in range(len(starts)) if starts[x][0]]); n = rng.choice(sorted(starts[r][0]))
                c = dict(starts[r][0]); c[n] += rng.choice([1, -1, c[n]]); starts[r] = ({k: v for k, v in c.items() if v}, starts[r][1])
            elif kind == "name gone" and any(c for c, _ in starts):
                r = rng.choice([x for x in range(len(starts)) if starts[x][0]]); c = dict(starts[r][0]); c.pop(rng.choice(sorted(c))); starts[r] = (c, starts[r][1])
            elif kind == "row gone" and len(starts) > 1: starts.pop(rng.randrange(len(starts)))
            elif kind == "left out" and steps: steps.pop(rng.randrange(len(steps)))
            elif kind == "another": steps = [tuple(s) for s in rng.choice(proofs)[1]]
            kinds[kind] = kinds.get(kind, 0) + 1
            changed.append((starts, steps))
        first = ["y" if first_says(p) else "n" for p in changed]
        lean = self.says(changed)
        differ = [k for k, (a, b) in enumerate(zip(first, lean)) if a != b]
        self.assertEqual(differ, [], f"the two differ on {len(differ)} of {len(changed)}; the first of them: {changed[differ[0]] if differ else None}")
        self.assertGreater(first.count("y"), 50); self.assertGreater(first.count("n"), 400)
        self.assertGreater(len(kinds), 8)

    def test_the_smallest_proofs_and_what_is_no_proof(self):
        def one(lines): return subprocess.run([self.exe], input=lines, capture_output=True, text=True).stdout.split()
        self.assertEqual(one("r -1\nq\n"), ["y"])                                        # -1 >= 0
        self.assertEqual(one("r 0 1\nr -1 -1\ns 0 1 1 1 1\nq\n"), ["y"])                 # x >= 0 and -x - 1 >= 0
        self.assertEqual(one("r -1 2\nr 1 -2\ns 0 1 0 1 4\ns 2 2 1 1 1\nq\n"), ["y"])    # 2x >= 1 rounds to x >= 1; with 1 >= 2x
        self.assertEqual(one("r -1 2\nr 2 -2\ns 0 1 0 1 4\ns 2 2 1 1 1\nq\n"), ["n"])    # 2x >= 1 and 2 >= 2x: x = 1
        self.assertEqual(one("r -1 2\nr 1 -2\ns 0 1 0 1 8\ns 2 2 1 1 1\nq\n"), ["n"])    # 8 does not divide 4
        self.assertEqual(one("r -1 2\nr 1 -2\ns 0 1 0 1 0\nq\n"), ["n"])                 # divided by nothing
        self.assertEqual(one("r -1 1\nq\n"), ["n"])                                      # a name is left
        self.assertEqual(one("q\n"), ["n"])                                              # no row
        self.assertEqual(one("r -1\nx\nq\nr -1\nq\n"), ["n", "y"])                       # a line that is none of the three
        self.assertEqual(one("r -1 0.5\nq\n"), ["n"])
        self.assertEqual(one("r 0 1\nr -1 -1\ns 0 1 1 -1 1\nq\n"), ["n"])
        self.assertEqual(one("r 0 1\nr -1 -1\ns 0 1 2 1 1\nq\n"), ["n"])                 # a row that is not there yet


if __name__ == "__main__":
    unittest.main()
