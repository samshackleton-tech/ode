"""Single unified prover search behavior (quick search escalating to full search automatically).

There is no `--effort` flag, no `--try-harder`, and no `TRY_HARDER` protocol. On every function,
the prover runs its quick search and, where that finds no proof and the long search may (`goes_on`),
runs the long search automatically before reporting to the coder. What is tested:

- when the long search is made after the quick one: after a `need`, or a refusal that only says a guess of
  the prover was wrong; not after a refusal of the function itself;
- a helper with four range tests of the kind `(c -% lo) <= hi - lo`: escalates automatically and is `shown`
  on both machines by both verifiers;
- a function the verifier refuses outright is searched once; one that needs a fact neither search has is
  searched twice and never prints `TRY_HARDER` or `--effort deep`;
- the CLI rejects `--effort` and `--try-harder` cleanly;
- where the quick search stopped early and the long search found no proof either, the coder is told how to
  help the proof cleanly without any offer to try harder.
"""
import contextlib
import io
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import ode_tool
import ode_unified
import prove
import test_fn_per_def as fpd

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

# four ranges, the last below the others, and one number: the quick search does not get through its cases
RANGES = """\
def pick(c) {
    if 100 <= c && c <= 119 then c - 100
    else if 200 <= c && c <= 219 then c - 180
    else if 150 <= c && c <= 169 then c - 110
    else if 10 <= c && c <= 29 then c + 50
    else if c == 5 then 80
    else 255
}

fn pick_of(c: u8) -> u64
    returns pick(c) below 256
    trace depends on nothing
{
    return select((c -% 100) <= 19, c -% 100,
        select((c -% 200) <= 19, c -% 180,
        select((c -% 150) <= 19, c -% 110,
        select((c -% 10) <= 19, c + 50,
        select(c == 5, 80, 255)))))
}
"""
# the verifier refuses outright (trace depends on nothing, yet branches on a[0]): no search gets past that
REFUSED = (
    "def pick_b(a) { if a[0] == 0 then 1 else 2 }\n\n"
    "fn pick_of(a: 16 bytes) -> u64\n"
    "    returns pick_b(a) below 3\n"
    "    trace depends on nothing\n"
    "{\n"
    "    if a[0] == 0 { return 1 }\n"
    "    return 2\n"
    "}\n"
)
# a loop whose `maintains` does not hold again: a fact is lacking, whatever the search
LACKING = """\
def total_from(a, i, acc) {
    if i >= len(a) then acc
    else total_from(a, i + 1, acc + a[i])
}

fn pick_of(a: n bytes, n: number)
    requires n <= 1000
    returns total_from(a, 0, 0)
    trace depends on n
{
    var acc: u64 := 0
    for i in 0..n
        maintains acc <= 99 * i
        maintains total_from(a, 0, 0) == total_from(a, i, acc)
    {
        acc := acc + a[i]
    }
    return acc
}
"""
KEYS = ("ODE_PROVE_EFFORT", "ODE_PROVE_FAST_FAIL")


@contextlib.contextmanager
def environment(**said):
    """The prover's two variables as given (None: not set), and as they were afterwards."""
    before = {k: os.environ.get(k) for k in KEYS}
    try:
        for k in KEYS:
            os.environ.pop(k, None)
        for k, v in said.items():
            if v is not None:
                os.environ[k] = v
        yield
    finally:
        for k, v in before.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


class Spy(prove.Prover):
    """A prover that says with which search it was made."""
    made = []

    def __init__(self, *args, **kw):
        Spy.made.append("fast" if kw["fast_fail"] else "deep")
        super().__init__(*args, **kw)


class ProverEffortTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_effort_")
        cls.real = prove.Prover
        prove.Prover = Spy

    @classmethod
    def tearDownClass(cls):
        prove.Prover = cls.real
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, text, arch, tag, entry="pick_of"):
        """(the verdict or the error, the searches that were made in their order, each once)."""
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(text)
        Spy.made = []
        try:
            res = ode_audit.pack_verified(src, None, os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof"),
                                          fn_name=entry, target=arch, c_abi=True, verifier="both")
            out = (res["verdict"], sorted(res["verifiers"]), [v["ok"] for v in res["verifiers"].values()])
        except ode_audit.PackProofError as exc:
            out = exc
        return out, [e for k, e in enumerate(Spy.made) if k == 0 or Spy.made[k - 1] != e]

    def test_01_no_effort_knobs_remain(self):
        self.assertFalse(hasattr(prove, "effort"))

    def test_02_when_the_long_search_is_made(self):
        last = "The verifier's last word:\n"
        for stopped, want in [
            # a question the search did not answer
            ("prove: no proof of f found. " + last + "need entail\nf 0 1\ng 0 -1\n", True),
            ("prove: no proof of f found (quick search stopped early at case-split limit (depth 3, tries 16) after 90 verifier queries). "
             + last + "need below\nf 0 1\ng 0 -1\n", True),
            ("prove: no proof of f found (search budget exceeded after 179 verifier queries, 120 search steps at one goal without advancing). "
             + last + "need spec\nc 2\no 1\nh 0\ny \n", True),
            # a guess of the prover that was wrong
            ("prove: no proof of f found. " + last + "refused: the value held is of another use", True),
            ("prove: no proof of f found. " + last + "refused: a use of a definition opened where a number is needed, and its value is still no number", True),
            # the function itself is refused: never retried
            ("prove: no proof of f found. " + last + "refused: a list is expected", False),
            ("prove: no proof of f found. " + last + "refused: four bytes at a place of a run that is no number", False),
            ("prove: no proof of f found. " + last + "at +12\nrefused: path returned to +12 with no place", False),
            # not the end of a search
            ("prove: the verifier does not take the proof that was found:\nneed entail\n", False),
            ("statement: a ring of calls: f -> g -> f", False),
            ("prove: no proof of f found.", False),
        ]:
            self.assertEqual(prove.goes_on(stopped), want, stopped[:90])
        self.assertIn("refused: the value held is of another use", prove.SPEC_LOCAL_REFUSALS)
        self.assertNotIn("refused: a list is expected", prove.SPEC_LOCAL_REFUSALS)

    def test_03_what_the_quick_search_misses_the_long_one_finds_by_itself(self):
        shown = ("shown", sorted(VERIFIERS), [True, True])
        for arch in ARCHES:
            self.assertEqual(self.pack(RANGES, arch, "ranges_auto"), (shown, ["fast", "deep"]), arch)

    def test_04_what_no_search_gets_past_is_searched_once_and_what_lacks_a_fact_twice(self):
        for arch in ARCHES:
            out, made = self.pack(REFUSED, arch, "refused")
            self.assertIsInstance(out, ode_audit.PackProofError, arch)
            self.assertIn("values kept out of the trace", str(out.reason), arch)
            self.assertTrue(str(out.reason).startswith("refused: a jump on a "), arch)
            self.assertEqual(made, ["fast"], arch)
            out, made = self.pack(LACKING, arch, "lacking")
            self.assertIsInstance(out, ode_audit.PackProofError, arch)
            self.assertTrue(str(out.reason).startswith("need entail\n"), f"{arch}: {str(out.reason)[:60]}")
            self.assertEqual(made, ["fast", "deep"], arch)
            self.assertNotIn("TRY_HARDER", out.extra_note or "", arch)
            self.assertNotIn("--effort deep", out.extra_note or "", arch)

    def test_05_the_suite_and_the_command_line(self):
        sys.path.insert(0, os.path.join(ROOT, "paper", "EXPERIMENTS"))
        import run_suite
        self.assertEqual(run_suite.ARM_ENV["ode"], {})
        src = os.path.join(self.td, "cli.ode")
        with open(src, "w") as f:
            f.write(RANGES)
        Spy.made = []
        said = io.StringIO()
        with contextlib.redirect_stdout(said):
            rc = ode_tool.main(["pack", src, "--c-abi", "--fn", "pick_of", "--target", "x86_64",
                                "--out", os.path.join(self.td, "cli.o"), "--proof", os.path.join(self.td, "cli.proof")])
        self.assertEqual(rc, 0)
        self.assertEqual([e for k, e in enumerate(Spy.made) if k == 0 or Spy.made[k - 1] != e], ["fast", "deep"])
        self.assertIn("VERDICT:           shown", said.getvalue())
        for removed in (["--effort", "deep"], ["--try-harder"]):
            with self.assertRaises(SystemExit) as cm:
                with contextlib.redirect_stderr(io.StringIO()):
                    ode_tool.main(["pack", src, "--out", os.path.join(self.td, "cli.o"),
                                   "--proof", os.path.join(self.td, "cli.proof")] + removed)
            self.assertEqual(cm.exception.code, 2, removed)

    def test_06_a_helper_with_branches_is_sent_to_a_fn(self):
        twice = """\
def pick(c) { if c < 10 then 1 else if c < 20 then 2 else 3 }

inline fn pick_in(c: u8) -> u64 {
    var r: u64 := 3
    r := select(c < 20, 2, r)
    r := select(c < 10, 1, r)
    return r
}

fn pick_of(a: n bytes, n: number)
    requires n >= 2
    returns pick(a[0]) + pick(a[1])
    trace depends on n
{
    let x := pick_in(a[0])
    let y := pick_in(a[1])
    return x + y
}
"""
        for arch in ARCHES:
            with self.assertRaises(ode_unified.UnifiedErr, msg=arch) as ctx:
                ode_unified.target_source_view(ode_unified.parse_unified(twice, src="<effort>", c_abi_fn="pick_of"), arch, "<effort>")
            self.assertEqual(str(ctx.exception),
                             "<effort>: line 16: inline fn `pick_in` has 2 branch/select splits and is called multiple times without a "
                             "`returns <spec_expr>` clause (which multiplies symbolic paths exponentially); make `pick_in` a `fn` whose contract "
                             "`returns <spec_expr>` (or give the `inline fn` that clause: its paths are then merged at a `join` after each use)", arch)
        # doing so gives a source that is shown
        as_fn = twice.replace("inline fn pick_in(c: u8) -> u64 {", "fn pick_in(c: u8) -> u64\n    returns pick(c) below 4\n    trace depends on nothing\n{")
        self.assertNotEqual(as_fn, twice)
        for arch in ARCHES:
            with environment():
                out, _ = self.pack(as_fn, arch, "as_fn")
            self.assertEqual(out, ("shown", sorted(VERIFIERS), [True, True]), arch)
        # and what is said when a search ends for its budget no longer names an `inline fn`
        with open(os.path.join(HERE, "ode_audit.py"), encoding="utf-8") as f:
            audit = f.read()
        self.assertNotIn("`returns <spec_expr>` to a multi-select `inline fn`", audit)
        self.assertNotIn("`returns <spec_expr>` on a repeated `inline fn`", audit)
        # (the note of the budget, of both searches, and of many-split need stops)
        self.assertEqual(audit.count("small helper `fn`"), 3)

    def test_07_after_both_searches_the_coder_is_still_told_how_to_help_the_proof(self):
        sources = fpd.sources()
        first = "prove: no proof of ode_[a-z2-7]{52} found"
        # A 5-branch function that fails to prove after quick pass stops early at case-split limit:
        # both searches run, and `BOTH_SEARCHES` advises how to help the proof without `TRY_HARDER`.
        old_pf = os.environ.get("ODE_PREFILTER")
        try:
            os.environ["ODE_PREFILTER"] = "0"
            broken_ranges = RANGES.replace("c -% 100,", "c -% 99,")
            for arch in ARCHES:
                out, made = self.pack(broken_ranges, arch, "broken_ranges_auto")
                self.assertEqual(made, ["fast", "deep"], arch)
                self.assertIn(prove.BOTH_SEARCHES, str(out), arch)
                self.assertEqual(out.extra_note.split("\n"), [
                    "NOTE: the prover's quick search stopped early, and its long search found no proof either.",
                    "What did you mean here, and how should I prove this step?",
                    "  If the code or loop invariant needs help: add the missing bound/equation to `maintains`, insert a `join maintains ...` "
                    "merge point, or move repeated checks into a small helper `fn` whose contract `returns` the specification's `def`."], arch)
                for word in ("TRY_HARDER", "--effort deep", "--try-harder", "fast-fail"):
                    self.assertNotIn(word, out.extra_note, arch)
                # a long search that goes over its budget keeps its own note
                out, made = self.pack(sources["adds the byte"], arch, "adds_auto", entry="weighted_sum")
                self.assertEqual(made, ["fast", "deep"], arch)
                self.assertNotIn(prove.BOTH_SEARCHES, str(out), arch)
                self.assertTrue(out.extra_note.startswith("NOTE: prover (search budget exceeded after "), arch)
                # no early stop of the quick search, or a refusal of the function itself: no more is said than was
                for text, tag, searches in ((LACKING, "lacking_note", ["fast", "deep"]), (REFUSED, "refused_note", ["fast"])):
                    out, made = self.pack(text, arch, tag)
                    self.assertEqual((made, out.extra_note), (searches, ""), f"{tag} {arch}")
                    self.assertNotIn(prove.BOTH_SEARCHES, str(out), f"{tag} {arch}")
        finally:
            if old_pf is None:
                os.environ.pop("ODE_PREFILTER", None)
            else:
                os.environ["ODE_PREFILTER"] = old_pf
        plain = "prove: no proof of f found. The verifier's last word:\nneed entail\ncannot show: x <= 3\n"
        self.assertEqual(prove.after_both(plain), "prove: no proof of f found (the quick search stopped early, and the long search found no "
                                                  "proof either). The verifier's last word:\nneed entail\ncannot show: x <= 3\n")
        over = "prove: no proof of f found (search budget exceeded after 2930 verifier queries; set X to raise). The verifier's last word:\nneed below\n"
        self.assertEqual(prove.after_both(over), over)
        for arch in ARCHES:
            out, _ = self.pack(REFUSED, arch, "refused_text")
            itself = str(out)
            self.assertRegex(itself, r"\Aprove: no proof of ode_[a-z2-7]{52} found\. The verifier's last word:\nrefused: a jump on a [^\n]+values kept out of the trace")
            self.assertEqual(prove.after_both(itself), itself, arch)
            self.assertNotEqual(prove.after_both(itself.replace("\nrefused: a jump on a", "\nneed entail\nof")), itself, arch)

    def test_08_many_splits_note_is_consistent_across_arches(self):
        # A non-trivial branching function (>= 6 branch/select splits) stopping on an open
        # `need` obligation gets the same proof-help note consistently on both x86_64 and arm64,
        # while straight-line LACKING and hard REFUSED stay note-free.
        many_splits = """\
fn many_splits(a: n bytes, n: number) -> u64
    requires n <= 16
    returns 0
    trace depends on a, n
{
    var r: u64 := 0
    for i in 0..n
        maintains r <= 1000
    {
        let c: u64 := a[i]
        if c == 1 { r := r + 0 }
        if c == 2 { r := r + 0 }
        if c == 3 { r := r + 0 }
        if c == 4 { r := r + 0 }
        if c == 5 { r := r + 0 }
        if c == 6 { r := r + 0 }
    }
    return r
}
"""
        notes = {}
        for arch in ARCHES:
            out, _ = self.pack(many_splits, arch, "many_splits", entry="many_splits")
            self.assertIsInstance(out, ode_audit.PackProofError, arch)
            self.assertTrue(str(out.reason).startswith("need "), f"{arch}: {str(out.reason)[:60]}")
            self.assertIn("branch/select splits in `many_splits`", out.extra_note, arch)
            self.assertIn("small helper `fn`", out.extra_note, arch)
            for word in ("TRY_HARDER", "--effort deep", "fast-fail"):
                self.assertNotIn(word, out.extra_note, arch)
            notes[arch] = out.extra_note
        self.assertEqual(notes["x86_64"], notes["arm64"])
        self.assertEqual(
            ode_audit._count_cond_splits({"line_map": [{"asm": "cbz x0, .L1"}, {"asm": "cbnz x1, .L2"}, {"asm": "add x0, x0, 1"}]}),
            2,
        )
        many_refused = many_splits.replace("trace depends on a, n", "trace depends on n")
        for arch in ARCHES:
            out_r, _ = self.pack(many_refused, arch, "many_refused", entry="many_splits")
            self.assertIsInstance(out_r, ode_audit.PackProofError, arch)
            self.assertTrue(str(out_r.reason).startswith("refused:"), arch)
            self.assertEqual(out_r.extra_note, "", arch)


if __name__ == "__main__":
    unittest.main()
