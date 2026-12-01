"""How long the prover searches before it says it found no proof.

The prover has a quick search (`fast`: it stops early at a goal it does not get past) and a long one
(`deep`). Until now the quick one alone was made unless the coder asked for the other (`--effort deep`, or
the reply `TRY_HARDER` in the suite, which costs a round). In the suite `hl-default-v20` a helper that was
right was refused by the quick search for five rounds of one cell, and the coder kept changing it; the long
search shows it in under a second. Of the 112 sources of that suite the prover stage refused, 12 stop at
another place, or are shown, when the long search is made.

Now, where nothing is said (`auto`), the prover makes the quick search and, where that finds no proof and
the long one may, the long one, before anything is said to the coder. What is tested:

- the effort the environment gives (`ODE_PROVE_EFFORT=auto|fast|deep`; the older `ODE_PROVE_FAST_FAIL`);
- when the long search is made after the quick one: after a `need`, or a refusal that only says a guess of
  the prover was wrong; not after a refusal of the function itself;
- a helper with four range tests of the kind `(c -% lo) <= hi - lo`: not shown by the quick search, shown by
  the long one, and shown where nothing is said, on both machines by both verifiers; which searches ran is
  seen from the provers that were made;
- a function the verifier refuses outright is searched once; one that needs a fact neither search has is
  searched twice and then told so without the offer to try harder, which is made only after `--effort fast`;
- the suite's arm `ode` says `auto`, and the command line has the three efforts;
- what is said to the coder no longer sends an `inline fn` with branches to a `returns` clause first;
- where the quick search stopped early and the long search, made after it, found no proof either, the coder
  is told how to help the proof in the words the quick search's note has for it, without the offer to search
  longer. (When the long search was first made by itself, that advice went with the offer: in the suite
  `hl-default-v21`, 26 rounds that the quick search alone would have ended with the note ended with none.)
  A search that goes over its budget keeps its own note; one that ends at a refusal of the function itself,
  or without an early stop, says no more than it did.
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
# the verifier refuses the first instruction: no search gets past that
REFUSED = "def first2(a) { a[0] + a[1] }\n\nfn pick_of(a: 16 bytes) -> u64\n    returns first2(a) below 511\n    trace depends on a\n{\n    return a[0] + a[1]\n}\n"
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

    def test_01_the_effort_the_environment_gives(self):
        for said, want in [
            ({}, "auto"),
            ({"ODE_PROVE_EFFORT": "auto"}, "auto"), ({"ODE_PROVE_EFFORT": "fast"}, "fast"), ({"ODE_PROVE_EFFORT": "deep"}, "deep"),
            ({"ODE_PROVE_EFFORT": " Deep "}, "deep"),
            ({"ODE_PROVE_FAST_FAIL": "1"}, "fast"), ({"ODE_PROVE_FAST_FAIL": "0"}, "deep"),
            # the newer variable is the one that counts where both are set, and a word it does not know says nothing
            ({"ODE_PROVE_EFFORT": "deep", "ODE_PROVE_FAST_FAIL": "1"}, "deep"), ({"ODE_PROVE_EFFORT": "auto", "ODE_PROVE_FAST_FAIL": "1"}, "auto"),
            ({"ODE_PROVE_EFFORT": "harder"}, "auto"), ({"ODE_PROVE_EFFORT": "harder", "ODE_PROVE_FAST_FAIL": "0"}, "deep"),
        ]:
            with environment(**said):
                self.assertEqual(prove.effort(), want, said)

    def test_02_when_the_long_search_is_made(self):
        last = "The verifier's last word:\n"
        for stopped, want in [
            # a question the search did not answer
            ("prove: no proof of f found. " + last + "need entail\nf 0 1\ng 0 -1\n", True),
            ("prove: no proof of f found (fast-fail: stopped early at case-split limit (depth 3, tries 16) after 90 verifier queries; "
             "re-run with --effort deep to try harder on the same source code). " + last + "need below\nf 0 1\ng 0 -1\n", True),
            ("prove: no proof of f found (search budget exceeded after 179 verifier queries, fast-fail: 120 search steps at one goal without advancing; "
             "set ODE_PROVE_MAX_ASKS/ODE_PROVE_MAX_LIVES to raise). " + last + "need spec\nc 2\no 1\nh 0\ny \n", True),
            # a guess of the prover that was wrong
            ("prove: no proof of f found. " + last + "refused: the value held is of another use", True),
            ("prove: no proof of f found. " + last + "refused: a use of a definition opened where a number is needed, and its value is still no number", True),
            # the function itself is refused: the same at any effort
            ("prove: no proof of f found. " + last + "refused: a list is expected", False),
            ("prove: no proof of f found. " + last + "refused: four bytes at a place of a run that is no number", False),
            ("prove: no proof of f found. " + last + "at +12\nrefused: path returned to +12 with no place", False),
            # not the end of a search
            ("prove: the verifier does not take the proof that was found:\nneed entail\n", False),
            ("statement: a ring of calls: f -> g -> f", False),
            ("prove: no proof of f found.", False),
        ]:
            self.assertEqual(prove.goes_on(stopped), want, stopped[:90])
        # the refusals that only say a guess was wrong are the prover's own list
        self.assertIn("refused: the value held is of another use", prove.SPEC_LOCAL_REFUSALS)
        self.assertNotIn("refused: a list is expected", prove.SPEC_LOCAL_REFUSALS)

    def test_03_what_the_quick_search_misses_the_long_one_finds_by_itself(self):
        shown = ("shown", sorted(VERIFIERS), [True, True])
        for arch in ARCHES:
            with environment(ODE_PROVE_EFFORT="fast"):
                out, made = self.pack(RANGES, arch, "ranges_fast")
            self.assertIsInstance(out, ode_audit.PackProofError, arch)
            self.assertTrue(str(out.reason).startswith("need below\n"), f"{arch}: {str(out.reason)[:60]}")
            self.assertIn("fast-fail prover stopped early", out.extra_note, arch)
            self.assertIn("reply `TRY_HARDER`", out.extra_note, arch)
            self.assertEqual(made, ["fast"], arch)
            with environment(ODE_PROVE_EFFORT="deep"):
                self.assertEqual(self.pack(RANGES, arch, "ranges_deep"), (shown, ["deep"]), arch)
            for said in ({}, {"ODE_PROVE_EFFORT": "auto"}):
                with environment(**said):
                    self.assertEqual(self.pack(RANGES, arch, "ranges_auto"), (shown, ["fast", "deep"]), f"{arch} {said}")

    def test_04_what_no_search_gets_past_is_searched_once_and_what_lacks_a_fact_twice(self):
        for arch in ARCHES:
            with environment():
                out, made = self.pack(REFUSED, arch, "refused")
                self.assertIsInstance(out, ode_audit.PackProofError, arch)
                self.assertEqual(str(out.reason), "refused: a read of a run of a fixed count that is not eight bytes within it: not here yet", arch)
                self.assertEqual(made, ["fast"], arch)
                out, made = self.pack(LACKING, arch, "lacking")
                self.assertIsInstance(out, ode_audit.PackProofError, arch)
                self.assertTrue(str(out.reason).startswith("need entail\n"), f"{arch}: {str(out.reason)[:60]}")
                self.assertEqual(made, ["fast", "deep"], arch)
                # both searches were made: nothing is said of trying harder
                self.assertNotIn("TRY_HARDER", out.extra_note or "", arch)
                self.assertNotIn("--effort deep", out.extra_note or "", arch)
            with environment(ODE_PROVE_EFFORT="fast"):
                out, made = self.pack(LACKING, arch, "lacking_fast")
                self.assertTrue(str(out.reason).startswith("need entail\n"), arch)
                self.assertEqual(made, ["fast"], arch)

    def test_05_the_suite_and_the_command_line(self):
        sys.path.insert(0, os.path.join(ROOT, "paper", "EXPERIMENTS"))
        import run_suite
        self.assertEqual(run_suite.ARM_ENV["ode"], {"ODE_PROVE_EFFORT": "auto"})
        # the command line: the three efforts, and nothing said where none is given
        src = os.path.join(self.td, "cli.ode")
        with open(src, "w") as f:
            f.write(RANGES)
        for flags, code, searches, told in [
            ([], 0, ["fast", "deep"], "VERDICT:           shown"),
            (["--effort", "auto"], 0, ["fast", "deep"], "VERDICT:           shown"),
            (["--effort", "deep"], 0, ["deep"], "VERDICT:           shown"),
            (["--try-harder"], 0, ["deep"], "VERDICT:           shown"),
            (["--effort", "fast"], 1, ["fast"], "reply `TRY_HARDER`"),
        ]:
            with environment():
                Spy.made = []
                said = io.StringIO()
                with contextlib.redirect_stdout(said):
                    rc = ode_tool.main(["pack", src, "--c-abi", "--fn", "pick_of", "--target", "x86_64",
                                        "--out", os.path.join(self.td, "cli.o"), "--proof", os.path.join(self.td, "cli.proof")] + flags)
                self.assertEqual(rc, code, flags)
                self.assertEqual([e for k, e in enumerate(Spy.made) if k == 0 or Spy.made[k - 1] != e], searches, flags)
                self.assertIn(told, said.getvalue(), flags)
                # the environment is as it was
                self.assertEqual([os.environ.get(k) for k in KEYS], [None, None], flags)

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
        # (the note of the quick search, of the budget, of both searches, and of many-split need stops)
        self.assertEqual(audit.count("small helper `fn`"), 4)

    def test_07_after_both_searches_the_coder_is_still_told_how_to_help_the_proof(self):
        sources = fpd.sources()
        # the caller tests the byte again where the specification tests the helper's result: no search shows it
        byte = sources["tests the byte"]
        first = "prove: no proof of ode_[a-z2-7]{52} found"
        last = r"\. The verifier's last word:\nneed below\n"
        for arch in ARCHES:
            with environment(ODE_PROVE_EFFORT="fast"):
                quick, made = self.pack(byte, arch, "byte_fast", entry="weighted_sum")
            self.assertEqual(made, ["fast"], arch)
            self.assertRegex(str(quick), rf"\A{first} \(search budget exceeded after \d+ verifier queries, fast-fail: [^)]*\){last}", arch)
            self.assertTrue(quick.extra_note.startswith("NOTE: fast-fail prover stopped early (search budget exceeded after "), arch)
            self.assertIn("reply `TRY_HARDER`", quick.extra_note, arch)
            # the same refusal where nothing is said: both searches, and what the quick one's note says of helping the proof
            with environment():
                out, made = self.pack(byte, arch, "byte_auto", entry="weighted_sum")
            self.assertEqual(made, ["fast", "deep"], arch)
            self.assertRegex(str(out), rf"\A{first} \(the quick search stopped early, and the long search found no proof either\){last}", arch)
            self.assertEqual((out.fn_sym, str(out.reason).split("\n")[0]), (quick.fn_sym, "need below"), arch)
            self.assertEqual(out.extra_note.split("\n"), [
                "NOTE: the prover's quick search stopped early, and its long search found no proof either.",
                "What did you mean here, and how should I prove this step?",
                "  If the code or loop invariant needs help: add the missing bound/equation to `maintains`, insert a `join maintains ...` "
                "merge point, or move repeated checks into a small helper `fn` whose contract `returns` the specification's `def`."], arch)
            help_the_proof = [line[len("  1. "):] for line in quick.extra_note.split("\n") if line.startswith("  1. ")]
            self.assertEqual(help_the_proof, [out.extra_note.split("\n")[2].strip()], arch)
            for word in ("TRY_HARDER", "--effort deep", "--try-harder", "fast-fail"):
                self.assertNotIn(word, out.extra_note, arch)
            # the long search alone: as it was
            with environment(ODE_PROVE_EFFORT="deep"):
                out, made = self.pack(byte, arch, "byte_deep", entry="weighted_sum")
            self.assertEqual(made, ["deep"], arch)
            self.assertRegex(str(out), rf"\A{first}{last}", arch)
            self.assertEqual(out.extra_note, "", arch)
            # a long search that goes over its budget keeps its own note
            with environment():
                out, made = self.pack(sources["adds the byte"], arch, "adds_auto", entry="weighted_sum")
            self.assertEqual(made, ["fast", "deep"], arch)
            self.assertNotIn(prove.BOTH_SEARCHES, str(out), arch)
            self.assertTrue(out.extra_note.startswith("NOTE: prover (search budget exceeded after "), arch)
            # no early stop of the quick search, or a refusal of the function itself: no more is said than was
            for text, tag, searches in ((LACKING, "lacking_note", ["fast", "deep"]), (REFUSED, "refused_note", ["fast"])):
                with environment():
                    out, made = self.pack(text, arch, tag)
                self.assertEqual((made, out.extra_note), (searches, ""), f"{tag} {arch}")
                self.assertNotIn(prove.BOTH_SEARCHES, str(out), f"{tag} {arch}")
        # the words are put in after `found`; not where the long search says something of its own there (its
        # budget), and not where it ended at a refusal of the function itself
        plain = "prove: no proof of f found. The verifier's last word:\nneed entail\ncannot show: x <= 3\n"
        self.assertEqual(prove.after_both(plain), "prove: no proof of f found (the quick search stopped early, and the long search found no "
                                                  "proof either). The verifier's last word:\nneed entail\ncannot show: x <= 3\n")
        over = "prove: no proof of f found (search budget exceeded after 2930 verifier queries; set X to raise). The verifier's last word:\nneed below\n"
        self.assertEqual(prove.after_both(over), over)
        for arch in ARCHES:
            with environment():
                out, _ = self.pack(REFUSED, arch, "refused_text")
            itself = str(out)
            self.assertRegex(itself, r"\Aprove: no proof of ode_[a-z2-7]{52} found\. The verifier's last word:\nrefused: a read of a run of a fixed count")
            self.assertEqual(prove.after_both(itself), itself, arch)
            self.assertNotEqual(prove.after_both(itself.replace("\nrefused: a read of", "\nneed entail\nof")), itself, arch)

    def test_08_many_splits_note_is_consistent_across_arches(self):
        # A non-trivial branching function (>= 6 branch/select splits) stopping on an open
        # `need` obligation under `--effort deep` (no fast-fail or budget hit) gets the same
        # proof-help note consistently on both x86_64 and arm64, while straight-line LACKING
        # and hard REFUSED stay note-free.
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
            with environment(ODE_PROVE_EFFORT="deep"):
                out, _ = self.pack(many_splits, arch, "many_splits", entry="many_splits")
            self.assertIsInstance(out, ode_audit.PackProofError, arch)
            self.assertTrue(str(out.reason).startswith("need "), f"{arch}: {str(out.reason)[:60]}")
            self.assertIn("branch/select splits in `many_splits`", out.extra_note, arch)
            self.assertIn("small helper `fn`", out.extra_note, arch)
            for word in ("TRY_HARDER", "--effort deep", "fast-fail"):
                self.assertNotIn(word, out.extra_note, arch)
            notes[arch] = out.extra_note
        self.assertEqual(notes["x86_64"], notes["arm64"])
        # `_count_cond_splits` handles dict `line_map` rows including arm64 `cbz`/`cbnz`, and
        # hard refusals on many-split functions still stay note-free.
        self.assertEqual(
            ode_audit._count_cond_splits({"line_map": [{"asm": "cbz x0, .L1"}, {"asm": "cbnz x1, .L2"}, {"asm": "add x0, x0, 1"}]}),
            2,
        )
        many_refused = many_splits.replace("a: n bytes, n: number", "a: 16 bytes").replace("requires n <= 16\n", "").replace("trace depends on a, n", "trace depends on a").replace("for i in 0..n", "for i in 0..16")
        for arch in ARCHES:
            with environment(ODE_PROVE_EFFORT="deep"):
                out_r, _ = self.pack(many_refused, arch, "many_refused", entry="many_splits")
            self.assertIsInstance(out_r, ode_audit.PackProofError, arch)
            self.assertTrue(str(out_r.reason).startswith("refused:"), arch)
            self.assertEqual(out_r.extra_note, "", arch)


if __name__ == "__main__":
    unittest.main()
