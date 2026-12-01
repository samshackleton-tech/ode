"""Where the verifier's word about a run of bytes left the coder with nothing to do next: the hint says the
rule, and the source changed as the hint says is shown.

In the suite `hl-default-v20` these refusals came with no hint, or with one that led away from a proof:

- `a list is expected`, at a `return`: the contract's `ensures RUN = f(args)` is shown from what the last
  loop before the `return` says it has written; a loop after it that says nothing of the run forgets it, and
  so does a `join`. The hint names the two loops. Doing the later loop's work first, or in the same loop,
  gives a source that is shown.
- `four bytes at a place of a run that is no number`: a store of a word at an offset that moves with a loop.
  (The hint said to unroll the loop.) Under a loop's `writes` clause single bytes are stored; the hint's own
  lines, put in, give a source that is shown.
- `a read of a run of a fixed count ...` and `the name X stands for nothing here`, where X is an argument of
  a fixed count (`step: 16 bytes`): such a run is a run of words. With its length as a parameter the same body
  is shown.
- `maintains RUN[.. j] = f(args)` (in a loop or a `join`): what is written is said by a loop's `writes` clause;
  the compiler says so with the line (it said to write `==`, which then failed in the reader of specifications
  with no line of the source).

Each is tested on x86-64 and AArch64, with the verifier in Lean (`odeverify`) and the one in Rust
(`ode-verify2`) where a source is shown.
"""
import os
import re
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

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

# ---- two loops: one writes the run, one counts ----
HEAD = """\
def inc_bytes(src) {
    [ (src[j] + 1) % 256 for j in 0..64 ]
}

def zeros_from(src, i, acc) {
    if i >= 64 then acc
    else zeros_from(src, i + 1, if src[i] == 0 then acc + 1 else acc)
}

def zeros(src) { zeros_from(src, 0, 0) }

fn inc_count(out: 64 bytes, src: n bytes, n: u64) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns zeros(src)
    trace depends on src, n
{
    var z: u64 := 0
"""
CLAUSE = "        writes out[.. i] = inc_bytes(src)\n"
WRITE = """\
    for i in 0..64
""" + CLAUSE + """\
    {
        let b := src[i]
        out[i] := (b + 1) & 255
    }
"""
COUNT = """\
    for k in 0..64
        maintains z <= k
        maintains zeros(src) == zeros_from(src, k, z)
    {
        if src[k] == 0 { z := z + 1 }
    }
"""
BOTH = """\
    for i in 0..64
        maintains z <= i
        maintains zeros(src) == zeros_from(src, i, z)
""" + CLAUSE + """\
    {
        let b := src[i]
        out[i] := (b + 1) & 255
        if b == 0 { z := z + 1 }
    }
"""
# (a `join` keeps what it says and no more: put before the writing loop it has to say the count again)
JOIN = "    var t: u64 := 0\n    if z == 0 { t := 1 } else { t := 2 }\n    join maintains t <= 2\n"
WRITE_WHILE = """\
    var i: u64 := 0
    while i < 64
        maintains i <= 64
""" + CLAUSE + """\
        decreases 64 - i
    {
        let b := src[i]
        out[i] := (b + 1) & 255
        i := i + 1
    }
"""
JOIN_MUT = "    var t: u64 := 0\n    if z == 0 { i := 0\n        t := 1 } else { t := 2 }\n    join maintains t <= 2\n"
COUNT_MUT = """\
    for k in 0..64
        maintains z <= k
        maintains zeros(src) == zeros_from(src, k, z)
    {
        out[k] := (src[k] + 1) & 255
        if src[k] == 0 { z := z + 1 }
    }
"""
JOIN_BEFORE = JOIN.replace("t <= 2\n", "t <= 2, zeros(src) == zeros_from(src, 64, z)\n")
TAIL = "    return z\n}\n"
WRITE_AT, COUNT_AFTER_AT = 20, 26       # the lines of the two loops where the writing loop is first

RULE = ("hint: at a `return` the contract's `ensures out = f(args)` is shown from what the last loop before it says it has written "
        "(`writes out[.. j] = f(args)`); a loop after that one which says nothing of `out` forgets it, and so does a `join`. ")

# ---- no loop at all: two bytes written one after the other ----
TWO = """\
def two(src) {
    [ src[j] for j in 0..2 ]
}

fn copy2(out: 2 bytes, src: n bytes, n: u64) -> u64
    requires disjoint(out, src, 1)
    requires 2 <= n, n <= 2
    ensures out = two(src)
    returns 1
    trace depends on n
{
BODY    return 1
}
"""

# ---- a store of four bytes at a place that moves with the loop ----
COPY = """\
def copy_bytes(src) {
    [ src[j] for j in 0..64 ]
}

fn copy64(out: 64 bytes, src: n bytes, n: u64) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = copy_bytes(src)
    returns 1
    trace depends on n
{
    for g in 0..16
        writes out[.. 4 * g] = copy_bytes(src)
    {
STORE    }
    return 1
}
"""
WORD_STORE = "        out.u32(4 * g) := src.u32(4 * g)\n"
WORDS_HINT = (
    "hint: on a buffer of a fixed count (`out: 192 bytes`), vector loads/stores (`.u32x4`, `.u32x16`) and word loads (`.u32`, `.u64`) "
    "require a constant offset divisible by four (inside `for i in 0..N unroll` an offset in `i` folds to one). "
    "Scalar `.u32`/`.u64` stores also work at moving or any byte offset under a loop's `writes` clause; to read at any place, "
    "declare the buffer with its length as a parameter (`a: n bytes, n: number`)")

FIXED_LOAD_MOVING = """\
fn f(a: 64 bytes) -> u64
    returns 0
    trace depends on a
{
    var s: u64 := 0
    for g in 0..16
        maintains s <= 4294967295 * g
    {
        s := s + a.u32(4 * g)
    }
    return 0
}
"""

# ---- a run of a fixed count, read by bytes or named in a specification of bytes ----
FIRST2 = "def first2(a) { a[0] + a[1] }\n\n"
LOW = "def low(a) { a[0] + 256 * a[1] + 65536 * a[2] + 16777216 * a[3] }\n\n"
FIXED = "fn f(a: 16 bytes) -> u64\n"
GIVEN = "fn f(a: m bytes, m: number) -> u64\n    requires m >= 16, m <= 16\n"
BYTES_READ = "    returns first2(a) below 511\n    trace depends on TRACE\n{\n    return a[0] + a[1]\n}\n"
NAMED = "    returns low(a)\n    trace depends on TRACE\n{\n    return a.u32(0)\n}\n"


def fixed_hint(name, count):
    return (f"hint: `{name}: {count} bytes` (a count that is a number) is a run of words: it is read with `.u32`/`.u64`/vector loads at "
            f"constant offsets divisible by four, and a specification speaks of its words. To read its bytes, or to name it in a "
            f"specification that reads bytes (`{name}[i]`), give its length as a parameter: `{name}: m bytes, m: number`, "
            f"with `requires m >= {count}, m <= {count}`")


def sources():
    """name -> (the function packed, the source)."""
    return {
        "write then count": ("inc_count", HEAD + WRITE + COUNT + TAIL),
        "write then overwrite": ("inc_count", HEAD + WRITE + COUNT_MUT + TAIL),
        "count then write": ("inc_count", HEAD + COUNT + WRITE + TAIL),
        "one loop": ("inc_count", HEAD + BOTH + TAIL),
        "no writes clause": ("inc_count", HEAD + COUNT + WRITE.replace(CLAUSE, "") + TAIL),
        "write then join": ("inc_count", HEAD + COUNT + WRITE + JOIN + TAIL),
        "write then mutate then join": ("inc_count", HEAD + COUNT + WRITE_WHILE + JOIN_MUT + TAIL),
        "join then write": ("inc_count", HEAD + COUNT + JOIN_BEFORE + WRITE + TAIL),
        "two bytes and no loop": ("copy2", TWO.replace("BODY", "    out[0] := src[0]\n    out[1] := src[1]\n")),
        "two bytes in a loop that says so": ("copy2", TWO.replace("BODY", "    for j in 0..2\n        writes out[.. j] = two(src)\n    {\n        out[j] := src[j]\n    }\n")),
        "a word stored at a moving place": ("copy64", COPY.replace("STORE", WORD_STORE)),
        "a fixed-count word loaded at a moving place": ("f", FIXED_LOAD_MOVING),
        "the bytes of the word, as the hint has them": ("copy64", COPY.replace(
            "STORE", "        let v := src.u32(4 * g)\n        out[4 * g] := v % 256\n        out[4 * g + 1] := (v >> 8) % 256\n"
                     "        out[4 * g + 2] := (v >> 16) % 256\n        out[4 * g + 3] := (v >> 24) % 256\n")),
        "a fixed count read by bytes": ("f", FIRST2 + FIXED + BYTES_READ.replace("TRACE", "a")),
        "its length a parameter, read by bytes": ("f", FIRST2 + GIVEN + BYTES_READ.replace("TRACE", "a, m")),
        "a fixed count named in returns": ("f", LOW + FIXED + NAMED.replace("TRACE", "a")),
        "its length a parameter, named in returns": ("f", LOW + GIVEN + NAMED.replace("TRACE", "a, m")),
    }


def compile_error(text, fn, arch):
    """What the compiler says of the source for this machine: None where it lowers it."""
    try:
        ode_unified.target_source_view(ode_unified.parse_unified(text, src="<runs>", c_abi_fn=fn), arch, "<runs>")
    except ode_unified.UnifiedErr as exc:
        return str(exc)
    return None


class RunHintTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_run_hints_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, name, arch):
        fn, text = sources()[name]
        tag = re.sub(r"\W+", "_", name)
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(text)
        return ode_audit.pack_verified(src, None, os.path.join(self.td, f"{tag}_{arch}.o"), os.path.join(self.td, f"{tag}_{arch}.proof"),
                                       fn_name=fn, target=arch, c_abi=True, verifier="both")

    def assert_shown(self, name):
        for arch in ARCHES:
            res = self.pack(name, arch)
            self.assertEqual((res["verdict"], sorted(res["verifiers"]), [v["ok"] for v in res["verifiers"].values()]),
                             ("shown", sorted(VERIFIERS), [True, True]), f"{name} {arch}")

    def refusal(self, name, arch):
        """(the verifier's reason, the lines of the diagnostic) of a source that is not shown."""
        with self.assertRaises(ode_audit.PackProofError, msg=f"{name} {arch}") as ctx:
            self.pack(name, arch)
        exc = ctx.exception
        by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
        diag, _ = ode_tool.format_source_diagnostic(by_sym, exc.pc, exc.fn_sym, exc.reason, target=exc.target,
                                                    contract=exc.contract, spec_text=exc.spec_text)
        return str(exc.reason), diag.splitlines()

    def test_01_the_last_loop_before_the_return_says_what_is_written(self):
        # a read-only second loop automatically carries the preceding loop's `writes` clause -> shown;
        # a second loop that writes `out` without a `writes` clause still triggers the hint naming both loops
        lines = sources()["write then overwrite"][1].splitlines()
        self.assertEqual((lines[WRITE_AT - 1], lines[COUNT_AFTER_AT - 1]), ("    for i in 0..64", "    for k in 0..64"))
        for arch in ARCHES:
            reason, diag = self.refusal("write then overwrite", arch)
            self.assertEqual(reason, "refused: a list is expected", arch)
            self.assertIn("  " + RULE + f"Here the loop at line {WRITE_AT} says what it writes and the loop at line {COUNT_AFTER_AT}, after it, does not: "
                          f"do the work of the loop at line {COUNT_AFTER_AT} before the loop at line {WRITE_AT}, or in it", diag, arch)
        self.assert_shown("write then count")
        self.assert_shown("count then write")
        self.assert_shown("one loop")

    def test_02_no_loop_says_it_and_a_join_forgets_it(self):
        for arch in ARCHES:
            reason, diag = self.refusal("no writes clause", arch)
            self.assertEqual(reason, "refused: a list is expected", arch)
            self.assertIn("  " + RULE + "Here no loop has a `writes` clause: give one to the loop that writes `out`, "
                          "and let that loop be the last one before the `return`", diag, arch)
            # the writing loop is the last, with its clause, and mutating `i` before `join` forgets it
            reason, diag = self.refusal("write then mutate then join", arch)
            self.assertEqual(reason, "refused: a list is expected", arch)
            self.assertIn("  " + RULE + "Here the loop at line 27 says what it writes, and a `join` after it forgets it: "
                          "do what the `join` merges before that loop", diag, arch)
        self.assertEqual(sources()["write then mutate then join"][1].splitlines()[26], "    while i < 64")
        self.assert_shown("write then join")
        self.assert_shown("join then write")
        # no loop before the `return` at all
        for arch in ARCHES:
            reason, diag = self.refusal("two bytes and no loop", arch)
            self.assertEqual(reason, "refused: a list is expected", arch)
            self.assertIn("  " + RULE + "Let the loop that writes `out` be the last one before the `return`, with that clause", diag, arch)
        self.assert_shown("two bytes in a loop that says so")
        # a body of instructions has places, not loops: the hint speaks of the place's line; and of `RUN` where the
        # contract has not one run to name
        by_hand = ("hint: at a `return` the contract's `ensures {run} = f(args)` is shown from what the last place come through before it "
                   "says is written (`wrote {run}[.. R] = f(args)`); a place after it without that line forgets it")
        one, both = {"leaves": [{"name": "out"}]}, {"leaves": [{"name": "out"}, {"name": "tag"}]}
        self.assertEqual(ode_tool._diagnostic_hint("refused: a list is expected", "x86_64", contract=one), by_hand.format(run="out"))
        self.assertEqual(ode_tool._diagnostic_hint("refused: a list is expected", "arm64", contract=both), by_hand.format(run="RUN"))
        self.assertEqual(ode_tool._diagnostic_hint("refused: a list is expected", "arm64"), by_hand.format(run="RUN"))

    def test_03_under_a_writes_clause_word_stores_work_and_fixed_load_hints(self):
        # Scalar `.u32` stores at moving offsets under `writes` now verify directly (`shown`)!
        self.assert_shown("a word stored at a moving place")
        # Fixed-count word loads at moving offsets still refuse with the exact `WORDS_HINT`.
        for arch in ARCHES:
            reason, diag = self.refusal("a fixed-count word loaded at a moving place", arch)
            self.assertEqual(reason, "refused: four bytes at a place of a run that is no number", arch)
            self.assertIn("  " + WORDS_HINT, diag, arch)
            self.assertFalse([l for l in diag if "unroll the loop" in l], arch)
        # Single-byte stores also continue to verify.
        self.assertIn("        out[4 * g] := v % 256\n        out[4 * g + 1] := (v >> 8) % 256\n", sources()["the bytes of the word, as the hint has them"][1])
        self.assert_shown("the bytes of the word, as the hint has them")
        # the same hint for the verifier's other words about a store or load that is not of whole words; they are the verifier's own
        with open(os.path.join(ROOT, "proof-core", "Core.lean"), encoding="utf-8") as f:
            core = f.read()
        for said in ("four bytes that are not a word of the run", "eight bytes that are not two words of the run",
                     "sixteen bytes that are not four words of the run", "sixty-four bytes that are not sixteen words of the run"):
            self.assertIn(f'"{said}"', core)
            self.assertEqual(ode_tool._diagnostic_hint("refused: " + said, "x86_64", info={"hl_meta": {}}), WORDS_HINT, said)
        self.assertIn('{bytes} bytes at a place of a run that is no number"', core)
        # another refusal gets another hint, or none
        self.assertNotEqual(ode_tool._diagnostic_hint("refused: four bytes of a run given only to write", "x86_64", info={"hl_meta": {}}), WORDS_HINT)

    def test_04_a_run_of_a_fixed_count_is_a_run_of_words(self):
        for arch in ARCHES:
            reason, diag = self.refusal("a fixed count read by bytes", arch)
            self.assertEqual(reason, "refused: a read of a run of a fixed count that is not eight bytes within it: not here yet", arch)
            self.assertIn("  " + fixed_hint("a", 16), diag, arch)
            reason, diag = self.refusal("a fixed count named in returns", arch)
            # (in the statement of an exported function the arguments are `a0`, `a1`, ...: the hint has the name the coder wrote)
            self.assertEqual(reason, "refused: the name a0 stands for nothing here", arch)
            self.assertIn("  " + fixed_hint("a", 16), diag, arch)
        self.assert_shown("its length a parameter, read by bytes")
        self.assert_shown("its length a parameter, named in returns")
        # a name that is no run of a fixed count gets no such hint
        contract = {"args": [("rows", "n bytes"), ("n", "number"), ("step", "16 bytes"), ("cur", "number")]}
        self.assertEqual(ode_tool._diagnostic_hint("refused: the name step stands for nothing here", "arm64", contract=contract), fixed_hint("step", 16))
        self.assertEqual(ode_tool._diagnostic_hint("refused: the name a2 stands for nothing here", "arm64", contract=contract), fixed_hint("step", 16))
        for other in ("rows", "cur", "a0", "a3", "a4", "a9", "nothing"):
            self.assertIsNone(ode_tool._diagnostic_hint(f"refused: the name {other} stands for nothing here", "arm64", contract=contract), other)
        self.assertIsNone(ode_tool._diagnostic_hint("refused: the name step stands for nothing here", "arm64", contract={"args": []}))
        # where the contract is not at hand, or has two such runs, the hint names none of them
        two = {"args": [("a", "16 bytes"), ("b", "32 bytes")]}
        for contract in (None, two):
            self.assertEqual(ode_tool._diagnostic_hint("refused: a read of a run of a fixed count at a place that is no number: not here yet", "x86_64", contract=contract),
                             fixed_hint("buf", "N"))
        self.assertEqual(ode_tool._diagnostic_hint("refused: the name b stands for nothing here", "x86_64", contract=two), fixed_hint("b", 32))
        with open(os.path.join(ROOT, "proof-core", "Core.lean"), encoding="utf-8") as f:
            core = f.read()
        for said in ("a read of a run of a fixed count that is not eight bytes within it: not here yet",
                     "a read of a run of a fixed count at a place that is no number: not here yet", "the name {x} stands for nothing here"):
            self.assertIn(f'"{said}"', core)

    def test_05_maintains_does_not_say_what_is_written(self):
        said = ("`maintains` does not say what is written (`{fact}`): that is a loop's `writes` clause, "
                "`writes out[.. j] = f(args)`, and a `join` does not carry it")
        in_loop = HEAD + COUNT + WRITE.replace(CLAUSE, "        maintains out[.. i] = inc_bytes(src)\n") + TAIL
        in_join = HEAD + COUNT + WRITE + "    join maintains z <= 64, out[.. 64] == inc_bytes(src)\n" + TAIL
        from_a_place_on = HEAD + COUNT + WRITE.replace(CLAUSE, "        maintains out[i ..] = inc_bytes(src)\n") + TAIL
        for arch in ARCHES:
            self.assertEqual(compile_error(from_a_place_on, "inc_count", arch), "<runs>: line 26: " + said.format(fact="out[i ..] = inc_bytes(src)"), arch)
            self.assertEqual(compile_error(in_loop, "inc_count", arch), "<runs>: line 26: " + said.format(fact="out[..i] = inc_bytes(src)"), arch)
            self.assertEqual(compile_error(in_join, "inc_count", arch), "<runs>: line 32: " + said.format(fact="out[..64] == inc_bytes(src)"), arch)
            # a fact about a number that has `..` nowhere is read as before
            self.assertIsNone(compile_error(sources()["count then write"][1], "inc_count", arch), arch)
        # (the line given is the loop's, whose clause it is, and the `join`'s own)
        self.assertEqual((in_loop.splitlines()[25:27], in_join.splitlines()[31]),
                         (["    for i in 0..64", "        maintains out[.. i] = inc_bytes(src)"], "    join maintains z <= 64, out[.. 64] == inc_bytes(src)"))


if __name__ == "__main__":
    unittest.main()
