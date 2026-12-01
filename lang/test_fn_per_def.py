"""A `fn` for each `def`: how a proof follows the specification.

The Quickstart tells the coder how the verifier comes to know that the code's value is the specification's:
at a `return` and at a loop's `maintains` it opens the definitions named there, and at each `if` of a
definition it must know which side holds from what the code tested on that path. The way that holds up is one
`fn` for each `def`, whose contract `returns` the `def`, and a caller that branches where the specification
branches. Its example is `paper/examples/weighted_sum.ode`. What is tested, on x86-64 and AArch64, with the
verifier in Lean (`odeverify`) and the one in Rust (`ode-verify2`):

- the example is shown, and the Quickstart and the source of its PDF hold the example as it is tested;
- of the helper's result the caller knows what the helper's contract says and no more: with a bound in the
  loop's `maintains` that only the helper's body would give (`99 * i` for `255 * i`) the loop is not shown,
  and the same bound IS shown where the helper is an `inline fn` (its body is pasted into the caller: it
  hides nothing);
- the caller tests the result, not the byte again: where it tests the byte, or the result and then adds the
  byte, or calls the helper a second time for the sum, it is not shown; where there is no helper at all and
  the caller tests the byte, it is shown (the verifier opens the definition where no value is held for it);
- where bytes are kept out of the trace the helper's body uses `select` under the same `returns`: shown with
  `trace depends on nothing`, and the body with `if` is refused there for the jump;
- on Linux x86-64 the compiled example is run, and what it returns compared with sums computed here.
"""
import os
import platform
import random
import re
import shutil
import subprocess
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

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
EXAMPLE_PATH = os.path.join(ROOT, "paper", "examples", "weighted_sum.ode")


def example():
    """The example's code: the file after its first line (a comment) and the empty line under it."""
    with open(EXAMPLE_PATH, encoding="utf-8") as f:
        head, empty, code = f.read().split("\n", 2)
    assert head.startswith("// ") and empty == "", (head, empty)
    return code


def change(text, *pairs):
    """`text` with each `old` (found exactly once) made `new`."""
    for old, new in pairs:
        assert text.count(old) == 1, (old, text.count(old))
        text = text.replace(old, new)
    return text


HELPER_HEAD = "fn weight_of(c: u8) -> u64\n    returns weight(c) below 256\n    trace depends on c\n{\n"
HELPER_BODY = "    if c < 100 { return c }\n    return 255\n}\n"
LOOP_BODY = "        let w := weight_of(a[i])\n        if w == 255 { return acc }\n        acc := acc + w\n"
BOUND = "        maintains acc <= 255 * i\n"
TIGHT = "        maintains acc <= 99 * i\n"


def sources():
    """The example and what the tests make of it: name -> source."""
    code = example()
    tight = change(code, (BOUND, TIGHT))
    quiet = change(code, ("    trace depends on c\n", "    trace depends on nothing\n"))
    return {
        "example": code,
        # a bound that only the helper's body would give
        "tight": tight,
        # the same bound, the helper an `inline fn`: its body is in the caller, which sees `w == c`, `c < 100`
        "pasted": change(tight, (HELPER_HEAD, "inline fn weight_of(c: u8) -> u64 {\n")),
        "tests the byte": change(code, (LOOP_BODY, "        let w := weight_of(a[i])\n        if a[i] >= 100 { return acc }\n        acc := acc + w\n")),
        "adds the byte": change(code, (LOOP_BODY, "        let c := a[i]\n        let w := weight_of(c)\n        if w == 255 { return acc }\n"
                                                  "        acc := acc + c\n")),
        "calls the helper again": change(code, (LOOP_BODY, "        let w := weight_of(a[i])\n        if w == 255 { return acc }\n"
                                                           "        let again := weight_of(a[i])\n        acc := acc + again\n")),
        # no helper at all: no value is held for `weight(a[i])`, the verifier opens it, and the test of the byte decides it
        "opened": change(code, (LOOP_BODY, "        let c := a[i]\n        if c >= 100 { return acc }\n        acc := acc + c\n")),
        "select": change(quiet, (HELPER_BODY, "    return select(c < 100, c, 255)\n}\n")),
        "quiet if": quiet,
    }


def weighted(data):
    """The specification's `weighted`, computed here."""
    total = 0
    for c in data:
        if c >= 100:
            return total
        total += c
    return total


class FnPerDefTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_fn_per_def_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, text, arch, tag):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(text)
        obj = os.path.join(self.td, f"{tag}_{arch}.o")
        res = ode_audit.pack_verified(src, None, obj, os.path.join(self.td, f"{tag}_{arch}.proof"),
                                      fn_name="weighted_sum", target=arch, c_abi=True, verifier="both")
        return obj, res

    def assert_shown(self, text, tag):
        for arch in ARCHES:
            _, res = self.pack(text, arch, tag)
            self.assertEqual((res["verdict"], sorted(res["verifiers"]), [v["ok"] for v in res["verifiers"].values()]),
                             ("shown", sorted(VERIFIERS), [True, True]), f"{tag} {arch}")

    def refusal(self, text, arch, tag):
        """(the verifier's reason, the diagnostic) of a source that is not shown."""
        with self.assertRaises(ode_audit.PackProofError, msg=f"{tag} {arch}") as ctx:
            self.pack(text, arch, tag)
        exc = ctx.exception
        by_sym = {exc.fn_sym: exc.info} if (exc.fn_sym and exc.info) else {}
        diag, _ = ode_tool.format_source_diagnostic(by_sym, exc.pc, exc.fn_sym, exc.reason, target=exc.target,
                                                    contract=exc.contract, spec_text=exc.spec_text)
        return str(exc.reason), diag

    def test_01_the_example_is_shown_by_both_verifiers(self):
        self.assert_shown(example(), "example")
        # the parts the other tests change are in it, each once
        for part in (HELPER_HEAD, HELPER_BODY, LOOP_BODY, BOUND):
            self.assertEqual(example().count(part), 1, part)

    def test_02_the_documents_hold_the_example_as_it_is_tested(self):
        code = example()
        with open(os.path.join(ROOT, "docs", "QUICKSTART.md"), encoding="utf-8") as f:
            quickstart = f.read()
        blocks = [b for b in re.findall(r"```ode\n(.*?)```", quickstart, re.S) if "fn weighted_sum(" in b]
        self.assertEqual(blocks, [code])
        # the PDF's source reads the tested file itself, and shows it whole in two boxes (cut where the caller begins)
        with open(os.path.join(ROOT, "paper", "quickstart.typ"), encoding="utf-8") as f:
            typ = f.read()
        self.assertIn('#let ws_raw   = read("examples/weighted_sum.ode").trim(at: end)\n', typ)
        self.assertIn('#let ws_spec  = ws_raw.slice(ws_raw.position("def weight("), ws_raw.position("\\nfn weighted_sum(")).trim(at: end)\n', typ)
        self.assertIn('#let ws_fn    = ws_raw.slice(ws_raw.position("fn weighted_sum(")).trim(at: end)\n', typ)
        self.assertEqual((typ.count(", ws_spec,"), typ.count(", ws_fn,")), (1, 1))
        self.assertTrue(code.startswith("def weight(") and code.count("\nfn weighted_sum(") == 1)
        # what is said about it, in both
        for name, text in (("docs/QUICKSTART.md", quickstart), ("paper/quickstart.typ", typ)):
            for said in ("give each `def` a `fn` whose contract `returns` it, and branch in the caller where the specification branches",
                         "Of `w` the caller knows what the contract of `weight_of` says and no more",
                         "(hence `acc <= 255 * i`, not `99 * i`)",
                         "So test `w`, not the byte again",
                         "Two calls with identical arguments are known equal",
                         "the helper's body uses `select` in place of `if` under the same `returns`"):
                self.assertIn(said, text, name)
        # the Quickstart no longer sends the coder to an `inline fn` for what follows a definition
        for name, text in (("docs/QUICKSTART.md", quickstart), ("paper/quickstart.typ", typ)):
            self.assertNotIn("`returns <spec_expr>`", text, name)
            self.assertIn("it hides nothing, so a helper that follows a `def` with `if`s belongs in a `fn`", text, name)

    def test_03_the_caller_knows_the_contract_of_the_helper_and_no_more(self):
        for arch in ARCHES:
            reason, diag = self.refusal(sources()["tight"], arch, "tight")
            # the loop's `maintains` is what does not hold again after a pass: the result is only known below 256
            self.assertTrue(reason.startswith("need entail\n"), f"{arch}: {reason[:80]}")
            self.assertIn("obligation site: loop back-edge -> `for` loop at line 25", diag, arch)
            self.assertIn("maintains acc <= 99 * i, weighted(a) == sum_from(a, i, acc)", diag, arch)
        # the same bound where the helper is an `inline fn`
        self.assert_shown(sources()["pasted"], "pasted")

    def test_04_the_caller_tests_the_result_and_not_the_byte_again(self):
        for name in ("tests the byte", "adds the byte"):
            for arch in ARCHES:
                reason, diag = self.refusal(sources()[name], arch, re.sub(r"\W+", "_", name))
                # a comparison of the specification is left open (which `if` of `weight`, or of `sum_from`, holds)
                self.assertRegex(reason, r"\Aneed (below|compare)\n", f"{name} {arch}")
                self.assertIn("def weight", diag, f"{name} {arch}")
        # calling the same helper again with identical arguments is known equal and shown!
        self.assert_shown(sources()["calls the helper again"], "calls_the_helper_again")
        # no helper at all
        self.assert_shown(sources()["opened"], "opened")

    def test_05_bytes_kept_out_of_the_trace_select_in_the_helper(self):
        self.assert_shown(sources()["select"], "select")
        # the body with `if` under that clause is refused for its jump, not taken
        for arch in ARCHES:
            reason, _ = self.refusal(sources()["quiet if"], arch, "quiet_if")
            self.assertIn("a jump on a flag that may depend on values kept out of the trace", reason, arch)

    @unittest.skipUnless(IS_LINUX_X86 and (shutil.which("cc") or shutil.which("gcc")), "runs the x86-64 code on Linux x86-64")
    def test_06_the_compiled_example_returns_the_sums_computed_here(self):
        obj, res = self.pack(example(), "x86_64", "native")
        self.assertEqual(res["verdict"], "shown")
        rng = random.Random(20261130)
        inputs = [[], [0], [99], [100], [255], [99, 99, 100, 99], [5, 254, 7], [99] * 1000, [0] * 999 + [1],
                  [rng.randrange(100) for _ in range(1000)], [rng.randrange(256) for _ in range(64)], [rng.randrange(120) for _ in range(300)]]
        want = [weighted(d) for d in inputs]
        # the bounds are among them: nothing, the largest sum, a stop at the first byte, and a stop in the middle
        self.assertEqual(want[:9], [0, 0, 99, 0, 0, 198, 5, 99000, 1])
        arrays = [f"static const uint8_t s{k}[{max(1, len(d))}] = {{{', '.join(map(str, d)) or '0'}}};" for k, d in enumerate(inputs)]
        checks = [f"CHK({res['symbol']}(s{k}, {len(d)}ULL) == {w}ULL);" for k, (d, w) in enumerate(zip(inputs, want))]
        c_src = "\n".join([
            "#include <stdint.h>", "#include <stdio.h>",
            f"uint64_t {res['symbol']}(const uint8_t *, uint64_t);",
            '#define CHK(c) do { if (!(c)) { fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; } } while (0)',
            *arrays, "int main(void) {", *("    " + c for c in checks),
            f'    printf("fn_per_def_native: OK %d\\n", {len(checks)});', "    return 0;", "}", ""])
        c_path, exe = os.path.join(self.td, "run.c"), os.path.join(self.td, "run")
        with open(c_path, "w") as f:
            f.write(c_src)
        subprocess.run([shutil.which("cc") or shutil.which("gcc"), "-O1", "-o", exe, c_path, obj], check=True, capture_output=True, text=True)
        r = subprocess.run([exe], capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, f"fn_per_def_native: OK {len(checks)}"), r.stderr)


if __name__ == "__main__":
    unittest.main()
