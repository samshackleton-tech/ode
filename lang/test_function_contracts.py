#!/usr/bin/env python3
"""Each verifier reads the contract of a function itself.

What `FnRead.lean` and `fn_read.rs` make of a contract is compared line by line with each other and with the lines the
prover is given. (`test_meaning.py` holds those lines against what the text means.) Then: what they refuse, and that
nothing that comes with the code can change what is verified."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for d in (HERE, ROOT / "proof-core", ROOT / "core", ROOT / "kcheck", ROOT / "arm64", ROOT / "advice"):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import ode
import ode_audit
import ode_proof_view
import statement
import test_meaning
from delivered import File
from elf_fixture import rebound
from ode2_parse import Ode2ParseErr, OWN_NAMES, parse_acc
from ode_canon import accord_symbol, blake3_b32 as id_of
from test_meaning import VERIFIERS

# Every kind of line a contract can come to, and each way of writing a type.
KINDS = """\
contract (a: [2]u32, i: u64) -> u64 { ensures result < 5 reveal i / 8 reveal a[1] stack(0) }
contract (a: [2]u32, i: u64) -> vartime u64 { ensures !(result >= 5) && result != i reveal i stack(0) }
contract (b: bool, i: {x: u64 | x < 9 && 2 * x <= 12}) -> bool { ensures if b { result } else { i == 3 } stack(0) }
contract (b: vartime bool, i: {x: u32 in 1..90 | x <= 80}) -> bool { ensures result == b stack(0) }
contract (x: u64, y: u64) -> u64 { requires aligned(x, 16), x - 3 * y > 5 requires x == 2 * y + 1 ensures result == x stack(64) }
contract (x: u64 in 3..) -> u64 in 3.. { ensures result == x stack(0) }
contract (x: vartime u64 in ..7, y: u8, z: usize) -> u64 in 1..=9 { ensures result == x + 1 stack(0) }
contract (out a: [16]u8 align(8), b: []u8, c: [8]u8) { requires disjoint(a, b, c, 64), aligned(b, 8), c.u32(4) <= 9, c[1] < 7
    ensures a == [0 for i in 0..16] ensures a.u16(2) < 4 && a[15] <= 3 stack(64 + 16 * bits((b.len - 3) / 2)) }
const K: u64 = 1000 const M: u32 = 100 contract (x: u32, y: u64) -> u32 { requires y < K requires 3 * y + 5 <= 80 ensures result == x +% M stack(16 + 8 * y) }
spec fn g(a: [4]u32) -> [2]u32 { [a[0], a[3]] } contract (mut a: [4]u32, k: u64) { ensures a[0..2] == g(old(a)), a[2..4] == [lo(k + 1), hi(k + 1)] needs(avx, avx512) decreases k stack(0) }
contract (out a: [4]u32, b: [4]u32) { ensures a[0..2] == b[1..3] ensures a[2..4] == b[0..2] stack(0) }
contract (x: u32, y: u32) -> u32 { ensures result == x *% y stack(0) }
contract (out a: [2]u16, out b: [3]u64, x: u16) { ensures a == [x, 5], b == [x, 1, 2] stack(0) }
contract (out a: [8]u8, b: [2]u32) -> u32 { ensures a == bytes_of([b[1], b[0]]) ensures result == b[1] +% b[0] stack(0) }
contract (mut a: [2]u64, mut b: [2]vartime u8) { ensures a == [old(a)[1], old(a)[0]] ensures b == old(b) with [0: 7] stack(0) }
contract (mut a: [2]u64) { requires a[0] < 65 ensures a == [old(a)[0], 7], a[0] < 65, a.u64(8) <= 9 stack(0) }
contract (mut a: [8]u8, k: u8) -> u8 { ensures a == [old(a)[7 - j] ^ k for j in 0..8], result == old(a)[0] stack(0) }
"""
KINDS = [t for t in KINDS.replace("\n    ", " ").splitlines()]

REFUSED = {
    "a definition that is not there": "contract (x: u64) -> u64 { ensures result == f(x) stack(0) }",
    "a name that is not there": "contract (x: u64) -> u64 { ensures result == y stack(0) }",
    "a `mut` array as it is after the call": "contract (mut a: [2]u32) { ensures a == [a[1], old(a)[1]] stack(0) }",
    "what an `out` array held": "contract (out a: [2]u32) { ensures a == [old(a)[1], 0] stack(0) }",
    "an array that is not promised": "contract (out a: [2]u32, out b: [2]u32) { ensures a == [1, 2] stack(0) }",
    "an array promised twice": "contract (out a: [2]u32) { ensures a == [1, 2] ensures a == [1, 3] stack(0) }",
    "parts with a gap": "contract (out a: [4]u32) { ensures a[0..1] == [1] ensures a[2..4] == [1, 2] stack(0) }",
    "parts that stop short": "contract (out a: [4]u32) { ensures a[0..2] == [1, 2] stack(0) }",
    "a part of bytes": "contract (out a: [4]u8) { ensures a[0..2] == [1, 2] ensures a[2..4] == [1, 2] stack(0) }",
    "no promise": "contract (x: u64) { stack(0) }",
    "nothing said of the result": "contract (x: u64) -> u64 { ensures x == x stack(0) }",
    "no stack": "contract (x: u64) -> u64 { ensures result == x }",
    "two stacks": "contract (x: u64) -> u64 { ensures result == x stack(0) stack(8) }",
    "two parameters of one name": "contract (x: u64, x: u64) -> u64 { ensures result == x stack(0) }",
    "a parameter that has the name of a length": "contract (a: []u8, a_len: u64) -> u64 { ensures result == a.len stack(0) }",
    "a range past the type": "contract (x: u64) -> u8 in 0..300 { ensures result == 299 stack(0) }",
    "an empty range": "contract (x: u64 in 5..5) -> u64 { ensures result == x stack(0) }",
    "a bound past the array": "contract (a: [8]u8) -> u64 { requires a.u64(1) < 5 ensures result == a[0] stack(0) }",
    "a boundary that is no power of two": "contract (x: u64) -> u64 { requires aligned(x, 12) ensures result == x stack(0) }",
    "a product of two arguments": "contract (x: u64, y: u64) -> u64 { requires x * y < 9 ensures result == x stack(0) }",
    **{f"a definition called `{name}`": f"spec fn {name}(x: u64) -> u32 {{ 7 }} contract (x: u64) -> u32 {{ ensures result == {name}(x) stack(0) }}"
       for name in sorted(OWN_NAMES - {"result", "aligned", "disjoint"})},    # (These three are no functions, and a contract in canonical form has no such definition.)
    "a parameter with the name of a constant": "const K: u64 = 5 contract (K: u64) -> u64 { ensures result == K stack(0) }",
    "registers of its own": "contract (x: u64) -> u64 { ensures result == x stack(0) calling(in: [rdx], out: rax) }",
    "text after it": "contract (x: u64) -> u64 { ensures result == x stack(0) } contract (x: u64) -> u64 { ensures result == 0 stack(0) }",
    "a clause that is not known": "contract (x: u64) -> u64 { ensures result == x assumes x < 5 stack(0) }",
}

PROGRAM = """\
spec fn four(x: u64) -> nat { 4 * x }

fn twice(x: u64) -> u64
    requires x < 1000
    ensures result == 2 * x
    stack(0)
{
    return x + x
}

extern "C" fn go(x: u64, y: u64) -> u64
    requires x < 500
    ensures result == four(x)
    stack(64)
{
    let t = twice(x)
    return twice(t)
}
"""


def run(exe, *args):
    r = subprocess.run([str(exe), *map(str, args)], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def lines_of(text):
    """The lines the prover is given for a contract; a constant's name as the number it is."""
    spec = ode.Spec(text)
    (name,) = spec.contracts
    rows = statement.contract_lines(spec.contracts[name], name, spec.consts) + statement.definitions(text)
    for c, v in spec.consts.items():
        rows = [r.replace(f"(call {c})", f"(num {v})") for r in rows if not r.startswith(f"def {c} ")]
    return sorted(rows)


def pack(source, folder, fn="go", arch="x86_64"):
    """The object of a function: its path, and the audit's report."""
    path, obj = folder / "go.ode", folder / "go.o"
    path.write_text(source, encoding="utf-8")
    return obj, ode_audit.pack_verified(str(path), str(obj), fn_name=fn, target=arch, verifier="both")


class TestFunctionContracts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = mock.patch.dict(os.environ, {"ODE_PROOF_CACHE": "0"})
        cls.env.start()
        cls.folder = tempfile.TemporaryDirectory(prefix="ode_chosen_")
        cls.dir = Path(cls.folder.name)

    @classmethod
    def tearDownClass(cls):
        cls.folder.cleanup()
        cls.env.stop()

    def read(self, texts):
        files = [self.dir / f"read-{i}.acc" for i in range(len(texts))]
        for f, t in zip(files, texts): f.write_text(t, encoding="utf-8")
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            return {name: list(pool.map(lambda f: run(exe, "--read", f), files)) for name, exe in VERIFIERS.items()}

    def test_01_both_verifiers_read_what_the_prover_is_given(self):
        repository = [f.read_text(encoding="utf-8") for f in sorted(ROOT.glob("examples/**/*.acc"))]
        repository = [t for t in repository if "\nexecutable {" not in "\n" + t]
        self.assertGreater(len(repository), 30)
        written = [test_meaning.Writer(seed, depth).of_a_function() for first, n, depth in ((500000, 900, 1), (600000, 600, 2)) for seed in range(first, first + n)]
        texts = KINDS + repository + written
        want = [lines_of(t) for t in texts]
        kinds = {row.split()[0] for rows in want for row in rows}
        every = {"arg", "returns", "retbelow", "retfrom", "outbelow", "rbelow", "postfact", "result", "ensures", "ensuresw", "needs", "below", "atleast",
                 "align", "disjoint", "hidden", "traceexpr", "resultdep", "stack", "stackbits", "stacklin", "fndecreases", "linpre", "def"}
        self.assertEqual(kinds, every)
        for name, got in self.read(texts).items():
            for text, rows, (rc, out) in zip(texts, want, got):
                self.assertEqual((rc, sorted(out.splitlines())), (0, rows), f"{name}\n{text}")

    def test_02_what_is_not_read_is_refused(self):
        for name, got in self.read(list(REFUSED.values())).items():
            for what, (rc, out) in zip(REFUSED, got):
                with self.subTest(what, verifier=name):
                    self.assertEqual(rc, 1, out)
                    self.assertIn("refused: ", out)

    def test_02b_a_definition_has_a_name_of_its_own(self):
        for name in sorted(OWN_NAMES):
            with self.subTest(name), self.assertRaisesRegex(Ode2ParseErr, f"line 2: `{name}` is a name of the language"):
                parse_acc(f"const K: u64 = 1\nspec fn {name}(x: u64) -> u64 {{ x }}\n")

    def test_03_nothing_beside_the_contract_says_what_is_verified(self):
        """The proof section says more of the private functions, and nothing of the one that is asked about."""
        for arch in ("x86_64", "arm64"):
            obj, res = pack(PROGRAM, self.dir, arch=arch)
            self.assertEqual(res["verdict"], "shown")
            own, last = res["canonical_acc"], lambda head: head.rindex("fn ")

            def ask(want, what, change=lambda head: head, contract=own):
                """The same code, said to be of this contract, with a change in what its proof section says before the proof."""
                file = File.of(rebound(obj.read_bytes(), res["symbol"], {"symbol": accord_symbol(id_of(contract)), "canonical": contract}))
                head, proof = file.proof.decode().split("for ", 1)
                self.assertEqual(("\nstack " in head[:last(head)], "\nstack " in head[last(head):]), (True, False))
                said = ode_audit.ask(replace(file, proof=(change(head) + "for " + proof).encode()).bytes(), id_of(contract), verifier="both")
                with self.subTest(what, arch=arch): self.assertEqual({n: v["ok"] for n, v in said.items()}, {"odeverify": want, "verify2": want}, said)

            again = "def f0 a0 = (bin * (num 4) (name a0))\n"
            ask(True, "as it is")
            for line in ("stack 64", "stack 0", "below a0 500", "returns (num 0)", "arg a0 number", "keeps", "needs avx2"):
                ask(False, f"the line `{line}` for the function asked about", lambda head: head + line + "\n")
            ask(False, "another name", lambda head: head[:last(head)] + "fn other\n")
            ask(False, "no private function", lambda head: head[last(head):])
            ask(False, "a last function that is another", lambda head: head + "fn empty\nstack 0\n")
            ask(False, "a contract without a function", lambda head: "fn more\narg a0 number\nreturns (num 0)\nstack 0\n" + head)
            ask(True, "a definition that only a private function could use", lambda head: head + "def hd0 x = (name x)\n")
            ask(False, "its definition a second time", lambda head: head + again)
            for before, after in (("4 * a0", "5 * a0"), ("a0 < 500", "a0 < 501"), ("stack(64)", "stack(0)"), ("a0: u64", "a0: u32")):
                self.assertIn(before, own)
                ask(before == "a0: u64", f"a contract with {after}", contract=own.replace(before, after))
            ask(False, "a definition that only the proof has", lambda head: head + again, own[own.index("contract"):])

    def test_04_a_mistake_in_the_translation_for_the_prover(self):
        """Until this change, both verifiers were given lines that Python made of the chosen contract. A mistake there
        once let a program that returns zero pass for the upper half of a sum (`contract-meaning.md`)."""
        head = 'extern "C" fn go(x: u64, y: u64) -> u32\n    ensures result == u32((x +% y) >> 40)\n    stack(0)\n{\n'
        real = statement.contract_lines

        def mistaken(*args, **kw):
            return ["returns (num 0)" if row.startswith("returns ") else row for row in real(*args, **kw)]

        with mock.patch.object(statement, "contract_lines", mistaken):
            _, res = pack(head + "    return 0\n}\n", self.dir)
        self.assertEqual((res["verdict"], {k: v["ok"] for k, v in res["verifiers"].items()}), ("refused", {"odeverify": False, "verify2": False}))
        obj, res = pack(head + "    let s: u64 = x +% y\n    return u32(s >> 40)\n}\n", self.dir)
        self.assertEqual(res["verdict"], "shown")
        with mock.patch.object(statement, "contract_lines", mistaken):          # (a right program does not need those lines)
            self.assertEqual(ode_audit.audit_binary(str(obj), contract=res["contract_b32"], verifier="both")["verdict"], "shown")

    def test_05_an_instruction_names_registers_of_its_machine(self):
        """AArch64's x18 is none of them: it is the platform's. On macOS a number kept there is lost now and then."""
        moves = 'extern "C" fn go(x: u64) -> u64\n    ensures result == x\n    stack(0)\n{\n    for %s asm {\n        mov %s, %s\n        mov %s, 7\n        mov %s, %s\n        ret\n    }\n}\n'
        for arch, (arg, ret, kept), good, bad in (("x86_64", ("rdi", "rax", "rcx"), "r11", ("x1", "ecx", "r16", "")),
                                                  ("arm64", ("x0", "x0", "x17"), "x16", ("x18", "x31", "w1", "rcx", ""))):
            source = moves % (arch, kept, arg, ret, ret, kept)
            obj, res = pack(source, self.dir, arch=arch)
            self.assertEqual(res["verdict"], "shown", res)
            lines, proof = ode_proof_view.statement_of(str(obj))
            text = "\n".join(lines) + "\n"
            self.assertEqual(text.count("." + kept), 2, text)
            (self.dir / "p").write_text("\n".join(proof) + "\n", encoding="utf-8")
            for other in (kept, good, *bad):
                (self.dir / "s").write_text(text.replace("." + kept, "." + other), encoding="utf-8")
                for name, exe in VERIFIERS.items():
                    rc, out = run(exe, "--statement", self.dir / "s", self.dir / "p")
                    with self.subTest(other, verifier=name, arch=arch):
                        self.assertEqual((rc, out.startswith("shown")), (int(other in bad), other not in bad), out)
        # The object of somebody who does not use this assembler; and what this assembler says.
        raw = obj.read_bytes()
        for r, verdict in ((16, "shown"), (18, "refused")):
            code = raw
            for word in (0xAA0003E0 | 17, 0xAA0003E0 | 17 << 16):                      # mov x17, x0; mov x0, x17
                old, new = (w.to_bytes(4, "little") for w in (word, word + (r - 17) * (1 if word & 31 == 17 else 1 << 16)))
                self.assertEqual(code.count(old), 1)
                code = code.replace(old, new)
            obj.write_bytes(code)
            for verifier in ("odeverify", "verify2"):
                with self.subTest(f"mov x{r}, x0", verifier=verifier):
                    self.assertEqual(ode_audit.audit_binary(str(obj), contract=res["contract_b32"], verifier=verifier)["verdict"], verdict)
        for r in ("x18", "w18"):
            line = source.replace("mov x17, x0", f"mov {r}, {r[0]}0")
            with self.assertRaisesRegex((SystemExit, ValueError), f"line 6: .*`{r}` is the platform's"): pack(line, self.dir, arch="arm64")

    def test_06_clean_design_a_monomorphic_readers(self):
        """Readers emit pure monomorphic ops (`+32`/`>>>32`/`>>32`/`+64`/`-64`, zero `number.of`),
        treat every `[N]u32` uniformly (`fixed` + `align 4`), drop dead `rotl`/`rotr` builtins, and
        refuse calls to missing definitions in executable contracts."""
        cases = [
            "contract (a: [2]u32, x: u32, y: u64) -> u32 { ensures result == ((a[0] +% x) >>> 7) +% (x >> 3) stack(0) }",
            "contract (x: u64, y: u64) -> u64 { ensures result == (x +% y) -% 1 stack(0) }",
            "spec fn rotr(x: u32) -> u32 { x >>> 5 }\ncontract (x: u32) -> u32 { ensures result == rotr(x) stack(0) }",
        ]
        got = self.read(cases)
        for name, outputs in got.items():
            rc0, out0 = outputs[0]
            self.assertEqual(rc0, 0, (name, out0))
            self.assertNotIn("number.of", out0, name)
            self.assertIn("arg a fixed 8", out0, name)
            self.assertIn("align a 4", out0, name)
            self.assertIn("+32", out0, name)
            self.assertIn(">>>32", out0, name)
            self.assertIn(">>32", out0, name)
            rc1, out1 = outputs[1]
            self.assertEqual(rc1, 0, (name, out1))
            self.assertIn("+64", out1, name)
            self.assertIn("-64", out1, name)
            rc2, out2 = outputs[2]
            self.assertEqual(rc2, 0, (name, out2))
            self.assertIn("def rotr x =", out2, name)
        bad_exec = "executable {\n    ensures stdout == unknown_fn(stdin)\n    stack(0)\n}\n"
        for name, outputs in self.read([bad_exec]).items():
            rc, out = outputs[0]
            self.assertNotEqual(rc, 0, (name, out))

    def test_07_r2_failstop_parity_and_fits_u64(self):
        """Round 2 fail-stop parity: non-constant stack subtrahend, `result` parameter name,
        excess parameter arity, non-constant `le_bytes` width on packed arrays, and `u64(...)`
        not eliding `counter(...)` on unchecked `let` or `spec fn` annotations."""
        refused = [
            "contract (n: u64, k: u64) -> u64 { ensures result == n stack(64 + 32 * (n - k)) }",
            "contract (result: u64) -> u64 { ensures result == 0 stack(0) }",
            "contract (a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64) -> u64 { ensures result == a0 stack(0) }",
            "contract (a: []u8, b: []u8, c: []u8, d: []u8) -> u64 { ensures result == a.len stack(0) }",
            "contract (a: [2]u64, w: u64) -> u64 { ensures result == le_bytes(w, a)[0] stack(0) }",
        ]
        for name, outputs in self.read(refused).items():
            for src, (rc, out) in zip(refused, outputs):
                with self.subTest(verifier=name, src=src):
                    self.assertNotEqual(rc, 0, f"{name} accepted {src}:\n{out}")
        # Unchecked `let v: u64 = a + b` and `spec fn f(...) -> u64 { a + b }` must still lower `u64(...)` via `counter(...)`.
        wrap_cases = [
            "spec fn f(a: u64, b: u64) -> u64 { let v: u64 = a + b\n u64(v) }\ncontract (a: u64, b: u64) -> u64 { ensures result == f(a, b) stack(0) }",
            "spec fn g(a: u64, b: u64) -> u64 { a + b }\ncontract (a: u64, b: u64) -> u64 { ensures result == u64(g(a, b)) stack(0) }",
        ]
        for name, outputs in self.read(wrap_cases).items():
            for src, (rc, out) in zip(wrap_cases, outputs):
                with self.subTest(verifier=name, src=src):
                    self.assertEqual(rc, 0, (name, out))
                    self.assertIn("(call counter ", out, (name, out))


if __name__ == "__main__":
    unittest.main()
