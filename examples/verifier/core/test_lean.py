#!/usr/bin/env python3
"""The proof in `lean/`: what `./ode-verify` accepts keeps its contract, in the sense of `odeverify`. Lean verifies it here.

It is about the definitions in the contract of `ode_verify` as it is now, which `make_lean.py` writes for it, and has one condition: that
both verifiers read the same instructions and the same contract in an object. For the objects made here Lean finds that they do.

    python3 examples/verifier/core/test_lean.py
"""
import concurrent.futures
import os
import random
import re
import shutil
import subprocess
import tempfile
import unittest
from collections import Counter
from pathlib import Path

import make_lean
import fn_cases
from fn_cases import A, X, Fn
from fn_emulate import REGISTERS
from fn_objects import JUMPS, assemble
from test_fn_contract import made
import kdecode  # noqa: E402
import obj as arm64_obj  # noqa: E402

LEAN, PROOF_CORE = Path(__file__).resolve().parent / "lean", make_lean.ROOT / "proof-core"
FILES = "Tables Meaning Path Ops Each Call Twin Aside Stays Good Act Loop Enter Whole Rows Simulate Contracts Meets Traces Agree Object".split()
SAYS = """import Object
open OdeVerify
example : ∀ {prog own cal pb : List Nat} {n mach head : Nat}, Tab prog → Tab own → n ≤ 1024 → mach < 2 ^ 64 → head < 2 ^ 64 → 0 < words.at own fn_contract.STACK →
    cfg_verify.verify_cfg prog n mach head pb own cal = 0 → Keeps ⟨mach, prog, n, own, cal⟩ := cfg_sound
example : ∀ {inp : List Nat}, fn_verify.answer inp = [49, 32, 48, 48, 10] →
    ∃ o, fn_verify.verify_object (odeSlice inp o inp.length) (odeSlice inp 53 o) (fn_verify.copy52 inp 0) = 0 := answer_is
example : ∀ {bob alice text nameB nameA : List Nat}, fn_verify.verify_object bob text nameB = 0 → fn_verify.verify_object alice [] nameA = 0 → (partsOf alice []).acc = text →
    ∀ {arm : Bool} {p q : Ode.Program} {at1 at2 : Nat → Nat} {callee other : String} {c d : Ode.Contract} {defs1 defs2 : List Ode.Def} {fuel1 fuel2 : Nat},
    codeOk ((partsOf bob text).fn text) arm p.code at1 callee = true → says arm (told (partsOf bob text).acc) c defs1 fuel1 = true →
    codeOk ((partsOf alice []).fn []) arm q.code at2 other = true → says arm (told (partsOf alice []).acc) d defs2 fuel2 = true →
    ∀ {world : List Ode.Program} {pieces : List Ode.Piece}, Ode.findProgram world callee = some q → q.fits →
    (Ode.Meets world pieces c defs1 p ∧ Ode.TraceOk world pieces c defs1 p) ∧ Ode.Meets world pieces d defs2 q ∧ Ode.TraceOk world pieces d defs2 q := two_objects
#print axioms cfg_sound
#print axioms answer_is
#print axioms two_objects
"""


def every(rng, arch):
    """A function with instructions of every form that `fn_code` knows, their registers and numbers at random."""
    r = lambda: rng.choice([x for x in REGISTERS[arch] if x not in ("rsp", "x18", "x30")])
    n = lambda most: rng.choice((0, 1, 8, most, rng.randrange(most + 1)))
    some = lambda count, *lines: [line() for line in lines for _ in range(count)]
    if arch == X:
        lines = [x for op in "add sub and or xor cmp mov".split() for x in some(8, lambda: f"{op} {r()}, {r()}")] + [x for op in "add sub cmp mov".split() for x in some(8, lambda: f"{op} {r()}, {n(2**31 - 1)}")]
        lines += [x for c in "e ne b ae a be".split() for x in some(3, lambda: f"cmov{c} {r()}, {r()}")] + some(8, lambda: f"push {r()}", lambda: f"pop {r()}")
        lines += some(3, lambda: f"add rsp, {8 * rng.randrange(1, 33)}", lambda: f"sub rsp, {8 * rng.randrange(1, 33)}") + [f"xor {s}, {s}" for s in some(3, r)] + ["nop", "ret", "call", "call"]
    else:
        lines = [x for op in "add sub and orr eor".split() for x in some(8, lambda: f"{op} {r()}, {r()}, {r()}")] + [x for op in "add sub".split() for x in some(8, lambda: f"{op} {r()}, {r()}, {n(4095)}")]
        lines += some(8, lambda: f"mov {r()}, {r()}", lambda: f"mov {r()}, {n(65535)}", lambda: f"cmp {r()}, {r()}", lambda: f"cmp {r()}, {n(4095)}")
        lines += [x for c in "eq ne hs lo hi ls".split() for x in some(4, lambda: f"csel {r()}, {r()}, {r()}, {c}")] + [x for op in ("ldr", "str") for x in some(8, lambda: f"{op} {rng.choice((r(), 'x30'))}, [sp, {8 * rng.randrange(32)}]")]
        lines += some(3, lambda: f"add sp, sp, {16 * rng.randrange(1, 17)}", lambda: f"sub sp, sp, {16 * rng.randrange(1, 17)}") + ["nop", "ret", "bl", "bl"]
    rng.shuffle(lines)
    for k in range(0, len(lines), 12): lines.insert(k, f"l{k}:")                             # places to jump to, from near by
    for k in [k for k, line in enumerate(lines) if line.endswith(":")][::-1]: lines.insert(k + rng.randrange(1, 9), f"{rng.choice(list(JUMPS[arch]))} {lines[k][:-1]}")
    lines += [x for k, jump in enumerate(JUMPS[arch]) for x in (f"{jump} m{k}", "nop", f"m{k}:")] + ["ret"]
    code = assemble(arch, *lines)
    if arch == X: code = b"\x0F\x84" + (len(code) - 1).to_bytes(4, "little") + code           # a jump to the last return: `odeverify` reads up to there
    at, calls = 6 * (arch == X), []
    for line in lines:
        if line in ("call", "bl"): calls.append(at + (arch == X))
        at += 0 if line.endswith(":") else 2 + 2 * (arch == A) if line.split(" ")[0] in JUMPS[arch] else len(assemble(arch, line))
    return code, calls


class Proof(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        """Everything compiled: of `proof-core/` what it uses, then the definitions, then the proof."""
        cls.tmp = tempfile.TemporaryDirectory(prefix="ode_lean_")
        cls.dir = Path(cls.tmp.name)
        subprocess.run(["lake", "build", "SoundTop", "SoundTrace", "FnReader"], cwd=PROOF_CORE, check=True, capture_output=True)
        env = lambda *cmd: subprocess.run(["lake", "env", *cmd], cwd=PROOF_CORE, capture_output=True, text=True, check=True).stdout.strip()
        cls.lean, cls.env = env("which", "lean"), os.environ | {"LEAN_PATH": f"{cls.dir}:{env('printenv', 'LEAN_PATH')}"}
        (cls.dir / "Definitions.lean").write_text(make_lean.text())
        (cls.dir / "Says.lean").write_text(SAYS)
        cls.said = {}
        for name in ("Definitions", *FILES, "Says"):
            src = (LEAN if name in FILES else cls.dir) / f"{name}.lean"
            r = subprocess.run([cls.lean, "-DwarningAsError=true", f"--root={src.parent}", "-o", f"{cls.dir}/{name}.olean", str(src)], capture_output=True, text=True, env=cls.env)
            cls.said[name] = r.stdout + r.stderr
            if r.returncode: raise AssertionError(f"{name}: {cls.said[name][-3000:]}")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_what_it_relies_on(self):
        uses = re.findall(r"depends on axioms: \[(.*)\]", self.said["Says"])
        self.assertEqual(len(uses), 3)
        for axioms in uses: self.assertLessEqual(set(axioms.split(", ")), {"propext", "Classical.choice", "Quot.sound"})

    def test_nothing_is_left_out(self):
        self.assertEqual({p.stem for p in LEAN.glob("*.lean")} - {"Definitions", "Reads"}, set(FILES))
        for p in LEAN.glob("*.lean"):
            if p.stem in FILES: self.assertEqual(re.findall(r"\b(?:sorry|axiom|native_decide|maxHeartbeats|unsafe|implemented_by|extern|admit)\b", p.read_text()), [], p.name)

    def test_both_read_the_same(self):
        """The condition of the proof holds for each object of `fn_cases.py` that is accepted, for functions with every form of instruction, and for contracts of every kind."""
        rng = random.Random(3)
        eight = {X: fn_cases.number(X, 8, "mov rax, 8", "ret"), A: fn_cases.number(A, 8, "mov x0, 8", "ret")}
        fns = {f"good{k}": c.good for k, c in enumerate(fn_cases.cases())}
        fns |= {f"called{k}": f.alice for k, f in enumerate(fns.values()) if f.alice}
        for k in range(24):
            arch = (X, A)[k % 2]
            code, calls = every(rng, arch)
            fns[f"every{k}"] = Fn(arch, code, made(rng).encode(), 0, relocs=calls, alice=eight[arch])
        fns |= {f"contract{k}": Fn((X, A)[k % 2], assemble((X, A)[k % 2], "ret"), made(rng).encode(), 0) for k in range(60)}
        folder, lines = self.dir / "reads", []
        folder.mkdir()
        for arch, table in ((X, "core/x86.tab"), (A, "arm64/arm64.tab")): shutil.copy(make_lean.ROOT / table, folder / f"{arch}.tab")
        for name, f in fns.items():
            for end, what in ((".o", f.obj), (".called", f.called), (".name", f.want.encode())): (folder / (name + end)).write_bytes(what)
            obj, symbol = str(folder / f"{name}.o"), "accord_" + f.want
            rows = arm64_obj.read_with_needs(obj, symbol) if f.arch == A else kdecode.read_with_needs(obj, symbol, 0, 0)[0]
            code = [f"fn {symbol}", *["machine arm64"] * (f.arch == A), *(f"i {a} {b} {'needs=' + need + ' ' if need else ''}{text}" for a, b, text, need in rows)]
            (folder / f"{name}.code").write_text("\n".join(code) + "\n")
            lines.append(f"{name} {f.arch} {'accord_' + f.alice.want if f.alice else '-'}\n")
        jobs = os.cpu_count() or 1
        for j in range(jobs): (folder / f"cases{j}").write_text("".join(lines[j::jobs]))
        ask = lambda j: subprocess.run([self.lean, "--run", str(LEAN / "Reads.lean"), str(folder), f"cases{j}"], capture_output=True, text=True, env=self.env)
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool: got = list(pool.map(ask, range(jobs)))
        for r in got: self.assertEqual((r.returncode, r.stderr), (0, ""))
        said = dict(line.split(" ", 1) for r in got for line in r.stdout.splitlines())
        self.assertEqual(set(said), set(fns))
        for name, answer in said.items(): self.assertEqual(answer.split(" ", 1)[1], "true true", name)
        self.assertEqual({n for n, a in said.items() if n.startswith(("good", "called")) and not a.startswith("0 ")}, set())


if __name__ == "__main__":
    unittest.main(verbosity=2)
