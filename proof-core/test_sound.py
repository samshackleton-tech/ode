#!/usr/bin/env python3
"""The theorems of proof-core are checked by Lean, and rest on nothing but Lean's own three axioms.

    python3 test_sound.py        (skipped where Lean's `lake` is not installed)

`lake build Sound` checks every proof. Then Lean is asked what each theorem depends on: an unfinished proof
would show there as `sorryAx`, an assumption of ours as an axiom's name."""
import os, shutil, subprocess, tempfile, unittest
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import built
HERE = os.path.dirname(os.path.abspath(__file__))
LAKE = shutil.which("lake") or (os.path.expanduser("~/.elan/bin/lake") if os.path.exists(os.path.expanduser("~/.elan/bin/lake")) else None)
THEOREMS = {"Ode.verify_all_sound": "[propext, Classical.choice, Quot.sound]",
            "Ode.verify_sound": "[propext, Classical.choice, Quot.sound]",
            "Ode.Arithmetic.refutes_sound": "[propext, Quot.sound]",
            "Ode.ends_trace": "[propext, Classical.choice, Quot.sound]",
            "Ode.execQ_exec": "[propext, Classical.choice, Quot.sound]",
            "Ode.runs_plain": "[propext, Classical.choice, Quot.sound]",
            "Ode.runs_free": "[propext, Classical.choice, Quot.sound]",
            "Ode.runs_trace": "[propext, Classical.choice, Quot.sound]",
            "Ode.verify_all_trace": "[propext, Classical.choice, Quot.sound]",
            "Ode.verify_all_result": "[propext, Classical.choice, Quot.sound]"}
STATEMENTS = [
    # of the functions of a statement together: what `odeverify` says yes of (`pieces`: the read-only data of
    # the object files, as the statement gives it; `Meets` is of every state in which the program is loaded)
    ("Ode.verify_all_sound : ∀ (world : List Ode.Program) (pieces : List Ode.Piece) (defs : List Ode.Def) (fns : List Ode.Fn), "
     "Ode.Linked world fns → Ode.verdictAll pieces defs fns = none → "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ Ode.Meets world pieces f.contract defs p"),
    # of one function, given that those it calls meet their contracts
    ("Ode.verify_sound : ∀ (world : List Ode.Program) (ctx : Ode.Ctx) (p : Ode.Program) (proof : List Ode.Item), "
     "p.code = ctx.code → Ode.CalleesMeet world ctx → Ode.verdict ctx proof = none → "
     "Ode.Meets world ctx.pieces ctx.contract ctx.defs p"),
    # what is asked of the functions there are: under each name, the instructions the statement gives, lying in memory
    ("def Ode.Linked : List Ode.Program → List Ode.Fn → Prop := fun world fns => "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ p.code = f.code ∧ p.fits"),
    # of the machine alone: two runs from states alike in everything not marked let the same things be observed
    ("Ode.ends_trace : ∀ {world : List Ode.Program} {p : Ode.Program} {a a' b b' : Ode.State}, "
     "Ode.Alike a b → Ode.Ends world p a a' → Ode.Ends world p b b' → a'.trace = b'.trace"),
    # the marks change no value: a run of the machine with marks is a run of the machine without any
    ("Ode.runs_plain : ∀ {world : List Ode.Program} {perm : Ode.Perm} {p : Ode.Program} {Q : Ode.State → Prop} {s : Ode.State}, "
     "Ode.Runs world perm p Q s → Ode.RunsP world perm p (fun t => ∃ s', Q s' ∧ t = s'.plain) s.plain"),
    # and nothing need be forbidden: it is a run of the plain machine that may touch all memory
    ("Ode.runs_free : ∀ {world : List Ode.Program} {perm : Ode.Perm} {p : Ode.Program} {Q : Ode.State → Prop} {s : Ode.State}, "
     "Ode.Runs world perm p Q s → Ode.RunsP world Ode.Perm.all p (fun t => ∃ s', Q s' ∧ t = s'.plain) s.plain"),
    # constant time of what the verifier says yes of, on the plain machine: stated directly on entry agreement
    # (`traceAgree`), with no mention of marks
    ("Ode.verify_all_trace : ∀ (world : List Ode.Program) (pieces : List Ode.Piece) (defs : List Ode.Def) (fns : List Ode.Fn), "
     "Ode.Linked world fns → Ode.verdictAll pieces defs fns = none → "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ "
     "∀ (a b : Ode.State), Ode.Loaded pieces a → f.contract.clear world pieces a → f.contract.pre p a → "
     "Ode.Loaded pieces b → f.contract.clear world pieces b → f.contract.pre p b → "
     "f.contract.traceAgree defs a b → "
     "∀ (a' b' : Ode.State), Ode.EndsP world p a.plain a' → Ode.EndsP world p b.plain b' → a'.trace = b'.trace"),
    # return-value independence (`result depends on`), stated directly on entry agreement (`traceAgree`)
    ("Ode.verify_all_result : ∀ (world : List Ode.Program) (pieces : List Ode.Piece) (defs : List Ode.Def) (fns : List Ode.Fn), "
     "Ode.Linked world fns → Ode.verdictAll pieces defs fns = none → "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ "
     "(f.contract.resultFollowsTrace = true → "
     "∀ (a b : Ode.State), Ode.Loaded pieces a → f.contract.clear world pieces a → f.contract.pre p a → "
     "Ode.Loaded pieces b → f.contract.clear world pieces b → f.contract.pre p b → "
     "f.contract.traceAgree defs a b → "
     "∀ (a' b' : Ode.State), Ode.EndsP world p a.plain a' → Ode.EndsP world p b.plain b' → a'.reg 0 = b'.reg 0) ∧ "
     "∀ (rh : List String), f.contract.resultHidden = some rh → "
     "∀ (a b : Ode.State), Ode.Loaded pieces a → f.contract.clear world pieces a → f.contract.pre p a → "
     "Ode.Loaded pieces b → f.contract.clear world pieces b → f.contract.pre p b → "
     "(f.contract.forResult rh).traceAgree defs a b → "
     "∀ (a' b' : Ode.State), Ode.EndsP world p a.plain a' → Ode.EndsP world p b.plain b' → a'.reg 0 = b'.reg 0"),
    # a run of the plain machine to a function's return: by `execP` with nothing forbidden
    ("Ode.EndsP.ret : ∀ {world : List Ode.Program} (p : Ode.Program) (s : Ode.State) (i : Ode.Instr) (u : Nat → Nat) (s' : Ode.State), "
     "p.fetch s.rip = some i → Ode.execP Ode.Perm.all p i u s = some (Ode.Outcome.returned s') → Ode.EndsP world p s s'"),
    ("Ode.EndsP.step : ∀ {world : List Ode.Program} (p : Ode.Program) (s : Ode.State) (i : Ode.Instr) (u : Nat → Nat) (s1 s' : Ode.State), "
     "p.fetch s.rip = some i → Ode.execP Ode.Perm.all p i u s = some (Ode.Outcome.next s1) → Ode.EndsP world p s1 s' → Ode.EndsP world p s s'"),
    ("Ode.EndsP.call : ∀ {world : List Ode.Program} (p : Ode.Program) (s : Ode.State) (i : Ode.Instr) (name : String) (q : Ode.Program) (s1 s' : Ode.State), "
     "p.fetch s.rip = some i → Ode.callTarget i = some name → Ode.findProgram world name = some q → "
     "Ode.EndsP world q (Ode.afterCallP p q i s) s1 → Ode.EndsP world p s1 s' → Ode.EndsP world p s s'"),
]


@unittest.skipUnless(LAKE, "Lean's lake is not installed")
class Sound(unittest.TestCase):
    def test_the_theorems_are_proved_from_leans_axioms_alone(self):
        env = dict(os.environ, PATH=os.path.dirname(LAKE) + os.pathsep + os.environ["PATH"])
        built.built("Sound")
        built.built("Trace")
        built.built("Plain")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "Ask.lean")
            with open(path, "w") as f:
                f.write("import SoundTop\nimport Trace\nimport Plain\n" + "".join(f"#print axioms {name}\n" for name in THEOREMS) +
                        "#check @Ode.verify_all_sound\n#check @Ode.verify_sound\n#print Ode.Linked\n#check @Ode.ends_trace\n#check @Ode.runs_plain\n"
                        "#check @Ode.runs_free\n#check @Ode.verify_all_trace\n#check @Ode.verify_all_result\n#print Ode.EndsP\n")
            r = subprocess.run([LAKE, "env", "lean", path], cwd=HERE, capture_output=True, text=True, env=env)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        said = " ".join(r.stdout.split())
        for name, axioms in THEOREMS.items(): self.assertIn(f"'{name}' depends on axioms: {axioms}", said)
        self.assertNotIn("sorry", said)
        for statement in STATEMENTS: self.assertIn(statement, said.replace("@", ""))

    def test_no_proof_is_left_open_in_the_text(self):
        for name in sorted(os.listdir(HERE)):
            if name.endswith(".lean"):
                with open(os.path.join(HERE, name)) as f: text = f.read()
                self.assertNotIn("sorry", text, name)
                self.assertNotIn("axiom ", text, name)

    def test_a_function_meets_the_contract_that_was_chosen(self):
        """`odeverify --function`: what is concluded is about the contract read from the chosen bytes, and about the
        definitions in it alone."""
        env = dict(os.environ, PATH=os.path.dirname(LAKE) + os.pathsep + os.environ["PATH"])
        built.built("SoundFn")
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "AskFn.lean")
            with open(path, "w") as f:
                f.write("import SoundFn\n#print axioms Ode.SoundFn.verifyFunctionBytes_sound\n#check @Ode.SoundFn.verifyFunctionBytes_sound\n")
            r = subprocess.run([LAKE, "env", "lean", path], cwd=HERE, capture_output=True, text=True, env=env)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        said = " ".join(r.stdout.split()).replace("@", "")
        self.assertIn("depends on axioms: [propext, Classical.choice, Quot.sound]", said)
        self.assertIn(
            "Ode.FnReader.verifyFunctionBytes table chosen name statement proof = Except.ok (pieces, fns) → "
            "∃ defs c f, Ode.FnRead.readFunction (table.rows.any fun r => r.name == \"svc0\") chosen = Except.ok (defs, c) ∧ "
            "f ∈ fns ∧ f.name = name ∧ ∀ (world : List Ode.Program), Ode.Linked world fns → "
            "∃ p, Ode.findProgram world name = some p ∧ p.code = f.code ∧ Ode.Meets world pieces c defs p ∧ Ode.TraceOk world pieces c defs p ∧ "
            "∀ (others : List String), c.resultHidden = some others → Ode.TraceOk world pieces (c.forResult others) defs p", said)

    def test_deliveries_add_up(self):
        """What `requires NAME ...` means, of a function and of a program (`odeverify --exec`), and that the condition is met when
        a function that keeps each of those contracts is delivered too. No two of the deliveries are verified together."""
        env = dict(os.environ, PATH=os.path.dirname(LAKE) + os.pathsep + os.environ["PATH"])
        built.built("SoundProgram")
        names = [f"Ode.{n}" for n in ("SoundFn.verifyAssuming_sound", "SoundFn.add_up", "SoundFn.linked", "SoundProgram.verifyProgram_sound", "SoundProgram.program_adds_up")]
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "AskAssumed.lean")
            with open(path, "w") as f:
                f.write("import SoundProgram\n" + "".join(f"#print axioms {n}\n#check @{n}\n" for n in names) + "#print Ode.SoundFn.Kept\n#print Ode.SoundFn.AddUp\n")
            r = subprocess.run([LAKE, "env", "lean", path], cwd=HERE, capture_output=True, text=True, env=env)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        said = " ".join(r.stdout.split()).replace("@", "")
        for n in names: self.assertIn(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]", said)
        arm64 = "(table.rows.any fun r => r.name == \"svc0\")"
        for statement in (
                f"Ode.FnReader.verifyAssuming table chosen name statement proof texts = Except.ok a → ∃ defs c f, Ode.FnRead.readFunction {arm64} chosen = Except.ok (defs, c) ∧ "
                f"f ∈ a.fns ∧ f.name = name ∧ ∀ (world : List Ode.Program), Ode.Linked world a.fns → Ode.SoundFn.Kept world a.pieces {arm64} a.assumed → "
                "∃ p, Ode.findProgram world name = some p ∧ p.code = f.code ∧ Ode.Meets world a.pieces c defs p ∧ Ode.TraceOk world a.pieces c defs p ∧ "
                "∀ (others : List String), c.resultHidden = some others → Ode.TraceOk world a.pieces (c.forResult others) defs p",
                f"Ode.SoundFn.AddUp table shown fns → ∀ {{world : List Ode.Program}}, Ode.Linked world fns → Ode.SoundFn.Kept world [] {arm64} shown",
                "fun world pieces arm64 assumed => ∀ (name : String) (text : ByteArray), (name, text) ∈ assumed → ∀ (defs : List Ode.Def) (c : Ode.Contract), "
                "Ode.FnRead.readFunction arm64 text = Except.ok (defs, c) → ∃ q, Ode.findProgram world name = some q ∧ q.fits ∧ Ode.Meets world pieces c defs q ∧ "
                "Ode.TraceOk world pieces c defs q ∧ ∀ (others : List String), c.resultHidden = some others → Ode.TraceOk world pieces (c.forResult others) defs q",
                "Ode.SoundFn.AddUp table shown fns → Ode.FnReader.verifyAssuming table chosen name statement proof texts = Except.ok a → a.pieces = [] → "
                "(∀ (x : String × ByteArray), x ∈ a.assumed → x ∈ shown) → Ode.SoundFn.AddUp table ((name, chosen) :: shown) (a.fns ++ fns)",
                "(List.map Ode.Fn.name fns).Nodup → ∀ (base : Ode.Fn → Nat), (∀ (f : Ode.Fn), f ∈ fns → { name := f.name, base := base f, code := f.code }.fits) → "
                "Ode.Linked (List.map (fun f => { name := f.name, base := base f, code := f.code }) fns) fns",
                f"Ode.ExecReader.verifyProgram table chosen statement proof texts = Except.ok a → ∃ defs spec, Ode.ExecRead.parseExecOcl {arm64} chosen = Except.ok (defs, spec) ∧ "
                f"∀ (world : List Ode.Program), Ode.Linked world a.fns → Ode.SoundFn.Kept world a.pieces {arm64} a.assumed → "
                "∀ (p : Ode.Program), p.code = a.start → Ode.MeetsExec world a.pieces spec defs p",
                "Ode.SoundFn.AddUp table shown fns → ∀ {chosen statement proof : ByteArray} {texts : List ByteArray} {a : Ode.ExecReader.Accepted}, "
                "Ode.ExecReader.verifyProgram table chosen statement proof texts = Except.ok a → a.pieces = [] → (∀ (x : String × ByteArray), x ∈ a.assumed → x ∈ shown) → "
                f"∃ defs spec, Ode.ExecRead.parseExecOcl {arm64} chosen = Except.ok (defs, spec) ∧ "
                "∀ (world : List Ode.Program), Ode.Linked world (a.fns ++ fns) → ∀ (p : Ode.Program), p.code = a.start → Ode.MeetsExec world [] spec defs p"):
            self.assertIn(statement, said)

    def test_exec_soundness_theorems_are_proved_from_leans_axioms_alone(self):
        env = dict(os.environ, PATH=os.path.dirname(LAKE) + os.pathsep + os.environ["PATH"])
        built.built("SoundExec")
        exec_theorems = {
            "Ode.SoundExec.verifyExec_sound": "[propext, Classical.choice, Quot.sound]",
            "Ode.SoundExec.verifyExecBytes_sound": "[propext, Classical.choice, Quot.sound]",
            "Ode.SoundExec.verifyExecBytes_sound_closed": "[propext, Classical.choice, Quot.sound]",
        }
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "AskExec.lean")
            with open(path, "w") as f:
                f.write("import SoundExec\n" + "".join(f"#print axioms {n}\n" for n in exec_theorems) + "#check @Ode.SoundExec.verifyExecBytes_sound_closed\n")
            r = subprocess.run([LAKE, "env", "lean", path], cwd=HERE, capture_output=True, text=True, env=env)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        said = " ".join(r.stdout.split())
        for name, axioms in exec_theorems.items():
            self.assertIn(f"'{name}' depends on axioms: {axioms}", said)
        self.assertNotIn("sorry", said)
        self.assertIn("Ode.ExecRead.parseExecOcl", said)
        self.assertIn("Ode.MeetsExec", said)


if __name__ == "__main__":
    unittest.main()
