#!/usr/bin/env python3
"""The theorems of proof-core are checked by Lean, and rest on nothing but Lean's own three axioms.

    python3 test_sound.py        (skipped where Lean's `lake` is not installed)

`lake build Sound` checks every proof. Then Lean is asked what each theorem depends on: an unfinished proof
would show there as `sorryAx`, an assumption of ours as an axiom's name."""
import collections, os, re, shutil, subprocess, tempfile, unittest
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
    # of the functions of a statement together: what `accord-verify-lean` says yes of
    ("Ode.verify_all_sound : ∀ (world : List Ode.Program) (defs : List Ode.Def) (fns : List Ode.Fn), "
     "Ode.Linked world fns → Ode.verdictAll defs fns = none → "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ Ode.Meets world f.contract defs p"),
    # of one function, given that those it calls meet their contracts
    ("Ode.verify_sound : ∀ (world : List Ode.Program) (ctx : Ode.Ctx) (p : Ode.Program) (proof : List Ode.Item), "
     "p.code = ctx.code → Ode.CalleesMeet world ctx → Ode.verdict ctx proof = none → "
     "Ode.Meets world ctx.contract ctx.defs p"),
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
    ("Ode.verify_all_trace : ∀ (world : List Ode.Program) (defs : List Ode.Def) (fns : List Ode.Fn), "
     "Ode.Linked world fns → Ode.verdictAll defs fns = none → "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ "
     "∀ (a b : Ode.State), f.contract.clear world a → f.contract.pre p a → "
     "f.contract.clear world b → f.contract.pre p b → "
     "f.contract.traceAgree defs a b → "
     "∀ (a' b' : Ode.State), Ode.EndsP world p a.plain a' → Ode.EndsP world p b.plain b' → a'.trace = b'.trace"),
    # return-value independence (`result depends on`), stated directly on entry agreement (`traceAgree`)
    ("Ode.verify_all_result : ∀ (world : List Ode.Program) (defs : List Ode.Def) (fns : List Ode.Fn), "
     "Ode.Linked world fns → Ode.verdictAll defs fns = none → "
     "∀ (f : Ode.Fn), f ∈ fns → ∃ p, Ode.findProgram world f.name = some p ∧ "
     "(f.contract.resultFollowsTrace = true → "
     "∀ (a b : Ode.State), f.contract.clear world a → f.contract.pre p a → "
     "f.contract.clear world b → f.contract.pre p b → "
     "f.contract.traceAgree defs a b → "
     "∀ (a' b' : Ode.State), Ode.EndsP world p a.plain a' → Ode.EndsP world p b.plain b' → a'.reg 0 = b'.reg 0) ∧ "
     "∀ (rh : List String), f.contract.resultHidden = some rh → "
     "∀ (a b : Ode.State), f.contract.clear world a → f.contract.pre p a → "
     "f.contract.clear world b → f.contract.pre p b → "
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

    def test_every_theorem_is_used(self):
        """Lean does not say where a theorem or a definition is used by nothing. Only those that say what the proof shows are for its readers alone."""
        for_readers = {"verify_all_sound", "verify_all_trace", "verify_all_result", "runs_plain", "runs_free", "runs_trace", "verifyExecBytes_sound", "program_adds_up", "callMeets"}
        given, words = set(), collections.Counter()
        for folder in (HERE, os.path.join(os.path.dirname(HERE), "examples")):
            for at, within, names in os.walk(folder):
                within[:] = [d for d in within if not d.startswith(".")]
                for name in names:
                    if name.endswith(".lean"):
                        with open(os.path.join(at, name)) as f: text = re.sub(r"/-.*?-/|--[^\n]*", "", f.read(), flags=re.S)
                        words.update(re.findall(r"[^\W\d][\w'?!]*", text))
                        if at == HERE:
                            for whole, n in re.findall(r"^((?:private |protected )?(?:theorem|def|abbrev) ([\w'?!.]+).*?)(?=^\S|\Z)", text, re.M | re.S):
                                given.add(n := n.split(".")[-1])
                                words[n] -= len(re.findall(rf"(?<![\w'?!]){re.escape(n)}(?![\w'?!])", whole))        # (where it uses itself)
        self.assertEqual({n for n in given if words[n] == 0} - for_readers, set())

    def test_what_a_verdict_on_a_file_means(self):
        """`accord-verify-lean ID FILE [CONTRACT ...]`: what is concluded is about the bytes of the file, and about the contract in it with the
        hash that was chosen. If the file requires contracts, it holds where the functions that keep them do; that is so when
        files that keep them are delivered too, and no two of these files are verified together."""
        env = dict(os.environ, PATH=os.path.dirname(LAKE) + os.pathsep + os.environ["PATH"])
        built.built("Receipt")
        names = [f"Ode.{n}" for n in ("SoundObject.verifyObject_sound", "SoundObject.add_up", "SoundFn.linked", "SoundProgram.verifyFile_sound", "SoundProgram.program_adds_up", "SoundProgram.program_sound",
                                         "Receipt.of_function", "Receipt.of_program", "Receipt.function", "Receipt.program", "Receipt.returns", "Receipt.leaves", "Receipt.writes")]
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "AskFiles.lean")
            with open(path, "w") as f:
                f.write("import Receipt\n" + "".join(f"#print axioms {n}\n#check @{n}\n" for n in names) +
                        "".join(f"#print Ode.{n}\n" for n in ("SoundFn.Kept", "SoundObject.Delivered", "SoundObject.CodesOf", "SoundObject.CodeOf", "SoundProgram.loaded", "Receipt.Function", "Receipt.Program", "Receipt.Writes")))
            r = subprocess.run([LAKE, "env", "lean", path], cwd=HERE, capture_output=True, text=True, env=env)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        said = " ".join(r.stdout.split()).replace("@", "")
        for n in names:
            axioms, = re.findall(rf"'{re.escape(n)}' depends on axioms: \[(.*?)\]", said)
            self.assertLessEqual(set(axioms.split(", ")), {"propext", "Classical.choice", "Quot.sound"}, n)
        arm64 = "(table.rows.any fun r => r.name == \"svc0\")"
        chosen = f"o.file = file ∧ {arm64} = o.arm ∧ Ode.Blake3.contractId o.contract = id ∧ "
        for statement in (
                # a function
                f"Ode.FnReader.verifyObject table id file texts = Except.ok a → ∃ o defs c codes f, {chosen}a.contract = o.contract ∧ Ode.Object.glance file = (o.arm, o.contract) ∧ "
                "Ode.FnRead.readFunction o.arm o.contract = Except.ok (defs, c) ∧ Ode.SoundObject.CodesOf table o codes ∧ "
                "List.map (fun f => (f.name, f.code)) a.fns = Ode.SoundObject.named (Ode.Blake3.contractName o.contract) ((List.map Prod.fst o.fns).zip codes) ∧ "
                "f ∈ a.fns ∧ f.name = Ode.Blake3.contractName o.contract ∧ ∀ (world : List Ode.Program), Ode.Linked world a.fns → "
                "Ode.SoundFn.Kept world o.arm (Ode.FnReader.byName texts) → ∃ p, Ode.findProgram world f.name = some p ∧ p.fits ∧ p.code = f.code ∧ "
                "Ode.Meets world c defs p ∧ Ode.TraceOk world c defs p ∧ "
                "∀ (others : List String), c.resultHidden = some others → Ode.TraceOk world (c.forResult others) defs p",
                # what is required is there
                "fun world arm64 assumed => ∀ (name : String) (text : ByteArray), (name, text) ∈ assumed → ∀ (defs : List Ode.Def) (c : Ode.Contract), "
                "Ode.FnRead.readFunction arm64 text = Except.ok (defs, c) → ∃ q, Ode.findProgram world name = some q ∧ q.fits ∧ Ode.Meets world c defs q ∧ "
                "Ode.TraceOk world c defs q ∧ ∀ (others : List String), c.resultHidden = some others → Ode.TraceOk world (c.forResult others) defs q",
                "Ode.SoundObject.Delivered table contracts fns → Ode.FnReader.verifyObject table id file texts = Except.ok a → "
                "(∀ (t : ByteArray), t ∈ texts → t ∈ contracts) → Ode.SoundObject.Delivered table (a.contract :: contracts) (a.fns ++ fns)",
                f"Ode.SoundObject.Delivered table contracts fns → ∀ {{world : List Ode.Program}}, Ode.Linked world fns → Ode.SoundFn.Kept world {arm64} (Ode.FnReader.byName contracts)",
                "(List.map Ode.Fn.name fns).Nodup → ∀ (base : Ode.Fn → Nat), (∀ (f : Ode.Fn), f ∈ fns → { name := f.name, base := base f, code := f.code }.fits) → "
                "Ode.Linked (List.map (fun f => { name := f.name, base := base f, code := f.code }) fns) fns",
                # a program: with what it calls in other files, and by itself
                f"Ode.SoundObject.Delivered table contracts fns → ∀ {{id : String}} {{file : ByteArray}} {{texts : List ByteArray}} {{a : Ode.ExecReader.Accepted}}, "
                "Ode.ExecReader.verifyFile table id file texts = Except.ok a → (∀ (t : ByteArray), t ∈ texts → t ∈ contracts) → "
                "∃ o defs spec, o.file = file ∧ Ode.Blake3.contractId o.contract = id ∧ Ode.ExecRead.parseExec o.arm o.contract = Except.ok (defs, spec) ∧ "
                "∀ (world : List Ode.Program), Ode.Linked world (a.fns ++ fns) → ∀ (p : Ode.Program), p.code = a.start → Ode.MeetsExec world spec defs p",
                f"Ode.ExecReader.verifyFile table id file texts = Except.ok a → ∃ o defs spec codes, {chosen}Ode.Object.glance file = (o.arm, o.contract) ∧ "
                "Ode.ExecRead.parseExec o.arm o.contract = Except.ok (defs, spec) ∧ Ode.SoundObject.CodesOf table o codes ∧ (texts = [] → "
                "∃ p, p ∈ Ode.SoundProgram.loaded o codes ∧ p.name = \"_start\" ∧ Ode.MeetsExec (Ode.SoundProgram.loaded o codes) spec defs p)",
                # what an acceptance says to somebody who has understood the text of the contract
                "Ode.Object.glance file = (arm, text) → ∀ {defs : List Ode.Def} {c : Ode.Contract}, Ode.FnRead.readFunction arm text = Except.ok (defs, c) → "
                "∀ {Says : Ode.State → Ode.State → Prop}, (∀ (p : Ode.Program) (s s' : Ode.State), c.pre p s → c.post defs s s' → Says s s') → "
                "∀ {table : Ode.MachineTable} {id : String} {a : Ode.FnReader.Accepted}, Ode.FnReader.verifyObject table id file [] = Except.ok a → "
                "Ode.Blake3.contractId text = id ∧ Ode.Receipt.Function table file (Ode.Blake3.contractName text) c defs Says",
                "fun table file name c defs Says => ∃ o codes fns, o.file = file ∧ Ode.SoundObject.CodesOf table o codes ∧ "
                "List.map (fun f => (f.name, f.code)) fns = Ode.SoundObject.named name ((List.map Prod.fst o.fns).zip codes) ∧ "
                "∀ (world : List Ode.Program), Ode.Linked world fns → ∃ p, Ode.findProgram world name = some p ∧ p.fits ∧ Ode.TraceOk world c defs p ∧ "
                "(∀ (others : List String), c.resultHidden = some others → Ode.TraceOk world (c.forResult others) defs p) ∧ ∀ (s : Ode.State), c.clear world s → c.pre p s → Ode.RunsPlain world (c.perm s) p (Says s) s",
                "Ode.Object.glance file = (arm, text) → ∀ {defs : List Ode.Def} {spec : Ode.ExecSpec}, Ode.ExecRead.parseExec arm text = Except.ok (defs, spec) → "
                "∀ {Says : List Ode.Byte → Nat → Ode.IoState → Prop}, (∀ (input : List Ode.Byte) (code : Nat) (io : Ode.IoState), "
                "(∀ (m : Nat), spec.maxStdin = some m → input.length ≤ m) → Ode.ExecPost spec defs input code io → Says input code io) → "
                "∀ {table : Ode.MachineTable} {id : String} {a : Ode.ExecReader.Accepted}, Ode.ExecReader.verifyFile table id file [] = Except.ok a → "
                "Ode.Blake3.contractId text = id ∧ Ode.Receipt.Program table file spec Says",
                "fun table file spec Says => ∃ o codes p, o.file = file ∧ Ode.SoundObject.CodesOf table o codes ∧ p ∈ Ode.SoundProgram.loaded o codes ∧ p.name = \"_start\" ∧ "
                "∀ (input : List Ode.Byte) (s : Ode.State), (∀ (m : Nat), spec.maxStdin = some m → input.length ≤ m) → Ode.ExecClear (Ode.SoundProgram.loaded o codes) spec.stack s → "
                "Ode.ExecEntry spec.stack p s → Ode.RunsExec (Ode.SoundProgram.loaded o codes) spec.arm64 (Ode.execPerm spec.stack s) p (Says input) s { stdin := input, stdout := [] }",
                "fun f input code io => if io.failed = true then 1 ≤ code ∧ code < 256 else code = 0 ∧ io.stdin = [] ∧ "
                "List.map (fun x => ↑x) io.stdout = f (List.map (fun x => ↑x) input)",
                # a receipt gives this for a file, or says why not
                "Except String (PLift (∀ {table : Ode.MachineTable} {id : String} {a : Ode.ExecReader.Accepted}, Ode.ExecReader.verifyFile table id file [] = Except.ok a → "
                "Ode.Receipt.Program table file (order (Ode.Object.glance file).fst) Says))",
                "Except String (PLift (∀ {table : Ode.MachineTable} {id : String} {a : Ode.FnReader.Accepted}, Ode.FnReader.verifyObject table id file [] = Except.ok a → "
                "Ode.Receipt.Function table file (Ode.Blake3.contractName (Ode.Object.glance file).snd) (order (Ode.Object.glance file).fst) defs (Says (Ode.Object.glance file).fst)))",
                # the functions are those in the bytes of the code, each from its place on and without a gap
                "fun table o codes => codes.length = o.fns.length ∧ ∀ (f : ((String × ByteArray) × Nat) × Ode.SoundObject.Code), "
                "f ∈ (o.fns.zip o.text.snd).zip codes → Ode.SoundObject.CodeOf table o.arm (o.calledAt f.fst.snd) f.fst.fst.snd 0 f.snd",
                "Ode.SoundObject.CodeOf table arm calls code code.size []",
                "Ode.SoundObject.Writes table arm calls code at_ i n → Ode.SoundObject.CodeOf table arm calls code (at_ + n) more → Ode.SoundObject.CodeOf table arm calls code at_ ((at_, i) :: more)",
                "((name, code), start) => { name := name, base := o.base + start, code := code }) ((Ode.SoundObject.named \"_start\" ((List.map Prod.fst o.fns).zip codes)).zip o.text.snd)"):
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
        self.assertIn("Ode.ExecRead.parseExec", said)
        self.assertIn("Ode.MeetsExec", said)


if __name__ == "__main__":
    unittest.main()
