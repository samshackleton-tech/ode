import SoundFn
import ExecReader
/-!
# What `odeverify --exec` says when it accepts

The contract is the one that `ExecRead.parseExecOcl` reads from the bytes that were chosen, and it means what its own
definitions say.
-/
namespace Ode

namespace SoundProgram

open ExecVerify SoundFn

theorem conclude_ok {table : MachineTable} {defs : List Def} {spec : ExecSpec} {texts : List ByteArray} {job : Job}
    {start : List (Nat × Instr)} {proof : ExecProof} {a : ExecReader.Accepted}
    (h : ExecReader.conclude table defs spec texts job start proof = .ok a) :
    ∃ extra l known proof, closedDefs defs spec.outExpr = true ∧ a.assumed = (l.map Prod.fst).zip texts ∧
      Assumed.contracts table (defs ++ extra) l texts = .ok known ∧ verdictFrom a.pieces (defs ++ extra) known a.fns = none ∧
      verifyExec (defs ++ extra) table.features spec (known ++ a.fns.map fun f => (f.name, f.contract)) ⟨"_start", 0, a.start⟩ proof = .ok () := by
  unfold ExecReader.conclude at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  next => simp at h
  next closed =>
    split at h
    next => simp at h
    next known hk =>
      split at h
      next => simp at h
      next v =>
        split at h
        next => simp at h
        next e =>
          cases Except.ok.inj h
          exact ⟨_, _, known, proof, by simpa using closed, rfl, hk, v, e⟩

theorem verifyProgram_ok {table : MachineTable} {chosen statement proof : ByteArray} {texts : List ByteArray}
    {a : ExecReader.Accepted} (accepted : ExecReader.verifyProgram table chosen statement proof texts = .ok a) :
    ∃ defs spec extra l known proof, ExecRead.parseExecOcl (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, spec) ∧
      closedDefs defs spec.outExpr = true ∧ a.assumed = (l.map Prod.fst).zip texts ∧
      Assumed.contracts table (defs ++ extra) l texts = .ok known ∧ verdictFrom a.pieces (defs ++ extra) known a.fns = none ∧
      verifyExec (defs ++ extra) table.features spec (known ++ a.fns.map fun f => (f.name, f.contract)) ⟨"_start", 0, a.start⟩ proof = .ok () := by
  unfold ExecReader.verifyProgram at accepted
  cases read : ExecRead.parseExecOcl (table.rows.any fun r => r.name == "svc0") chosen with
  | error e => simp [read, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  | ok dc =>
    obtain ⟨defs, spec⟩ := dc
    simp only [read, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
    repeat' split at accepted
    all_goals first
      | (simp at accepted; done)
      | exact let ⟨extra, l, known, proof, h⟩ := conclude_ok accepted; ⟨defs, spec, extra, l, known, proof, rfl, h⟩

/-- **What `shown` and `requires NAME …` mean for a program.** If `verifyProgram` accepts, the bytes that were chosen say
a contract. Take any world in which the functions of the statement are where they are named, and each function that is
assumed to keep a contract is where it is named and keeps the one that its text says. There a program with these
instructions meets the contract that was chosen: from every state in which Linux starts it, for every input. -/
theorem verifyProgram_sound {table : MachineTable} {chosen statement proof : ByteArray} {texts : List ByteArray}
    {a : ExecReader.Accepted} (accepted : ExecReader.verifyProgram table chosen statement proof texts = .ok a) :
    ∃ defs spec, ExecRead.parseExecOcl (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, spec) ∧
      ∀ world : List Program, Linked world a.fns →
        Kept world a.pieces (table.rows.any fun r => r.name == "svc0") a.assumed →
        ∀ p : Program, p.code = a.start → MeetsExec world a.pieces spec defs p := by
  obtain ⟨defs, spec, extra, l, known, proof, read, closed, names, assumed, verdict, start⟩ := verifyProgram_ok accepted
  refine ⟨defs, spec, read, fun world place kept p code => ?_⟩
  have known' := known_of_kept assumed (names ▸ kept)
  have start' : verifyExec (defs ++ extra) table.features spec (known ++ a.fns.map fun f => (f.name, f.contract)) p proof = .ok () := by
    unfold verifyExec at start ⊢; rw [code]; exact start
  have same : (chosen == chosen) = true := by cases chosen with | mk d => exact beq_self_eq_true d
  refine SoundExec.verifyExecBytes_sound_closed (expectedOcl := chosen) (embeddedOcl := chosen) read same closed (fun name c m => ?_) start'
  rcases List.mem_append.mp m with m | m
  · obtain ⟨q, find, fits, _, meets, _⟩ := known' name c m
    exact ⟨q, find, fits, meets⟩
  · obtain ⟨f, inside, e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨q, at_, meets⟩ := verdictFrom_sound world a.pieces (defs ++ extra) a.fns known
      (fun name c l => let ⟨q, find, fits, _, meets, _⟩ := known' name c (lookup_mem l); ⟨q, find, fits, meets⟩) place verdict f inside
    obtain ⟨q', at', _, fits⟩ := place f inside
    cases at_.symm.trans at'
    exact ⟨q, at_, fits, meets⟩

/-- **A program and the deliveries that it calls add up.** Each function was delivered and verified by itself, and so was
the program. If it relies only on contracts that they were shown to keep, it meets its own, on no condition, in every world
that has them all. -/
theorem program_adds_up {table : MachineTable} {shown : List (String × ByteArray)} {fns : List Fn} (h : AddUp table shown fns)
    {chosen statement proof : ByteArray} {texts : List ByteArray} {a : ExecReader.Accepted}
    (accepted : ExecReader.verifyProgram table chosen statement proof texts = .ok a) (pieces : a.pieces = [])
    (required : ∀ x ∈ a.assumed, x ∈ shown) :
    ∃ defs spec, ExecRead.parseExecOcl (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, spec) ∧
      ∀ world : List Program, Linked world (a.fns ++ fns) → ∀ p : Program, p.code = a.start → MeetsExec world [] spec defs p := by
  obtain ⟨defs, spec, read, all⟩ := verifyProgram_sound accepted
  refine ⟨defs, spec, read, fun world place p code => ?_⟩
  have kept := add_up h fun f m => place f (List.mem_append_right _ m)
  rw [pieces] at all
  exact all world (fun f m => place f (List.mem_append_left _ m)) (fun name text m => kept name text (required _ m)) p code

end SoundProgram

end Ode
