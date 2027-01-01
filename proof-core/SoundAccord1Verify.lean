import Accord1Verify
import SoundAccord1Kept
/-!
# What `shown` means for a contract of Accord 1

`verify_sound` starts from the bytes of the file and the ID of the contract.
-/
namespace Accord

open Ode (MachineTable Object Fn Program)

/-- **What `shown` means.** Suppose `verify` accepts the bytes of a file and the ID of the contract that was chosen. Then the file is an object that
has a text with this hash, which says the contract `a.contract`, and each definition that it uses under the hash by which it is named. The bytes of its
functions are these instructions by the table, and none of them needs a feature of the processor that the contract does not allow. In every program in
which these functions are where they are named, the function that the object exports keeps the contract. -/
theorem verify_sound {table : MachineTable} {id : String} {file : ByteArray} {a : Accepted} (accepted : verify table id file = .ok a) :
    ∃ o codes, o.file = file ∧ (table.rows.any fun r => r.name == "svc0") = o.arm ∧ readBundle o.contract = .ok (id, a.contract, a.definitions) ∧ Ode.SoundObject.CodesOf table o codes ∧
      a.fns.map (fun f => (f.name, f.code)) = Ode.SoundObject.named (symbol id) ((o.fns.map Prod.fst).zip codes) ∧
      (∀ f ∈ a.fns, ∀ i ∈ f.code, ∀ w, i.2.need = some w → w ∈ a.contract.needs) ∧
      ∀ world : List Program, Ode.Linked world a.fns → ∃ q, Ode.findProgram world (symbol id) = some q ∧ q.fits ∧ a.contract.Kept a.definitions o.arm world q := by
  unfold verify at accepted
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
  repeat' split at accepted
  all_goals first
    | (simp at accepted; done)
    | skip
  rename_i _ o made arm _ bundle read same _ _ _ parts _ _ oc old yes _ taken said _ b settled _ fit
  cases accepted
  obtain ⟨theirs, p, defs⟩ := bundle
  have same : theirs = id := by simpa using same
  subst same
  have arm : (table.rows.any fun r => r.name == "svc0") = o.arm := by simpa using arm
  obtain ⟨codes, f, code, which, inside, named, all⟩ := Ode.SoundObject.settled_sound (o := { o with proof := parts.2 }) arm old said settled
  refine ⟨o, codes, Ode.SoundObject.read_ok made, arm, read, code, which, fun f hf i hi w hw => ?_, fun world place => ?_⟩
  · have none_ : ((b.fns.flatMap Fn.code).find? fun i => !allowed p.needs i.2) = none := by
      cases h : (b.fns.flatMap Fn.code).find? fun i => !allowed p.needs i.2 with
      | none => rfl
      | some i => exact absurd h (fit i)
    have := List.find?_eq_none.mp none_ i (List.mem_flatMap.mpr ⟨f, hf, hi⟩)
    simpa [allowed, hw] using this
  · obtain ⟨q, at_, fits, _, meets, trace, _⟩ := all world place fun _ _ m => by simp [Ode.FnReader.byName] at m
    have yes : oc.2.arm64 = o.arm ∧ Same.restates p defs oc.1 oc.2 = true := by simpa using yes
    exact ⟨q, named ▸ at_, fits, yes.1 ▸ restates_kept yes.2 fits meets trace⟩

end Accord
