import AnswerReceipt
import ExtraAnswer

/-! The executable produces a Checked report. Release it with these
consequences: service in one world and the meaning of each answer. -/
namespace AnswerReceipt
open Ode SessionOrder SessionMeaning AnswerVisits AnswerImage ExtraAnswer
open SessionImage (physical)
open Reduction (Slot imageAt placedOK)

def Meaning (d : Bodies) (depth : Nat) : Report → Prop
  | .short => atDepth d depth = none ∧ ∃ m > depth, ∃ k,
      OneAnswer.Probe (steps d) k ∧ atDepth d m = some (val k)
  | .yes => atDepth d depth = some (val 0) ∧ Qualifies d ∧
      ∀ R, Laws d R ↔ R = (steps d).readout
  | .no n => atDepth d depth = some (.int n) ∧ 0 < n ∧ n < 256 ∧ ¬ Qualifies d ∧
      ∀ a b, ¬ OneAnswer.Answer (steps d) a [b] (a ^^^ b)

/-- In particular, the only way to defer is to get no value. A
completed evaluation always produces an integer in the byte range. -/
theorem sound {w : List Program} {arm : Bool} {d : Bodies}
    (h : Service w d arm) (f : Features) (depth : Nat) : Meaning d depth (report d depth) := by
  unfold report
  cases got : atDepth d depth with
  | none => exact ⟨got, deeper h f got⟩
  | some v =>
    obtain ⟨k,rfl,_⟩ := (predict h f got).2
    change Meaning d depth (if (k.toNat : Int) = 0 then .yes else .no k.toNat)
    split
    next zero =>
      have x : k = 0 := BitVec.eq_of_toNat_eq (Int.natCast_eq_zero.mp zero)
      subst k
      exact ⟨got,(predict h f got).1.mpr rfl,interpretation h f got⟩
    next nz =>
      have bound := k.isLt
      exact ⟨got,by omega,by omega,fun q => nz ((criterion h f got).mp q),everyPair h f got nz⟩

/-- Bind the extra answer to the job the verifiers actually saw. -/
def Justified (job : Job) (slots : List Slot) (arm : Bool) (depth : Nat) (r : Report) :=
  let world := imageAt (physical job) slots
  job.checkSections none = .ok () ∧ verdictAll job.pieces job.defs job.fns = none ∧
  placedOK (physical job) slots = true ∧ Linked world job.fns ∧
  ∃ d, job.defs = dictionary d ∧ Service world d arm ∧ Meaning d depth r

theorem justified {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {depth : Nat}
    {r : Report} (accepted : Checked job slots arm f depth r) : Justified job slots arm depth r := by
  obtain ⟨d,ops,door,empty,terms,orderOf,imports,name,want,jump,placed,sections,passed,rfl⟩ := accepted
  obtain ⟨linked,service⟩ := certified empty terms orderOf imports name want jump placed passed
  exact ⟨sections,passed,placed,linked,d,terms,service,sound service f depth⟩

end AnswerReceipt

#print axioms AnswerReceipt.sound
#print axioms AnswerReceipt.justified
#print axioms AnswerReceipt.inspect
