import LawReceipt
import LawLibrary
import AnswerImage

/-! The decision is exact for the evidence requested. The positive
case establishes the law in the world of the actual application. -/
namespace LawReceipt
open Ode SessionOrder
open SessionOffer (symbol hop)
open SessionImage (physical)
open Reduction (Slot placedOK imageAt)

/-- Exactly what a normal answer asserts, including a report that the
requested checks are missing. -/
def Checked (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (r : Bool) :=
  ∃ d a b c door, job.pieces = [] ∧ job.defs = dictionary d ∧
    job.fns = [a,b,c,client arm f,door] ∧
    Substitution.exportsOf [a,b,c] [] = LawOrder.roles arm 256 ∧
    door.name = symbol ∧ door.contract = order arm ∧ door.code = [(0,hop arm)] ∧
    placedOK (physical job) slots = true ∧ job.checkSections none = .ok () ∧
    verdictAll job.pieces job.defs job.fns = none ∧ r = LawOrder.present a b

variable {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {r : Bool}

private theorem proceed {c : Prop} [Decidable c] {why : String} {rest : Except String Bool} :
    ((if c then .error why else rest) = .ok r) ↔ ¬c ∧ rest = .ok r := by
  split <;> simp_all

theorem binds (ok : inspect job slots arm f = .ok r) : Checked job slots arm f r := by
  unfold inspect at ok
  split at ok
  · dsimp only at ok
    simp only [proceed] at ok
    obtain ⟨empty,defs,orderOf,roles,name,contract,code,placed,rest⟩ := ok
    split at rest
    · contradiction
    rename_i sections
    simp only [proceed, Except.ok.injEq] at rest
    obtain ⟨passed,eq⟩ := rest
    simp at empty defs orderOf roles name contract code placed passed
    exact ⟨_,_,_,_,_,empty,defs,orderOf,roles,name,contract,code,placed,sections,passed,
      eq.symm⟩
  · contradiction

/-- Completeness for recognizing these records in the decoded job,
not for producing a proof of a true assertion. -/
theorem exactTest : inspect job slots arm f = .ok r ↔ Checked job slots arm f r := by
  refine ⟨binds,?_⟩
  rintro ⟨d,a,b,c,door,empty,terms,orderOf,roles,name,contract,code,placed,sections,passed,rfl⟩
  rw [empty,terms,orderOf] at passed
  simp [inspect,empty,terms,orderOf,dictionary,roles,name,contract,code,placed,sections]
  exact passed

def Justified (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (r : Bool) :=
  let w := imageAt (physical job) slots
  Checked job slots arm f r ∧ Linked w job.fns ∧
  ∃ d, job.defs = dictionary d ∧ AnswerImage.Service w d arm ∧
    (r = true → LawLibrary.Certified w d arm 256 ∧ Selected.Entry w [] [goal] "client" (order arm))

/-- Use the application verdict for the application. Derive the law
from just the verified prefix and the designated facts, then supply
it to the caller proof made before the library arrived. -/
theorem justified (ok : inspect job slots arm f = .ok r) : Justified job slots arm f r := by
  have checked := binds ok
  obtain ⟨d,a,b,c,door,empty,terms,orderOf,roles,name,contract,code,placed,_,passed,answer⟩ := checked
  obtain ⟨linked,service⟩ := AnswerImage.certified (ops := [a,b,c]) (f := f) empty terms orderOf
    roles name contract code placed passed
  refine ⟨binds ok,linked,d,terms,service,?_⟩
  intro yes
  let w := imageAt (physical job) slots
  rw [empty,terms,orderOf] at passed
  have library := ((Substitution.cut [] (dictionary d) [] [a,b,c] [client arm f,door]).mp passed).1
  have actual : Linked w [a,b,c] := by
    intro g mem
    apply linked
    rw [orderOf]
    exact List.mem_append_left [client arm f,door] mem
  have laws := LawLibrary.direct service.high (by decide : 256 ≤ M64) actual library
    (List.Subset.refl _) roles (answer.symm.trans yes)
  refine ⟨laws,laws.close (f := f) ?_⟩
  intro g mem
  apply linked
  rw [orderOf]
  simp only [List.mem_singleton] at mem
  rw [mem]; simp

end LawReceipt

#print axioms LawReceipt.binds
#print axioms LawReceipt.exactTest
#print axioms LawReceipt.justified
