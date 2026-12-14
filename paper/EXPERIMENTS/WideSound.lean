import WideReceipt
import WideProof
import SessionLink

/-! State precisely what each normal decision says about the decoded
job. In particular, an application can pass without the four requested
facts. No inference that the library is wrong follows from their absence. -/
namespace WideReceipt
open Ode SessionOrder WideOrder
open SessionOffer (symbol hop)
open SessionImage (physical)
open Reduction (Slot placedOK imageAt)

variable {job : Job} {slots : List Slot} {arm : Bool} {f : Features} {r : Bool}

def Checked (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (r : Bool) :=
  job.checkSections none = .ok () ∧ verdictAll job.pieces job.defs job.fns = none ∧
    ∃ d a b c door, Shape job slots arm f d a b c door ∧ r = present width a b

theorem exactTest : inspect job slots arm f = .ok r ↔ Checked job slots arm f r := by
  constructor
  · intro pass
    unfold inspect at pass
    split at pass
    · dsimp only at pass
      split at pass
      · rename_i shape
        split at pass
        · contradiction
        rename_i sections
        split at pass
        · rename_i verified
          exact ⟨sections,verified,_,_,_,_,_,shape,(Except.ok.inj pass).symm⟩
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨sections,verified,d,a,b,c,door,shape,rfl⟩
    simp only [inspect,sections,verified,ite_true]
    rw [shape.2.1,shape.2.2.1]
    change (if Shape job slots arm f d a b c door then _ else _) = _
    rw [ite_eq_left shape]

private theorem formula (arm : Bool) (s : State) (d : Bodies) :
    ∃ e v, (order arm).returns = some e ∧ Value (dictionary d) ((order arm).env s) e v ∧
      Value [goal] ((order arm).env s) e v := by
  let val := Val.int (s.reg (SessionMeaning.ra arm) ^^^ s.reg (SessionMeaning.rb arm) ^^^ s.reg 2 : Nat)
  refine ⟨_,val,rfl,⟨6,?_⟩,⟨6,?_⟩⟩
  all_goals cases arm <;> rfl

/-- The export uses only the formula Carol ordered. Compare the two
interpretations even at states that violate the entry requirements. -/
theorem independent (arm : Bool) (d : Bodies) :
    Selected.Reading (order arm) (dictionary d) [goal] := by
  constructor
  · intro s t post
    obtain ⟨pc,sp,regs,mem,ret,small,_,vec,bound,_⟩ := post
    refine ⟨pc,sp,regs,mem,?_,small,?_,vec,bound,?_⟩
    · obtain ⟨e,v,expr,left,right⟩ := formula arm s d
      intro out same
      rw [Option.some.inj (same.symm.trans expr),(ret e expr).unique left]
      exact right
    · simp [order,scalar]
    · simp [order,scalar]
  · intro a b same
    exact (SessionMeaning.view true arm (dictionary d) a b).mpr
      ((SessionMeaning.view true arm [goal] a b).mp same)

/-- The outer result is always available. A positive answer gives the
running law as well, from just the prefix for the operations. -/
def Justified (job : Job) (slots : List Slot) (arm : Bool) (f : Features) (r : Bool) :=
  let w := imageAt (physical job) slots
  Checked job slots arm f r ∧ placedOK (physical job) slots = true ∧ Linked w job.fns ∧
    Selected.Entry w [] [goal] symbol (order arm) ∧
    (r = true → WideProof.Agreement w arm width ∧ Selected.Entry w [] [goal] "client" (order arm))

theorem justified (pass : inspect job slots arm f = .ok r) : Justified job slots arm f r := by
  obtain ⟨_,ok,d,a,b,c,door,shape,answer⟩ := exactTest.mp pass
  obtain ⟨empty,terms,fns,roles,name,want,_,placed⟩ := shape
  let w := imageAt (physical job) slots
  have linked : Linked w job.fns := by
    intro fn member
    apply Reduction.placed_link placed fn
    rw [← List.take_append_drop 4 job.fns] at member
    exact List.mem_append.mpr (List.mem_append.mp member).symm
  rw [empty,terms] at ok
  refine ⟨exactTest.mp pass,placed,linked,?_,?_⟩
  · have view : Selected.Reading door.contract (dictionary d) [goal] := by
      rw [want]; exact independent arm d
    have serves := Selected.provide (done := []) (fun _ _ h => by simp [List.lookup] at h)
      linked ok (by rw [fns]; simp : door ∈ job.fns) view
    rw [name,want] at serves
    exact serves
  · intro yes
    rw [fns] at ok
    have library := ((Substitution.cut [] (dictionary d) [] [a,b,c] [client arm f,door]).mp ok).1
    have ops : Linked w [a,b,c] := by
      intro g mem; apply linked; rw [fns]; exact List.mem_append_left [client arm f,door] mem
    have fact := (WideProof.direct (HelperDelivery.above (physical job) slots)
      (by decide : width ≤ M64) ops library (List.Subset.refl _) roles (answer.symm.trans yes)).1
    refine ⟨fact,fact.close (f := f) ?_⟩
    intro g mem; apply linked; rw [fns,List.mem_singleton.mp mem]; simp

/-- For either normal report, every input triple has a complete
execution of the export. All these executions in the model have the
ordered result and one common address trace at the specified entries. -/
theorem allInputs (pass : inspect job slots arm f = .ok r) :
    let w := imageAt (physical job) slots
    ∃ p, findProgram w symbol = some p ∧ ∃ trace : List (Nat × Nat), ∀ a b c,
      (∃ t, SessionMeaning.Run w arm p a b c t) ∧ ∀ t, SessionMeaning.Run w arm p a b c t →
        t.trace = trace ∧ t.reg 0 = (a ^^^ b ^^^ c).toNat ∧ t.rip = 3072 ∧ t.reg RSP = 2048 := by
  obtain ⟨p,hit,fits,_,meets,quiet,_⟩ := (justified pass).2.2.2.1
  exact ⟨p,hit,SessionMeaning.allInputs (HelperDelivery.above _ _) fits meets quiet⟩

/-- A transfer to the right name alone would not identify the
instruction. Bind the exact jump and the caller to the same target. -/
theorem locations (pass : inspect job slots arm f = .ok r) :
    let w := imageAt (physical job) slots
    ∃ p q, findProgram w symbol = some p ∧ p.code = [(0,hop arm)] ∧
      findProgram w "client" = some q ∧ q.code = code arm ∧ q.fits := by
  obtain ⟨checked,_,linked,_⟩ := justified pass
  obtain ⟨_,_,_,_,_,_,door,shape,_⟩ := checked
  obtain ⟨_,_,fns,_,name,_,jump,_⟩ := shape
  obtain ⟨p,hit,body,_⟩ := linked door (by rw [fns]; simp)
  obtain ⟨q,go,same,fit⟩ := linked (client arm f) (by rw [fns]; simp)
  rw [name] at hit
  exact ⟨p,q,hit,body.trans jump,go,same,fit⟩

open SessionMeaning (Inputs ready)
open SessionProtocol (schedule argRegs)

/-- Follow the actual exported jump. Even if another explanation of
the same code is possible, the record must give the right arguments,
in order, with three states that the program can really reach. -/
theorem visits (yes : inspect job slots arm f = .ok true) {p : Program}
    (selected : findProgram (imageAt (physical job) slots) symbol = some p) :
    let w := imageAt (physical job) slots
    let R := LiveStates.Reached (LawCalls.actual w arm width)
    ∃ q, findProgram w "client" = some q ∧ q.code = code arm ∧
      ∀ s, (order arm).clear w [] s → (order arm).pre p s →
      ∀ a b c, Inputs arm s a b c → ∀ t, EndsP w p s.plain t →
        let visits := CallDiary.Records w q (argRegs arm) (afterTail q s).plain t
        (∃ log, visits log) ∧ ∀ log, visits log →
          ∃ x y z, R x a ∧ R y (a ^^^ b) ∧ R z (a ^^^ b ^^^ c) ∧
            log = schedule a.toNat b.toNat c.toNat x.val y.val z.val (t.reg 0) ∧
            t.reg 0 = (a ^^^ b ^^^ c).toNat := by
  obtain ⟨_,q,hit,jump,go,same,fit⟩ := locations yes
  rw [selected] at hit; cases hit
  have law := ((justified yes).2.2.2.2 rfl).1
  obtain ⟨_,supply⟩ := law.services
  refine ⟨q,go,same,?_⟩
  intro s clear pre a b c inputs t run
  have taken := (SessionLink.enters jump go pre.1).mp run
  refine ⟨CallDiary.complete.mp taken,?_⟩
  intro log seen
  have legal : (order arm).pre q (afterTail q s) := by
    obtain ⟨_,regs,sp,top,_,rest⟩ := (ready true arm p s).mp pre
    exact (ready true arm q _).mpr ⟨rfl,regs,sp,top,fit,rest⟩
  exact WideSession.protocol (s := afterTail q s) supply law.determined
    (LiveStates.smallest law.determined law.messages) same clear legal inputs seen f

end WideReceipt

#print axioms WideReceipt.exactTest
#print axioms WideReceipt.independent
#print axioms WideReceipt.justified
#print axioms WideReceipt.allInputs
#print axioms WideReceipt.locations
#print axioms WideReceipt.visits
