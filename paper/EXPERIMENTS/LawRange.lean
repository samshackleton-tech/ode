import LawSound
import ExtraAnswer
import SpareWalk

/-! Can a different account of the same programs repair a wrong
reply? Keep the code, placement, ABI and role shapes. Allow different
storage bounds, mathematical bodies and proof records. -/
namespace LawRange
open Ode SessionOrder LawOrder LawReading LawCalls OneAnswer

variable {w : List Program} {arm : Bool} {n m : Nat} {d e : Bodies}
variable {a b y : B} {bs : List B}

/-- Raise the upper bound on the stored argument of feed and readout.
The result bound on start and feed does not affect a legal entry. -/
private theorem limits (le : n ≤ m) (arm : Bool) (p : Program) (s : State) :
    ((start arm n).pre p s → (start arm m).pre p s) ∧
    ((feed arm n).pre p s → (feed arm m).pre p s) ∧
    ((readout arm n).pre p s → (readout arm m).pre p s) := by
  refine ⟨?_,?_,?_⟩ <;> intro pre <;> cases arm <;>
    simp [Contract.pre, start, feed, readout, scalar,
      Contract.stackAt, Contract.slot, Contract.regions, regionsIn, Contract.argRegs,
      argRegsX86, argRegsArm, Contract.outs, outsIn, Contract.fixeds, fixedsIn,
      Contract.tableAt, Contract.valArrays, valArraysIn, Contract.regOf, regOfIn,
      or_imp, forall_and, and_assoc] at pre ⊢
  all_goals first | exact pre |
    obtain ⟨pc,regs,top,fit,x,rest⟩ := pre
    exact ⟨pc,regs,top,fit,Nat.lt_of_lt_of_le x le,rest⟩

private theorem feedMore (le : n ≤ m) {s t : Fin n}
    (h : (actual w arm n).feed s b t) : (actual w arm m).feed (s.castLE le) b (t.castLE le) := by
  obtain ⟨p,u,v,hit,⟨l,c,pre,env⟩,run,out⟩ := h
  refine ⟨p,u,v,hit,⟨l,?_,(limits le arm p u).2.1 pre,?_⟩,run,out⟩
  · cases arm <;> exact c
  · cases arm <;> exact env

private theorem tail (le : n ≤ m) {s : Fin n}
    (h : More (actual w arm n) s bs y) : More (actual w arm m) (s.castLE le) bs y := by
  induction bs generalizing s with
  | nil =>
    obtain ⟨p,u,v,hit,⟨l,c,pre,env⟩,run,out⟩ := h
    refine ⟨p,u,v,hit,⟨l,?_,(limits le arm p u).2.2 pre,?_⟩,run,out⟩
    · cases arm <;> exact c
    · cases arm <;> exact env
  | cons b bs ih =>
    obtain ⟨t,f,rest⟩ := h
    exact ⟨t.castLE le,feedMore le f,ih rest⟩

/-- Use exactly the same machine calls, without assuming any verdict. -/
theorem wider (le : n ≤ m) (h : Answer (actual w arm n) a bs y) :
    Answer (actual w arm m) a bs y := by
  obtain ⟨s,⟨p,u,v,hit,⟨l,c,pre,env⟩,run,out⟩,rest⟩ := h
  refine ⟨s.castLE le,⟨p,u,v,hit,⟨l,?_,(limits le arm p u).1 pre,?_⟩,run,out⟩,tail le rest⟩
  · cases arm <;> exact c
  · cases arm <;> exact env

private theorem complete {T : Type} {p : Steps T} (all : Total p) (x : B) (more : List B) :
    ∃ z, Answer p x more z := by
  have run (s : T) (xs : List B) : ∃ z, More p s xs z := by
    induction xs generalizing s with
    | nil => exact all.readout s
    | cons i is ih =>
      obtain ⟨u,f⟩ := all.feed s i
      obtain ⟨z,r⟩ := ih u
      exact ⟨z,u,f,r⟩
  obtain ⟨s,i⟩ := all.start x
  obtain ⟨z,r⟩ := run s more
  exact ⟨z,s,i,r⟩

private theorem agree (le : n ≤ m) (all : Total (actual w arm n))
    (det : Determined (actual w arm m)) :
    Answer (actual w arm n) a bs y ↔ Answer (actual w arm m) a bs y := by
  refine ⟨wider le,?_⟩
  intro large
  obtain ⟨z,small⟩ := complete all a bs
  have eq := SpareWalk.unique det (wider le small) large
  rw [← eq]; exact small

/-- Even two services for which no checksum law is known have to give
identical replies when they use the same programs and ABI. -/
theorem stable (high : HelperDelivery.High w) (left : n ≤ M64) (right : m ≤ M64)
    (first : Supplied w d arm n) (second : Supplied w e arm m) :
    Answer (actual w arm n) a bs y ↔ Answer (actual w arm m) a bs y := by
  obtain ⟨u,p⟩ := tables high left first
  obtain ⟨v,q⟩ := tables high right second
  rcases Nat.le_total n m with le | le
  · exact agree le (by rw [p]; exact u) (by rw [q]; exact single e m)
  · exact (agree le (by rw [q]; exact v) (by rw [p]; exact single d n)).symm

variable {depth : Nat} {k : Int}
open ExtraAnswer (atDepth)
open AnswerImage (Service)

/-- Use the nonzero answer from the earlier procedure. Every pair is
wrong in the machine model even under a second set of definitions and
a different storage bound, if the programs meet those contracts too. -/
theorem wrong (h : Service w d arm) (f : Features) (answer : atDepth d depth = some (.int k))
    (nz : k ≠ 0) (word : n ≤ M64) (other : Supplied w e arm n) (x y : B) :
    ¬ Answer (actual w arm n) x [y] (x ^^^ y) := by
  have roles : Supplied w d arm 256 := h.operations
  have fits : 256 ≤ M64 := by decide
  rw [← stable h.high fits word roles other, (tables h.high fits roles).2]
  rintro ⟨s,i,t,step,r⟩
  exact ExtraAnswer.everyPair h f answer nz x y ⟨BitVec.ofFin s,i,BitVec.ofFin t,step,r⟩

theorem noLaw (h : Service w d arm) (f : Features) (answer : atDepth d depth = some (.int k))
    (nz : k ≠ 0) (word : n ≤ M64) (other : Supplied w e arm n) :
    ¬ ∃ R, Law (actual w arm n) R := by
  rintro ⟨R,law⟩
  have det : Determined (actual w arm n) := by
    rw [(tables h.high word other).2]; exact single e n
  exact wrong h f answer nz word other 0 0 ((messages det law 0 [0] _).mpr rfl)

/-- No choice of evidence for that same image can earn the positive
decision. No failure message is needed as a premise. -/
theorem impossible {job : Job} {slots : List Reduction.Slot}
    (h : Service (Reduction.imageAt (SessionImage.physical job) slots) d arm)
    (f : Features) (answer : atDepth d depth = some (.int k)) (nz : k ≠ 0) :
    LawReceipt.inspect job slots arm f ≠ .ok true := by
  intro yes
  obtain ⟨_,_,_,_,_,result⟩ := LawReceipt.justified yes
  have pass := (result rfl).1
  exact noLaw h f answer nz (by decide : 256 ≤ M64) pass.services ⟨_,pass.law.1⟩

end LawRange

#print axioms LawRange.wider
#print axioms LawRange.stable
#print axioms LawRange.wrong
#print axioms LawRange.noLaw
#print axioms LawRange.impossible
