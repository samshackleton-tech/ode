import LawCalls

/-! The two assertions and ordinary verification of a library give a
single meaning for every storage value. Neither a caller proof nor a
trial of the operations is a premise. -/
namespace LawLibrary
open Ode SessionOrder LawOrder LawReading LawCalls OneAnswer
open HelperDelivery (High)
open Substitution (exportsOf)

variable {w : List Program} {arm : Bool} {d : Bodies} {n : Nat}
variable {fs : List Fn} {a b c : Fn} {done : List (String × Contract)}

private theorem atEntry {f : Fn} {k : Contract} {args : List (String × Val)} {e : SExpr}
    (linked : Linked w fs) (ok : verdictFrom [] (dictionary d) done fs = none)
    (member : f ∈ fs) (role : f.contract = k) (check : EntryFacts.present f.checks e = true)
    (site : Admits w k args) : Asserts (dictionary d) args e := by
  subst k
  obtain ⟨p,_,body,fit⟩ := linked _ member
  obtain ⟨s,loaded,clear,pre,env⟩ := site p fit
  rw [← env]
  exact EntryFacts.extract ok member check body loaded clear pre

/-- Even a conditional proof establishes these assertions. They are
checked before any call. Actual values will come from the services. -/
theorem equations (high : High w) (word : n ≤ M64) (linked : Linked w fs)
    (ok : verdictFrom [] (dictionary d) done fs = none)
    (left : a ∈ fs) (right : b ∈ fs) (first : a.contract = start arm n)
    (next : b.contract = feed arm n) (checks : present a b = true) : Equations d n := by
  simp only [present, Bool.and_eq_true] at checks
  obtain ⟨i,f⟩ := checks
  exact ⟨fun x => atEntry linked ok left first i (starts high arm n x),
    fun u x => atEntry linked ok right next f (feeds high word arm u x)⟩

structure Certified (w : List Program) (d : Bodies) (arm : Bool) (n : Nat) : Prop where
  services : Supplied w d arm n
  tables : actual w arm n = ops d n
  law : Whole (actual w arm n) (actual w arm n).readout

/-- The three functions may be part of a larger verified collection.
The recipient fixes the roles but not their code, order of verification,
private definitions or additional checks. -/
theorem direct (high : High w) (word : n ≤ M64) (linked : Linked w fs)
    (ok : verdictAll [] (dictionary d) fs = none) (inside : [a,b,c] ⊆ fs)
    (names : exportsOf [a,b,c] [] = roles arm n) (checks : present a b = true) :
    Certified w d arm n := by
  have supply : Supplied w d arm n := by
    intro key k lookup
    rw [← names] at lookup
    have hit := lookup_mem lookup
    change (key,k) ∈ [(c.name,c.contract),(b.name,b.contract),(a.name,a.contract)] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
    have service (f : Fn) (m : f ∈ [a,b,c]) : Selected.Entry w [] (dictionary d) f.name f.contract :=
      Selected.provide (done := []) (fun _ _ h => by simp [List.lookup] at h)
        linked ok (inside m) (Selected.same _ _)
    rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact service c (by simp)
    · exact service b (by simp)
    · exact service a (by simp)
  obtain ⟨total,agree⟩ := tables high word supply
  refine ⟨supply,agree,?_⟩
  rw [agree]
  simp [exportsOf,roles] at names
  obtain ⟨_,⟨_,step⟩,_,init⟩ := names
  exact interpret total (equations (done := []) high word linked ok (inside (by simp : a ∈ [a,b,c]))
    (inside (by simp : b ∈ [a,b,c])) init step checks)

variable (h : Certified w d arm n)
include h

theorem Certified.determined : Determined (actual w arm n) := by
  rw [h.tables]; exact single d n

theorem Certified.only (R) : Whole (actual w arm n) R ↔ R = (actual w arm n).readout :=
  ⟨graph h.determined,by rintro rfl; exact h.law⟩

theorem Certified.continueFrom (u : Fin n) (x : B) (read : (actual w arm n).readout u x)
    (bs : List B) (y : B) : More (actual w arm n) u bs y ↔ y = bs.foldl (· ^^^ ·) x :=
  continuation h.determined h.law.1 read bs y

theorem Certified.every (x : B) (bs : List B) (y : B) :
    Answer (actual w arm n) x bs y ↔ y = bs.foldl (· ^^^ ·) x :=
  messages h.determined h.law.1 x bs y

/-- Whole sessions can use either implementation, even at different
storage bounds. The storage representations need not agree. -/
theorem Certified.replace {v e cpu m} (other : Certified v e cpu m) (x : B) (bs : List B) (y : B) :
    Answer (actual w arm n) x bs y ↔ Answer (actual v cpu m) x bs y := by
  rw [h.every, other.every]

/-- Two stored states give the same replies on all common continuations
exactly when they have a common readout. This compares two separate
sessions. It does not grant permission to switch during a session. -/
theorem Certified.future {v e cpu m} (other : Certified v e cpu m) (u : Fin n) (t : Fin m) :
    (∀ bs y, More (actual w arm n) u bs y ↔ More (actual v cpu m) t bs y) ↔
      ∃ x, (actual w arm n).readout u x ∧ (actual v cpu m).readout t x := by
  constructor
  · intro all
    obtain ⟨x,r⟩ := h.law.2 u
    exact ⟨x,r,(all [] x).mp r⟩
  · rintro ⟨x,l,r⟩ bs y
    rw [h.continueFrom u x l, other.continueFrom t x r]

omit h

/-- With exactly one byte of storage, even the earlier agreement
covers every state. The two questions have the same mathematical
answer, though the producer may need different evidence. -/
theorem byte : SessionMeaning.Qualifies d ↔ Total (ops d 256) ∧ Equations d 256 := by
  rw [← criterion]
  constructor
  · rintro ⟨R,law⟩
    have all : ∀ s, ∃ x, R s x := by
      apply full
      · intro x; obtain ⟨s,r,_⟩ := law.start x; exact ⟨s,r⟩
      · intro s a b u v
        exact (single d 256).readout (s := s.toFin) (law.readout _ _ u) (law.readout _ _ v)
    refine ⟨fun s x => R (BitVec.ofFin s) x,⟨?_,?_,?_⟩,fun s => all _⟩
    · intro x; obtain ⟨s,r,i⟩ := law.start x; exact ⟨s.toFin,i,r⟩
    · intro s a b r
      obtain ⟨t,out,f⟩ := law.feed (BitVec.ofFin s) a b r
      exact ⟨t.toFin,f,out⟩
    · exact fun s a r => law.readout (BitVec.ofFin s) a r
  · rintro ⟨R,law,_⟩
    refine ⟨fun s x => R s.toFin x,?_,?_,?_⟩
    · intro x; obtain ⟨s,i,r⟩ := law.start x; exact ⟨BitVec.ofFin s,r,i⟩
    · intro s a b r
      obtain ⟨t,f,out⟩ := law.feed s.toFin a b r
      exact ⟨BitVec.ofFin t,out,f⟩
    · exact fun s a r => law.readout s.toFin a r

theorem Certified.qualifies (accepted : Certified w d arm 256) : SessionMeaning.Qualifies d := by
  apply byte.mpr
  apply criterion.mp
  rw [← accepted.tables]
  exact ⟨_,accepted.law⟩

/-- Supply the missing premise of the caller proof. The result uses
only the definition in the commission, not the three local bodies. -/
theorem Certified.close {f : Features} (accepted : Certified w d arm 256)
    (linked : Linked w [client arm f]) : Selected.Entry w [] [goal] "client" (order arm) :=
  SessionMeaning.commission accepted.qualifies accepted.services linked

end LawLibrary

#print axioms LawLibrary.equations
#print axioms LawLibrary.direct
#print axioms LawLibrary.Certified.determined
#print axioms LawLibrary.Certified.only
#print axioms LawLibrary.Certified.continueFrom
#print axioms LawLibrary.Certified.every
#print axioms LawLibrary.Certified.replace
#print axioms LawLibrary.Certified.future
#print axioms LawLibrary.byte
#print axioms LawLibrary.Certified.qualifies
#print axioms LawLibrary.Certified.close
