import SpareState

/-! Extend the agreement to every positive length. Work only on
reachable states; the operations need not cover a spare state that
no input can reach. -/
namespace SpareWalk
open OneAnswer SpareState

def Immediate (p : Steps S) := ∀ a, Answer p a [] a

/-- A state reached by a start or by one more feed, read as x. -/
def Current (p : Steps S) (s : S) (x : B) :=
  (First p s ∨ ∃ a, Mid p s a) ∧ p.readout s x

variable {p : Steps S} {s : S} {a x k : B}

theorem enter (one : Immediate p) (a : B) : ∃ s, p.start a s ∧ Current p s a := by
  obtain ⟨s,start,read⟩ := one a
  exact ⟨s,start,.inl ⟨a,start⟩,read⟩

/-- From a starting state we reach the middle. From a middle state
outside the starts we either stay there or reach a start. -/
theorem next (d : Determined p) (ok : Triples p) (one : Immediate p)
    (off : Offset p k) (now : Current p s x) (b : B) :
    ∃ t, p.feed s b t ∧ Current p t (k ^^^ (x ^^^ b)) := by
  by_cases first : First p s
  · obtain ⟨a,start⟩ := first
    obtain ⟨u,h,read⟩ := one a
    cases d.start start h
    cases d.readout now.2 read
    obtain ⟨t,step⟩ := advance d ok start b
    have middle := Mid.of start step
    exact ⟨t,step,.inr ⟨_,middle⟩,off.read d ok middle⟩
  · obtain ⟨a,mid⟩ := now.1.resolve_left first
    obtain ⟨t,step,read⟩ := mid.last d ok b
    refine ⟨t,step,?_,?_⟩
    · by_cases start : First p t
      · exact .inl start
      · cases (firstMany d ok).outside first start; exact now.1
    · rw [d.readout now.2 (off.read d ok mid), ← BitVec.xor_assoc,
        ← BitVec.xor_assoc k k]
      simpa using read

section Reply
variable {T : Type} {r : Steps T} {u : T} {y : B}

private theorem uniqueTail (d : Determined r) {bs : List B}
    (left : More r u bs x) (right : More r u bs y) : x = y := by
  induction bs generalizing u with
  | nil => exact d.readout left right
  | cons b bs ih =>
    obtain ⟨_,f,tail⟩ := left
    obtain ⟨_,g,rest⟩ := right
    cases d.feed f g; exact ih tail rest

theorem unique (d : Determined r) {bs : List B}
    (left : Answer r a bs x) (right : Answer r a bs y) : x = y := by
  obtain ⟨_,i,t⟩ := left
  obtain ⟨_,j,v⟩ := right
  cases d.start i j; exact uniqueTail d t v

end Reply

def checksum (a : B) (bs : List B) := bs.foldl (· ^^^ ·) a

def predicted (k a : B) (bs : List B) :=
  if bs.length % 2 = 0 then checksum a bs else k ^^^ checksum a bs

/-- Two feeds cancel the fixed offset and leave a state to which the
same argument applies. -/
private theorem run (d : Determined p) (ok : Triples p) (one : Immediate p)
    (off : Offset p k) (bs : List B) {s : S} {x : B} (h : Current p s x) :
    More p s bs (predicted k x bs) := by
  match bs with
  | [] => exact h.2
  | [b] =>
    obtain ⟨t,f,now⟩ := next d ok one off h b
    exact ⟨t,f,now.2⟩
  | b :: c :: rest =>
    obtain ⟨t,f,now⟩ := next d ok one off h b
    obtain ⟨u,g,after⟩ := next d ok one off now c
    have cancel : k ^^^ (k ^^^ (x ^^^ b) ^^^ c) = x ^^^ b ^^^ c := by
      rw [← BitVec.xor_assoc k, ← BitVec.xor_assoc k k]; simp
    rw [cancel] at after
    have eq : predicted k x (b :: c :: rest) = predicted k (x ^^^ b ^^^ c) rest := by
      simp only [predicted, checksum, List.foldl_cons, List.length_cons,
        show (rest.length + 1 + 1) % 2 = rest.length % 2 by omega]
    rw [eq]
    exact ⟨t,f,u,g,run d ok one off rest after⟩

theorem every (d : Determined p) (ok : Triples p) (one : Immediate p) (off : Offset p k)
    (a : B) (bs : List B) (y : B) : Answer p a bs y ↔ y = predicted k a bs := by
  obtain ⟨s,start,h⟩ := enter one a
  have good : Answer p a bs (predicted k a bs) := ⟨s,start,run d ok one off bs h⟩
  exact ⟨fun left => unique d left good, fun eq => eq.symm ▸ good⟩

/-- Correctness of the immediate readouts supplies the base case.
Everything reachable can then be read, without a condition on any
other state. -/
theorem criterion (d : Determined p) (ok : Triples p) (off : Offset p k) :
    (∃ R, Law p R) ↔ Immediate p ∧ k = 0 := by
  constructor
  · rintro ⟨R,h⟩
    refine ⟨?_,d.probe (off.probe d ok) h.probe⟩
    intro a
    obtain ⟨s,start,r⟩ := h.start a
    exact ⟨s,start,h.readout s a r⟩
  · rintro ⟨one,rfl⟩
    refine ⟨Current p, enter one, ?_, fun _ _ h => h.2⟩
    intro s x b now
    simpa using next d ok one off now b

theorem correct (d : Determined p) (ok : Triples p) (law : ∃ R, Law p R)
    (a : B) (bs : List B) : Answer p a bs (checksum a bs) := by
  obtain ⟨k,off⟩ := offset d ok
  obtain ⟨one,rfl⟩ := (criterion d ok off).mp law
  exact (every d ok one off _ _ _).mpr (by simp [predicted])

/-- Start has already consumed one byte. An odd number of feeds means
an even message length. Any such message will do. -/
theorem test (d : Determined p) (ok : Triples p) (a : B) (bs : List B)
    (odd : bs.length % 2 = 1) :
    (∃ R, Law p R) ↔ Immediate p ∧ Answer p a bs (checksum a bs) := by
  obtain ⟨k,off⟩ := offset d ok
  constructor
  · intro law; exact ⟨((criterion d ok off).mp law).1, correct d ok law a bs⟩
  · rintro ⟨one,answer⟩
    have eq := (every d ok one off a bs _).mp answer
    refine (criterion d ok off).mpr ⟨one,?_⟩
    apply (BitVec.xor_left_inj (checksum a bs)).mp
    simpa [predicted,odd] using eq.symm

end SpareWalk

#print axioms SpareWalk.enter
#print axioms SpareWalk.next
#print axioms SpareWalk.unique
#print axioms SpareWalk.every
#print axioms SpareWalk.criterion
#print axioms SpareWalk.correct
#print axioms SpareWalk.test
