import OneAnswer

/-! Mathematical limits of the one-answer test. These are relations on
finite sets. They supply no definitions or code for the machine study. -/
namespace AnswerLimits
open OneAnswer

private def graph {S : Type} (a : B → S) (u : S → B → S) (q : S → B) : Steps S :=
  ⟨fun b s => s = a b, fun s b t => t = u s b, fun s b => b = q s⟩

private theorem deterministic {S : Type} (a : B → S) (u : S → B → S) (q : S → B) :
    Determined (graph a u q) :=
  ⟨fun x y => x.trans y.symm, fun x y => x.trans y.symm, fun x y => x.trans y.symm⟩

/-- No error value is excluded by the triples themselves. -/
theorem anyError (k : B) : ∃ p : Steps B, Determined p ∧ Triples p ∧ Probe p k := by
  let p := graph id (fun s b => k ^^^ s ^^^ b) id
  have h : Form p k id := ⟨fun a => ⟨a,rfl,rfl⟩, fun s b => ⟨_,rfl,rfl⟩, fun _ => rfl⟩
  exact ⟨p,deterministic .., h.triples, h.probe⟩

/-- With a single extra state, move exactly one starting byte out of
the ordinary set. Its first feed decodes it faithfully. Its immediate
readout does not. -/
def initial (fault a : B) : Option B := if a = fault then none else some a

def spare (fault : B) : Steps (Option B) :=
  graph (initial fault) (fun s b => some (s.getD fault ^^^ b)) (fun s => s.getD (fault ^^^ 1))

private theorem decode (fault a : B) : (initial fault a).getD fault = a := by
  unfold initial; split <;> simp_all

theorem total (fault : B) : Determined (spare fault) ∧
    (∀ a, ∃ s, (spare fault).start a s) ∧ (∀ s b, ∃ t, (spare fault).feed s b t) ∧
    ∀ s, ∃ y, (spare fault).readout s y :=
  ⟨deterministic .., fun _ => ⟨_,rfl⟩, fun _ _ => ⟨_,rfl⟩, fun _ => ⟨_,rfl⟩⟩

private theorem rest (fault a : B) (bs : List B) (y : B) :
    More (spare fault) (some a) bs y ↔ y = bs.foldl (· ^^^ ·) a := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [More, spare, graph, Option.getD_some, List.foldl_cons, exists_eq_left]
    exact ih _

/-- Every answer after at least one feed agrees with the specification,
even if the starting state was the extra one. -/
theorem afterOne (fault a b : B) (bs : List B) (y : B) :
    Answer (spare fault) a (b::bs) y ↔ y = bs.foldl (· ^^^ ·) (a ^^^ b) := by
  simp only [Answer, More, spare, graph, exists_eq_left, decode]
  exact rest fault _ _ _

theorem immediate (fault a : B) :
    Answer (spare fault) a [] a ↔ a ≠ fault := by
  simp only [Answer, More, spare, graph, exists_eq_left, initial]
  split
  next eq =>
    subst a
    have bad : fault ^^^ 1 ≠ fault := by
      intro h
      have impossible : (1 : B) = 0 := (BitVec.xor_right_inj fault).mp (by simpa using h)
      contradiction
    simp; exact Ne.symm bad
  next ne => simp [ne]

theorem insufficient (fault : B) :
    Triples (spare fault) ∧ Probe (spare fault) 0 ∧ ¬ ∃ R, Law (spare fault) R := by
  refine ⟨?_, (afterOne fault 0 0 [] 0).mpr rfl, ?_⟩
  · intro a b c
    obtain ⟨s,h,t,g,u,l,r⟩ := (afterOne fault a b [c] (a ^^^ b ^^^ c)).mpr rfl
    exact ⟨s,t,h,g,u,l,r⟩
  · rintro ⟨_,law⟩
    obtain ⟨s,start,related⟩ := law.start fault
    exact (immediate fault fault).mp ⟨s,start,law.readout _ _ related⟩ rfl

end AnswerLimits

#print axioms AnswerLimits.anyError
#print axioms AnswerLimits.total
#print axioms AnswerLimits.afterOne
#print axioms AnswerLimits.immediate
#print axioms AnswerLimits.insufficient
