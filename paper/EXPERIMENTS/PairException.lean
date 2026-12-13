import SpareQuestions

/-! With two spare states, select one two-byte message. Even knowing
the right answer on every other message need not settle its answer. -/
namespace PairException
open OneAnswer SpareWalk SpareQuestions

inductive Store where
  | byte (x : B)
  | lead
  | pair

private def beginAt (a x : B) := if x = a then Store.lead else Store.byte x

private def step (a b : B) : Store → B → Store
  | .byte s, x => .byte (s ^^^ x)
  | .lead, x => if x = b then .pair else .byte (a ^^^ x)
  | .pair, x => .byte (a ^^^ b ^^^ x)

private def reply (a b : B) : Store → B
  | .byte s => s
  | .lead => a
  | .pair => a ^^^ b ^^^ 1

def table (a b : B) : Steps Store :=
  ⟨fun x s => s = beginAt a x, fun s y t => t = step a b s y, fun s z => z = reply a b s⟩

theorem total (a b : B) :
    let p := table a b
    Determined p ∧ (∀ x, ∃ s, p.start x s) ∧ (∀ s y, ∃ t, p.feed s y t) ∧
      ∀ s, ∃ z, p.readout s z :=
  ⟨⟨fun x y => x.trans y.symm,fun x y => x.trans y.symm,fun x y => x.trans y.symm⟩,
    fun _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩

private theorem ordinary (a b x : B) (bs : List B) (y : B) :
    More (table a b) (.byte x) bs y ↔ y = checksum x bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [More, table, step, exists_eq_left]
    exact ih _

private theorem first (a b x y : B) :
    step a b (beginAt a x) y = if x = a ∧ y = b then .pair else .byte (x ^^^ y) := by
  by_cases h : x = a <;> simp [h, beginAt, step]

/-- Exact answer, including all lengths greater than three. -/
theorem isolated (a b x : B) (bs : List B) (y : B) :
    Answer (table a b) x bs y ↔
      y = if (x,bs) = (a,[b]) then checksum x bs ^^^ 1 else checksum x bs := by
  match bs with
  | [] =>
    simp only [Answer, More, table, exists_eq_left, beginAt]
    split <;> simp_all [reply,checksum]
  | [c] =>
    simp only [Answer, More, table, exists_eq_left, first]
    by_cases h : x = a ∧ c = b
    · obtain ⟨rfl,rfl⟩ := h; simp [reply,checksum]
    · simp [h,reply,checksum]
  | c :: d :: rest =>
    have reach : step a b (step a b (beginAt a x) c) d = .byte (x ^^^ c ^^^ d) := by
      rw [first]; split
      · next pair => rw [pair.1,pair.2]; rfl
      · rfl
    simp only [Answer, More, table, exists_eq_left, reach]
    simpa [checksum,table] using ordinary a b (x ^^^ c ^^^ d) rest y

theorem only (a b : B) (m : Message) :
    Answer (table a b) m.1 m.2 (checksum m.1 m.2) ↔ m ≠ (a,[b]) := by
  rw [isolated]
  by_cases eq : m = (a,[b])
  · subst m
    have different (v : B) : v ≠ v ^^^ 1 := by
      intro h
      have bad : (0 : B) = 1 := (BitVec.xor_right_inj v).mp (by simpa using h)
      contradiction
    simp; exact different _
  · simp [eq]

theorem triples (a b : B) : Triples (table a b) := by
  intro i j k
  obtain ⟨s,start,t,f,u,g,out⟩ := (only a b (i,[j,k])).mpr (by simp)
  exact ⟨s,t,start,f,u,g,out⟩

theorem fails (a b : B) : ¬ ∃ R, Law (table a b) R := by
  rintro ⟨R,h⟩
  obtain ⟨s,start,x⟩ := h.start a
  obtain ⟨t,step,y⟩ := h.feed s a b x
  exact (only a b (a,[b])).mp ⟨s,start,t,step,h.readout t _ y⟩ rfl

/-- Any sufficient list of tests for 258 states must contain every pair. -/
theorem necessary (qs : List Message)
    (h : ∀ p : Steps Store, Determined p → Triples p →
      (∀ m ∈ qs, Answer p m.1 m.2 (checksum m.1 m.2)) → ∃ R, Law p R) (a b : B) :
    (a,[b]) ∈ qs := by
  apply Classical.byContradiction
  intro missed
  apply fails a b
  apply h _ (total a b).1 (triples a b)
  intro m mem
  apply (only a b m).mpr
  intro eq
  have hit : (a,[b]) ∈ qs := eq ▸ mem
  exact missed hit

/-- In particular the previously sufficient 257 questions can all pass. -/
theorem breaks : (∀ m ∈ sample, Answer (table 0 1) m.1 m.2 (checksum m.1 m.2)) ∧
    ¬ ∃ R, Law (table 0 1) R := by
  refine ⟨fun m mem => (only _ _ _).mpr ?_,fails 0 1⟩
  intro eq; subst m
  rcases List.mem_cons.mp mem with same | single
  · contradiction
  · obtain ⟨_,_,bad⟩ := List.mem_map.mp single; contradiction

/-! Back at 257 states: a wrong immediate readout can also spoil a
*longer* computation. The exceptional state starts as zero and is read
as one. A feed may enter it again when the checksum should be one. -/
open AnswerLimits (initial)

private def go (s : Option B) (b : B) :=
  if s = some 0 ∧ b = 1 then none else some (s.getD 0 ^^^ b)

def revisit : Steps (Option B) :=
  ⟨fun x s => s = initial 0 x, fun s y t => t = go s y, fun s z => z = s.getD 1⟩

private theorem middle (a b : B) : go (initial 0 a) b = some (a ^^^ b) := by
  unfold initial; split
  next eq => subst a; simp [go]
  next ne =>
    have notFirst : ¬ (some a = some (0 : B) ∧ b = 1) := fun h => ne (Option.some.inj h.1)
    exact ite_eq_right notFirst

private theorem last (s b : B) : (go (some s) b).getD 1 = s ^^^ b := by
  unfold go; split
  next hit => simp [Option.some.inj hit.1,hit.2]
  next => rfl

theorem fourth : Determined revisit ∧ Triples revisit ∧
    (∀ a b, Answer revisit a [b] (a ^^^ b)) ∧ Answer revisit 0 [] 1 ∧
    Answer revisit 0 [0,1,0] 0 ∧ ¬ Answer revisit 0 [0,1,0] 1 := by
  have d : Determined revisit :=
    ⟨fun x y => x.trans y.symm,fun x y => x.trans y.symm,fun x y => x.trans y.symm⟩
  have wrong : Answer revisit 0 [0,1,0] 0 := ⟨none,rfl,some 0,rfl,none,rfl,some 0,rfl,rfl⟩
  refine ⟨d,?_,?_,⟨none,rfl,rfl⟩,wrong,fun h => (by decide : (0 : B) ≠ 1) (unique d wrong h)⟩
  · intro a b c
    exact ⟨initial 0 a,some (a ^^^ b),rfl,(middle a b).symm,
      go (some (a ^^^ b)) c,rfl,(last _ _).symm⟩
  · intro a b; exact ⟨initial 0 a,rfl,some (a ^^^ b),(middle a b).symm,rfl⟩

end PairException

#print axioms PairException.total
#print axioms PairException.isolated
#print axioms PairException.only
#print axioms PairException.triples
#print axioms PairException.fails
#print axioms PairException.necessary
#print axioms PairException.breaks
#print axioms PairException.fourth
