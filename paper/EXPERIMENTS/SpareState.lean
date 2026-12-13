import CommonSteps

/-! Correct triples with one spare state. The extra value of the
storage type is a state like any other. An operation may have no
result. That is different from returning the spare state. -/
namespace SpareState
open OneAnswer

abbrev S := Option B

/-- At least two members and at most one omission. -/
structure Many (P : S → Prop) : Prop where
  two : ∃ s t, P s ∧ P t ∧ s ≠ t
  outside : ∀ {s t}, ¬ P s → ¬ P t → s = t

theorem Many.meet {P Q : S → Prop} (a : Many P) (b : Many Q) : ∃ s, P s ∧ Q s := by
  obtain ⟨s,t,hs,ht,ne⟩ := a.two
  by_cases x : Q s
  · exact ⟨s,hs,x⟩
  by_cases y : Q t
  · exact ⟨t,ht,y⟩
  exact False.elim (ne (b.outside x y))

/-- Remove any one state and a byte can name all the rest. -/
private theorem remaining (s : S) : ∃ name : B → S, ∀ t ≠ s, ∃ x, name x = t := by
  cases s with
  | none =>
    refine ⟨some, ?_⟩
    rintro (_ | a) ne
    · contradiction
    · exact ⟨a,rfl⟩
  | some a =>
    refine ⟨fun x => if x = a then none else some x, ?_⟩
    rintro (_ | b) ne
    · exact ⟨a,ite_eq_left rfl⟩
    · exact ⟨b,ite_eq_right fun eq => ne (congrArg some eq)⟩

theorem many (R : S → B → Prop) (all : ∀ x, ∃ s, R s x)
    (unique : ∀ {s x y}, R s x → R s y → x = y) : Many (fun s => ∃ x, R s x) := by
  constructor
  · obtain ⟨s,p⟩ := all 0
    obtain ⟨t,q⟩ := all 1
    refine ⟨s,t,⟨_,p⟩,⟨_,q⟩,?_⟩
    rintro rfl
    exact (by decide : (0 : B) ≠ 1) (unique p q)
  · intro s t missing other
    obtain ⟨name,hit⟩ := remaining s
    have complete : ∀ x, ∃ j, R (name j) x := by
      intro x
      obtain ⟨u,g⟩ := all x
      obtain ⟨j,eq⟩ := hit u (fun h => missing ⟨x,h ▸ g⟩)
      exact ⟨j,eq.symm ▸ g⟩
    by_cases eq : t = s
    · exact eq.symm
    obtain ⟨i,atI⟩ := hit t eq
    obtain ⟨v,r⟩ := full (fun b x => R (name b) x) complete (fun h k => unique h k) i
    exact False.elim (other ⟨v,atI ▸ r⟩)

/-- A state after two inputs, labelled by their XOR. -/
def Mid (p : Steps S) (t : S) (x : B) :=
  ∃ a s b, p.start a s ∧ p.feed s b t ∧ a ^^^ b = x

def First (p : Steps S) (s : S) := ∃ a, p.start a s

def Next (p : Steps S) (s t : S) := ∃ b, p.feed s b t

variable {p : Steps S} {s t : S} {a b c x y : B}

theorem Mid.of (start : p.start a s) (feed : p.feed s b t) : Mid p t (a ^^^ b) :=
  ⟨a,s,b,start,feed,rfl⟩

theorem Mid.last (h : Mid p s x) (d : Determined p) (ok : Triples p) (c : B) :
    Last p s c (x ^^^ c) := by
  obtain ⟨a,t,b,start,feed,rfl⟩ := h
  obtain ⟨i,j,first,step,last⟩ := ok a b c
  cases d.start start first
  cases d.feed feed step
  exact last

theorem Mid.unique (h : Mid p s x) (d : Determined p) (ok : Triples p) (g : Mid p s y) :
    x = y := by simpa using d.last (h.last d ok 0) (g.last d ok 0)

theorem beginAt (ok : Triples p) (a : B) : ∃ s, p.start a s := by
  obtain ⟨s,_,h,_⟩ := ok a 0 0; exact ⟨s,h⟩

theorem advance (d : Determined p) (ok : Triples p) (start : p.start a s) (b : B) :
    ∃ t, p.feed s b t := by
  obtain ⟨_,t,h,f,_⟩ := ok a b 0
  cases d.start start h; exact ⟨t,f⟩

theorem starts (d : Determined p) (ok : Triples p) (one : p.start a s) (two : p.start b s) :
    a = b := by
  obtain ⟨_,go⟩ := advance d ok one 0
  simpa using (Mid.of one go).unique d ok (Mid.of two go)

theorem firstMany (d : Determined p) (ok : Triples p) : Many (First p) :=
  many (fun t b => p.start b t) (beginAt ok) (fun x y => starts d ok x y)

theorem nextMany (d : Determined p) (ok : Triples p) (start : p.start a s) : Many (Next p s) := by
  apply many (fun t b => p.feed s b t) (advance d ok start)
  intro t b c left right
  exact (BitVec.xor_right_inj a).mp ((Mid.of start left).unique d ok (Mid.of start right))

/-- At least one state occurs both immediately after start and after
one feed. The input histories reaching it need not be the same. -/
theorem overlap (d : Determined p) (ok : Triples p) :
    ∃ s a x, p.start a s ∧ Mid p s x := by
  obtain ⟨s,h⟩ := beginAt ok 0
  obtain ⟨_,⟨_,start⟩,⟨_,step⟩⟩ := (firstMany d ok).meet (nextMany d ok h)
  exact ⟨_,_,_,start,Mid.of h step⟩

/-- Every middle state has a predecessor in that overlap. If its
original predecessor is outside, that predecessor already accounts for
the sole possible omission among the successors of any start. -/
theorem Mid.fromBoth (h : Mid p t x) (d : Determined p) (ok : Triples p) :
    ∃ s a b y, p.start a s ∧ Mid p s y ∧ p.feed s b t ∧ a ^^^ b = x := by
  obtain ⟨a,s,b,start,step,eq⟩ := h
  by_cases atS : ∃ y, Mid p s y
  · obtain ⟨y,r⟩ := atS
    exact ⟨s,a,b,y,start,r,step,eq⟩
  obtain ⟨r,i,y,src,mid⟩ := overlap d ok
  have missed : ¬ Next p r s := by
    rintro ⟨_,go⟩; exact atS ⟨_,Mid.of src go⟩
  have atT : Next p r t := by
    apply Classical.byContradiction
    intro no
    have same := (nextMany d ok src).outside missed no
    exact atS ⟨_,same.symm ▸ Mid.of start step⟩
  obtain ⟨j,go⟩ := atT
  exact ⟨r,i,j,y,src,mid,go,((Mid.of src go).unique d ok (Mid.of start step)).trans eq⟩

theorem Mid.reply (h : Mid p s x) (d : Determined p) (ok : Triples p)
    (step : p.feed s b t) : p.readout t (x ^^^ b) := by
  obtain ⟨_,go,out⟩ := h.last d ok b
  cases d.feed step go; exact out

private theorem twice (a b x : B) : (a ^^^ x) ^^^ (b ^^^ x) = a ^^^ b := by
  rw [BitVec.xor_comm b x, BitVec.xor_assoc a, ← BitVec.xor_assoc x]
  simp

/-- Compare any two states in the overlap by feeding each of them to
one common successor. The two inputs may differ. -/
theorem agree (d : Determined p) (ok : Triples p)
    (left : p.start a s) (ls : Mid p s x) (right : p.start b t) (rs : Mid p t y) :
    x ^^^ a = y ^^^ b := by
  obtain ⟨u,⟨i,f⟩,⟨j,g⟩⟩ := (nextMany d ok left).meet (nextMany d ok right)
  have label := (Mid.of left f).unique d ok (Mid.of right g)
  have result := d.readout (ls.reply d ok f) (rs.reply d ok g)
  exact (twice x a i).symm.trans (by rw [label,result,twice])

/-- The difference between the two labels of a state. -/
def Offset (p : Steps S) (k : B) :=
  ∀ {s a x}, p.start a s → Mid p s x → x = k ^^^ a

theorem offset (d : Determined p) (ok : Triples p) : ∃ k, Offset p k := by
  obtain ⟨s,a,x,start,mid⟩ := overlap d ok
  refine ⟨x ^^^ a,?_⟩
  intro t b y first second
  rw [agree d ok start mid first second,BitVec.xor_assoc]; simp

variable {k : B}

theorem Offset.read (h : Offset p k) (d : Determined p) (ok : Triples p)
    (mid : Mid p s x) : p.readout s (k ^^^ x) := by
  obtain ⟨_,a,b,y,first,second,step,rfl⟩ := mid.fromBoth d ok
  rw [← BitVec.xor_assoc,← h first second]
  exact second.reply d ok step

theorem Offset.pair (h : Offset p k) (d : Determined p) (ok : Triples p) (a b y : B) :
    Answer p a [b] y ↔ y = k ^^^ (a ^^^ b) := by
  constructor
  · rintro ⟨_,first,_,second,reply⟩
    exact d.readout reply (h.read d ok (Mid.of first second))
  · rintro rfl
    obtain ⟨_,first⟩ := beginAt ok a
    obtain ⟨_,step⟩ := advance d ok first b
    exact ⟨_,first,_,step,h.read d ok (Mid.of first step)⟩

theorem Offset.probe (h : Offset p k) (d : Determined p) (ok : Triples p) : Probe p k :=
  (h.pair d ok 0 0 k).mpr (by simp)

theorem commonProbe {q : Steps S} (d : Determined p) (e : Determined q)
    (both : Triples (CommonSteps.shared p q)) :
    ∃ k, (∀ i, Probe p i ↔ i = k) ∧ ∀ j, Probe q j ↔ j = k := by
  have det : Determined (CommonSteps.shared p q) :=
    ⟨fun f g => d.start f.1 g.1,fun f g => d.feed f.1 g.1,fun f g => d.readout f.1 g.1⟩
  obtain ⟨k,h⟩ := offset det both
  obtain ⟨s,⟨a,b⟩,t,⟨i,j⟩,x,y⟩ := h.probe det both
  have left : Probe p k := ⟨s,a,t,i,x⟩
  have right : Probe q k := ⟨s,b,t,j,y⟩
  exact ⟨k,fun _ => ⟨fun v => d.probe v left,fun eq => eq.symm ▸ left⟩,
    fun _ => ⟨fun v => e.probe v right,fun eq => eq.symm ▸ right⟩⟩

/-- Only a starting state outside the middle can be misread. There
can be at most one such first byte, even counting absent readouts. -/
theorem exception (d : Determined p) (ok : Triples p)
    (bad : ¬ Answer p a [] a) (also : ¬ Answer p b [] b) : a = b := by
  obtain ⟨k,h⟩ := offset d ok
  obtain ⟨r,zero⟩ := beginAt ok 0
  have absent {i : B} {s : S} (start : p.start i s) (no : ¬ Answer p i [] i) : ¬ Next p r s := by
    rintro ⟨_,step⟩
    have mid := Mid.of zero step
    have reads := h.read d ok mid
    rw [h start mid,← BitVec.xor_assoc] at reads
    exact no ⟨s,start,by simpa [More] using reads⟩
  obtain ⟨s,first⟩ := beginAt ok a
  obtain ⟨t,second⟩ := beginAt ok b
  have eq := (nextMany d ok zero).outside (absent first bad) (absent second also)
  exact starts d ok first (eq.symm ▸ second)

end SpareState

#print axioms SpareState.Many.meet
#print axioms SpareState.many
#print axioms SpareState.Mid.unique
#print axioms SpareState.overlap
#print axioms SpareState.Mid.fromBoth
#print axioms SpareState.agree
#print axioms SpareState.offset
#print axioms SpareState.Offset.read
#print axioms SpareState.Offset.pair
#print axioms SpareState.Offset.probe
#print axioms SpareState.commonProbe
#print axioms SpareState.exception
