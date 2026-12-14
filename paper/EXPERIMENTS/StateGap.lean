import StateFacts
import WideFacts

/-! A start returns a byte. A feed returns a byte plus 512. At 256,
strictly between these bands, feeding zero changes the reading.
Which words can any proof of the running agreement keep? -/
namespace StateGap
open Ode SessionOrder OneAnswer LiveStates LawReading
open WideOrder (width)

abbrev Cell := Fin width

def bodies : Bodies :=
  let byte := SExpr.bin "%" (.name "s") (.num 256)
  let bit := SExpr.bin "%" (.bin "/" (.name "s") (.num 256)) (.num 2)
  ⟨.name "x",.bin "+" (.bin "^" byte (.name "b")) (.num 512),.bin "^" byte bit⟩

def steps := ops bodies width

def low (s : Cell) := BitVec.ofNat 8 s.val

def flag (s : Cell) := BitVec.ofNat 8 (s.val / 256 % 2)

def first (x : B) : Cell := ⟨x.toNat,Nat.lt_trans x.isLt (by decide)⟩

def tagged (x : B) : Cell := ⟨x.toNat + 512, by
  have := x.isLt; unfold width; omega⟩

private theorem lo (s : Cell) : (low s).toNat = s.val % 256 := rfl

private theorem bit (s : Cell) : (flag s).toNat = s.val / 256 % 2 := by
  change s.val / 256 % 2 % 256 = _
  omega

private theorem byte {env} {s : Cell}
    (v : Value (dictionary bodies) env (.name "s") (.int s.val)) :
    Value (dictionary bodies) env (.bin "%" (.name "s") (.num 256)) (.int (low s).toNat) := by
  apply Value.bin v (Value.num (by decide : (0 : Int) ≤ 256))
  simp [binop,lo,Int.natCast_emod]

theorem beginAt (x : B) : steps.start x (first x) := Value.name rfl

theorem feedAt (s : Cell) (b : B) : steps.feed s b (tagged (low s ^^^ b)) := by
  have v := byte (s := s) (env := pair s.val b) (Value.name rfl)
  have arg : Value (dictionary bodies) (pair s.val b) (.name "b") (.int b.toNat) := Value.name rfl
  have mix : Value (dictionary bodies) (pair s.val b) (.bin "^" _ _) (.int (low s ^^^ b).toNat) :=
    Value.bin v arg (by simp [binop,BitVec.toNat_xor])
  apply Value.bin mix (Value.num (by decide : (0 : Int) ≤ 512))
  simp [binop,tagged]

theorem readAt (s : Cell) : steps.readout s (low s ^^^ flag s) := by
  let V := Value (dictionary bodies) (stored s.val)
  have v : V (.name "s") (.int s.val) := Value.name rfl
  have high : V (.bin "/" (.name "s") (.num 256)) (.int (s.val / 256 : Nat)) := by
    apply Value.bin v (Value.num (by decide : (0 : Int) ≤ 256))
    simp [binop,Int.natCast_ediv]
  have part : V (.bin "%" _ (.num 2)) (.int (flag s).toNat) :=
    Value.bin high (Value.num (by decide : (0 : Int) ≤ 2)) (by simp [binop,bit,Int.natCast_emod])
  apply Value.bin (byte (s := s) v) part
  simp [binop,BitVec.toNat_xor]

private theorem total : Total steps :=
  ⟨fun x => ⟨_,beginAt x⟩,fun s b => ⟨_,feedAt s b⟩,fun s => ⟨_,readAt s⟩⟩

private theorem det : Determined steps := LawReading.single bodies width

/-- The first interpretation uses just the two bands. The second
allows any word with bit 8 clear. Both read its low byte. -/
def Bands (s : Cell) (x : B) :=
  (s.val < 256 ∨ 512 ≤ s.val ∧ s.val < 768) ∧ x = low s

def Clear (s : Cell) (x : B) := s.val / 256 % 2 = 0 ∧ x = low s

variable {s : Cell} {x : B} {R : Cell → B → Prop}

private theorem inside (h : Bands s x) : Clear s x := by
  exact ⟨by have := h.1; omega,h.2⟩

private theorem initialByte (b : B) : Bands (first b) b :=
  ⟨.inl b.isLt,BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (show b.toNat < 256 from b.isLt)).symm⟩

private theorem nextByte (b : B) : Bands (tagged b) b := by
  have bound : b.toNat < 256 := b.isLt
  refine ⟨.inr ?_,BitVec.eq_of_toNat_eq ?_⟩
  · simp only [tagged]; omega
  · rw [lo]; simp only [tagged]; omega

private theorem out (h : Clear s x) : steps.readout s x := by
  have zero : flag s = 0 := BitVec.eq_of_toNat_eq ((bit s).trans h.1)
  simpa [h.2,zero] using readAt s

/-- The reason every intermediate choice works: feeding any state with
its stated meaning lands in the second band, a required state. -/
private theorem between (need : ∀ s x, Bands s x → R s x)
    (limit : ∀ s x, R s x → Clear s x) : Law steps R := by
  refine ⟨fun a => ⟨_,beginAt a,need _ _ (initialByte a)⟩,?_,fun _ _ h => out (limit _ _ h)⟩
  intro u a b h
  rw [(limit u a h).2]
  exact ⟨_,feedAt u b,need _ _ (nextByte _)⟩

theorem reached : Reached steps s x ↔ Bands s x := by
  refine ⟨necessary det (between (R := Bands) (fun _ _ v => v) (fun _ _ v => inside v)),?_⟩
  rintro ⟨bounds,rfl⟩
  rcases bounds with loBand | hiBand
  · have eq : first (low s) = s := Fin.ext ((lo s).trans (Nat.mod_eq_of_lt loBand))
    have h := Reached.first (beginAt (low s))
    rw [eq] at h; exact h
  · have eq : tagged (low s) = s := by
      apply Fin.ext; simp only [tagged,lo]; omega
    have h := Reached.after (Reached.first (beginAt 0)) (feedAt (first 0) (low s))
    rw [← (initialByte 0).2] at h
    simpa [eq] using h

/-- A zero update exposes the low byte even from a broken state. -/
theorem afterZero (s : Cell) : Last steps s 0 (low s) := by
  have f := feedAt s 0
  simp at f
  exact ⟨_,f,out (inside (nextByte _))⟩

theorem future : Future steps s x ↔ Clear s x := by
  refine ⟨?_,sufficient det (between (R := Clear) (fun _ _ v => inside v) (fun _ _ v => v))⟩
  intro h
  have here : low s = x := by simpa using (h [0] (low s)).mp (afterZero s)
  have both := (det.readout (readAt s) (now h)).trans here.symm
  have zero := congrArg (fun y => low s ^^^ y) both
  simp only [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at zero
  exact ⟨(bit s).symm.trans (congrArg BitVec.toNat zero),here.symm⟩

theorem choices : Law steps R ↔
    (∀ s x, Bands s x → R s x) ∧ (∀ s x, R s x → Clear s x) := by
  exact ⟨fun h => ⟨fun _ _ r => necessary det h (reached.mpr r),
    fun _ _ r => future.mp (sufficient det h r)⟩,fun h => between h.1 h.2⟩

/-- Two zero bytes reach 512. At 256 the immediate reading and the
reading after one zero differ. No continuation law can include 256. -/
theorem witness :
    steps.start 0 0 ∧ steps.feed 0 0 512 ∧ Reached steps 512 0 ∧
    steps.readout 256 1 ∧ Last steps 256 0 0 ∧ ¬ ∃ a, Future steps 256 a := by
  refine ⟨beginAt 0,feedAt 0 0,reached.mpr ?_,readAt 256,afterZero 256,?_⟩
  · unfold Bands; decide
  · rintro ⟨_,h⟩
    exact absurd (future.mp h).1 (by decide)

/-- No threshold works, even one above all the stored words. -/
theorem noSegment (k : Nat) : ¬ Law steps (WideFacts.Below steps k) :=
  WideFacts.gap det total witness.2.2.1 (by decide) witness.2.2.2.2.2

theorem noRemainder {k : Nat} (fits : WideFacts.Fits width k) :
    ¬ WideFacts.Truth bodies width k :=
  fun h => noSegment k ((WideFacts.segment fits total).mp h)

/-! Match the two expressions as written, not just the sets of
numbers that could serve as their fixed points. -/

def project (narrow : Bool) :=
  let q := SExpr.bin "/" (.name "s") (.num 512)
  let high := if narrow then SExpr.bin "%" q (.num 2) else q
  SExpr.bin "+" (.bin "%" (.name "s") (.num 256)) (.bin "*" (.num 512) high)

def number (narrow : Bool) (s : Cell) :=
  let q := s.val / 512
  s.val % 256 + 512 * (if narrow then q % 2 else q)

theorem evaluated (narrow : Bool) (s : Cell) :
    Value (dictionary bodies) (stored s.val) (project narrow) (.int (number narrow s)) := by
  let V := Value (dictionary bodies) (stored s.val)
  have h : V (.name "s") (.int s.val) := Value.name rfl
  let q := SExpr.bin "/" (.name "s") (.num 512)
  have div : V q (.int (s.val / 512 : Nat)) := by
    apply Value.bin h (Value.num (by decide : (0 : Int) ≤ 512))
    simp [binop,Int.natCast_ediv]
  have upper : V (if narrow then SExpr.bin "%" q (.num 2) else q)
      (.int (if narrow then s.val / 512 % 2 else s.val / 512 : Nat)) := by
    cases narrow
    · exact div
    · apply Value.bin div (Value.num (by decide : (0 : Int) ≤ 2))
      simp [binop,Int.natCast_emod]
  have mult : V (.bin "*" (.num 512) _)
      (.int (512 * (if narrow then s.val / 512 % 2 else s.val / 512) : Nat)) :=
    Value.bin (Value.num (by decide)) upper (by simp [binop])
  apply Value.bin (byte (s := s) h) mult
  simp [binop,lo,number]

theorem fixed (narrow : Bool) (s : Cell) :
    StateFacts.Fixed bodies (project narrow) s ↔
    if narrow then Bands s (low s) else Clear s (low s) := by
  have eq : StateFacts.Fixed bodies (project narrow) s ↔ number narrow s = s.val := by
    refine ⟨fun h => Int.ofNat_inj.mp (Val.int.inj ((evaluated narrow s).unique h)),?_⟩
    intro same
    have h := evaluated narrow s
    rw [same] at h; exact h
  rw [eq]
  cases narrow <;> simp [Bands,Clear,number] <;> omega

/-- The two expressions describe the smallest and largest readings. -/
theorem meanings (narrow : Bool) :
    StateFacts.Reading bodies (project narrow) =
    if narrow then Reached steps else Future steps := by
  funext t y
  apply propext
  have lowByte : StateFacts.Fixed bodies (project narrow) t → steps.readout t (low t) := by
    rw [fixed]
    cases narrow
    · exact fun h => out h
    · exact fun h => out (inside h)
  have both : StateFacts.Reading bodies (project narrow) t y ↔
      StateFacts.Fixed bodies (project narrow) t ∧ y = low t := by
    exact ⟨fun h => ⟨h.2,det.readout h.1 (lowByte h.2)⟩,fun ⟨h,e⟩ => ⟨e.symm ▸ lowByte h,h⟩⟩
  rw [both,fixed]
  cases narrow <;> simp [reached,future,Bands,Clear]

/-- Each remaining choice is independent. This concerns true
assertions, not ordinary deductions for every such expression. -/
theorem sets (keep : Cell → Prop) :
    (∃ e, StateTerm.unary e ∧ StateFacts.TrueAt bodies width e ∧
      ∀ s : Cell, StateFacts.Fixed bodies e s ↔ keep s) ↔
    ∀ s, (Bands s (low s) → keep s) ∧ (keep s → Clear s (low s)) := by
  constructor
  · rintro ⟨e,ok,valid,same⟩ t
    have law := choices.mp (StateFacts.interpret ok total valid)
    refine ⟨fun h => (same t).mp (law.1 t _ h).2,?_⟩
    intro present
    obtain ⟨b,r⟩ := total.readout t
    exact ⟨(law.2 t b ⟨r,(same t).mpr present⟩).1,rfl⟩
  · intro take
    let R := fun (t : Cell) y => keep t ∧ y = low t
    have good : Law steps R := by
      apply between
      · exact fun t _ h => ⟨(take t).1 ⟨h.1,rfl⟩,h.2⟩
      · exact fun t _ h => ⟨((take t).2 h.1).1,h.2⟩
    obtain ⟨e,u,valid,same⟩ := (StateFacts.readings total).mp good
    refine ⟨e,u,valid,?_⟩
    intro t
    constructor
    · intro fixedAt
      obtain ⟨b,r⟩ := total.readout t
      have h : R t b := by rw [← same]; exact ⟨r,fixedAt⟩
      exact h.1
    · intro present
      have h : StateFacts.Reading bodies e t (low t) := by rw [same]; exact ⟨present,rfl⟩
      exact h.2

end StateGap

#print axioms StateGap.beginAt
#print axioms StateGap.feedAt
#print axioms StateGap.readAt
#print axioms StateGap.reached
#print axioms StateGap.afterZero
#print axioms StateGap.future
#print axioms StateGap.choices
#print axioms StateGap.witness
#print axioms StateGap.noSegment
#print axioms StateGap.noRemainder
#print axioms StateGap.evaluated
#print axioms StateGap.fixed
#print axioms StateGap.meanings
#print axioms StateGap.sets
