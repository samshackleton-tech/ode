import LawOrder
import OneAnswer

/-! Ordinary verification supplies actual results. With them the entry
assertions characterize exactly one interpretation on the entire
storage domain. -/
namespace LawReading
open Ode SessionOrder OneAnswer
open LawOrder (startLaw feedLaw)

variable {T : Type}

structure Total (p : Steps T) : Prop where
  start : ∀ a, ∃ s, p.start a s
  feed : ∀ s b, ∃ t, p.feed s b t
  readout : ∀ s, ∃ x, p.readout s x

def Whole (p : Steps T) (R : T → B → Prop) := Law p R ∧ ∀ s, ∃ x, R s x

theorem graph {p : Steps T} {R} (d : Determined p) (h : Whole p R) : R = p.readout := by
  funext s x
  apply propext
  refine ⟨h.1.readout s x, ?_⟩
  intro hit
  obtain ⟨y,related⟩ := h.2 s
  cases d.readout hit (h.1.readout s y related)
  exact related

def input (a : B) := [("x", Val.int a.toNat)]

def pair (s : Nat) (b : B) := [("s", Val.int s), ("b", Val.int b.toNat)]

def stored (s : Nat) := [("s", Val.int s)]

def ops (d : Bodies) (n : Nat) : Steps (Fin n) where
  start a s := Value (dictionary d) (input a) d.start (.int s.val)
  feed s b t := Value (dictionary d) (pair s.val b) d.feed (.int t.val)
  readout s x := Value (dictionary d) (stored s.val) d.readout (.int x.toNat)

def Equations (d : Bodies) (n : Nat) :=
  (∀ a, Asserts (dictionary d) (input a) startLaw) ∧
  ∀ (s : Fin n) b, Asserts (dictionary d) (pair s.val b) feedLaw

variable {n : Nat} {d : Bodies} {a b x : B} {s t : Fin n}

theorem single (d : Bodies) (n : Nat) : Determined (ops d n) :=
  ⟨fun u v => Fin.ext (Int.ofNat_inj.mp (Val.int.inj (Value.unique u v))),
   fun u v => Fin.ext (Int.ofNat_inj.mp (Val.int.inj (Value.unique u v))),
   fun u v => BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp (Val.int.inj (Value.unique u v)))⟩

private theorem readAt {env : List (String × Val)} {e : SExpr}
    (has : Value (dictionary d) env e (.int s.val)) (out : (ops d n).readout s x) :
    Value (dictionary d) env (answer e) (.int x.toNat) :=
  (Value.call (d := ⟨"answer", ["s"], d.readout⟩) rfl rfl rfl rfl (Values.cons has Values.nil) _).mpr out

private theorem compare {env : List (String × Val)} {u v : SExpr}
    (left : Value (dictionary d) env u (.int a.toNat))
    (right : Value (dictionary d) env v (.int b.toNat)) :
    Asserts (dictionary d) env (.bin "==" u v) ↔ a = b := by
  rw [asserts_eq left right,Int.ofNat_inj]
  exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩

/-- Interpret the three declared return expressions in the argument
lists that the verifier uses, including the argument order of feed. -/
theorem startAt (d : Bodies) (a : B) (s : Fin n) :
    Value (dictionary d) (input a) (initial (.name "x")) (.int s.val) ↔ (ops d n).start a s :=
  Value.call (d := ⟨"initial",["x"],d.start⟩) rfl rfl rfl rfl
    (Values.cons (v := .int a.toNat) (Value.name rfl) Values.nil) _

theorem feedAt (d : Bodies) (s : Fin n) (b : B) (t : Fin n) :
    Value (dictionary d) (pair s.val b) (absorb (.name "s") (.name "b")) (.int t.val) ↔
      (ops d n).feed s b t :=
  Value.call (d := ⟨"absorb",["s","b"],d.feed⟩) rfl rfl rfl rfl
    (Values.cons (v := .int s.val) (Value.name rfl)
      (Values.cons (v := .int b.toNat) (Value.name rfl) Values.nil)) _

theorem readoutAt (d : Bodies) (s : Fin n) (x : B) :
    Value (dictionary d) (stored s.val) (answer (.name "s")) (.int x.toNat) ↔
      (ops d n).readout s x :=
  Value.call (d := ⟨"answer",["s"],d.readout⟩) rfl rfl rfl rfl
    (Values.cons (v := .int s.val) (Value.name rfl) Values.nil) _

private theorem startEq (i : (ops d n).start a s) (out : (ops d n).readout s x) :
    Asserts (dictionary d) (input a) startLaw ↔ x = a :=
  compare (readAt ((startAt d a s).mpr i) out) (Value.name rfl)

private theorem feedEq (r : (ops d n).readout s a) (f : (ops d n).feed s b t)
    (out : (ops d n).readout t x) :
    Asserts (dictionary d) (pair s.val b) feedLaw ↔ x = a ^^^ b := by
  have sv : Value (dictionary d) (pair s.val b) (.name "s") (.int s.val) := Value.name rfl
  have bv : Value (dictionary d) (pair s.val b) (.name "b") (.int b.toNat) := Value.name rfl
  refine compare (readAt ((feedAt d s b t).mpr f) out) ?_
  apply Value.bin (readAt sv r) bv
  simp [binop, BitVec.toNat_xor]

/-- The equations concern actual values. In particular the two sides
of the second equality cannot both lack a value. -/
theorem interpret (total : Total (ops d n)) (eq : Equations d n) :
    Whole (ops d n) (ops d n).readout := by
  refine ⟨⟨?_,?_,fun _ _ r => r⟩,total.readout⟩
  · intro a
    obtain ⟨s,i⟩ := total.start a
    obtain ⟨x,r⟩ := total.readout s
    obtain rfl := (startEq i r).mp (eq.1 a)
    exact ⟨s,i,r⟩
  · intro s a b r
    obtain ⟨t,f⟩ := total.feed s b
    obtain ⟨x,out⟩ := total.readout t
    obtain rfl := (feedEq r f out).mp (eq.2 s b)
    exact ⟨t,f,out⟩

/-- This converse concerns truth, not the existence of proof records. -/
theorem criterion : (∃ R, Whole (ops d n) R) ↔ Total (ops d n) ∧ Equations d n := by
  constructor
  · rintro ⟨R,h,covers⟩
    have beginAt (a : B) : (∃ s, (ops d n).start a s) ∧ Asserts (dictionary d) (input a) startLaw := by
      obtain ⟨s,i,r⟩ := h.start a
      exact ⟨⟨s,i⟩,(startEq i (h.readout _ _ r)).mpr rfl⟩
    have step (s : Fin n) (b : B) : (∃ t, (ops d n).feed s b t) ∧
        Asserts (dictionary d) (pair s.val b) feedLaw := by
      obtain ⟨a,r⟩ := covers s
      obtain ⟨t,f,out⟩ := h.feed s a b r
      exact ⟨⟨t,f⟩,(feedEq (h.readout _ _ r) f (h.readout _ _ out)).mpr rfl⟩
    refine ⟨⟨fun a => (beginAt a).1,fun s b => (step s b).1,?_⟩,
      fun a => (beginAt a).2,fun s b => (step s b).2⟩
    intro s; obtain ⟨x,r⟩ := covers s; exact ⟨x,h.readout s x r⟩
  · rintro ⟨t,e⟩; exact ⟨_,interpret t e⟩

/-- One meaning works for any continuation, even from a storage value
that a client cannot reach by starting and feeding. -/
theorem continuation {p : Steps T} {R} (det : Determined p) (law : Law p R)
    {u : T} (related : R u a) (bs : List B) (y : B) :
    More p u bs y ↔ y = bs.foldl (· ^^^ ·) a := by
  induction bs generalizing u a with
  | nil =>
    have r := law.readout u a related
    exact ⟨fun v => det.readout v r, fun e => e.symm ▸ r⟩
  | cons b bs ih =>
    obtain ⟨t,f,r⟩ := law.feed u a b related
    constructor
    · rintro ⟨v,g,rest⟩
      cases det.feed f g; exact (ih r).mp rest
    · exact fun e => ⟨t,f,(ih r).mpr e⟩

theorem messages {p : Steps T} {R} (det : Determined p) (law : Law p R)
    (a : B) (bs : List B) (y : B) : Answer p a bs y ↔ y = bs.foldl (· ^^^ ·) a := by
  obtain ⟨u,i,r⟩ := law.start a
  constructor
  · rintro ⟨v,j,rest⟩
    cases det.start i j; exact (continuation det law r bs y).mp rest
  · exact fun e => ⟨u,i,(continuation det law r bs y).mpr e⟩

/-- The extra storage value never occurs after a start. A feed there
leaves it in place, even when the byte would change its meaning. -/
private def spare : Steps (Option B) where
  start a s := s = some a
  feed s b t := t = s.map (· ^^^ b)
  readout s x := x = s.getD 0

/-- All nonempty messages give the right answers. Even total,
deterministic operations need not admit a meaning everywhere. -/
theorem distinction : ∃ p : Steps (Option B), Total p ∧ Determined p ∧ (∃ R, Law p R) ∧
    (∀ a bs y, Answer p a bs y ↔ y = bs.foldl (· ^^^ ·) a) ∧ ¬ ∃ R, Whole p R := by
  have total : Total spare :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  have det : Determined spare :=
    ⟨fun h k => h.trans k.symm,fun h k => h.trans k.symm,fun h k => h.trans k.symm⟩
  have law : Law spare (fun s a => s = some a) := by
    refine ⟨fun _ => ⟨_,rfl,rfl⟩,?_,?_⟩
    · rintro _ a b rfl; exact ⟨_,rfl,rfl⟩
    · rintro _ a rfl; rfl
  refine ⟨spare,total,det,⟨_,law⟩,messages det law,?_⟩
  rintro ⟨R,h⟩
  rw [graph det h] at h
  obtain ⟨t,f,r⟩ := h.1.feed none 0 1 rfl
  have eq : t = none := f
  subst t
  exact absurd (show (0 : B) ^^^ 1 = 0 from r) (by decide)

end LawReading

#print axioms LawReading.graph
#print axioms LawReading.single
#print axioms LawReading.startAt
#print axioms LawReading.feedAt
#print axioms LawReading.readoutAt
#print axioms LawReading.interpret
#print axioms LawReading.criterion
#print axioms LawReading.continuation
#print axioms LawReading.messages
#print axioms LawReading.distinction
