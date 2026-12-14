import StateTerm
import LawReading
import LiveReach

/-! What the four decoded assertions say. A state has a meaning when
it has a reading and the supplied expression fixes it. The proof of
an update needs to evaluate that expression only on such states. -/
namespace StateFacts
open Ode SessionOrder LawReading OneAnswer
open StateTerm (unary fill)

variable {d : Bodies} {n : Nat} {e : SExpr} {s u t : Fin n} {b x : B}

def kept (e z : SExpr) := SExpr.bin "==" (fill e z) z

def fixStart (e : SExpr) := kept e (initial (.name "x"))

def step (e : SExpr) := absorb e (.name "b")

def update (e : SExpr) := SExpr.bin "==" (answer (step e)) (.bin "^" (answer e) (.name "b"))

def fixFeed (e : SExpr) := kept e (step e)

def First (d : Bodies) (e : SExpr) (x : B) :=
  Asserts (dictionary d) (input x) LawOrder.startLaw ∧ Asserts (dictionary d) (input x) (fixStart e)

def MoreAt (d : Bodies) (e : SExpr) (s : Nat) (b : B) :=
  Asserts (dictionary d) (pair s b) (update e) ∧ Asserts (dictionary d) (pair s b) (fixFeed e)

def TrueAt (d : Bodies) (n : Nat) (e : SExpr) :=
  (∀ x, First d e x) ∧ ∀ (s : Fin n) b, MoreAt d e s.val b

def Fixed (d : Bodies) (e : SExpr) (s : Fin n) := Value (dictionary d) (stored s.val) e (.int s.val)

def Reading (d : Bodies) (e : SExpr) (s : Fin n) (x : B) :=
  (ops d n).readout s x ∧ Fixed d e s

private theorem result {env : List (String × Val)} {z rhs : SExpr}
    (ok : unary e) (word : Value (dictionary d) env z (.int s.val))
    (byte : Value (dictionary d) env rhs (.int x.toNat)) :
    (Asserts (dictionary d) env (.bin "==" (answer z) rhs) ∧
      Asserts (dictionary d) env (kept e z)) ↔ Reading d e s x := by
  have read (v) : Value (dictionary d) env (answer z) v ↔
      Value (dictionary d) (stored s.val) d.readout v :=
    Value.call (d := ⟨"answer",["s"],d.readout⟩) rfl rfl rfl rfl (Values.cons word Values.nil) v
  exact and_congr (asserts_call read byte) (asserts_call (StateTerm.replace ok word) word)

private theorem beginAt (ok : unary e) (i : (ops d n).start x s) :
    First d e x ↔ Reading d e s x := result ok ((startAt d x s).mpr i) (Value.name rfl)

private theorem inside (ok : unary e) (s : Fin n) (b : B) (v : Val) :
    Value (dictionary d) (pair s.val b) e v ↔ Value (dictionary d) (stored s.val) e v := by
  have raw : Value (dictionary d) (pair s.val b) (.name "s") (.int s.val) := Value.name rfl
  simpa only [StateTerm.self ok,stored] using StateTerm.replace ok raw v

private theorem advance (ok : unary e) (old : Value (dictionary d) (stored s.val) e (.int u.val))
    (r : (ops d n).readout u x) (f : (ops d n).feed u b t) :
    MoreAt d e s.val b ↔ Reading d e t (x ^^^ b) := by
  let V := Value (dictionary d) (pair s.val b)
  have arg : V (.name "b") (.int b.toNat) := Value.name rfl
  have word := (inside ok s b _).mpr old
  have read : V (answer e) (.int x.toNat) :=
    (Value.call (d := ⟨"answer",["s"],d.readout⟩) rfl rfl rfl rfl (Values.cons word Values.nil) _).mpr r
  have next : V (step e) (.int t.val) :=
    (Value.call (d := ⟨"absorb",["s","b"],d.feed⟩) rfl rfl rfl rfl
      (Values.cons word (Values.cons arg Values.nil)) _).mpr f
  refine result ok next ?_
  apply Value.bin read arg
  simp [binop,BitVec.toNat_xor]

/-- Neither totality nor a range premise about the chosen expression
is needed. Obtain the actual state before interpreting each equality. -/
theorem interpret (ok : unary e) (all : Total (ops d n)) (h : TrueAt d n e) :
    Law (ops d n) (Reading d e) := by
  refine ⟨?_,?_,fun _ _ r => r.1⟩
  · intro x
    obtain ⟨s,i⟩ := all.start x
    exact ⟨s,i,(beginAt ok i).mp (h.1 x)⟩
  · rintro s x b ⟨r,fix⟩
    obtain ⟨t,f⟩ := all.feed s b
    exact ⟨t,f,(advance ok fix r f).mp (h.2 s b)⟩

private theorem strict {env : List (String × Val)} {z zs : SExpr} {f : String}
    (absent : ∀ v, ¬ Value (dictionary d) env z v) :
    ∀ v, ¬ Value (dictionary d) env (.call f (.cons z zs)) v := by
  rintro _ ⟨_|k,h⟩
  · contradiction
  · have miss : evalSpec (dictionary d) k env z = none := by
      cases hx : evalSpec (dictionary d) k env z with
      | none => rfl
      | some w => exact False.elim (absent w ⟨k,hx⟩)
    simp [evalSpec,evalList,miss] at h

/-- If T(s) has no result, neither side of C has one. The outer T
in D cannot turn a missing argument into a value either. -/
private theorem skip (ok : unary e) (b : B)
    (absent : ∀ v, ¬ Value (dictionary d) (stored s.val) e v) : MoreAt d e s.val b := by
  let V := Value (dictionary d) (pair s.val b)
  have old : ∀ v, ¬ V e v := fun v h => absent _ ((inside ok s b v).mp h)
  have next : ∀ v, ¬ V (step e) v := strict old
  have after : ∀ v, ¬ V (answer (step e)) v := strict next
  have now : ∀ v, ¬ V (answer e) v := strict old
  have right : ∀ v, ¬ V (.bin "^" (answer e) (.name "b")) v := by
    intro v h
    obtain ⟨_,_,r,_⟩ := StateTerm.binary.mp h
    exact now _ r
  have twice := StateTerm.missing ok next absent
  exact ⟨fun v => iff_of_false (after v) (right v),fun v => iff_of_false (twice v) (next v)⟩

variable {R : Fin n → B → Prop}

/-- It suffices to keep every state in an interpretation and to land
in that interpretation whenever there is a result. -/
theorem certify (law : Law (ops d n) R) (ok : unary e)
    (keeps : ∀ s x, R s x → Fixed d e s)
    (into : ∀ (s : Fin n) v, Value (dictionary d) (stored s.val) e v →
      ∃ u x, R u x ∧ v = .int u.val) : TrueAt d n e := by
  have read (s x) (r : R s x) : Reading d e s x := ⟨law.readout _ _ r,keeps _ _ r⟩
  constructor
  · intro x
    obtain ⟨s,i,r⟩ := law.start x
    exact (beginAt ok i).mpr (read _ _ r)
  · intro s b
    by_cases found : ∃ v, Value (dictionary d) (stored s.val) e v
    · obtain ⟨v,h⟩ := found
      obtain ⟨u,x,r,rfl⟩ := into s v h
      obtain ⟨t,f,j⟩ := law.feed u x b r
      exact (advance ok h (law.readout _ _ r) f).mpr (read _ _ j)
    · exact skip ok b (fun v h => found ⟨v,h⟩)

/-- Fix each state in the interpretation. For an input outside it,
either return the starting state for zero or give no result. -/
def Choice (d : Bodies) (e : SExpr) (R : Fin n → B → Prop) (full : Bool) :=
  ∃ z, (ops d n).start 0 z ∧ ∀ (s : Fin n) v, Value (dictionary d) (stored s.val) e v ↔
    ((∃ x, R s x) ∧ v = .int s.val) ∨ ((¬ ∃ x, R s x) ∧ full = true ∧ v = .int z.val)

/-- Every lawful reading has an expression of either kind. -/
theorem realize (law : Law (ops d n) R) (full : Bool) :
    ∃ e, unary e ∧ TrueAt d n e ∧ Reading d e = R ∧ Choice d e R full := by
  classical
  obtain ⟨z,i,r⟩ := law.start 0
  let f (s : Fin n) := if ∃ x, R s x then some s.val else if full then some z.val else none
  let T := StateTerm.table f
  have eq (s : Fin n) (v) : Value (dictionary d) (stored s.val) T v ↔
      ((∃ x, R s x) ∧ v = .int s.val) ∨ ((¬ ∃ x, R s x) ∧ full = true ∧ v = .int z.val) := by
    unfold T stored
    rw [StateTerm.exactly]
    by_cases h : ∃ x, R s x
    · simp [f,h]
    · cases full <;> simp [f,h]
  have stays (s x) (a : R s x) : Fixed d T s := (eq s _).mpr (.inl ⟨⟨x,a⟩,rfl⟩)
  have into (s : Fin n) v (h : Value (dictionary d) (stored s.val) T v) :
      ∃ t x, R t x ∧ v = .int t.val := by
    rcases (eq s v).mp h with ⟨⟨x,a⟩,p⟩ | ⟨_,_,p⟩
    · exact ⟨s,x,a,p⟩
    · exact ⟨z,0,r,p⟩
  have form := StateTerm.form f
  refine ⟨T,form,certify law form stays into,?_,z,i,eq⟩
  funext s x
  apply propext
  refine ⟨?_,fun a => ⟨law.readout _ _ a,stays _ _ a⟩⟩
  rintro ⟨y,fix⟩
  obtain ⟨t,b,h,same⟩ := into _ _ fix
  have st : s = t := Fin.ext (Int.ofNat_inj.mp (Val.int.inj same))
  subst t
  cases (single d n).readout y (law.readout s b h)
  exact h

/-- The expressions describe exactly the lawful readings. -/
theorem readings (all : Total (ops d n)) :
    Law (ops d n) R ↔ ∃ e, unary e ∧ TrueAt d n e ∧ Reading d e = R := by
  constructor
  · intro law
    obtain ⟨e,ok,h,same,_⟩ := realize law true
    exact ⟨e,ok,h,same⟩
  · rintro ⟨_,ok,h,same⟩
    exact (congrArg (Law (ops d n)) same).mp (interpret ok all h)

/-- Correctness needs no additional representation in the agreement.
These witnesses concern truth, not the existence of proof records. -/
theorem witnesses (good : LiveStates.Correct (ops d n)) (full : Bool) :
    ∃ e, unary e ∧ TrueAt d n e ∧ Reading d e = LiveStates.Reached (ops d n) ∧
      Choice d e (LiveStates.Reached (ops d n)) full :=
  realize (LiveStates.smallest (single d n) good) full

theorem criterion (all : Total (ops d n)) :
    (∃ e, unary e ∧ TrueAt d n e) ↔ LiveStates.Correct (ops d n) := by
  constructor
  · rintro ⟨_,ok,h⟩; exact LiveStates.correct (single d n) (interpret ok all h)
  · intro good
    obtain ⟨e,ok,h,_⟩ := witnesses good true
    exact ⟨e,ok,h⟩

end StateFacts

#print axioms StateFacts.interpret
#print axioms StateFacts.certify
#print axioms StateFacts.realize
#print axioms StateFacts.readings
#print axioms StateFacts.witnesses
#print axioms StateFacts.criterion
