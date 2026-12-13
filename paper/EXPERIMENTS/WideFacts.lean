import LiveReach
import WideOrder
import LawReading

/-! Interpret the four entry checks in the original argument lists.
The map is in the evidence, never in the client or the operations. -/
namespace WideFacts
open Ode SessionOrder WideOrder LawReading LiveStates OneAnswer

variable {d : Bodies} {n k : Nat} {s t : Fin n} {a b x : B}

def Fits (n k : Nat) := 0 < k ∧ k ≤ n

def cut (h : Fits n k) (s : Fin n) : Fin n := ⟨s.val % k,Nat.lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2⟩

theorem fixed (h : Fits n k) : cut h s = s ↔ s.val < k := by
  rw [Fin.ext_iff]
  exact ⟨fun eq => eq ▸ Nat.mod_lt s.val h.1,Nat.mod_eq_of_lt⟩

structure Truth (d : Bodies) (n k : Nat) : Prop where
  first : ∀ x, Asserts (dictionary d) (input x) LawOrder.startLaw
  keepFirst : ∀ x, Asserts (dictionary d) (input x) (fixStart k)
  update : ∀ (s : Fin n) b, Asserts (dictionary d) (pair s.val b) (readFeed k)
  keepNext : ∀ (s : Fin n) b, Asserts (dictionary d) (pair s.val b) (fixFeed k)

variable {env : List (String × Val)} {expr : SExpr}

private theorem reduced (h : Fits n k) (v : Value (dictionary d) env expr (.int s.val)) :
    Value (dictionary d) env (project k expr) (.int (cut h s).val) := by
  apply Value.bin v (Value.num (Int.natCast_nonneg k))
  have pos := h.1
  simp [cut,binop,Int.natCast_emod,pos]

private theorem readAt (v : Value (dictionary d) env expr (.int s.val))
    (r : (ops d n).readout s a) : Value (dictionary d) env (answer expr) (.int a.toNat) :=
  (Value.call (d := ⟨"answer",["s"],d.readout⟩) rfl rfl rfl rfl (Values.cons v Values.nil) _).mpr r

private theorem byteEq {u v : SExpr}
    (l : Value (dictionary d) env u (.int a.toNat)) (r : Value (dictionary d) env v (.int b.toNat)) :
    Asserts (dictionary d) env (.bin "==" u v) ↔ a = b := by
  rw [asserts_eq l r,Int.ofNat_inj]; exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩

private theorem fixedEq (h : Fits n k) (v : Value (dictionary d) env expr (.int s.val)) :
    Asserts (dictionary d) env (.bin "==" (project k expr) expr) ↔ cut h s = s := by
  rw [asserts_eq (reduced h v) v,Int.ofNat_inj,Fin.ext_iff]

private theorem beginAt (h : Fits n k) (i : (ops d n).start a s) (r : (ops d n).readout s x) :
    (Asserts (dictionary d) (input a) LawOrder.startLaw ↔ x = a) ∧
    (Asserts (dictionary d) (input a) (fixStart k) ↔ cut h s = s) := by
  have init := (startAt d a s).mpr i
  exact ⟨byteEq (readAt init r) (Value.name rfl),fixedEq h init⟩

private theorem feedAt (h : Fits n k) (r : (ops d n).readout (cut h s) a)
    (step : (ops d n).feed (cut h s) b t) (v : (ops d n).readout t x) :
    (Asserts (dictionary d) (pair s.val b) (readFeed k) ↔ x = a ^^^ b) ∧
    (Asserts (dictionary d) (pair s.val b) (fixFeed k) ↔ cut h t = t) := by
  let V := Value (dictionary d) (pair s.val b)
  have raw : V (.name "s") (.int s.val) := Value.name rfl
  have arg : V (.name "b") (.int b.toNat) := Value.name rfl
  have small := reduced h raw
  have toNext : V (WideOrder.next k) (.int t.val) :=
    (Value.call (d := ⟨"absorb",["s","b"],d.feed⟩) rfl rfl rfl rfl
      (Values.cons small (Values.cons arg Values.nil)) _).mpr step
  refine ⟨byteEq (readAt toNext v) ?_,fixedEq h toNext⟩
  apply Value.bin (readAt small r) arg
  simp [binop,BitVec.toNat_xor]

/-- What is promised for all stored words below the chosen cut. -/
def Below (p : Steps (Fin n)) (k : Nat) (s : Fin n) (x : B) := s.val < k ∧ p.readout s x

private theorem inside (h : Fits n k) (s : Fin n) : (cut h s).val < k := Nat.mod_lt _ h.1

/-- With a result at every argument, the four assertions say exactly
that readout interprets this initial segment of storage. -/
theorem segment (h : Fits n k) (total : Total (ops d n)) :
    Truth d n k ↔ Law (ops d n) (Below (ops d n) k) := by
  constructor
  · intro truth
    refine ⟨?_,?_,fun _ _ r => r.2⟩
    · intro x
      obtain ⟨s,i⟩ := total.start x
      obtain ⟨y,r⟩ := total.readout s
      obtain ⟨left,right⟩ := beginAt h i r
      obtain rfl := left.mp (truth.first x)
      exact ⟨s,i,(fixed h).mp (right.mp (truth.keepFirst _)),r⟩
    · rintro s x b ⟨lo,r⟩
      obtain ⟨t,f⟩ := total.feed s b
      obtain ⟨y,v⟩ := total.readout t
      have eq := (fixed h).mpr lo
      obtain ⟨left,right⟩ := feedAt (s := s) h (by rw [eq]; exact r) (by rw [eq]; exact f) v
      have good := left.mp (truth.update s b)
      rw [good] at v
      exact ⟨t,f,(fixed h).mp (right.mp (truth.keepNext _ _)),v⟩
  · intro law
    have first (x : B) : Asserts (dictionary d) (input x) LawOrder.startLaw ∧
        Asserts (dictionary d) (input x) (fixStart k) := by
      obtain ⟨s,i,lo,r⟩ := law.start x
      obtain ⟨left,right⟩ := beginAt h i r
      exact ⟨left.mpr rfl,right.mpr ((fixed h).mpr lo)⟩
    have feed (s : Fin n) (b : B) : Asserts (dictionary d) (pair s.val b) (readFeed k) ∧
        Asserts (dictionary d) (pair s.val b) (fixFeed k) := by
      obtain ⟨x,r⟩ := total.readout (cut h s)
      obtain ⟨t,f,lo,v⟩ := law.feed (cut h s) x b ⟨inside h s,r⟩
      obtain ⟨left,right⟩ := feedAt h r f v
      exact ⟨left.mpr rfl,right.mpr ((fixed h).mpr lo)⟩
    exact ⟨fun x => (first x).1,fun x => (first x).2,fun s b => (feed s b).1,fun s b => (feed s b).2⟩

/-- Exactly the four equations, for this family of proof maps. -/
theorem equations (h : Fits n k) (total : Total (ops d n)) :
    Truth d n k ↔ Four (ops d n) (graph (cut h)) := by
  rw [segment h total]
  constructor
  · intro law
    refine certify (LawReading.single d n) law (cut h) ?_ (fun s _ r => (fixed h).mpr r.1)
    intro s; obtain ⟨x,r⟩ := total.readout (cut h s); exact ⟨x,inside h s,r⟩
  · intro proof
    have same : Reading (ops d n) (graph (cut h)) = Below (ops d n) k := by
      funext s x; apply propext
      unfold Reading Below
      rw [point (P := graph (cut h)) (LiveStates.single (cut h)) s]
      exact and_congr (eq_comm.trans (fixed h)) Iff.rfl
    rw [← same]
    exact LiveStates.interpret (LawReading.single d n) proof

section Size
variable {p : Steps (Fin n)}

/-- A map cannot compress 256 distinct immediate readings into a
smaller initial segment. -/
theorem size (det : Determined p) (law : Law p (Below p k)) : 256 ≤ k := by
  have all (b : Fin 256) : ∃ s : Fin k, ∃ t : Fin n, s.val = t.val ∧ p.readout t (BitVec.ofFin b) := by
    obtain ⟨t,_,lo,r⟩ := law.start (BitVec.ofFin b)
    exact ⟨⟨_,lo⟩,t,rfl,r⟩
  let encode := fun b => Classical.choose (all b)
  have inj {b c} (same : encode b = encode c) : b = c := by
    obtain ⟨s,e,u⟩ := Classical.choose_spec (all b)
    obtain ⟨t,g,v⟩ := Classical.choose_spec (all c)
    have eq := Fin.ext (e.symm.trans ((congrArg Fin.val same).trans g))
    subst t
    exact congrArg BitVec.toFin (det.readout u v)
  have nd : ((List.finRange 256).map encode).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange 256)
    exact fun neq eq => neq (inj eq)
  have sub : (List.finRange 256).map encode ⊆ List.finRange k := fun x _ => List.mem_finRange x
  simpa using nd.length_le_of_subset sub

/-- If a state at or below a reachable one has no correct future,
no modulus can work, even when the caller cannot reach the bad state. -/
theorem gap (det : Determined p) (total : Total p) (reach : Reached p s a)
    (low : t.val ≤ s.val) (bad : ¬ ∃ x, Future p t x) : ¬ Law p (Below p k) := by
  intro law
  have lo := (necessary det law reach).1
  obtain ⟨x,r⟩ := total.readout t
  exact bad ⟨x,sufficient det law ⟨Nat.lt_of_le_of_lt low lo,r⟩⟩

end Size

end WideFacts

#print axioms WideFacts.fixed
#print axioms WideFacts.segment
#print axioms WideFacts.equations
#print axioms WideFacts.size
#print axioms WideFacts.gap
