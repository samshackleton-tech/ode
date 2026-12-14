import TwoMaps
import WideFacts

/-! Which divisors force agreement, regardless of the supplier?
The declared ranges are half-open. The two promises concern the
starts below j and the updates below k. -/
namespace TwoBounds
open OneAnswer LiveStates TwoMaps WideFacts
open LawReading (Total)

variable {n j k : Nat} {p : Steps (Fin n)} {J : Fits n j} {K : Fits n k}

structure Given (p : Steps (Fin n)) (J : Fits n j) (K : Fits n k) : Prop where
  total : Total p
  det : Determined p
  parts : Parts p (graph (cut J)) (graph (cut K))

theorem below (K : Fits n k) (s : Fin n) : Keeps (graph (cut K)) s ↔ s.val < k :=
  (point (P := graph (cut K)) (single _) s).trans (eq_comm.trans (fixed K))

theorem ranges (J : Fits n j) (K : Fits n k) :
    (∀ s, Keeps (graph (cut J)) s → Keeps (graph (cut K)) s) ↔ j ≤ k := by
  simp only [below]
  refine ⟨?_,fun le _ lt => Nat.lt_of_lt_of_le lt le⟩
  intro all
  apply Nat.le_of_not_lt; intro lt
  exact Nat.lt_irrefl k (all ⟨k,Nat.lt_of_lt_of_le lt J.2⟩ lt)

theorem covered (given : Given p J K) (le : j ≤ k) : Correct p :=
  agreement given.det given.parts ((ranges J K).mpr le)

theorem one (given : Given p J K) (bound : n ≤ k + 1) (zero : EndZero p) : Correct p := by
  refine oneOutside given.det given.parts.a given.parts.c given.parts.d ?_ zero
  simp only [below]
  intro s t a b; omega

/-! Use the bottom 256 states as ordinary bytes. Start at k on the
chosen first byte a. From k on the chosen second byte b, enter a
state v of our choosing. All other feeds return an ordinary byte. -/
section Example

variable (space : 256 ≤ k) (room : k < n) (a b : B) (v : Fin n)

def pack (x : B) : Fin n := ⟨x.toNat,Nat.lt_trans (Nat.lt_of_lt_of_le x.isLt space) room⟩

private def initial (x : B) := if x = a then (⟨k,room⟩ : Fin n) else pack space room x

private def value (k : Nat) (s : Fin n) :=
  if s.val = k then a else if s.val = k + 1 then a ^^^ b else BitVec.ofNat 8 s.val

private def output (k : Nat) (s : Fin n) :=
  if s.val = k + 1 then a ^^^ b ^^^ 1 else value a b k s

private def update (s : Fin n) (y : B) :=
  if s.val = k ∧ y = b then v else pack space room (value a b k s ^^^ y)

def table : Steps (Fin n) where
  start x s := s = initial space room a x
  feed s y t := t = update space room a b v s y
  readout s x := x = output a b k s

private theorem byte (x : B) :
    value a b k (pack space room x) = x ∧ output a b k (pack space room x) = x := by
  have h : x.toNat < k := by omega
  simp [value,output,pack,Nat.ne_of_lt h,Nat.ne_of_lt (Nat.lt_succ_of_lt h)]

private theorem init (x : B) :
    output a b k (initial space room a x) = x := by
  by_cases h : x = a
  · simp [h,initial,output,value]
  · rw [initial,ite_eq_right h]; exact (byte space room a b x).2

theorem promises (J : Fits n j) (K : Fits n k) (gap : k < j) :
    Given (table space room a b v) J K := by
  let q := table space room a b v
  have det : Determined q :=
    ⟨fun u w => u.trans w.symm,fun u w => u.trans w.symm,fun u w => u.trans w.symm⟩
  have all : Total q := ⟨fun _ => ⟨_,rfl⟩,fun _ _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  have idem (s) : cut K (cut K s) = cut K s := (fixed K).mpr (Nat.mod_lt _ K.1)
  refine ⟨all,det,(describe det (cut J) (cut K) idem (fun s => all.readout _)).mpr ?_⟩
  simp only [fixed]
  constructor
  · intro x
    refine ⟨initial space room a x,rfl,?_,(init space room a b x).symm⟩
    unfold initial; split <;> simp only [pack] <;> omega
  · intro s x y lo read
    change x = output a b k s at read
    have next : update space room a b v s y = pack space room (x ^^^ y) := by
      rw [read]; simp [update,output, Nat.ne_of_lt lo,Nat.ne_of_lt (Nat.lt_succ_of_lt lo)]
    exact ⟨_,next.symm,Nat.lt_of_lt_of_le (x ^^^ y).isLt space,(byte space room a b _).2.symm⟩

private theorem first (x y : B) :
    update space room a b v (initial space room a x) y =
      if x = a ∧ y = b then v else pack space room (x ^^^ y) := by
  by_cases e : x = a
  · simp [e,initial,update,value]
  · have ne : (pack space room x).val ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le x.isLt space)
    simp [e,initial,update,ne,(byte space room a b x).1]

private theorem chosen (bad : output a b k v = a ^^^ b ^^^ 1) :
    ¬ Correct (table space room a b v) := by
  intro ok
  have ans : Answer (table space room a b v) a [b] (output a b k v) := by
    refine ⟨initial space room a a,rfl,v,?_,rfl⟩
    exact ((first space room a b v a b).trans (ite_eq_left ⟨rfl,rfl⟩)).symm
  have eq : a ^^^ b ^^^ 1 = a ^^^ b := bad.symm.trans ((ok a [b] _).mp ans)
  have falseEq : (1 : B) = 0 := (BitVec.xor_right_inj (a ^^^ b)).mp (by simpa using eq)
  contradiction

private theorem next (x y : B) :
    update space room a b v (pack space room x) y = pack space room (x ^^^ y) := by
  have ne : (pack space room x).val ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le x.isLt space)
  simp [update,ne,(byte space room a b x).1]

private theorem ordinary (x : B) (bs : List B) (z : B) :
    More (table space room a b v) (pack space room x) bs z ↔ z = bs.foldl (· ^^^ ·) x := by
  induction bs generalizing x with
  | nil => simp [More,table,(byte space room a b x).2]
  | cons y bs ih =>
    simp only [More,table,exists_eq_left,next]
    exact ih _

/-- A correct table, or a question that misses its selected prefix. -/
theorem reply (x : B) (bs : List B) (z : B)
    (safe : ∀ rest, (x,bs) = (a,b::rest) → v = pack space room (a ^^^ b)) :
    Answer (table space room a b v) x bs z ↔ z = bs.foldl (· ^^^ ·) x := by
  cases bs with
  | nil => simp [Answer,More,table,init]
  | cons y bs =>
    have hit : update space room a b v (initial space room a x) y = pack space room (x ^^^ y) := by
      rw [first]; split
      · next h => obtain ⟨rfl,rfl⟩ := h; exact safe _ rfl
      · rfl
    simp only [Answer,More,table,exists_eq_left,hit]
    exact ordinary space room a b v (x ^^^ y) bs z

theorem wrong : ¬ Correct (table space room a b (pack space room (a ^^^ b ^^^ 1))) :=
  chosen space room a b _ (byte space room a b _).2

/-- With a second state outside the feed promise, the error can
disappear on the very next feed. State k + 1 gives a wrong reading
but feeds as though it held the right checksum. -/
theorem delayed (extra : k + 1 < n) :
    let q := table space room a b ⟨k+1,extra⟩
    Triples q ∧ ¬ Correct q := by
  let u : Fin n := ⟨k+1,extra⟩
  refine ⟨?_,chosen space room a b u (by simp [u,output])⟩
  intro x y z
  let s := initial space room a x
  let t := update space room a b u s y
  have hit : update space room a b u t z = pack space room (x ^^^ y ^^^ z) := by
    dsimp only [t,s]; rw [first]; split
    · next h => obtain ⟨rfl,rfl⟩ := h; simp [update,u,value]
    · exact next space room a b u _ _
  exact ⟨s,t,rfl,rfl,_,hit.symm,(byte space room a b _).2.symm⟩

end Example

/-- Inclusion is exact for a guarantee based on just the four
promises. One particular library can work without inclusion. -/
theorem factsAlone (J : Fits n j) (K : Fits n k) (space : 256 ≤ k) :
    (∀ p, Given p J K → Correct p) ↔ j ≤ k := by
  refine ⟨?_,fun le _ h => covered h le⟩
  intro all
  apply Nat.le_of_not_lt; intro gap
  have room := Nat.lt_of_lt_of_le gap J.2
  exact wrong space room 0 0 (all _ (promises space room 0 0 _ J K gap))

private theorem enough (given : Given p J K) (bound : j ≤ k ∨ n ≤ k + 1) (zero : EndZero p) :
    Correct p := bound.elim (covered given) (fun small => one given small zero)

/-- Correct triples suffice if the feed promise misses at most
one state. If it misses two, inclusion is necessary again. -/
theorem withTriples (J : Fits n j) (K : Fits n k) (space : 256 ≤ k) :
    (∀ p, Given p J K → Triples p → Correct p) ↔ j ≤ k ∨ n ≤ k + 1 := by
  refine ⟨?_,fun h _ facts t => enough facts h (ending t)⟩
  intro all
  by_cases le : j ≤ k
  · exact Or.inl le
  right
  apply Nat.le_of_not_lt; intro two
  have gap := Nat.lt_of_not_ge le
  have room := Nat.lt_of_lt_of_le gap J.2
  obtain ⟨yes,no⟩ := delayed space room 0 0 two
  exact no (all _ (promises space room 0 0 _ J K gap) yes)

theorem withZero (J : Fits n j) (K : Fits n k) (space : 256 ≤ k) :
    (∀ p, Given p J K → EndZero p → Correct p) ↔ j ≤ k ∨ n ≤ k + 1 :=
  ⟨fun h => (withTriples J K space).mp (fun q g t => h q g (ending t)),fun h _ g => enough g h⟩

end TwoBounds

#print axioms TwoBounds.below
#print axioms TwoBounds.ranges
#print axioms TwoBounds.covered
#print axioms TwoBounds.one
#print axioms TwoBounds.promises
#print axioms TwoBounds.reply
#print axioms TwoBounds.wrong
#print axioms TwoBounds.delayed
#print axioms TwoBounds.factsAlone
#print axioms TwoBounds.withTriples
#print axioms TwoBounds.withZero
