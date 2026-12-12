import Std

/-! What does a correct answer after two calls imply about either call?
A bounds the client's argument, B bounds the supplier's argument, and
W bounds a word. First fix one coefficient. Then allow any relation. -/
namespace TwoCalls

abbrev A : Nat := 2^62
abbrev B : Nat := 2^63
abbrev W : Nat := 2^64

/-- Arithmetic on words. The second application of this formula always
has a value, even if that argument lies outside the commission. -/
def step (k x : Nat) := (x + k*x % W) % W
def Answer (k : Nat) : Prop := ∀ x, x < A → step k (step k x) = 4*x
def Fits (k : Nat) : Prop := ∀ x, x < A → step k x < B
def Doubles (k : Nat) : Prop := ∀ x, x < B → step k x = 2*x

theorem scale (k x : Nat) : step k x = (k+1)*x % W := by
  rw [step, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

theorem twice (k x : Nat) : step k (step k x) = ((k+1)*(k+1) % W)*x % W := by
  rw [scale, scale, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mod_mul_mod]

/-- Testing the numerical answer at one suffices for this family only. -/
theorem square (k : Nat) : Answer k ↔ (k+1)*(k+1) % W = 4 := by
  constructor
  · intro ok
    have := ok 1 (by decide)
    rwa [twice, Nat.mul_one, Nat.mod_mod, Nat.mul_one] at this
  · intro ok x hx
    rw [twice, ok, Nat.mod_eq_of_lt (by unfold A at hx; unfold W; omega)]

private theorem odd (m : Nat) (h : m % 2 = 1) (n : Nat) : (2^n).Coprime m := by
  apply Nat.Coprime.pow_left
  show Nat.gcd 2 m = 1
  rw [Nat.gcd_rec, h]; decide

private theorem adjacent (t n : Nat) : 2^n ∣ t*(t+1) ↔ 2^n ∣ t ∨ 2^n ∣ t+1 := by
  constructor
  · intro h
    by_cases ht : t % 2 = 1
    · exact .inr ((odd t ht n).dvd_of_dvd_mul_left h)
    · exact .inl ((odd (t+1) (by omega) n).dvd_of_dvd_mul_right h)
  · rintro (h | h)
    · exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)

private theorem lowBits (z : Nat) (h : 16 ∣ z*(z+4)) : 4 ∣ z := by
  have small : ∀ i : Fin 16, i.val * (i.val+4) % 16 = 0 → i.val % 4 = 0 := by decide
  have eq : (z % 16)*(z%16+4) % 16 = 0 := by
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_add_mod, ← Nat.mul_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp h
  have e := small ⟨z%16, Nat.mod_lt _ (by decide)⟩ eq
  exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)] using e)

/-- Put z = k - 1. The low four bits force z = 4t. Removing the factor
16 leaves t(t+1), in which only one factor can be even. -/
private theorem factors (z n : Nat) :
    16*2^n ∣ z*(z+4) ↔ 4*2^n ∣ z ∨ 4*2^n ∣ z+4 := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := lowBits z (Nat.dvd_trans (Nat.dvd_mul_right 16 _) h)
    rw [← Nat.mul_succ 4 t, Nat.mul_mul_mul_comm, Nat.mul_dvd_mul_iff_left (by decide)] at h
    rw [← Nat.mul_succ 4 t, Nat.mul_dvd_mul_iff_left (by decide), Nat.mul_dvd_mul_iff_left (by decide)]
    exact (adjacent t n).mp h
  · rintro (h | h)
    · rw [show 16*2^n = (4*2^n)*4 by omega]
      exact Nat.mul_dvd_mul h (Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_right 4 _) h) (Nat.dvd_refl 4))
    · rw [show 16*2^n = 4*(4*2^n) by omega]
      exact Nat.mul_dvd_mul ((Nat.dvd_add_iff_left (Nat.dvd_refl 4)).mpr
        (Nat.dvd_trans (Nat.dvd_mul_right 4 _) h)) h

theorem roots (k : Nat) : Answer k ↔ k % A = 1 ∨ k % A = A-3 := by
  rw [square]
  cases k with
  | zero => decide
  | succ z =>
    have e : (z+1+1)*(z+1+1) = z*(z+4)+4 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [e, show (z*(z+4)+4) % W = 4 ↔ W ∣ z*(z+4) by unfold W; omega,
      show W = 16*2^60 by decide, factors, show 4*2^60 = A by decide]
    unfold A; omega

def choices : List Nat := [1, A-3, A+1, B-3, B+1, 3*A-3, 3*A+1, W-3]

theorem eight : choices.Nodup ∧ choices.length = 8 ∧ ∀ k ∈ choices, k < W := by decide

theorem listed {k : Nat} (word : k < W) : Answer k ↔ k ∈ choices := by
  rw [roots]
  simp [choices, A, B, W] at *
  omega

theorem commission {k : Nat} (word : k < W) : Doubles k ↔ k = 1 := by
  constructor
  · intro ok
    have h := ok 1 (by decide)
    rw [scale, Nat.mul_one] at h
    unfold W at *; omega
  · rintro rfl x hx
    rw [scale, Nat.mod_eq_of_lt (by unfold B at hx; unfold W; omega)]

/-- Ask only whether the argument of the second call is in range. -/
def responses (k : Nat) : Bool × Bool × Bool :=
  (decide (step k 1 < B), decide (step k 2 < B), decide (step k 3 < B))

/-- All eight answer patterns occur, each for just one coefficient. -/
theorem identify : (∀ a b c : Bool, ∃ k ∈ choices, responses k = (a,b,c)) ∧
    ∀ k ∈ choices, ∀ j ∈ choices, responses k = responses j → k = j := by decide

theorem three {k : Nat} (word : k < W) (ok : Answer k) :
    (step k 1 < B ∧ step k 2 < B ∧ step k 3 < B) ↔ k = 1 := by
  constructor
  · intro hits
    apply identify.2 k ((listed word).mp ok) 1 (by decide)
    rw [show responses 1 = (true,true,true) by decide]
    simp [responses, hits]
  · rintro rfl; decide

theorem distinguish {k : Nat} (word : k < W) : Answer k ∧ Fits k ↔ Doubles k := by
  constructor
  · rintro ⟨ok, small⟩
    exact (commission word).mpr ((three word ok).mp
      ⟨small 1 (by decide), small 2 (by decide), small 3 (by decide)⟩)
  · intro doubles
    have one := (commission word).mp doubles
    subst k
    refine ⟨(square _).mpr (by decide), ?_⟩
    intro x hx
    have low : x < B := by unfold A at hx; unfold B; omega
    rw [doubles _ low]; unfold A at hx; unfold B; omega

/-! No two range questions can even single out the genuine doubler.
Adding B to the coefficient preserves even probes and flips odd ones. -/
private theorem highBit (k x : Nat) : step (k+B) x = (step k x + B*(x%2)) % W := by
  rw [scale, scale, Nat.add_right_comm k B 1, Nat.add_mul, Nat.add_mod,
    show B*x % W = B*(x%2) from Nat.mul_mod_mul_left B x 2]

private theorem smallHalf (x : Nat) (hx : x < A) : step 1 x < B := by
  have h : x < B := by unfold A at hx; unfold B; omega
  rw [(commission (k := 1) (by decide)).mpr rfl x h]
  unfold A at hx; unfold B; omega

private theorem window {v : Nat} (q : Nat) (lo : W*q ≤ v) (hi : v < W*q+B) : v % W < B := by
  have h := Nat.mod_eq_iff.mpr (Or.inr ⟨show v-W*q < W by unfold W B at *; omega,
    ⟨q, (Nat.add_sub_of_le lo).symm⟩⟩)
  omega

/-- An even probe is either zero or two modulo four. These two choices
of the coefficient put the product in the lower half respectively. -/
private theorem evenHalf (x : Nat) (hx : x < A) (he : x%2 = 0) :
    step (A+1) x < B ∨ step (A-3) x < B := by
  rw [scale, scale]
  by_cases r : x%4 = 0
  · left; apply window (x/4) <;> simp only [W, B, A] at * <;> omega
  · right; apply window (x/4) <;> simp only [W, B, A] at * <;> omega

private theorem oddHalf (x : Nat) (hx : x < A) (ho : x%2 = 1) :
    step (B-3) x < B := by
  rw [scale]
  apply window (x/2) <;> simp only [W, B, A] at * <;> omega

private theorem evenSame (k : Nat) {x : Nat} (he : x%2 = 0) : step (k+B) x = step k x := by
  rw [highBit, he, Nat.mul_zero, Nat.add_zero]
  exact Nat.mod_mod _ _

private theorem opposite (k : Nat) {x : Nat} (ho : x%2 = 1) : step (k+B) x < B ↔ B ≤ step k x := by
  have h : step k x < W := Nat.mod_lt _ (by decide : 0 < W)
  rw [highBit, ho, Nat.mul_one]; unfold B W at *; omega

private def Miss (x y : Nat) : Prop := ∃ k ∈ choices, k ≠ 1 ∧ step k x < B ∧ step k y < B

/-- Meet the even probe first. Then adjust the high bit for the odd one. -/
private theorem mixed (x y : Nat) (hx : x < A) (he : x%2 = 0) (ho : y%2 = 1) : Miss x y := by
  obtain ⟨k, member, small⟩ : ∃ k ∈ [A+1, A-3], step k x < B := by
    rcases evenHalf x hx he with ok | ok
    · exact ⟨A+1, by decide, ok⟩
    · exact ⟨A-3, by decide, ok⟩
  have both : ∀ t ∈ [A+1,A-3], t ∈ choices ∧ t ≠ 1 ∧ t+B ∈ choices ∧ t+B ≠ 1 := by decide
  obtain ⟨a, b, c, d⟩ := both k member
  by_cases low : step k y < B
  · exact ⟨k, a, b, small, low⟩
  · exact ⟨k+B, c, d, by rwa [evenSame k he], (opposite k ho).mpr (Nat.le_of_not_lt low)⟩

private theorem foil (x y : Nat) (hx : x < A) (hy : y < A) : Miss x y := by
  by_cases ex : x%2 = 0 <;> by_cases ey : y%2 = 0
  · exact ⟨1+B, by decide, by decide, by rw [evenSame 1 ex]; exact smallHalf x hx,
      by rw [evenSame 1 ey]; exact smallHalf y hy⟩
  · exact mixed x y hx ex (by omega)
  · obtain ⟨k, a, b, l, r⟩ := mixed y x hy ey (by omega)
    exact ⟨k, a, b, r, l⟩
  · exact ⟨B-3, by decide, by decide, oddHalf x hx (by omega), oddHalf y hy (by omega)⟩

/-- Even on the path where both replies are yes, there is another
possibility. This covers an adaptive choice of the second argument. -/
theorem two (x y : Nat) (hx : x < A) (hy : y < A) :
    ∃ k < W, k ≠ 1 ∧ Answer k ∧ step k x < B ∧ step k y < B := by
  obtain ⟨k, m, ne, h⟩ := foil x y hx hy
  have word := eight.2.2 k m
  exact ⟨k, word, ne, (listed word).mpr m, h⟩

/-! A stateless supplier can permit more than one answer. On each call
it can give any permitted answer, independently of the other call. -/
abbrev Relation := Nat → Nat → Prop

def graph (f : Nat → Nat) : Relation := fun x y => x < B ∧ y = f x
def double : Relation := graph (2 * ·)
def Within (R T : Relation) : Prop := ∀ x y, R x y → T x y

/-- The first call must put the next argument in range. The second must
give the promised final answer. Totality is required separately. -/
def Pair (R T : Relation) : Prop :=
  ∀ x, x < A → ∀ y, R x y → y < B ∧ ∀ z, T y z → z = 4*x

structure Sufficient (R : Relation) : Prop where
  total : ∀ x, x < B → ∃ y, R x y
  bounds : ∀ x y, R x y → x < B ∧ y < W
  twice : Pair R R

theorem function_iff (f : Nat → Nat) : Sufficient (graph f) ↔
    (∀ x, x < B → f x < W) ∧ ∀ x, x < A → f x < B ∧ f (f x) = 4*x := by
  constructor
  · intro ok
    refine ⟨fun x h => (ok.bounds x _ ⟨h, rfl⟩).2, ?_⟩
    intro x h
    have h' : x < B := by simp only [A, B] at *; omega
    obtain ⟨small, correct⟩ := ok.twice x h _ ⟨h', rfl⟩
    exact ⟨small, correct _ ⟨small, rfl⟩⟩
  · rintro ⟨sizes, good⟩
    refine ⟨fun x h => ⟨f x, h, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨hx, rfl⟩; exact ⟨hx, sizes x hx⟩
    · rintro x hx y ⟨_, rfl⟩
      refine ⟨(good x hx).1, ?_⟩
      rintro z ⟨_, rfl⟩; exact (good x hx).2

theorem table {k : Nat} (word : k < W) : Sufficient (graph (step k)) ↔ k = 1 := by
  rw [function_iff, ← commission word, ← distinguish word]
  exact ⟨fun h => ⟨fun x hx => (h.2 x hx).2, fun x hx => (h.2 x hx).1⟩,
    fun h => ⟨fun _ _ => Nat.mod_lt _ (by decide : 0 < W), fun x hx => ⟨h.2 x hx, h.1 x hx⟩⟩⟩

/-- Require doubling on the first inputs and on the even inputs. -/
def Wide (x y : Nat) : Prop := x < B ∧ y < W ∧ ((x < A ∨ x%2 = 0) → y = 2*x)

theorem includes : Within double Wide := by
  rintro x y ⟨h, rfl⟩
  exact ⟨h, by change 2*x < W; unfold B at h; unfold W; omega, fun _ => rfl⟩

theorem independent {R T : Relation} (one : Within R Wide) (two : Within T Wide) : Pair R T := by
  intro x hx y hy
  have eq := (one x y hy).2.2 (Or.inl hx)
  refine ⟨by unfold A at hx; unfold B; omega, ?_⟩
  intro z hz
  rw [(two y z hz).2.2 (Or.inr (by omega))]; omega

/-- Against this reference, testing either position separately suffices.
In the second position doubling determines its input from the answer. -/
theorem positions {R : Relation} (bounds : ∀ x y, R x y → x < B ∧ y < W) :
    Pair R double ∧ Pair double R ↔ Within R Wide := by
  constructor
  · rintro ⟨left, right⟩ x y h
    obtain ⟨hx, hy⟩ := bounds x y h
    refine ⟨hx, hy, ?_⟩
    rintro (first | second)
    · obtain ⟨small, result⟩ := left x first y h
      have := result (2*y) ⟨small, rfl⟩
      omega
    · have half : x/2 < A := by unfold B at hx; unfold A; omega
      have first : double (x/2) x := ⟨by omega, by change x = 2*(x/2); omega⟩
      have := (right _ half x first).2 y h
      omega
  · exact fun sub => ⟨independent sub includes, independent includes sub⟩

/-- The most permissive sufficient relation that admits every double. -/
theorem greatest {R : Relation} (has : Within double R) : Sufficient R ↔ Within R Wide := by
  constructor
  · intro ok
    apply (positions ok.bounds).mp
    constructor
    · intro x hx y h
      obtain ⟨small, result⟩ := ok.twice x hx y h
      exact ⟨small, fun z hz => result z (has y z hz)⟩
    · exact fun x hx y h => ok.twice x hx y (has x y h)
  · intro sub
    exact ⟨fun x h => ⟨2*x, has x _ ⟨h, rfl⟩⟩,
      fun x y h => ⟨(sub x y h).1, (sub x y h).2.1⟩, independent sub sub⟩

theorem sufficient : Sufficient Wide := (greatest includes).mpr fun _ _ h => h

theorem remaining (n : Nat) :
    (A ≤ n ∧ n < B ∧ n%2 = 1) ↔ ∃ i < 2^61, n = A+2*i+1 := by
  unfold A B
  constructor
  · intro h; exact ⟨(n-2^62)/2, by omega, by omega⟩
  · rintro ⟨i, h, rfl⟩; omega

def change (n x : Nat) : Nat := if x = n then 0 else 2*x

/-- At any remaining argument, a separate caller can observe a change
that no pair of calls under Wide can detect. -/
theorem missed {n : Nat} (large : A ≤ n) (small : n < B) (oddArg : n%2 = 1) :
    Within (graph (change n)) Wide ∧ graph (change n) n 0 ∧ ¬double n 0 := by
  constructor
  · rintro x y ⟨hx, rfl⟩
    refine ⟨hx, ?_, ?_⟩
    · simp only [change, B, W] at *; split <;> omega
    · intro needed; unfold change; split <;> omega
  · refine ⟨⟨small, by simp [change]⟩, ?_⟩
    unfold A at large; simp [double, graph]; omega

def differs (f : Nat → Nat) (x : Nat) := x < B ∧ f x ≠ 2*x

/-- Suppose using f twice works but replacing the first call fails at
positive x. Then x, f(x) and 2x are distinct points of disagreement. -/
theorem at_least_three {x : Nat} {f : Nat → Nat} (ok : Sufficient (graph f))
    (pos : 0 < x) (h : x < A) (wrong : f (2*x) ≠ 4*x) :
    [x, f x, 2*x].Nodup ∧ ∀ n ∈ [x, f x, 2*x], differs f n := by
  obtain ⟨lo, eq⟩ := ((function_iff f).mp ok).2 x h
  have ne : f x ≠ 2*x := fun same => wrong (by rwa [← same])
  have other : x ≠ f x := by
    intro same
    rw [← same] at eq
    omega
  constructor
  · have distinct : x ≠ 2*x := by omega
    simp [List.nodup_cons, ne, other, distinct]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, differs, A, B] at *
    rintro n (rfl | rfl | rfl) <;> omega

/-- Send A-1 to an odd argument above the first domain. Supply its
answer there. No call in this composition needs the old route via B-2. -/
def detour (x : Nat) : Nat :=
  if x = A-1 then A+1 else if x = A+1 then 4*(A-1) else if x = B-2 then 0 else 2*x

theorem example_ok : Sufficient (graph detour) := by
  rw [function_iff]
  constructor
  · intro x hx; simp only [B, W, detour, A] at *; repeat' first | split | omega
  · intro x hx
    by_cases rare : x = A-1
    · subst x; decide
    have normal : detour x = 2*x := by simp only [A, B, detour] at *; repeat' first | split | omega
    rw [normal]
    simp only [A, B, detour] at *; repeat' first | split | omega

theorem both_fail : detour 0 = 0 ∧ detour (2*(A-1)) ≠ 4*(A-1) ∧
    2*detour (A-1) ≠ 4*(A-1) ∧ [A-1,A+1,B-2].Nodup ∧
    ∀ n, differs detour n ↔ n ∈ [A-1,A+1,B-2] := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro n
  simp [differs, detour, A, B]
  repeat' first | split | omega

/-- No sufficient relation can contain both double and the detour. -/
theorem no_greatest : ¬ ∃ R, Sufficient R ∧ ∀ T, Sufficient T → Within T R := by
  rintro ⟨R, ok, top⟩
  have usual : Sufficient double := (greatest (fun _ _ h => h)).mpr includes
  have allowed := (greatest (top double usual)).mp ok
  have mem := top _ example_ok (A-1) (detour (A-1)) ⟨by decide, rfl⟩
  have eq := (allowed _ _ mem).2.2 (.inl (by decide))
  exact (by decide : detour (A-1) ≠ 2*(A-1)) eq

end TwoCalls

#print axioms TwoCalls.scale
#print axioms TwoCalls.twice
#print axioms TwoCalls.square
#print axioms TwoCalls.roots
#print axioms TwoCalls.eight
#print axioms TwoCalls.listed
#print axioms TwoCalls.commission
#print axioms TwoCalls.identify
#print axioms TwoCalls.three
#print axioms TwoCalls.distinguish
#print axioms TwoCalls.two
#print axioms TwoCalls.function_iff
#print axioms TwoCalls.table
#print axioms TwoCalls.includes
#print axioms TwoCalls.independent
#print axioms TwoCalls.positions
#print axioms TwoCalls.greatest
#print axioms TwoCalls.sufficient
#print axioms TwoCalls.remaining
#print axioms TwoCalls.missed
#print axioms TwoCalls.at_least_three
#print axioms TwoCalls.example_ok
#print axioms TwoCalls.both_fail
#print axioms TwoCalls.no_greatest
