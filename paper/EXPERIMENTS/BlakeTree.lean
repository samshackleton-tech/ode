import Theorems

/-! Earlier chunks need only chaining values. The last one may still be
the root, so the final fold builds a Node, not a chaining value. -/
namespace BlakeTree
open Blake3

abbrev CV := Vector Word 8

variable {key : CV} {mode : Word} {xs ys zs : Array Node} {i j h n : Nat} {stack : List CV}

/-- Moving the same contiguous run of leaves does not change its subtree. -/
private theorem window (key : CV) (mode : Word) (pos : 0 < n)
    (same : ∀ k, k < n → xs[i+k]! = ys[j+k]!) :
    tree.go key mode xs i n = tree.go key mode ys j n := by
  induction n using Nat.strongRecOn generalizing i j with
  | ind n ih =>
    rw [tree.go.eq_def, tree.go.eq_def]
    by_cases one : n ≤ 1
    · simpa only [dite_eq_left one, Nat.add_zero] using same 0 pos
    simp only [dite_eq_right one]
    have big : 2 ≤ n := by omega
    have left := leftCount_lt n big
    obtain ⟨a, b⟩ := split_nonempty n big
    rw [ih _ left (i := i) (j := j) a (fun k hk => same k (by omega))]
    have right : n - leftCount n < n := by omega
    rw [ih _ right (i := i + leftCount n) (j := j + leftCount n) b]
    intro k hk
    rw [Nat.add_assoc, Nat.add_assoc]
    exact same _ (by omega)

theorem single (key : CV) (mode : Word) (last : Node) : tree key mode #[last] = last := by
  unfold tree
  rw [tree.go.eq_def]
  simp

/-- Here the full first group is the left child in the specified tree.
We use no associative law for parent compression. -/
theorem join (key : CV) (mode : Word) (full : xs.size = 2^h)
    (pos : 0 < ys.size) (fits : ys.size ≤ xs.size) :
    tree key mode (xs ++ ys) = parentNode key mode (tree key mode xs).cv (tree key mode ys).cv := by
  have big : 2 ≤ (xs ++ ys).size := by rw [Array.size_append]; omega
  have k : leftCount (xs ++ ys).size = xs.size := by
    have split := split_unique _ h big (by rw [Array.size_append]; omega) (by rw [Array.size_append]; omega)
    exact split.symm.trans full.symm
  have left : tree.go key mode (xs ++ ys) 0 xs.size = tree key mode xs := by
    apply window _ _ (by omega)
    intro i hi
    rw [Nat.zero_add, getElem!_pos (xs ++ ys) _ (by rw [Array.size_append]; omega),
      getElem!_pos xs i hi, Array.getElem_append_left hi]
  have right : tree.go key mode (xs ++ ys) xs.size ys.size = tree key mode ys := by
    apply window _ _ pos
    intro i hi
    rw [Nat.zero_add, getElem!_pos (xs ++ ys) _ (by rw [Array.size_append]; omega),
      getElem!_pos ys i hi, Array.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  change tree.go key mode (xs ++ ys) 0 _ = _
  rw [tree.go.eq_def, dite_eq_right (by omega), k]
  simp only [Nat.zero_add, left, Array.size_append, Nat.add_sub_cancel_left, right]

/-- Add one full subtree to the right. A set low bit means the top
entry has the same width: combine them and carry to the next bit. -/
def carry (key : CV) (mode : Word) : Nat → List CV → CV → List CV
  | _, [], v => [v]
  | n, left :: rest, v =>
    if n % 2 = 0 then v :: left :: rest
    else carry key mode (n/2) rest (parentNode key mode left v).cv

/-- During a query the newest entry combines with the last chunk first. -/
def finish (key : CV) (mode : Word) (stack : List CV) (last : Node) : Node :=
  stack.foldl (fun node left => parentNode key mode left node.cv) last

/-- The stack represents n units of width 2^h. Every set bit contributes
one entry. The proof remembers the leaves; the stack has only chaining values. -/
inductive Stores (key : CV) (mode : Word) : Nat → Nat → Array Node → List CV → Prop where
  | empty (h : Nat) : Stores key mode h 0 #[] []
  | even {h n : Nat} {xs : Array Node} {stack : List CV} :
      Stores key mode (h+1) n xs stack → Stores key mode h (2*n) xs stack
  | odd {h n : Nat} {xs ys : Array Node} {stack : List CV} :
      Stores key mode (h+1) n xs stack → ys.size = 2^h →
      Stores key mode h (2*n+1) (xs ++ ys) ((tree key mode ys).cv :: stack)

theorem Stores.size (ok : Stores key mode h n xs stack) : xs.size = n * 2^h := by
  induction ok with
  | empty => simp
  | even _ ih => rw [ih, Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]
  | odd _ width ih =>
    rw [Array.size_append, width, ih, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]

private theorem atEven (key : CV) (mode : Word) (n : Nat) (stack : List CV) (v : CV) :
    carry key mode (2*n) stack v = v :: stack := by
  cases stack <;> simp [carry]

/-- The carry loop preserves the meaning of the stack. -/
theorem Stores.add (ok : Stores key mode h n xs stack) (size : zs.size = 2^h) :
    Stores key mode h (n+1) (xs ++ zs) (carry key mode n stack (tree key mode zs).cv) := by
  induction ok generalizing zs with
  | empty h =>
    simpa [carry] using (Stores.odd (key := key) (mode := mode) (.empty (h+1)) size)
  | even rest ih =>
    simpa only [atEven] using Stores.odd rest size
  | @odd h n xs ys stack rest width ih =>
    have odd : (2*n+1) % 2 ≠ 0 := by omega
    have more : (ys ++ zs).size = 2^(h+1) := by rw [Array.size_append, Nat.pow_succ]; omega
    have eq := join key mode width (show 0 < zs.size by rw [size]; exact Nat.two_pow_pos _) (by omega)
    rw [carry, ite_eq_right odd, show (2*n+1)/2 = n by omega, ← eq,
      Array.append_assoc, show 2*n+1+1 = 2*(n+1) by omega]
    exact Stores.even (ih more)

theorem Stores.push (ok : Stores key mode 0 n xs stack) (chunk : Node) :
    Stores key mode 0 (n+1) (xs.push chunk) (carry key mode n stack chunk.cv) := by
  have extended := ok.add (zs := #[chunk]) (by simp)
  rwa [single, ← Array.push_eq_append] at extended

private theorem fold (ok : Stores key mode h n xs stack) (pos : 0 < zs.size) (fits : zs.size ≤ 2^h) :
    finish key mode stack (tree key mode zs) = tree key mode (xs ++ zs) := by
  induction ok generalizing zs with
  | empty => simp [finish]
  | even rest ih =>
    apply ih pos
    rw [Nat.pow_succ]; omega
  | @odd h n xs ys stack rest width ih =>
    have grow := join key mode width pos (by omega : zs.size ≤ ys.size)
    have bound : (ys ++ zs).size ≤ 2^(h+1) := by rw [Array.size_append, Nat.pow_succ]; omega
    rw [Array.append_assoc, ← ih (by rw [Array.size_append]; omega) bound, grow]
    simp only [finish, List.foldl_cons]

/-- Obtain exactly the one-shot root, including its compression inputs. -/
theorem Stores.root (ok : Stores key mode 0 n xs stack) (last : Node) :
    finish key mode stack last = tree key mode (xs.push last) := by
  have actual := fold ok (zs := #[last]) (by simp) (by simp)
  rwa [single, ← Array.push_eq_append] at actual

/-- The least count with k entries has its low k bits all set. -/
theorem Stores.room (ok : Stores key mode h n xs stack) : 2^stack.length ≤ n + 1 := by
  induction ok with
  | empty => simp
  | even _ ih => omega
  | odd _ _ ih => rw [List.length_cons, Nat.pow_succ]; omega

theorem Stores.allOnes (ok : Stores key mode h n xs stack) {k : Nat} (full : n+1 = 2^k) :
    stack.length = k := by
  induction ok generalizing k with
  | empty =>
    have := Nat.lt_two_pow_self (n := k)
    simp only [List.length_nil]; omega
  | even _ ih =>
    cases k with
    | zero => apply ih; simp at full ⊢; omega
    | succ k => rw [Nat.pow_succ] at full; omega
  | odd _ _ ih =>
    cases k with
    | zero => simp at full
    | succ k =>
      rw [Nat.pow_succ] at full
      rw [List.length_cons, ih (k := k) (by omega)]

theorem Stores.bound (ok : Stores key mode h n xs stack) (small : n < 2^54) :
    stack.length ≤ 54 ∧ (stack.length = 54 ↔ n = 2^54 - 1) := by
  have room := ok.room
  constructor
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2^stack.length ≤ 2^54 by omega)
  constructor
  · intro full; rw [full] at room; omega
  · intro full; exact ok.allOnes (by omega)

end BlakeTree

#print axioms BlakeTree.single
#print axioms BlakeTree.join
#print axioms BlakeTree.Stores.size
#print axioms BlakeTree.Stores.add
#print axioms BlakeTree.Stores.push
#print axioms BlakeTree.Stores.root
#print axioms BlakeTree.Stores.room
#print axioms BlakeTree.Stores.allOnes
#print axioms BlakeTree.Stores.bound
