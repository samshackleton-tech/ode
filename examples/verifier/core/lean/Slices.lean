import Definitions
/-!
# Parts of a list

What `fn_verify` and the others take out of the bytes that they read, and the lists that they make of numbers.
-/

namespace OdeVerify

theorem get_map (n : Nat) (f : Nat → Nat) {j : Nat} (h : j < n) : odeGet ((odeRange 0 n).map f) j = f j := by
  unfold odeGet odeRange
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)]; rfl
theorem length_map (n : Nat) (f : Nat → Nat) : ((odeRange 0 n).map f).length = n := by unfold odeRange; simp
theorem length_slice {l : List Nat} {i j : Nat} (h1 : i ≤ j) (h2 : j ≤ l.length) : (odeSlice l i j).length = j - i := by unfold odeSlice; rw [List.length_take, List.length_drop]; omega
theorem get_slice {l : List Nat} {i j k : Nat} (h : k < j - i) : odeGet (odeSlice l i j) k = odeGet l (i + k) := by
  unfold odeGet odeSlice
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h, List.getElem?_drop]
theorem of_slice {l : List Nat} {lo hi b : Nat} (h : b ∈ odeSlice l lo hi) : b ∈ l := List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem same_list {a b : List Nat} (n : a.length = b.length) (h : ∀ k, k < a.length → odeGet a k = odeGet b k) : a = b := by
  apply List.ext_getElem n
  intro k h1 h2
  have := h k h1
  unfold odeGet at this
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this
theorem copy_is {l : List Nat} {i : Nat} (h : i + 52 ≤ l.length) : fn_verify.copy52 l i = odeSlice l i (i + 52) := by
  have n : (fn_verify.copy52 l i).length = 52 := by unfold fn_verify.copy52; exact length_map _ _
  refine same_list (by rw [n, length_slice (by omega) h]; omega) fun k hk => ?_
  rw [n] at hk
  rw [get_slice (by omega)]
  unfold fn_verify.copy52
  exact get_map _ _ hk

end OdeVerify
