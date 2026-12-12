import Continuation

/-! The agreement is a grammar of complete byte strings and a Boolean
query. Each nonempty case takes one row of Unicode 17.0 Table 3-7,
then another complete string. All byte ranges include both endpoints. -/
namespace Utf8
open Continuation

abbrev Octet := Fin 256

def band (lo hi : Nat) (a : Octet) : Prop := lo ≤ a.val ∧ a.val ≤ hi
def tail (a : Octet) : Prop := band 0x80 0xBF a

inductive Text : List Octet → Prop where
  | empty : Text []
  | ascii {a xs} : band 0x00 0x7F a → Text xs → Text (a :: xs)
  | two {a b xs} : band 0xC2 0xDF a → tail b → Text xs → Text (a :: b :: xs)
  | e0 {a b c xs} : a.val = 0xE0 → band 0xA0 0xBF b → tail c → Text xs → Text (a :: b :: c :: xs)
  | e1 {a b c xs} : band 0xE1 0xEC a → tail b → tail c → Text xs → Text (a :: b :: c :: xs)
  | ed {a b c xs} : a.val = 0xED → band 0x80 0x9F b → tail c → Text xs → Text (a :: b :: c :: xs)
  | ee {a b c xs} : band 0xEE 0xEF a → tail b → tail c → Text xs → Text (a :: b :: c :: xs)
  | f0 {a b c d xs} : a.val = 0xF0 → band 0x90 0xBF b → tail c → tail d → Text xs →
      Text (a :: b :: c :: d :: xs)
  | f1 {a b c d xs} : band 0xF1 0xF3 a → tail b → tail c → tail d → Text xs →
      Text (a :: b :: c :: d :: xs)
  | f4 {a b c d xs} : a.val = 0xF4 → band 0x80 0x8F b → tail c → tail d → Text xs →
      Text (a :: b :: c :: d :: xs)

def Agreement (answer : List Octet → Bool) : Prop := ∀ xs, answer xs = true ↔ Text xs

variable {f g : List Octet → Bool}

theorem same_answers (a : Agreement f) (b : Agreement g) : f = g := by
  funext xs
  exact Bool.eq_iff_iff.mpr ((a xs).trans (b xs).symm)

/-- Both E0 and ED need two more bytes, but not the same ones. -/
theorem separate (ok : Agreement f) :
    f [0xE0] = f [0xED] ∧ ¬ Same f [0xE0] [0xED] := by
  have lone (a : Octet) (high : 0x80 ≤ a.val) : f [a] = false := by
    apply Bool.eq_false_iff.mpr
    intro holds
    cases (ok [a]).mp holds with
    | ascii h _ => unfold band at h; omega
  refine ⟨by rw [lone 0xE0 (by decide), lone 0xED (by decide)], ?_⟩
  intro same
  have yes : f [0xE0, 0xA0, 0x80] = true :=
    (ok _).mpr (.e0 rfl (by unfold band; decide) (by unfold tail band; decide) .empty)
  have eq := same [0xA0, 0x80]
  have impossible := (ok [0xED, 0xA0, 0x80]).mp (eq.symm.trans yes)
  cases impossible <;> simp [band, tail] at * <;> omega

theorem no_answer (ok : Agreement f) : ¬ Sufficient f f :=
  fun h => (separate ok).2 (h _ _ (separate ok).1)

end Utf8

#print axioms Utf8.same_answers
#print axioms Utf8.separate
#print axioms Utf8.no_answer
