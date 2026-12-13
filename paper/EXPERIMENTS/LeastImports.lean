import Joint

/-! Fix an environment and one successful proof. Restrict by name, never
by position: keep every entry for a name or none of them. -/
namespace LeastImports
open Ode FuturePieces

abbrev Mask := String → Bool
abbrev Test := Imports → Option String

def keep (xs : Imports) (k : Mask) := xs.filter fun p => k p.1

def required (test : Test) (xs : Imports) (name : String) : Bool :=
  (test (keep xs (fun n => n != name))).isSome

variable {xs : Imports} {a b c : Mask} {test : Test}

theorem lookup (xs : Imports) (k : Mask) (n : String) :
    (keep xs k).lookup n = if k n then xs.lookup n else none := by
  induction xs with
  | nil => simp [keep]
  | cons p rest ih =>
    by_cases eq : n = p.1
    · subst n
      cases h : k p.1 <;> simp [keep, List.lookup, h] at ih ⊢ <;> exact ih
    · have ne := beq_eq_false_iff_ne.mpr eq
      cases h : k p.1 <;> simp [keep, List.lookup, h, ne] at ih ⊢ <;> exact ih

theorem share (xs : Imports) (common : ∀ n, a n → b n → c n) :
    Joint.Shared (keep xs a) (keep xs b) (keep xs c) := by
  intro n u v
  rw [lookup, lookup, lookup]
  cases ha : a n <;> cases hb : b n <;> simp
  intro x y
  exact ⟨Option.some.inj (x.symm.trans y), common n ha hb, x⟩

def Closed (test : Test) (xs : Imports) :=
  ∀ a b c : Mask, (∀ n, a n → b n → c n) →
    test (keep xs a) = none → test (keep xs b) = none → test (keep xs c) = none

/-- Necessity uses extension: a successful restriction omitting n
could put back everything except n. Sufficiency uses intersection:
remove finitely many names, adding back one name in the induction. -/
theorem criterion (original : test xs = none) (rule : Closed test xs) (k : Mask) :
    test (keep xs k) = none ↔ ∀ n, required test xs n → k n := by
  constructor
  · intro success n must
    cases h : k n with
    | true => rfl
    | false =>
      have ok := rule k k (fun m => m != n) (by
        intro m yes _
        exact bne_iff_ne.mpr (fun e => by subst m; rw [h] at yes; contradiction)) success success
      simp [required, ok] at must
  intro retains
  suffices build : ∀ todo : List String, ∀ m : Mask, (∀ n, required test xs n → m n) →
      (∀ d ∈ xs, m d.1 = false → d.1 ∈ todo) → test (keep xs m) = none by
    exact build (xs.map Prod.fst) k retains (fun d hd _ => List.mem_map_of_mem hd)
  intro todo
  induction todo with
  | nil =>
    intro m _ empty
    have all : keep xs m = xs := by
      apply List.filter_eq_self.mpr
      intro d hd
      cases h : m d.1 with
      | true => rfl
      | false => cases empty d hd h
    rw [all]; exact original
  | cons n more ih =>
    intro m yes pending
    let plus := fun s => m s || s == n
    have restored : test (keep xs plus) = none := by
      apply ih
      · intro j h; simp [plus, yes j h]
      · intro d hd no
        simp [plus] at no
        exact (List.mem_cons.mp (pending d hd no.1)).resolve_left no.2
    cases hn : m n with
    | true =>
      refine rule plus plus m ?_ restored restored
      intro j h _
      simp [plus] at h
      rcases h with ok | rfl
      · exact ok
      · exact hn
    | false =>
      have erase : test (keep xs (fun j => j != n)) = none := by
        cases result : test (keep xs (fun j => j != n)) with
        | none => rfl
        | some _ =>
          have h := yes n (by simp [required, result])
          rw [hn] at h; contradiction
      refine rule plus _ m ?_ restored erase
      intro j h ne
      simp [plus, bne_iff_ne.mp ne] at h
      exact h

/-- The least mask exists and is unique even as a function on all names.
A name outside the original environment cannot be required. -/
theorem unique (original : test xs = none) (rule : Closed test xs) (m : Mask) :
    (test (keep xs m) = none ∧ ∀ k : Mask, test (keep xs k) = none → ∀ n, m n → k n) ↔
      m = required test xs := by
  have law := criterion original rule
  have minimal := (law (required test xs)).mpr (fun _ h => h)
  constructor
  · rintro ⟨pass,least⟩
    funext n
    exact Bool.eq_iff_iff.mpr ⟨least _ minimal n, (law m).mp pass n⟩
  · rintro rfl
    exact ⟨minimal, fun k => (law k).mp⟩

def single (ctx : Ctx) (tape : List Item) : Test :=
  fun ds => verdict {ctx with callees := ds} tape

theorem one (ctx : Ctx) (tape : List Item) : Closed (single ctx tape) xs :=
  fun _ _ _ common => Joint.function (share xs common) ctx tape

/-- An arbitrary larger list could cause a collision. A restriction
of a successful list cannot. -/
theorem many {ps : List Piece} {ds : List Def} {fs : List Fn}
    (ok : verdictFrom ps ds xs fs = none) : Closed (fun env => verdictFrom ps ds env fs) xs := by
  intro a b c common
  apply Joint.list (share xs common)
  intro f hf
  apply List.any_eq_false.mpr
  intro d hd
  exact List.any_eq_false.mp (Joint.fresh ok f hf) d (List.mem_filter.mp hd).1

end LeastImports

#print axioms LeastImports.lookup
#print axioms LeastImports.share
#print axioms LeastImports.criterion
#print axioms LeastImports.unique
#print axioms LeastImports.one
#print axioms LeastImports.many
