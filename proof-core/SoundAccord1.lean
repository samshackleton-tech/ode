import Accord1
/-!
# What is true of the meaning of Accord 1

`eval_mono`: a value that an expression has within some steps, it has within any more.
-/
namespace Accord

/-- What `a` says, `b` says too. -/
def Le {α : Type} (a b : Option α) : Prop := ∀ v, a = some v → b = some v

theorem Le.refl {α : Type} (a : Option α) : Le a a := fun _ h => h

theorem both_le {a a' b b' : Option Val} (ha : Le a a') (hb : Le b b') : Le (both a b) (both a' b') := by
  intro v h
  unfold both at h
  split at h
  · rw [ha _ rfl]; simpa [both] using h
  · rw [hb _ rfl]; cases h; unfold both; split <;> simp_all
  · rw [ha _ rfl, hb _ rfl]; simpa [both] using h
  · cases h

theorem either_le {a a' b b' : Option Val} (ha : Le a a') (hb : Le b b') : Le (either a b) (either a' b') := by
  intro v h
  unfold either at h
  split at h
  · rw [ha _ rfl]; simpa [either] using h
  · rw [hb _ rfl]; cases h; unfold either; split <;> simp_all
  · rw [ha _ rfl, hb _ rfl]; simpa [either] using h
  · cases h

theorem mapM_le {α β : Type} {f g : α → Option β} (h : ∀ x, Le (f x) (g x)) : ∀ l : List α, Le (l.mapM f) (l.mapM g)
  | [] => Le.refl _
  | x :: l => by
    intro v hv
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨y, hy, ys, hys, e⟩ := hv
    exact ⟨y, h x y hy, ys, mapM_le h l ys hys, e⟩

theorem through_le {f g : Val → Option Val} (h : ∀ x, Le (f x) (g x)) (w : Through) (l : List Val) :
    Le (w.apply (l.map f)) (w.apply (l.map g)) := by
  cases w
  case all =>
    simp only [Through.apply]
    induction l with
    | nil => exact Le.refl _
    | cons x l ih => simpa using both_le (h x) ih
  case any =>
    simp only [Through.apply]
    induction l with
    | nil => exact Le.refl _
    | cons x l ih => simpa using either_le (h x) ih
  case sum =>
    simp only [Through.apply]
    induction l with
    | nil => exact Le.refl _
    | cons x l ih =>
      intro v hv
      simp only [List.map_cons, List.foldr_cons] at hv ⊢
      split at hv
      · rename_i a b ha hb
        rw [h x _ ha, ih _ hb]; exact hv
      · cases hv
  case list =>
    simp only [Through.apply, List.mapM_map]
    intro v hv
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact Option.map_eq_some_iff.mpr ⟨vs, mapM_le (fun x => h x) l vs hvs, rfl⟩

theorem isTrue_iff {a : Option Val} : isTrue a = true ↔ a = some (.bool true) := by
  unfold isTrue; split <;> simp_all

/-- **More steps change no value.** -/
theorem eval_succ (defs : List Definition) : ∀ (n : Nat) (E : Env) (e : Expr), Le (eval defs n E e) (eval defs (n + 1) E e)
  | 0, _, _ => fun _ h => by simp [eval] at h
  | n + 1, E, e => by
    have ih := eval_succ defs n
    intro v h
    unfold eval at h ⊢
    cases e <;> dsimp only at h ⊢
    case num | truth | param | old | result | var | nil => exact h
    case here k =>
      split at h
      · rename_i x hx; exact ih _ _ _ h
      · cases h
    case not a | neg a | len a | part a _ | list a | record _ a =>
      first
        | exact ih _ _ _ h
        | (split at h
           · rename_i hx; rw [ih _ _ _ hx]; exact h
           · cases h)
    case op o a b =>
      cases o <;> dsimp only at h ⊢
      case and => exact both_le (ih E a) (ih E b) v h
      case or => exact either_le (ih E a) (ih E b) v h
      all_goals
        split at h
        · rename_i hx hy; rw [ih _ _ _ hx, ih _ _ _ hy]; exact h
        · cases h
    case ite c a b =>
      split at h
      · rename_i hc; rw [ih _ _ _ hc]; exact ih _ _ _ h
      · rename_i hc; rw [ih _ _ _ hc]; exact ih _ _ _ h
      · cases h
    case through w l body =>
      split at h
      · rename_i hl; rw [ih _ _ _ hl]; exact through_le (fun x => ih _ body) w _ v h
      · cases h
    case index a i | cons a i =>
      split at h
      · rename_i hx hy; rw [ih _ _ _ hx, ih _ _ _ hy]; exact h
      · cases h
    case use k args =>
      split at h
      · rename_i d vs hd hv
        rw [hd, ih _ _ _ hv]
        dsimp only
        split at h
        · rename_i ok
          have ok' : (d.params.length == vs.length && (d.params.zip vs).all (fun (k, v) => k.has v)
              && d.requires.all (fun r => isTrue (eval defs (n + 1) { params := vs, names := d.names } r))) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true, isTrue_iff] at ok ⊢
            exact ⟨ok.1, fun r hr => ih _ _ _ (ok.2 r hr)⟩
          rw [ite_eq_left ok']; exact ih _ _ _ h
        · cases h
      · cases h

theorem eval_mono {defs : List Definition} {n m : Nat} (le : n ≤ m) {E : Env} {e : Expr} {v : Val} (h : eval defs n E e = some v) :
    eval defs m E e = some v := by
  induction le with
  | refl => exact h
  | step _ ih => exact eval_succ defs _ E e v ih

/-- An expression has one value at most. -/
theorem Has.unique {defs : List Definition} {E : Env} {e : Expr} {v w : Val} (a : Has defs E e v) (b : Has defs E e w) : v = w := by
  obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
  have x := eval_mono (Nat.le_max_left n m) hn; have y := eval_mono (Nat.le_max_right n m) hm
  rw [x] at y; exact Option.some.inj y

end Accord
