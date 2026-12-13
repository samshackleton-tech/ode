/-! When do local comparison proofs imply a global one? The view fixes
what may influence the observation. A case covers starts, not pairs of
starts. A start may belong to more than one case. -/
namespace TraceCover

variable {X I V T : Type}

structure Family (X I V : Type) where
  legal : X → Prop
  view : X → V
  part : I → X → Prop

def Family.inCase (f : Family X I V) (i : I) (x : X) := f.legal x ∧ f.part i x

/-- An observation can be any result of a run. Requiring a run at each
legal start matters when two comparison proofs share a start. -/
structure Law (f : Family X I V) (domain ok : X → Prop) (obs : X → T → Prop) : Prop where
  each : ∀ x, domain x → ok x ∧ ∃ t, obs x t
  equal : ∀ x y, domain x → domain y → f.view x = f.view y →
    ∀ a b, obs x a → obs y b → a = b

/-- Positive length: to connect even x to itself a case must cover x. -/
inductive Chain (f : Family X I V) : X → X → Prop where
  | pair {i x y} : f.inCase i x → f.inCase i y → f.view x = f.view y → Chain f x y
  | join {x y z} : Chain f x y → Chain f y z → Chain f x z

def Connected (f : Family X I V) :=
  ∀ x y, f.legal x → f.legal y → f.view x = f.view y → Chain f x y

variable {f : Family X I V} {x y : X}

theorem Chain.start (c : Chain f x y) : ∃ i, f.inCase i x := by
  induction c with
  | pair a _ _ => exact ⟨_, a⟩
  | join _ _ ih _ => exact ih

theorem Chain.flip (c : Chain f x y) : Chain f y x := by
  induction c with
  | pair a b e => exact .pair b a e.symm
  | join _ _ i j => exact .join j i

theorem Chain.view (c : Chain f x y) : f.view x = f.view y := by
  induction c with
  | pair _ _ e => exact e
  | join _ _ i j => exact i.trans j

theorem Connected.covers (c : Connected f) (hx : f.legal x) : ∃ i, f.inCase i x :=
  (c x x hx hx rfl).start

theorem combine {ok : X → Prop} {obs : X → T → Prop} (c : Connected f)
    (casesOk : ∀ i, Law f (f.inCase i) ok obs) : Law f f.legal ok obs := by
  constructor
  · intro x hx
    obtain ⟨i, yes⟩ := c.covers hx
    exact (casesOk i).each x yes
  intro x y hx hy same
  have path := c x y hx hy same
  clear hx hy same
  induction path with
  | @pair i x y left right eq => exact (casesOk i).equal x y left right eq
  | @join x y z _ right one two =>
    intro a b ha hb
    obtain ⟨i, yes⟩ := right.start
    obtain ⟨t, ht⟩ := ((casesOk i).each y yes).2
    exact (one a t ha ht).trans (two t b ht hb)

/-- It suffices to ask whether the inference works for Boolean observations.
If there is a gap, a predicate or a single bit can witness it. -/
theorem criterion (f : Family X I V) : Connected f ↔
    ∀ (ok : X → Prop) (obs : X → Bool → Prop),
      (∀ i, Law f (f.inCase i) ok obs) → Law f f.legal ok obs := by
  refine ⟨fun c _ _ localProof => combine c localProof, ?_⟩
  intro all
  have cover : ∀ x, f.legal x → ∃ i, f.inCase i x := by
    have g := all (fun x => ∃ i, f.inCase i x) (fun _ b => b = false) (by
      intro i
      exact ⟨fun _ h => ⟨⟨i, h⟩, false, rfl⟩, fun _ _ _ _ _ _ _ a b => a.trans b.symm⟩)
    exact fun x h => (g.each x h).1
  intro x y hx hy same
  classical
  let bit (z : X) := decide (Chain f x z)
  have localBit (i : I) : Law f (f.inCase i) (fun _ => True) (fun z b => b = bit z) := by
    refine ⟨fun z _ => ⟨trivial, bit z, rfl⟩, ?_⟩
    rintro a b ha hb fixed _ _ rfl rfl
    have edge : Chain f a b := .pair ha hb fixed
    have eq : Chain f x a ↔ Chain f x b :=
      ⟨fun path => .join path edge, fun path => .join path edge.flip⟩
    simp only [bit, eq]
  obtain ⟨_, first⟩ := cover x hx
  have reaches : Chain f x x := .pair first first rfl
  have e := (all _ _ localBit).equal x y hx hy same _ _ rfl rfl
  exact of_decide_eq_true (e.symm.trans (decide_eq_true reaches))

private theorem two (i j : Bool) : j = i ∨ j = !i := by cases i <;> cases j <;> decide

section
variable {g : Family X Bool V} {i : Bool}

theorem Chain.cross (c : Chain g x y) (hx : g.inCase i x) (hy : g.inCase (!i) y) :
    ∃ z, g.inCase i z ∧ g.inCase (!i) z ∧ g.view x = g.view z := by
  induction c with
  | @pair j x y left right same =>
    rcases two i j with e | e
    · subst j; exact ⟨y, right, hy, same⟩
    · subst j; exact ⟨x, hx, left, rfl⟩
  | @join x y z first second a b =>
    obtain ⟨j, mid⟩ := second.start
    rcases two i j with e | e
    · subst j
      obtain ⟨u, here, there, same⟩ := b mid hy
      exact ⟨u, here, there, first.view.trans same⟩
    · subst j; exact a hx mid

/-- With two cases, the cases have to meet wherever the contract demands
a comparison between them. Meeting for some other view does not help. -/
theorem bridge (g : Family X Bool V) : Connected g ↔
    (∀ x, g.legal x → ∃ i, g.inCase i x) ∧
    ∀ i x y, g.inCase i x → g.inCase (!i) y → g.view x = g.view y →
      ∃ z, g.inCase i z ∧ g.inCase (!i) z ∧ g.view x = g.view z := by
  constructor
  · intro c
    exact ⟨fun _ hx => c.covers hx, fun i x y hx hy e => (c x y hx.1 hy.1 e).cross hx hy⟩
  rintro ⟨cover, meet⟩ x y hx hy eq
  obtain ⟨i, left⟩ := cover x hx
  obtain ⟨j, right⟩ := cover y hy
  rcases two i j with e | e
  · subst j; exact .pair left right eq
  · subst j
    obtain ⟨z, l, r, middle⟩ := meet i x y left right eq
    exact .join (.pair left l middle) (.pair r right (middle.symm.trans eq))

end

/-- If a middle start has no run, connectivity alone cannot lift local
trace equalities. The two endpoints have different observations but
there is no observation to compare with either one at the common start. -/
theorem emptyMiddle :
    ∃ (g : Family Nat Bool Unit) (obs : Nat → Bool → Prop), Connected g ∧
      (∀ i x y, g.inCase i x → g.inCase i y → g.view x = g.view y →
        ∀ a b, obs x a → obs y b → a = b) ∧
      (¬ ∃ t, obs 1 t) ∧ g.legal 0 ∧ g.legal 2 ∧ g.view 0 = g.view 2 ∧
      obs 0 false ∧ obs 2 true := by
  let g : Family Nat Bool Unit := ⟨(· ≤ 2), fun _ => (), fun i x => if i then 1 ≤ x else x ≤ 1⟩
  let obs (x : Nat) (b : Bool) := (x = 0 ∧ b = false) ∨ (x = 2 ∧ b = true)
  refine ⟨g, obs, (bridge g).mpr ?_, ?_, by simp [obs], by decide, by decide, rfl,
    Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · constructor
    · intro x hx
      by_cases low : x ≤ 1
      · exact ⟨false, hx, low⟩
      · exact ⟨true, hx, by change 1 ≤ x; omega⟩
    · intro i x y _ _ _
      exact ⟨1, by cases i <;> simp [Family.inCase, g], by cases i <;> simp [Family.inCase, g], rfl⟩
  · intro i x y hx hy _ a b h k
    cases i <;> simp [g, Family.inCase] at hx hy <;>
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | rfl | omega

end TraceCover

#print axioms TraceCover.combine
#print axioms TraceCover.criterion
#print axioms TraceCover.bridge
#print axioms TraceCover.emptyMiddle
