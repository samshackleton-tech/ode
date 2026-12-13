import Std

/-! Two independent choices at an intermediate value. Start with total
reference functions. Each proposed relation includes the old function;
callers may get any of the answers it permits. No finiteness assumption. -/
namespace Partners
namespace Bits

def pack (x : Bool) := (x, false)
def other (x : Bool) := (x, true)
def take (m : Bool × Bool) := m.1
def flip (m : Bool × Bool) := if m.2 then !m.1 else m.1

theorem clash (x : Bool) :
    take (pack x) = x ∧ take (other x) = x ∧ flip (pack x) = x ∧ flip (other x) ≠ x := by
  cases x <;> decide

end Bits

universe u v w z
abbrev Rel (X : Type u) (Y : Type v) := X → Y → Prop
variable {X : Type u} {M : Type v} {Y : Type w} {K : Type z}

def graph (f : X → Y) : Rel X Y := fun x y => y = f x

def Within (A B : Rel X Y) := ∀ ⦃x y⦄, A x y → B x y

def reaches (L : Rel X M) (m : M) := ∃ x, L x m

def eligible (f : X → M) (g : M → Y) (m : M) := ∃ x, g m = g (f x)

/-- The answer must hold for every combination, not just for the old
pair or for each new operation paired with its old partner. -/
structure Good (f : X → M) (g : M → Y) (L : Rel X M) (R : Rel M Y) : Prop where
  first : ∀ x, L x (f x)
  second : ∀ m, R m (g m)
  result : ∀ ⦃x m y⦄, L x m → R m y → y = g (f x)

/-- S contains every old intermediate and only values whose image by g
is a reference answer. The extremes are low and high. -/
abbrev Boundary (f : X → M) (g : M → Y) :=
  { S : M → Prop // (∀ x, S (f x)) ∧ ∀ m, S m → eligible f g m }

def low (f : X → M) (g : M → Y) : Boundary f g :=
  ⟨reaches (graph f), fun x => ⟨x, rfl⟩, by rintro m ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩

def high (f : X → M) (g : M → Y) : Boundary f g :=
  ⟨eligible f g, fun x => ⟨x, rfl⟩, fun _ h => h⟩

variable {f : X → M} {g : M → Y} {L : Rel X M} {R : Rel M Y} {S T : Boundary f g}

/-- On input x send any value in S that yields the reference answer. -/
def left (S : Boundary f g) : Rel X M := fun x m => S.val m ∧ g m = g (f x)

/-- On S keep the original answer. Elsewhere permit anything. -/
def right (S : Boundary f g) : Rel M Y := fun m y => S.val m → y = g m

theorem reaches_left (m : M) : reaches (left S) m ↔ S.val m := by
  constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h
    obtain ⟨x, eq⟩ := S.property.2 m h
    exact ⟨x, h, eq⟩

theorem Good.value (ok : Good f g L R) {x m} (l : L x m) : g m = g (f x) :=
  ok.result l (ok.second m)

theorem Good.fixed (ok : Good f g L R) {m y} (used : reaches L m) (r : R m y) : y = g m := by
  obtain ⟨x, l⟩ := used
  exact (ok.result l r).trans (ok.value l).symm

/-- The values the proposed first operation can send give a boundary.
Every compatible pair is contained in the agreements for its boundary. -/
def Good.boundary (ok : Good f g L R) : Boundary f g :=
  ⟨reaches L, fun x => ⟨x, ok.first x⟩, by
    rintro m ⟨x, h⟩
    exact ⟨x, ok.value h⟩⟩

theorem Good.extend (ok : Good f g L R) :
    Within L (left ok.boundary) ∧ Within R (right ok.boundary) :=
  ⟨fun x _ h => ⟨⟨x, h⟩, ok.value h⟩, fun _ _ h used => ok.fixed used h⟩

theorem covers (h : ∀ m, S.val m → T.val m) : Good f g (left S) (right T) :=
  ⟨fun x => ⟨S.property.1 x, rfl⟩, fun _ _ => rfl,
   fun _ m _ l r => (r (h m l.1)).trans l.2⟩

theorem aligned (S : Boundary f g) : Good f g (left S) (right S) := covers (fun _ h => h)

def Distinct (Y : Type w) := ∃ u v : Y, u ≠ v

/-- If S sends something outside T, the right side for T is free to give
two different answers there. Otherwise the two agreements work together. -/
theorem cross (two : Distinct Y) : Good f g (left S) (right T) ↔ ∀ m, S.val m → T.val m := by
  refine ⟨?_, covers⟩
  intro ok m h
  apply Classical.byContradiction
  intro absent
  obtain ⟨a, b, ne⟩ := two
  have force (y : Y) : y = g m := ok.fixed ((reaches_left m).mpr h) (fun ht => (absent ht).elim)
  exact ne ((force a).trans (force b).symm)

theorem antisymm (two : Distinct Y) (st : Good f g (left S) (right T))
    (ts : Good f g (left T) (right S)) : S = T := by
  apply Subtype.ext
  exact funext fun m => propext ⟨(cross two).mp st m, (cross two).mp ts m⟩

/-- Allowing more at one or both positions while retaining all current
choices would lose compatibility. -/
def Maximal (f : X → M) (g : M → Y) (L : Rel X M) (R : Rel M Y) : Prop :=
  Good f g L R ∧ ∀ A B, Good f g A B → Within L A → Within R B → A = L ∧ B = R

private theorem equal {P Q : Rel X Y} (h : Within P Q) (k : Within Q P) : P = Q :=
  funext fun _ => funext fun _ => propext ⟨fun a => h a, fun a => k a⟩

theorem maximal (two : Distinct Y) :
    Maximal f g L R ↔ ∃ S : Boundary f g, L = left S ∧ R = right S := by
  constructor
  · rintro ⟨ok, largest⟩
    obtain ⟨l, r⟩ := ok.extend
    obtain ⟨a, b⟩ := largest _ _ (aligned ok.boundary) l r
    exact ⟨_, a.symm, b.symm⟩
  · rintro ⟨S, rfl, rfl⟩
    refine ⟨aligned S, ?_⟩
    intro A B ok l r
    obtain ⟨a, b⟩ := ok.extend
    have base := aligned S
    have full := aligned ok.boundary
    have same : ok.boundary = S := antisymm two
      ⟨full.first, base.second, fun _ _ _ h k => full.result h (b (r k))⟩
      ⟨base.first, full.second, fun _ _ _ h k => full.result (a (l h)) k⟩
    rw [same] at a b
    exact ⟨equal a l, equal b r⟩

/-- Is separate testing against the old partners enough? -/
def Solo (f : X → M) (g : M → Y) :=
  ∀ A B, Good f g A (graph g) → Good f g (graph f) B → Good f g A B

/-- Sharing an output of g with an old intermediate forces membership
in the set of old intermediates. -/
def Saturated (f : X → M) (g : M → Y) :=
  ∀ m, eligible f g m → reaches (graph f) m

theorem first_alone (S : Boundary f g) : Good f g (left S) (graph g) :=
  ⟨(aligned S).first, fun _ => rfl, fun _ _ _ h k => Eq.trans k h.2⟩

theorem second_alone (S : Boundary f g) : Good f g (graph f) (right S) := by
  refine ⟨fun _ => rfl, (aligned S).second, ?_⟩
  rintro x m y e h
  change m = f x at e
  subst m
  exact h (S.property.1 x)

theorem criterion : Solo f g ↔ Saturated f g ∨ ∀ a b : Y, a = b := by
  constructor
  · intro solo
    by_cases two : Distinct Y
    · exact .inl ((cross two).mp (solo _ _ (first_alone (high f g)) (second_alone (low f g))))
    · exact .inr (fun a b => Classical.byContradiction (fun ne => two ⟨a, b, ne⟩))
  · intro h A B l r
    refine ⟨l.first, r.second, ?_⟩
    intro x m y a b
    rcases h with sat | simple
    · have eq := l.value a
      exact (r.fixed (sat m ⟨x, eq⟩) b).trans eq
    · exact simple _ _

theorem injective (inj : Function.Injective g) : Solo f g := by
  apply criterion.mpr
  left
  rintro m ⟨x, h⟩
  exact ⟨x, inj h⟩

def Greatest (f : X → M) (g : M → Y) (L : Rel X M) (R : Rel M Y) : Prop :=
  Good f g L R ∧ ∀ A B, Good f g A B → Within A L ∧ Within B R

theorem greatest : (∃ A B, Greatest f g A B) ↔ Solo f g := by
  constructor
  · rintro ⟨A, B, ok, top⟩ L R l r
    exact ⟨l.first, r.second, fun _ _ _ a b => ok.result ((top _ _ l).1 a) ((top _ _ r).2 b)⟩
  · intro solo
    refine ⟨_, _, solo _ _ (first_alone (high f g)) (second_alone (low f g)), ?_⟩
    intro L R ok
    exact ⟨fun x m a => ⟨⟨x, ok.value a⟩, ok.value a⟩, by
      intro m y b used
      obtain ⟨x, h⟩ : reaches (graph f) m := used
      change m = f x at h
      subst m
      exact ok.result (ok.first x) b⟩

/-- A missing intermediate suffices for failure, even with deterministic
replacements. The new functions need each change only one entry. -/
theorem counterexample (two : Distinct Y) (gap : ¬Saturated f g) :
    ∃ a : X → M, ∃ b : M → Y, (∀ x, g (a x) = g (f x)) ∧ (∀ x, b (f x) = g (f x)) ∧
      ∃ x, b (a x) ≠ g (f x) := by
  classical
  obtain ⟨m, ⟨x, ok⟩, absent⟩ : ∃ m, eligible f g m ∧ ¬reaches (graph f) m := by
    apply Classical.byContradiction
    intro none
    exact gap fun m h => Classical.byContradiction fun no => none ⟨m, h, no⟩
  obtain ⟨u, v, diff⟩ := two
  obtain ⟨y, bad⟩ : ∃ y, y ≠ g (f x) := by
    by_cases e : u = g (f x)
    · exact ⟨v, e ▸ Ne.symm diff⟩
    · exact ⟨u, e⟩
  refine ⟨fun t => if t = x then m else f t, fun t => if t = m then y else g t, ?_, ?_, x, ?_⟩
  · intro t; by_cases h : t = x <;> simp [h, ok]
  · intro t
    have ne : f t ≠ m := fun e => absent ⟨t, e.symm⟩
    simp [ne]
  · simpa using bad

/-- With the first projection separate tests do not suffice. With the
second they do, even though the projection is still many-to-one. -/
theorem bit_test : ¬Solo Bits.pack Bits.take ∧ Solo Bits.pack Prod.snd ∧
    ¬Function.Injective (Prod.snd : Bool × Bool → Bool) := by
  refine ⟨?_, ?_, ?_⟩
  · intro solo
    rcases criterion.mp solo with sat | same
    · obtain ⟨x, hx⟩ := sat (true, true) ⟨true, rfl⟩
      simp [graph, Bits.pack] at hx
    · exact Bool.noConfusion (same true false)
  · apply criterion.mpr
    left
    rintro ⟨x, b⟩ ⟨u, h⟩
    exact ⟨x, Prod.ext rfl h⟩
  · intro inj
    have impossible : (true, false) = (false, false) := inj rfl
    cases impossible

theorem deterministic : Solo f g ↔
    ∀ a : X → M, ∀ b : M → Y, (∀ x, g (a x) = g (f x)) →
      (∀ x, b (f x) = g (f x)) → ∀ x, b (a x) = g (f x) := by
  constructor
  · intro solo a b l r x
    rcases criterion.mp solo with ok | only
    · obtain ⟨t, eq⟩ := ok (a x) ⟨x, l x⟩
      change a x = f t at eq
      exact (show b (a x) = g (a x) by rw [eq, r]).trans (l x)
    · exact only _ _
  · intro all
    apply criterion.mpr
    by_cases two : Distinct Y
    · left
      apply Classical.byContradiction
      intro gap
      obtain ⟨a, b, l, r, x, ne⟩ := counterexample two gap
      exact ne (all a b l r x)
    · exact .inr (fun a b => Classical.byContradiction (fun ne => two ⟨a, b, ne⟩))

/-! Which choices must an exact common witness distinguish? Each
eligible intermediate outside the original image gives one free choice. -/
abbrev Extra (f : X → M) (g : M → Y) :=
  { m : M // eligible f g m ∧ ¬reaches (graph f) m }

def expand (p : Extra f g → Prop) : Boundary f g :=
  ⟨fun m => reaches (graph f) m ∨ ∃ t : Extra f g, t.val = m ∧ p t,
    fun x => .inl ⟨x, rfl⟩, by
      rintro m (⟨x, rfl⟩ | ⟨t, rfl, _⟩)
      · exact ⟨x, rfl⟩
      · exact t.property.1⟩

theorem selection (p : Extra f g → Prop) (m : Extra f g) : (expand p).val m.val ↔ p m := by
  constructor
  · rintro (h | ⟨t, eq, ht⟩)
    · exact (m.property.2 h).elim
    · exact Subtype.ext eq ▸ ht
  · exact fun h => .inr ⟨m, rfl, h⟩

theorem recover (S : Boundary f g) : expand (fun m : Extra f g => S.val m.val) = S := by
  apply Subtype.ext
  apply funext
  intro m
  apply propext
  constructor
  · rintro (⟨x, h⟩ | ⟨t, rfl, ht⟩)
    · change m = f x at h; exact h.symm ▸ S.property.1 x
    · exact ht
  · intro h
    by_cases used : reaches (graph f) m
    · exact .inl used
    · exact .inr ⟨⟨m, S.property.2 m h, used⟩, rfl, h⟩

/-- A coordinator may choose the witness after seeing both relations.
Each local test sees only the witness and its own relation. -/
def Exact (f : X → M) (g : M → Y) (a : K → Rel X M → Prop) (b : K → Rel M Y → Prop) : Prop :=
  ∀ L R, Good f g L R ↔ ∃ k, a k L ∧ b k R

def firstTest (S : Boundary f g) (L : Rel X M) := (∀ x, L x (f x)) ∧ Within L (left S)
def secondTest (S : Boundary f g) (R : Rel M Y) := (∀ m, R m (g m)) ∧ Within R (right S)

theorem enough : Exact (K := Boundary f g) f g firstTest secondTest := by
  intro A B
  constructor
  · intro ok
    exact ⟨ok.boundary, ⟨ok.first, ok.extend.1⟩, ok.second, ok.extend.2⟩
  · rintro ⟨S, ⟨l, a⟩, r, b⟩
    exact ⟨l, r, fun _ _ _ h k => (aligned S).result (a h) (b k)⟩

/-- Fix one witness. If every crossing of its two local acceptance
sets is safe, one boundary covers the entire rectangle. Each acceptance
set must be inhabited for the opposite local test to be constrained. -/
theorem rectangle {a : Rel X M → Prop} {b : Rel M Y → Prop}
    (liveL : ∃ A, a A) (liveR : ∃ B, b B)
    (safe : ∀ A B, a A → b B → Good f g A B) :
    ∃ S : Boundary f g, (∀ A, a A → firstTest S A) ∧ (∀ B, b B → secondTest S B) := by
  obtain ⟨A, a₀⟩ := liveL
  obtain ⟨B, b₀⟩ := liveR
  have base := safe A B a₀ b₀
  let U : Rel X M := fun x m => ∃ C, a C ∧ C x m
  let V : Rel M Y := fun m y => ∃ D, b D ∧ D m y
  have all : Good f g U V := by
    refine ⟨fun x => ⟨A, a₀, base.first x⟩, fun m => ⟨B, b₀, base.second m⟩, ?_⟩
    rintro x m y ⟨C, h, l⟩ ⟨D, k, r⟩
    exact (safe C D h k).result l r
  obtain ⟨S, l, r⟩ := (enough U V).mp all
  exact ⟨S, fun C h => ⟨(safe C B h b₀).first, fun _ _ step => l.2 ⟨C, h, step⟩⟩,
    fun D k => ⟨(safe A D a₀ k).second, fun _ _ step => r.2 ⟨D, k, step⟩⟩⟩

/-- The first team can choose the values it might send before it knows
the other proposal. The second test then answers the whole question. -/
theorem left_first (old : Good f g L (graph g)) :
    Good f g L R ↔ secondTest old.boundary R := by
  constructor
  · intro ok; exact ⟨ok.second, ok.extend.2⟩
  · intro r; exact (enough L R).mpr ⟨old.boundary, ⟨old.first, old.extend.1⟩, r⟩

/-- In the opposite order, keep every eligible intermediate at which
the second team already guarantees the original result. -/
def available (old : Good f g (graph f) R) : Boundary f g :=
  ⟨fun m => eligible f g m ∧ ∀ y, R m y → y = g m,
    fun x => ⟨⟨x, rfl⟩, fun _ h => old.result (old.first x) h⟩, fun _ h => h.1⟩

theorem right_first (old : Good f g (graph f) R) :
    Good f g L R ↔ firstTest (available old) L := by
  constructor
  · intro ok
    refine ⟨ok.first, ?_⟩
    intro x m h
    have e := ok.value h
    exact ⟨⟨⟨x, e⟩, fun _ r => ok.fixed ⟨x, h⟩ r⟩, e⟩
  · intro l
    exact (enough L R).mpr ⟨available old, l, old.second, fun _ _ r h => h.2 _ r⟩

variable {a : K → Rel X M → Prop} {b : K → Rel M Y → Prop}

/-- If one witness served both pairs it would also serve both crossings. -/
theorem separate (two : Distinct Y) (works : Exact f g a b) {k : K}
    (one : a k (left S) ∧ b k (right S)) (other : a k (left T) ∧ b k (right T)) : S = T :=
  antisymm two ((works _ _).mpr ⟨k, one.1, other.2⟩) ((works _ _).mpr ⟨k, other.1, one.2⟩)

theorem minimum (two : Distinct Y) (works : Exact f g a b) :
    ∃ choose : Boundary f g → K, Function.Injective choose := by
  have codes (S : Boundary f g) := (works _ _).mp (aligned S)
  let choose := fun S => Classical.choose (codes S)
  have pass (S) : a (choose S) (left S) ∧ b (choose S) (right S) := Classical.choose_spec (codes S)
  refine ⟨choose, ?_⟩
  intro S T eq
  exact separate two works (pass S) (by rw [eq]; exact pass T)

/-- Any alphabet works exactly when it can distinguish all boundaries.
This is an existence result, not a decision procedure on arbitrary relations. -/
theorem alphabet (two : Distinct Y) :
    (∃ a : K → Rel X M → Prop, ∃ b, Exact f g a b) ↔ ∃ e : Boundary f g → K, Function.Injective e := by
  constructor
  · rintro ⟨a, b, tests⟩; exact minimum two tests
  · rintro ⟨e, inj⟩
    refine ⟨fun k L => ∃ S, e S = k ∧ firstTest S L, fun k R => ∃ S, e S = k ∧ secondTest S R, ?_⟩
    intro A B
    rw [enough A B]
    constructor
    · rintro ⟨S, l, r⟩; exact ⟨e S, ⟨S, rfl, l⟩, S, rfl, r⟩
    · rintro ⟨k, ⟨S, hit, l⟩, T, tag, r⟩
      have eq := inj (tag.trans hit.symm)
      exact ⟨S, l, eq ▸ r⟩

theorem single (only : ∀ y z : Y, y = z) :
    Exact f g (fun (_ : Unit) L => ∀ x, L x (f x)) (fun _ R => ∀ m, R m (g m)) := by
  intro A B
  constructor
  · exact fun ok => ⟨(), ok.first, ok.second⟩
  · rintro ⟨_, l, r⟩
    exact ⟨l, r, fun _ _ _ _ _ => only _ _⟩

end Partners

#print axioms Partners.Bits.clash
#print axioms Partners.reaches_left
#print axioms Partners.Good.value
#print axioms Partners.Good.fixed
#print axioms Partners.Good.extend
#print axioms Partners.covers
#print axioms Partners.aligned
#print axioms Partners.cross
#print axioms Partners.antisymm
#print axioms Partners.maximal
#print axioms Partners.first_alone
#print axioms Partners.second_alone
#print axioms Partners.criterion
#print axioms Partners.injective
#print axioms Partners.greatest
#print axioms Partners.counterexample
#print axioms Partners.bit_test
#print axioms Partners.deterministic
#print axioms Partners.selection
#print axioms Partners.recover
#print axioms Partners.enough
#print axioms Partners.rectangle
#print axioms Partners.left_first
#print axioms Partners.right_first
#print axioms Partners.separate
#print axioms Partners.minimum
#print axioms Partners.alphabet
#print axioms Partners.single
