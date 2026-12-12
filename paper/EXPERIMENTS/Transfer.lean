import XorClient

/-! A handover changes who supplies the operations. Can it preserve every
answer without transmitting the history? Which handovers compose with
ones proved independently? Storage types can differ at every step. -/
namespace Checksum

variable {S T M : Type} {p : Ops S} {q : Ops T} {f : S → T} {R : S → Byte → Prop}

/-- Starting here, all suffixes give the right answer. No initialization. -/
def Future (p : Ops S) (s : S) (x : Byte) : Prop :=
  ∀ ys : List Byte, p.finish (ys.foldl p.update s) = ys.foldl (· ^^^ ·) x

theorem Future.now {s x} (h : Future p s x) : p.finish s = x := h []

theorem Correct.future (h : Correct p) : Laws p (Future p) where
  start := h
  step _ _ b old ys := old (b :: ys)
  observe _ _ ok := ok.now

/-- For any correct service these bounds are attained: `Correct.reached`
and `Correct.future` make the two endpoints valid relations themselves. -/
theorem extremes (h : Laws p R) (s : S) (x : Byte) :
    (Reached p s x → R s x) ∧ (R s x → Future p s x) :=
  ⟨(sandwich h s x).1, fun ok ys => h.observe _ _ (h.feed ys s x ok)⟩

/-- A representation can be reached for each possible checksum by one
update. This property of XOR will matter for both bounds below. -/
theorem singleton (p : Ops S) (x : Byte) : Reached p (p.update p.init x) x :=
  ⟨[x], rfl, by simp [checksum]⟩

/-- One move, flanked by ordinary use. -/
def Once (p : Ops S) (q : Ops T) (f : S → T) : Prop :=
  ∀ xs ys, q.finish (List.foldl q.update (f (state p xs)) ys) = checksum (xs ++ ys)

def Carries (R : S → Byte → Prop) (U : T → Byte → Prop) (f : S → T) : Prop :=
  ∀ s x, R s x → U (f s) x

theorem once_iff : Once p q f ↔ Carries (Reached p) (Future q) f := by
  constructor
  · rintro h _ _ ⟨xs, rfl, rfl⟩ ys
    simpa [checksum] using h xs ys
  · intro carry xs ys
    simpa [checksum] using carry (state p xs) (checksum xs) ⟨xs, rfl, rfl⟩ ys

theorem once_some (a : Correct p) (b : Correct q) :
    Once p q f ↔ ∃ R U, Laws p R ∧ Laws q U ∧ Carries R U f := by
  refine ⟨fun h => ⟨_, _, a.reached, b.future, once_iff.mp h⟩, ?_⟩
  rintro ⟨r, u, hr, hu, step⟩
  exact once_iff.mpr fun s x hx =>
    (extremes hu _ x).2 (step s x ((extremes hr s x).1 hx))

theorem Once.adaptive (h : Once p q f) (a : Correct p) (b : Correct q)
    (xs : List Byte) (choose : Nat → Byte → Byte) (k : Nat) :
    client p choose k (state p xs) = client q choose k (f (state p xs)) := by
  have live : Reached p (state p xs) (checksum xs) := ⟨xs, rfl, rfl⟩
  exact related a.reached b.future choose k _ _ _ live (once_iff.mp h _ _ live)

/-- Require the move to work between any two independently justified
single moves. Those moves, like ours, may inspect representations. -/
def Between (p : Ops S) (q : Ops T) (f : S → T) : Prop :=
  ∀ (A B : Type) (a : Ops A) (b : Ops B) (g : A → S) (h : T → B),
    Correct a → Correct b → Once a p g → Once q b h → Once a b (h ∘ f ∘ g)

/-- An earlier move can supply any future-correct state. The earlier
supplier can even be the same one as the first endpoint. -/
private theorem arrive (a : Correct p) {s x} (live : Future p s x) :
    ∃ g : S → S, Once p p g ∧ g (p.update p.init x) = s := by
  refine ⟨fun t => if p.finish t = x then s else t, once_iff.mpr ?_, ?_⟩
  · intro t y reached
    simp only [a.reached.observe t y reached]
    split
    · subst y; exact live
    · exact (extremes a.reached t y).2 reached
  · simp [a.reached.observe _ _ (singleton p x)]

/-- A later move need only work on ordinary reachable states. If its
argument is never such a state, that move can give a different answer
there without breaking its own promise. -/
private theorem depart (b : Correct q) (z : T) (x : Byte)
    (any : ∀ h : T → T, Once q q h → Future q (h z) x) : Reached q z x := by
  classical
  have now : q.finish z = x := (any id (once_iff.mpr fun t y => (extremes b.reached t y).2)).now
  by_cases hit : Reached q z x
  · exact hit
  let y : Byte := if x = 0 then 1 else 0
  have ne : y ≠ x := by
    unfold y; split
    · rename_i zero; rw [zero]; decide
    · rename_i nz; exact Ne.symm nz
  let h := fun t => if t = z then q.update q.init y else t
  have legal : Once q q h := by
    apply once_iff.mpr
    intro t v reached
    have diff : t ≠ z := by
      intro eq; subst t
      have same := (b.reached.observe _ _ reached).symm.trans now
      exact hit (same ▸ reached)
    simp only [h, ite_eq_right diff]
    exact (extremes b.reached t v).2 reached
  have later := (any h legal).now
  simp only [h, ↓reduceIte, b.reached.observe _ _ (singleton q y)] at later
  exact (ne later).elim

/-- Sufficiency does not need the argument by cases about arbitrary
storage values used for necessity in `depart`. -/
theorem Carries.between (step : Carries (Future p) (Reached q) f) : Between p q f := by
  intro A B u v g h _ _ first last
  exact once_iff.mpr fun s x reached =>
    once_iff.mp last _ x (step _ x (once_iff.mp first s x reached))

/-- Exact test for putting the move between arbitrary neighbors. -/
theorem between_iff (a : Correct p) (b : Correct q) :
    Between p q f ↔ Carries (Future p) (Reached q) f := by
  constructor
  · intro robust s x live
    obtain ⟨g, first, atX⟩ := arrive a live
    apply depart b
    intro h last
    have whole := once_iff.mp (robust S T p q g h a b first last) _ _ (singleton p x)
    simpa only [Function.comp_apply, atX] using whole
  · exact Carries.between

theorem between_all (a : Correct p) (b : Correct q) :
    Between p q f ↔ ∀ R U, Laws p R → Laws q U → Carries R U f := by
  rw [between_iff a b]
  exact ⟨fun h _ _ r u s x live =>
    (extremes u _ _).1 (h s x ((extremes r s x).2 live)), fun h => h _ _ a.future b.reached⟩

theorem Between.once (h : Between p q f) (a : Correct p) (b : Correct q) : Once p q f :=
  (once_some a b).mpr ⟨_, _, a.future, b.reached, (between_iff a b).mp h⟩

theorem Between.chain {V : Type} {r : Ops V} {g : T → V}
    (h : Between p q f) (j : Between q r g) (a : Correct p) (b : Correct q) (c : Correct r) :
    Between p r (g ∘ f) := by
  apply (between_all a c).mpr
  intro _ _ start stop s x live
  exact (between_all b c).mp j _ _ b.reached stop _ x
    ((between_all a b).mp h _ _ start b.reached s x live)

/-- No dependence on the old layout, the new layout or the past inputs.
Ask the old supplier; initialize the new one and feed it that byte. -/
def relay (p : Ops S) (q : Ops T) (s : S) : T := q.update q.init (p.finish s)

theorem relay_safe (a : Correct p) (b : Correct q) :
    Once p q (relay p q) ∧ Between p q (relay p q) := by
  have step : Carries (Future p) (Reached q) (relay p q) := by
    intro s x live
    rw [relay, live.now]
    exact singleton q x
  exact ⟨(once_some a b).mpr ⟨_, _, a.future, b.reached, step⟩, step.between⟩

/-- A receiver that sees only the message must distinguish the singleton
histories, even if the internal states are arbitrarily large. -/
theorem distinct (send : S → M) (receive : M → T) (ok : Once p q (receive ∘ send)) :
    Function.Injective (fun x => send (p.update p.init x)) := by
  intro x y eq
  have read (b : Byte) := (once_iff.mp ok _ _ (singleton p b)).now
  exact (read x).symm.trans ((congrArg (q.finish ∘ receive) eq).trans (read y))

theorem capacity (send : S → M) (receive : M → T) (ok : Once p q (receive ∘ send))
    (messages : List M) (covers : ∀ x, send (p.update p.init x) ∈ messages) :
    256 ≤ messages.length := by
  let emit := fun i : Fin (2^8) => send (p.update p.init (BitVec.ofFin i))
  have nd : ((List.finRange (2^8)).map emit).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro i j ne eq
    have same := distinct send receive ok (a₁ := BitVec.ofFin i) (a₂ := BitVec.ofFin j) eq
    exact ne (congrArg BitVec.toFin same)
  have sub : (List.finRange (2^8)).map emit ⊆ messages := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact covers _
  simpa only [List.length_map, List.length_finRange] using nd.length_le_of_subset sub

/-- If each state space is exactly one byte, comparing the immediate
answers on every byte decides both transfer questions. -/
theorem bytes {p q : Ops Byte} (a : Correct p) (b : Correct q) (f : Byte → Byte) :
    (Once p q f ↔ ∀ s, q.finish (f s) = p.finish s) ∧
    (Between p q f ↔ ∀ s, q.finish (f s) = p.finish s) := by
  have read (h : Once p q f) (s : Byte) : q.finish (f s) = p.finish s :=
    (once_iff.mp h s _ ((unique a.reached s _).mpr rfl)).now
  have write (h : ∀ s, q.finish (f s) = p.finish s) : Between p q f := by
    apply (between_iff a b).mpr
    intro s x live
    exact (unique b.reached _ x).mpr ((h s).trans live.now)
  exact ⟨⟨read, fun h => (write h).once a b⟩, ⟨fun h => read (h.once a b), write⟩⟩

end Checksum

#print axioms Checksum.Correct.future
#print axioms Checksum.extremes
#print axioms Checksum.once_iff
#print axioms Checksum.once_some
#print axioms Checksum.Once.adaptive
#print axioms Checksum.Carries.between
#print axioms Checksum.between_iff
#print axioms Checksum.between_all
#print axioms Checksum.Between.once
#print axioms Checksum.Between.chain
#print axioms Checksum.relay_safe
#print axioms Checksum.distinct
#print axioms Checksum.capacity
#print axioms Checksum.bytes
