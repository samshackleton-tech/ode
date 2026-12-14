import LiveReach

/-! Separate the promise about initial states from the promise about
updates. The operations can be partial. Neither map needs to be a
function. As before, equality compares sets of possible results. -/
namespace TwoMaps
open OneAnswer LiveStates

variable {S : Type} {p : Steps S} {P Q : MapOn S} {s : S} {x : B}

structure Parts (p : Steps S) (P Q : MapOn S) : Prop where
  a : ReadStart p
  b : FixStart p P
  c : ReadFeed p Q
  d : FixFeed p Q

/-- Preserving a set of at most one element means keeping each
member. Apply this at the results of both start and feed. -/
private theorem keep {T : S → Prop} (one : ∀ {s t}, T s → T t → s = t) :
    (∀ t, (∃ s, T s ∧ P s t) ↔ T t) ↔ ∀ s, T s → Keeps P s := by
  constructor
  · intro same s h t
    refine ⟨fun m => one ((same t).mp ⟨s,h,m⟩) h,?_⟩
    intro eq; subst t
    obtain ⟨t,g,m⟩ := (same s).mpr h
    cases one h g; exact m
  · intro stays t
    constructor
    · rintro ⟨s,h,m⟩; rw [(stays s h t).mp m]; exact h
    · exact fun h => ⟨t,h,(stays _ h t).mpr rfl⟩

theorem start (det : Determined p) :
    FixStart p P ↔ ∀ x s, p.start x s → Keeps P s :=
  forall_congr' fun _ => keep det.start

/-- If the second map keeps every state the first one keeps, all
four facts hold with the second map alone. No sample reply or
application result is needed. -/
theorem transfer (det : Determined p) (parts : Parts p P Q)
    (covers : ∀ s, Keeps P s → Keeps Q s) : Four p Q :=
  ⟨parts.a,(start det).mpr (fun x s h => covers s ((start det).mp parts.b x s h)),parts.c,parts.d⟩

theorem agreement (det : Determined p) (parts : Parts p P Q)
    (covers : ∀ s, Keeps P s → Keeps Q s) : Correct p :=
  correct det (interpret det (transfer det parts covers))

private theorem step (det : Determined p) (c : ReadFeed p Q) (d : FixFeed p Q)
    (inQ : Keeps Q s) (r : p.readout s x) (b : B) :
    ∃ t, p.feed s b t ∧ Keeps Q t ∧ p.readout t (x ^^^ b) := by
  obtain ⟨t,next,reply⟩ := (c s b (x ^^^ b)).mpr ⟨s,x,(inQ s).mpr rfl,r,rfl⟩
  have real {u} : Next p Q s b u → p.feed s b u := by
    rintro ⟨v,m,h⟩; rw [(inQ v).mp m] at h; exact h
  have one : ∀ {u v}, Next p Q s b u → Next p Q s b v → u = v :=
    fun h g => det.feed (real h) (real g)
  exact ⟨t,real next,(keep one).mp (d s b) t next,reply⟩

/-- For ordinary functions, spell out both promises on their own
domains. Only the second map has to be a projection; only its image
needs a readout in advance. -/
theorem describe (det : Determined p) (j k : S → S)
    (project : ∀ s, k (k s) = k s) (total : ∀ s, ∃ x, p.readout (k s) x) :
    Parts p (graph j) (graph k) ↔
      (∀ a, ∃ s, p.start a s ∧ j s = s ∧ p.readout s a) ∧
      ∀ s a b, k s = s → p.readout s a → ∃ t, p.feed s b t ∧ k t = t ∧ p.readout t (a ^^^ b) := by
  have fixed (f : S → S) (s : S) : Keeps (graph f) s ↔ f s = s :=
    (point (P := graph f) (single f) s).trans eq_comm
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨s,i,r⟩ := (h.a a a).mpr rfl
      exact ⟨s,i,(fixed j s).mp ((start det).mp h.b _ _ i),r⟩
    · intro s a b e r
      obtain ⟨t,g,m,q⟩ := step det h.c h.d ((fixed k s).mpr e) r b
      exact ⟨t,g,(fixed k t).mp m,q⟩
  · rintro ⟨initial,advance⟩
    refine ⟨?_,(start det).mpr ?_,?_,?_⟩
    · intro a y
      obtain ⟨s,i,_,r⟩ := initial a
      refine ⟨?_,by rintro rfl; exact ⟨_,i,r⟩⟩
      rintro ⟨_,g,v⟩; cases det.start i g; exact det.readout v r
    · intro a t i
      obtain ⟨s,g,e,_⟩ := initial a
      cases det.start i g; exact (fixed j t).mpr e
    · intro s b y
      obtain ⟨a,r⟩ := total s
      obtain ⟨t,f,_,q⟩ := advance (k s) a b (project s) r
      simp only [Next,graph,exists_eq_left]
      constructor
      · rintro ⟨_,g,v⟩; cases det.feed f g; exact ⟨_,_,rfl,r,det.readout v q⟩
      · rintro ⟨_,_,rfl,v,rfl⟩; cases det.readout r v; exact ⟨_,f,q⟩
    · intro s b
      simp only [Next,graph,exists_eq_left]
      apply (keep (P := graph k) (T := p.feed (k s) b) det.feed).mpr
      intro u g
      obtain ⟨a,r⟩ := total s
      obtain ⟨t,f,e,_⟩ := advance (k s) a b (project s) r
      cases det.feed g f; exact (fixed k u).mpr e

/-- Work backwards through C. A reply after feeding zero forces the
same reading before the feed, even for a partial readout. -/
private theorem before (c : ReadFeed p Q) (inQ : Keeps Q s) (last : Last p s 0 x) : p.readout s x := by
  obtain ⟨t,f,r⟩ := last
  obtain ⟨u,y,m,a,eq⟩ := (c s 0 x).mp ⟨t,⟨s,(inQ s).mpr rfl,f⟩,r⟩
  rw [(inQ u).mp m] at a
  simpa [eq] using a

/-- Only triples whose final byte is zero. -/
def EndZero (p : Steps S) := ∀ x b, ∃ s t, p.start x s ∧ p.feed s b t ∧ Last p t 0 (x ^^^ b)

theorem ending (triples : Triples p) : EndZero p := by
  intro x b; simpa using triples x b 0

/-- If Q misses at most one state, correct triples ending in zero
suffice with A, C and D. No fact about the start map is needed.
If a feed from an exceptional start returns there, the final zero
measures a feed of zero from the start. Its result is known: the
first zero either stays there or enters the region covered by Q. -/
theorem oneOutside (det : Determined p) (a : ReadStart p) (c : ReadFeed p Q) (d : FixFeed p Q)
    (only : ∀ s t, ¬ Keeps Q s → ¬ Keeps Q t → s = t) (zero : EndZero p) :
    Correct p := by
  let R (s : S) (x : B) := (Keeps Q s ∨ p.start x s) ∧ p.readout s x
  apply correct det (R := R)
  refine ⟨?_,?_,fun _ _ h => h.2⟩
  · intro x
    obtain ⟨s,i,r⟩ := (a x x).mpr rfl
    exact ⟨s,i,Or.inr i,r⟩
  rintro s x b ⟨h,r⟩
  by_cases good : Keeps Q s
  · obtain ⟨t,f,m,v⟩ := step det c d good r b
    exact ⟨t,f,Or.inl m,v⟩
  have i := h.resolve_left good
  have run (u : B) : ∃ t, p.feed s u t ∧ Last p t 0 (x ^^^ u) := by
    obtain ⟨q,t,j,f,l⟩ := zero x u
    cases det.start i j; exact ⟨t,f,l⟩
  obtain ⟨t,f,last⟩ := run b
  by_cases inside : Keeps Q t
  · exact ⟨t,f,Or.inl inside,before c inside last⟩
  cases only s t good inside
  have self : Last p s 0 x := by
    obtain ⟨u,g,l⟩ := run 0
    refine ⟨u,g,?_⟩
    by_cases ok : Keeps Q u
    · simpa using before c ok l
    · rw [only u s ok good]; exact r
  rw [← det.last self last]
  exact ⟨s,f,Or.inr i,r⟩

end TwoMaps

#print axioms TwoMaps.start
#print axioms TwoMaps.transfer
#print axioms TwoMaps.agreement
#print axioms TwoMaps.describe
#print axioms TwoMaps.ending
#print axioms TwoMaps.oneOutside
