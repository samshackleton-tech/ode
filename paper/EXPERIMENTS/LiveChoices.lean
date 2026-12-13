import LiveReach
import SpareState

/-! Two ways of writing the map using nothing specific to the
implementation: keep the state or start afresh from its readout. -/
namespace LiveChoices
open OneAnswer LiveStates

variable {S : Type} {p : Steps S} {P : MapOn S} {s : S} {x y : B}

def restart (p : Steps S) : MapOn S := fun s t => ∃ x, p.readout s x ∧ p.start x t

theorem one (det : Determined p) : Single (restart p) := by
  rintro _ _ _ ⟨_,r,i⟩ ⟨_,q,j⟩; cases det.readout r q; exact det.start i j

/-- For a correct library, reading then starting again works precisely
when no checksum has a second reachable representation. -/
theorem canonical (det : Determined p) : Four p (restart p) ↔
    Correct p ∧ ∀ s x, Reached p s x → p.start x s := by
  constructor
  · intro ok
    refine ⟨correct det (interpret det ok),?_⟩
    intro s x h
    obtain ⟨kept,r⟩ := required det ok h
    obtain ⟨_,q,i⟩ := (kept s).mpr rfl
    cases det.readout r q; exact i
  · rintro ⟨ok,all⟩
    have law := smallest det ok
    refine select det law ?_ ?_
    · exact fun s x r => (point (one det) s).mpr ⟨x,law.readout _ _ r,all s x r⟩
    · rintro _ _ ⟨y,_,i⟩; exact ⟨y,.first i⟩

theorem stays (ok : Four p P) (det : Determined p) (all : ∀ s, ∃ x, Reached p s x) :
    P = graph id := by
  funext s t
  obtain ⟨x,h⟩ := all s
  exact propext ((required det ok h).1 t)

private theorem origin (det : Determined p) (ok : Correct p) (h : Reached p s x)
    (i : p.start y s) : p.start x s := by
  have read := (smallest det ok).readout s
  cases det.readout (read x h) (read y (.first i)); exact i

/-- Equation A implies that different first bytes have different
starting states. At a byte of storage every state must be a start. -/
theorem covered {q : Steps B} (det : Determined q) (a : ReadStart q) : ∀ s, ∃ x, q.start x s := by
  have reads {x s} (i : q.start x s) : q.readout s x := by
    obtain ⟨t,j,r⟩ := (a x x).mpr rfl
    cases det.start i j; exact r
  apply full (fun s x => q.start x s)
  · intro x; obtain ⟨s,i,_⟩ := (a x x).mpr rfl; exact ⟨s,i⟩
  · exact fun i j => det.readout (reads i) (reads j)

/-- A library with exactly one byte of storage leaves no choice of
witness. This comparison also allows relations as candidates. -/
theorem tight {q : Steps B} {Q : MapOn B} (det : Determined q) :
    Four q Q ↔ Correct q ∧ Q = graph id := by
  constructor
  · intro proof
    exact ⟨correct det (interpret det proof), stays proof det
      (fun s => by obtain ⟨x,i⟩ := covered det proof.a s; exact ⟨x,.first i⟩)⟩
  · rintro ⟨ok,rfl⟩
    have all : ReadStart q := fun x y => ok x [] y
    refine certify det (smallest det ok) id ?_ (fun _ _ _ => rfl)
    intro s; obtain ⟨x,i⟩ := covered det all s; exact ⟨x,.first i⟩

private theorem many {q : Steps (Option B)} (det : Determined q) (ok : Correct q) :
    SpareState.Many (fun s => ∃ x, q.start x s) := by
  have law := smallest det ok
  exact SpareState.many (fun s x => q.start x s)
    (fun x => by obtain ⟨s,i,_⟩ := law.start x; exact ⟨s,i⟩)
    (fun i j => det.readout (law.readout _ _ (.first i)) (law.readout _ _ (.first j)))

/-- With only one extra state, these two choices suffice even for
partial operations. If any state is missing, it is the only one that
is not a starting state. Otherwise the identity is compulsory. -/
theorem eitherMap {q : Steps (Option B)} (det : Determined q) :
    Correct q ↔ Four q (graph id) ∨ Four q (restart q) := by
  constructor
  · intro ok
    have law := smallest det ok
    by_cases all : ∀ s, ∃ x, Reached q s x
    · exact .inl (certify det law id all (fun _ _ _ => rfl))
    right
    refine (canonical det).mpr ⟨ok,?_⟩
    intro s x h
    apply Classical.byContradiction
    intro notStart
    have later : ¬ ∃ y, q.start y s := fun ⟨_,i⟩ => notStart (origin det ok h i)
    apply all
    intro t
    by_cases initial : ∃ y, q.start y t
    · obtain ⟨y,i⟩ := initial; exact ⟨y,Reached.first i⟩
    · rw [(many det ok).outside initial later]; exact ⟨x,h⟩
  · rintro (h | h) <;> exact correct det (interpret det h)

/-- Every single-valued witness on 257 states is already idempotent
where defined. There cannot be two states outside the starting set. -/
theorem lands {q : Steps (Option B)} {Q : MapOn (Option B)} (det : Determined q)
    (oneQ : Single Q) (yes : Four q Q) {u v} (edge : Q u v) : Keeps Q v := by
  have law := interpret det yes
  have fixes (t) (h : ∃ x, q.start x t) : Keeps Q t := by
    obtain ⟨_,i⟩ := h; exact (required det yes (.first i)).1
  by_cases left : ∃ x, q.start x u
  · rw [(fixes u left v).mp edge]; exact fixes _ left
  by_cases right : ∃ x, q.start x v
  · exact fixes _ right
  · cases (many det (correct det law)).outside left right
    exact (point oneQ _).mpr edge

/-- A nonidentity map on 257 states must fix every reachable state
and send every other input where it is defined to a reachable state.
These conditions suffice as well. -/
theorem classify {q : Steps (Option B)} {Q : MapOn (Option B)} (det : Determined q)
    (oneQ : Single Q) (different : Q ≠ graph id) : Four q Q ↔
    Correct q ∧ (∀ s x, Reached q s x → Keeps Q s) ∧
      ∀ s t, Q s t → ∃ x, Reached q t x := by
  refine ⟨?_,fun ⟨ok,stay,into⟩ => select det (smallest det ok) stay into⟩
  intro yes
  have ok := correct det (interpret det yes)
  refine ⟨ok,fun _ _ r => (required det yes r).1,?_⟩
  intro s t edge
  apply Classical.byContradiction
  intro absent
  apply different
  funext u v; apply propext
  by_cases first : ∃ x, q.start x u
  · obtain ⟨x,i⟩ := first; exact (required det yes (.first i)).1 v
  have eq := (many det ok).outside first (fun ⟨x,i⟩ => absent ⟨x,.first i⟩)
  cases eq; exact lands (Q := Q) det oneQ yes edge v

end LiveChoices

#print axioms LiveChoices.one
#print axioms LiveChoices.canonical
#print axioms LiveChoices.stays
#print axioms LiveChoices.covered
#print axioms LiveChoices.tight
#print axioms LiveChoices.eitherMap
#print axioms LiveChoices.lands
#print axioms LiveChoices.classify
