import OneAnswer

/-! The proof chooses a map P on storage. It can be partial: compare
sets of results, including the empty set. No client calls P. -/
namespace LiveStates
open OneAnswer

variable {S : Type}

abbrev MapOn (S : Type) := S → S → Prop

def Single (P : MapOn S) := ∀ {s t u}, P s t → P s u → t = u

def graph (g : S → S) : MapOn S := fun s t => t = g s

def Keeps (P : MapOn S) (s : S) := ∀ t, P s t ↔ t = s

def Reading (p : Steps S) (P : MapOn S) (s : S) (x : B) := Keeps P s ∧ p.readout s x

/-- A. Read immediately. -/
def ReadStart (p : Steps S) :=
  ∀ x y, (∃ s, p.start x s ∧ p.readout s y) ↔ y = x

/-- B. Every starting state is fixed. -/
def FixStart (p : Steps S) (P : MapOn S) :=
  ∀ x t, (∃ s, p.start x s ∧ P s t) ↔ p.start x t

/-- Feed b to P(s), not necessarily to s. -/
def Next (p : Steps S) (P : MapOn S) (s : S) (b : B) (t : S) :=
  ∃ u, P s u ∧ p.feed u b t

/-- C. From P(s), reading after the feed gives the right update. -/
def ReadFeed (p : Steps S) (P : MapOn S) :=
  ∀ s b y, (∃ t, Next p P s b t ∧ p.readout t y) ↔
    ∃ u x, P s u ∧ p.readout u x ∧ y = x ^^^ b

/-- D. Applying P to the results of Next gives back the same set. -/
def FixFeed (p : Steps S) (P : MapOn S) :=
  ∀ s b t, (∃ v, Next p P s b v ∧ P v t) ↔ Next p P s b t

structure Four (p : Steps S) (P : MapOn S) : Prop where
  a : ReadStart p
  b : FixStart p P
  c : ReadFeed p P
  d : FixFeed p P

variable {p : Steps S} {P : MapOn S} {R : S → B → Prop}

theorem single (g : S → S) : Single (graph g) := fun h k => h.trans k.symm

theorem point (one : Single P) (s : S) : Keeps P s ↔ P s s := by
  refine ⟨fun fix => (fix s).mpr rfl,?_⟩
  intro h t
  exact ⟨fun rel => one rel h,by rintro rfl; exact h⟩

/-- If the possible outputs before and after applying P are both the
singleton s, then P takes s to s and nowhere else. -/
private theorem keep {T : S → Prop} {s : S}
    (eq : ∀ t, (∃ u, T u ∧ P u t) ↔ T t) (atS : T s) (only : ∀ t, T t → t = s) :
    Keeps P s := by
  intro t
  refine ⟨fun h => only t ((eq t).mp ⟨s,atS,h⟩),?_⟩
  rintro rfl
  obtain ⟨u,m,h⟩ := (eq _).mpr atS
  rw [only _ m] at h; exact h

/-- A supplies a real start and readout. C supplies a real feed and
readout because the old readout is already known. B and D show that
P fixes those very states. No assumption about P elsewhere is needed,
not even determinism. -/
theorem interpret (det : Determined p) (ok : Four p P) : Law p (Reading p P) := by
  refine ⟨?_,?_,fun _ _ r => r.2⟩
  · intro x
    obtain ⟨s,i,r⟩ := (ok.a x x).mpr rfl
    exact ⟨s,i,keep (ok.b x) i (fun _ j => det.start j i),r⟩
  · rintro s x b ⟨fixed,r⟩
    obtain ⟨t,n,out⟩ := (ok.c s b (x ^^^ b)).mpr ⟨s,x,(fixed s).mpr rfl,r,rfl⟩
    have step (u) : Next p P s b u → p.feed s b u := by
      rintro ⟨v,m,f⟩
      rw [(fixed v).mp m] at f; exact f
    exact ⟨t,step t n,keep (ok.d s b) n (fun u j => det.feed (step u j) (step t n)),out⟩

private theorem fixed {T : S → Prop} (h : ∀ s, T s → Keeps P s) (t : S) :
    (∃ s, T s ∧ P s t) ↔ T t := by
  constructor
  · rintro ⟨s,ok,e⟩; rw [(h s ok t).mp e]; exact ok
  · exact fun ok => ⟨t,ok,(h t ok t).mpr rfl⟩

/-- Fix the domain of the interpretation. On any other input the map
may have no value or give a state in that domain. -/
theorem select (det : Determined p) (law : Law p R)
    (stay : ∀ s x, R s x → Keeps P s) (into : ∀ s t, P s t → ∃ x, R t x) : Four p P := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨s,i,r⟩ := law.start x
    constructor
    · rintro ⟨t,j,v⟩
      cases det.start i j; exact det.readout v (law.readout s x r)
    · rintro rfl; exact ⟨s,i,law.readout _ _ r⟩
  · intro x t
    apply fixed
    intro s i
    obtain ⟨u,j,r⟩ := law.start x
    cases det.start i j; exact stay s x r
  · intro s b y
    constructor
    · rintro ⟨v,⟨u,h,f⟩,reply⟩
      obtain ⟨x,r⟩ := into s u h
      obtain ⟨t,g,next⟩ := law.feed u x b r
      cases det.feed f g
      exact ⟨u,x,h,law.readout _ _ r,det.readout reply (law.readout _ _ next)⟩
    · rintro ⟨u,x,h,v,rfl⟩
      obtain ⟨z,r⟩ := into s u h
      cases det.readout v (law.readout _ _ r)
      obtain ⟨t,f,next⟩ := law.feed u x b r
      exact ⟨t,⟨u,h,f⟩,law.readout _ _ next⟩
  · intro s b t
    apply fixed
    rintro v ⟨u,h,f⟩
    obtain ⟨x,r⟩ := into s u h
    obtain ⟨w,k,rel⟩ := law.feed u x b r
    cases det.feed f k; exact stay _ _ rel

theorem certify (det : Determined p) (law : Law p R) (g : S → S)
    (into : ∀ s, ∃ x, R (g s) x) (stay : ∀ s x, R s x → g s = s) : Four p (graph g) := by
  refine select det law ?_ ?_
  · exact fun s x r => (point (single g) s).mpr (stay s x r).symm
  · intro s t h; rw [show t = g s from h]; exact into s

/-- Even a partial implementation has a total idempotent witness. Map
anything outside the chosen domain to the starting state for zero. -/
theorem realize (det : Determined p) (law : Law p R) :
    ∃ g, Four p (graph g) ∧ (∀ s, g (g s) = g s) ∧
      (∀ s, g s = s ↔ ∃ x, R s x) ∧ Reading p (graph g) = R := by
  classical
  obtain ⟨z,_,zero⟩ := law.start 0
  let g := fun s => if ∃ x, R s x then s else z
  have into (s) : ∃ x, R (g s) x := by
    unfold g; split
    · assumption
    · exact ⟨0,zero⟩
  have stay (s x) (r : R s x) : g s = s := ite_eq_left (show ∃ y, R s y from ⟨x,r⟩)
  refine ⟨g,certify det law g into stay,?_,?_,?_⟩
  · intro s; obtain ⟨x,r⟩ := into s; exact stay _ _ r
  · intro s
    exact ⟨fun e => e ▸ into s,fun ⟨x,r⟩ => stay _ _ r⟩
  · funext s x; apply propext
    refine ⟨?_,fun r => ⟨(point (single g) s).mpr (stay _ _ r).symm,law.readout _ _ r⟩⟩
    rintro ⟨e,v⟩
    obtain ⟨y,r⟩ := into s
    rw [show g s = s from ((point (single g) s).mp e).symm] at r
    cases det.readout v (law.readout _ _ r)
    exact r

/-- An interpretation can be given by four equations, without either
supplying it separately or asking the caller to remember a history. -/
theorem criterion (det : Determined p) :
    (∃ R, Law p R) ↔ ∃ P, Single P ∧ Four p P := by
  constructor
  · rintro ⟨R,h⟩
    obtain ⟨g,ok,_⟩ := realize det h
    exact ⟨graph g,single g,ok⟩
  · rintro ⟨P,_,ok⟩; exact ⟨_,interpret det ok⟩

/-- The same reading has a total idempotent witness even if P was an
arbitrary relation. This is an existence proof, not a search. -/
theorem normalize (det : Determined p) (ok : Four p P) :
    ∃ g, Four p (graph g) ∧ (∀ s, g (g s) = g s) ∧ Reading p (graph g) = Reading p P := by
  obtain ⟨g,valid,idem,_,same⟩ := realize det (interpret det ok)
  exact ⟨g,valid,idem,same⟩

end LiveStates

#print axioms LiveStates.single
#print axioms LiveStates.point
#print axioms LiveStates.interpret
#print axioms LiveStates.select
#print axioms LiveStates.certify
#print axioms LiveStates.realize
#print axioms LiveStates.criterion
#print axioms LiveStates.normalize
