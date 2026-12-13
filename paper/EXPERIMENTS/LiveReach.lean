import LiveStates

/-! How much storage must the proof keep? Use partial step relations,
with a first byte required to start. No bound on the storage type. -/
namespace LiveStates
open OneAnswer

variable {S : Type} {p : Steps S} {P : MapOn S} {R : S → B → Prop}
variable {s : S} {x : B}

/-- Every nonempty input has an answer, and only the right one. -/
def Correct (p : Steps S) := ∀ a bs y, Answer p a bs y ↔ y = bs.foldl (· ^^^ ·) a

def Future (p : Steps S) (s : S) (x : B) :=
  ∀ bs y, More p s bs y ↔ y = bs.foldl (· ^^^ ·) x

inductive Reached (p : Steps S) : S → B → Prop where
  | first {s : S} {x : B} : p.start x s → Reached p s x
  | after {s t : S} {x b : B} : Reached p s x → p.feed s b t → Reached p t (x ^^^ b)

theorem now (live : Future p s x) : p.readout s x := (live [] x).mpr rfl

/-- The reply on a one-byte continuation supplies an actual feed. At
that same successor, every longer continuation now works. -/
theorem advance (det : Determined p) (live : Future p s x) (b : B) :
    ∃ t, p.feed s b t ∧ Future p t (x ^^^ b) := by
  obtain ⟨t,f,_⟩ := (live [b] (x ^^^ b)).mpr rfl
  refine ⟨t,f,?_⟩
  intro bs y
  change _ ↔ y = (b::bs).foldl (· ^^^ ·) x
  rw [← live]
  constructor
  · exact fun r => ⟨t,f,r⟩
  · rintro ⟨u,g,r⟩; cases det.feed f g; exact r

theorem largest (det : Determined p) (ok : Correct p) : Law p (Future p) := by
  refine ⟨?_,fun _ _ b h => advance det h b,fun _ _ h => now h⟩
  intro a
  obtain ⟨s,i,_⟩ := (ok a [] a).mpr rfl
  refine ⟨s,i,?_⟩
  intro bs y
  rw [← ok]
  constructor
  · exact fun r => ⟨s,i,r⟩
  · rintro ⟨t,j,r⟩; cases det.start i j; exact r

theorem necessary (det : Determined p) (law : Law p R) (h : Reached p s x) : R s x := by
  induction h with
  | first i =>
    obtain ⟨_,j,r⟩ := law.start _
    cases det.start i j; exact r
  | after _ f ih =>
    obtain ⟨_,g,r⟩ := law.feed _ _ _ ih
    cases det.feed f g; exact r

theorem smallest (det : Determined p) (ok : Correct p) : Law p (Reached p) := by
  have good := largest det ok
  refine ⟨?_,?_,fun _ _ h => now (necessary det good h)⟩
  · intro a; obtain ⟨s,i,_⟩ := good.start a; exact ⟨s,i,.first i⟩
  · intro s x b h
    obtain ⟨t,f,_⟩ := good.feed _ _ b (necessary det good h)
    exact ⟨t,f,.after h f⟩

/-- Every interpretation lies between the history and future readings. -/
theorem sufficient (det : Determined p) (law : Law p R) (h : R s x) : Future p s x := by
  intro bs y
  induction bs generalizing s x with
  | nil =>
    have v := law.readout s x h
    exact ⟨fun u => det.readout u v, by rintro rfl; exact v⟩
  | cons b bs ih =>
    obtain ⟨t,f,r⟩ := law.feed s x b h
    constructor
    · rintro ⟨u,g,q⟩; cases det.feed f g; exact (ih r).mp q
    · exact fun e => ⟨t,f,(ih r).mpr e⟩

theorem correct (det : Determined p) (law : Law p R) : Correct p := by
  intro a bs y
  obtain ⟨s,i,r⟩ := law.start a
  have eq := sufficient det law r bs y
  constructor
  · rintro ⟨t,j,h⟩; cases det.start i j; exact eq.mp h
  · exact fun e => ⟨s,i,eq.mpr e⟩

theorem histories (det : Determined p) : Correct p ↔ ∃ P, Single P ∧ Four p P := by
  rw [← criterion det]
  exact ⟨fun h => ⟨_,smallest det h⟩,fun ⟨_,h⟩ => correct det h⟩

theorem required (det : Determined p) (ok : Four p P) (h : Reached p s x) :
    Keeps P s ∧ p.readout s x := necessary det (interpret det ok) h

/-- A total map need move only the states outside the history reading. -/
theorem enough (det : Determined p) (ok : Correct p) :
    ∃ g, Four p (graph g) ∧ (∀ s, g (g s) = g s) ∧
      (∀ s, g s = s ↔ ∃ x, Reached p s x) ∧ Reading p (graph g) = Reached p :=
  realize det (smallest det ok)

/-- Not only a least fixed set: there is a least possible graph. It
is the identity on reachable states and has no other results. -/
def minimumMap (p : Steps S) : MapOn S := fun s t => (∃ x, Reached p s x) ∧ t = s

theorem least (det : Determined p) (ok : Correct p) :
    Single (minimumMap p) ∧ Four p (minimumMap p) ∧
    ∀ Q, Four p Q → ∀ s t, minimumMap p s t → Q s t := by
  refine ⟨fun u v => u.2.trans v.2.symm,select det (smallest det ok) ?_ ?_,?_⟩
  · exact fun s x r t => ⟨And.right,fun e => ⟨⟨x,r⟩,e⟩⟩
  · exact fun _ _ h => h.2.symm ▸ h.1
  · rintro Q good s t ⟨⟨x,h⟩,eq⟩; exact ((required det good h).1 t).mpr eq

end LiveStates

#print axioms LiveStates.now
#print axioms LiveStates.advance
#print axioms LiveStates.largest
#print axioms LiveStates.necessary
#print axioms LiveStates.smallest
#print axioms LiveStates.sufficient
#print axioms LiveStates.correct
#print axioms LiveStates.histories
#print axioms LiveStates.required
#print axioms LiveStates.enough
#print axioms LiveStates.least
