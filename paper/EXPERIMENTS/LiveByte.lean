import LiveChoices

/-! For a single-valued map on 256 states we can drop D, or drop B
if the map has a result somewhere. At 257 states both matter. -/
namespace LiveByte
open OneAnswer LiveStates LiveChoices

variable {p : Steps B} {P : MapOn B}

theorem identity (p : Steps B) : FixStart p (graph id) ∧ FixFeed p (graph id) := by
  simp [FixStart, FixFeed, graph]

private theorem begins (det : Determined p) (a : ReadStart p) {u x} (read : p.readout u x) :
    p.start x u := by
  obtain ⟨y,i⟩ := covered det a u
  rw [(a y x).mp ⟨u,i,read⟩]; exact i

theorem fromStart (det : Determined p) (a : ReadStart p) (b : FixStart p P) : P = graph id := by
  funext s t; apply propext
  obtain ⟨x,i⟩ := covered det a s
  constructor
  · exact fun hit => det.start ((b x t).mp ⟨s,i,hit⟩) i
  · intro eq
    obtain ⟨u,j,k⟩ := (b x s).mpr i
    cases det.start i j
    rw [show t = s from eq]; exact k

/-- From one value of the map, the update equation reaches all 256
readings. Equation D therefore reaches and fixes every state. -/
theorem fromFeed (det : Determined p) (one : Single P) (somewhere : ∃ s t, P s t)
    (a : ReadStart p) (c : ReadFeed p P) (d : FixFeed p P) : P = graph id := by
  obtain ⟨s,u,edge⟩ := somewhere
  obtain ⟨x,i⟩ := covered det a u
  obtain ⟨v,j,r⟩ := (a x x).mpr rfl
  cases det.start i j
  have kept (t : B) : Keeps P t := by
    obtain ⟨y,began⟩ := covered det a t
    have aim : y = x ^^^ (x ^^^ y) := by rw [← BitVec.xor_assoc]; simp
    obtain ⟨w,step,last⟩ := (c s (x ^^^ y) y).mpr ⟨u,x,edge,r,aim⟩
    cases det.start began (begins det a last)
    obtain ⟨z,⟨m,h,f⟩,fix⟩ := (d s (x ^^^ y) t).mpr step
    obtain ⟨l,g,k⟩ := step
    cases one g h
    cases det.feed k f
    exact (point one t).mpr fix
  funext t z; exact propext (kept t z)

theorem three (det : Determined p) (one : Single P) (a : ReadStart p) (c : ReadFeed p P)
    (extra : FixStart p P ∨ ((∃ s t, P s t) ∧ FixFeed p P)) : Four p P := by
  have eq : P = graph id := by
    rcases extra with b | ⟨hit,d⟩
    · exact fromStart det a b
    · exact fromFeed det one hit a c d
  subst P
  exact ⟨a,(identity p).1,c,(identity p).2⟩

/-- Write the four tests directly on functions for examples with
total operations. -/
def table {S : Type} (i : B → S) (f : S → B → S) (r : S → B) : Steps S :=
  ⟨fun x s => s = i x,fun s b t => t = f s b,fun s x => x = r s⟩

variable {S : Type} {i : B → S} {f : S → B → S} {r : S → B} {g : S → S}

theorem determinate (i : B → S) (f : S → B → S) (r : S → B) : Determined (table i f r) :=
  ⟨fun h k => h.trans k.symm,fun h k => h.trans k.symm,fun h k => h.trans k.symm⟩

private theorem same {T : Type} {u v : T} : (∀ t, t = u ↔ t = v) ↔ u = v :=
  ⟨fun ok => (ok u).mp rfl,fun eq t => by rw [eq]⟩

theorem testA : ReadStart (table i f r) ↔ ∀ x, r (i x) = x := by
  simp [ReadStart,table,same]

theorem testB : FixStart (table i f r) (graph g) ↔ ∀ x, g (i x) = i x := by
  simp [FixStart,table,graph,same]

theorem testC : ReadFeed (table i f r) (graph g) ↔
    ∀ s b, r (f (g s) b) = r (g s) ^^^ b := by
  simp [ReadFeed,Next,table,graph,exists_and_left,same]

theorem testD : FixFeed (table i f r) (graph g) ↔
    ∀ s b, g (f (g s) b) = f (g s) b := by
  simp [FixFeed,Next,table,graph,same]

/-- A particular message gets a different answer. -/
def Wrong (p : Steps S) (a : B) (bs : List B) (y : B) :=
  Answer p a bs y ∧ y ≠ bs.foldl (· ^^^ ·) a

theorem Wrong.disproves {p : Steps S} {a bs y} (h : Wrong p a bs y) : ¬Correct p :=
  fun c => h.2 ((c a bs y).mp h.1)

/-- A and C cannot be dropped even with a prescribed identity map.
Use any encoding i with a left inverse r on the starting states. -/
theorem omitA (decodes : ∀ x, r (i x) = x) :
    let q := table (fun _ => i 0) (fun s b => i (r s ^^^ b)) r
    FixStart q (graph id) ∧ ReadFeed q (graph id) ∧ FixFeed q (graph id) ∧ Wrong q 1 [] 0 := by
  exact ⟨testB.mpr (fun _ => rfl),testC.mpr (fun _ _ => decodes _),testD.mpr (fun _ _ => rfl),
    ⟨i 0,rfl,(decodes 0).symm⟩,by decide⟩

theorem omitC (decodes : ∀ x, r (i x) = x) :
    let q := table i (fun s _ => s) r
    ReadStart q ∧ FixStart q (graph id) ∧ FixFeed q (graph id) ∧ Wrong q 0 [1] 0 := by
  exact ⟨testA.mpr decodes,testB.mpr (fun _ => rfl),testD.mpr (fun _ _ => rfl),
    ⟨i 0,rfl,i 0,rfl,(decodes 0).symm⟩,by decide⟩

/-- With a supplied map, A and C by themselves do not suffice even
at a byte. A missing map makes both C and D vacuous. -/
theorem two :
    let q := table id (fun (s : B) b => if s = 0 then b else s) id
    let collapse := fun _ : B => (0 : B)
    let empty : MapOn B := fun _ _ => False
    ReadStart q ∧ ReadFeed q (graph collapse) ∧ (∀ s, collapse (collapse s) = collapse s) ∧
      ReadFeed q empty ∧ FixFeed q empty ∧ Wrong q 1 [1] 1 := by
  refine ⟨testA.mpr (fun _ => rfl),testC.mpr ?_,fun _ => rfl,?_,?_,⟨1,rfl,1,rfl,rfl⟩,by decide⟩
  · intro s b; simp
  · simp [ReadFeed,Next]
  · simp [FixFeed,Next]

/-! One more storage value. Mark zero with the extra state. Both
that state and the ordinary zero have the same readout. -/

abbrev Extra := Option B

def value (s : Extra) := s.getD 0

def mark (x : B) : Extra := if x = 0 then none else some x

def reset (s : Extra) := some (value s)

theorem clearMark (x : B) : value (mark x) = x := by
  unfold mark; split
  · subst x; rfl
  · rfl

theorem twice (s : Extra) : reset (reset s) = reset s := rfl

/-- Without B, the start on zero can send us outside the states that
the proof covers. The next feed leaves the mark in place. -/
theorem omitB :
    let q := table mark (fun s b => s.map (· ^^^ b)) value
    ReadStart q ∧ ReadFeed q (graph reset) ∧ FixFeed q (graph reset) ∧ Wrong q 0 [1] 0 := by
  exact ⟨testA.mpr clearMark,testC.mpr (fun _ _ => rfl),testD.mpr (fun _ _ => rfl),
    ⟨none,rfl,none,rfl,rfl⟩,by decide⟩

/-- Without D, the first feed can do the same. Its own answer is
right, but there is no guarantee about the following byte. -/
theorem omitD :
    let q := table some (fun s b => s.bind (fun x => mark (x ^^^ b))) value
    ReadStart q ∧ FixStart q (graph reset) ∧ ReadFeed q (graph reset) ∧ Wrong q 0 [0,1] 0 := by
  exact ⟨testA.mpr (fun _ => rfl),testB.mpr (fun _ => rfl),testC.mpr (fun _ _ => clearMark _),
    ⟨some 0,rfl,none,rfl,none,rfl,rfl⟩,by decide⟩

/-- With one extra state either standard choice can fail on its own.
If the mark is a second live zero, the proof must keep both zeros.
If the mark is a dead end, the proof may send it to ordinary zero. -/
theorem alternatives :
    let live := table some (fun s b => mark (value s ^^^ b)) value
    let dead := table some (fun s b => s.map (· ^^^ b)) value
    (Four live (graph id) ∧ ¬Four live (restart live)) ∧
    (Four dead (restart dead) ∧ ¬Four dead (graph id)) := by
  intro live dead
  have startLive : Reached live (some 0) 0 := .first rfl
  have later : Reached live none (0 ^^^ 0) := .after startLive (b := 0) rfl
  have resetEq : restart dead = graph reset := by
    funext s t; simp [restart,graph,dead,table,reset]
  refine ⟨⟨⟨testA.mpr (fun _ => rfl),testB.mpr (fun _ => rfl),
    testC.mpr (fun _ _ => clearMark _),testD.mpr (fun _ _ => rfl)⟩,?_⟩,?_,?_⟩
  · intro ok
    have bad : none = some (0 ^^^ (0 : B)) := ((canonical (determinate _ _ _)).mp ok).2 _ _ later
    contradiction
  · rw [resetEq]
    exact ⟨testA.mpr (fun _ => rfl),testB.mpr (fun _ => rfl),
      testC.mpr (fun _ _ => rfl),testD.mpr (fun _ _ => rfl)⟩
  · intro ok
    exact absurd (show (0 : B) = 0 ^^^ 1 from testC.mp ok.c none 1) (by decide)

/-- Two extra states can play both parts at once. The inner mark is
reachable, the outer one is not. Neither standard choice suffices. -/
theorem neither :
    let key := fun s : Option Extra => s.getD none
    let q := table (fun x => some (some x))
      (fun s b => s.map (fun t => mark (value t ^^^ b))) (fun s => value (key s))
    let g := fun s => some (key s)
    (∀ s, g (g s) = g s) ∧ Four q (graph g) ∧ Correct q ∧
      ¬ Four q (graph id) ∧ ¬ Four q (restart q) := by
  intro key q g
  have det : Determined q := determinate _ _ _
  have yes : Four q (graph g) := ⟨testA.mpr (fun _ => rfl),testB.mpr (fun _ => rfl),
    testC.mpr (fun _ _ => clearMark _),testD.mpr (fun _ _ => rfl)⟩
  refine ⟨fun _ => rfl,yes,correct det (interpret det yes),?_,?_⟩
  · intro ok
    exact absurd (show (0 : B) = 0 ^^^ 1 from testC.mp ok.c none 1) (by decide)
  · intro ok
    have first : Reached q (some (some 0)) 0 := .first rfl
    have next : Reached q (some none) (0 ^^^ 0) := .after first (b := 0) rfl
    have bad : some none = some (some (0 ^^^ (0 : B))) := ((canonical det).mp ok).2 _ _ next
    cases bad

end LiveByte

#print axioms LiveByte.identity
#print axioms LiveByte.fromStart
#print axioms LiveByte.fromFeed
#print axioms LiveByte.three
#print axioms LiveByte.determinate
#print axioms LiveByte.testA
#print axioms LiveByte.testB
#print axioms LiveByte.testC
#print axioms LiveByte.testD
#print axioms LiveByte.Wrong.disproves
#print axioms LiveByte.omitA
#print axioms LiveByte.omitC
#print axioms LiveByte.two
#print axioms LiveByte.clearMark
#print axioms LiveByte.twice
#print axioms LiveByte.omitB
#print axioms LiveByte.omitD
#print axioms LiveByte.alternatives
#print axioms LiveByte.neither
