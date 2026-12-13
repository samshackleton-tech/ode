import Std

/-! Start takes a byte. The transition and readout are relations, so
nothing here presumes that evaluating an operation always succeeds. -/
namespace OneAnswer

abbrev B := BitVec 8

structure Steps (S : Type) where
  start : B → S → Prop
  feed : S → B → S → Prop
  readout : S → B → Prop

variable {S : Type} {p : Steps S}

structure Determined (p : Steps S) : Prop where
  start : ∀ {a s t}, p.start a s → p.start a t → s = t
  feed : ∀ {s b t u}, p.feed s b t → p.feed s b u → t = u
  readout : ∀ {s a b}, p.readout s a → p.readout s b → a = b

def Last (p : Steps S) (s : S) (b y : B) := ∃ t, p.feed s b t ∧ p.readout t y

def Triples (p : Steps S) :=
  ∀ a b c, ∃ s t, p.start a s ∧ p.feed s b t ∧ Last p t c (a ^^^ b ^^^ c)

def Probe (p : Steps S) (y : B) := ∃ s, p.start 0 s ∧ Last p s 0 y

structure Law (p : Steps S) (R : S → B → Prop) : Prop where
  start : ∀ a, ∃ s, p.start a s ∧ R s a
  feed : ∀ s a b, R s a → ∃ t, p.feed s b t ∧ R t (a ^^^ b)
  readout : ∀ s a, R s a → p.readout s a

/-- k is a fixed error per update, expressed in checksum coordinates. -/
structure Form (p : Steps S) (k : B) (q : S → B) : Prop where
  start : ∀ a, ∃ s, p.start a s ∧ q s = a
  feed : ∀ s b, ∃ t, p.feed s b t ∧ q t = k ^^^ q s ^^^ b
  readout : ∀ s, p.readout s (q s)

theorem Determined.last (d : Determined p) {s : S} {b x y : B}
    (a : Last p s b x) (c : Last p s b y) : x = y := by
  obtain ⟨_,u,v⟩ := a
  obtain ⟨_,w,z⟩ := c
  cases d.feed u w
  exact d.readout v z

theorem Determined.probe (d : Determined p) {x y : B} (a : Probe p x) (b : Probe p y) : x = y := by
  obtain ⟨_,first,u⟩ := a
  obtain ⟨_,second,v⟩ := b
  cases d.start first second
  exact d.last u v

private theorem cancel (k x : B) : k ^^^ (k ^^^ x) = x := by
  rw [← BitVec.xor_assoc]; simp

/-- A relation on two byte sets covers every state if every byte has
a state and two different bytes never share a state. -/
theorem full (R : B → B → Prop) (one : ∀ x, ∃ s, R s x)
    (unique : ∀ {s x y}, R s x → R s y → x = y) : ∀ s, ∃ x, R s x := by
  let enc := fun i : Fin 256 => Classical.choose (one (BitVec.ofFin i))
  have atI (i : Fin 256) : R (enc i) (BitVec.ofFin i) := Classical.choose_spec (one _)
  let all := List.finRange 256
  have nd : (all.map enc).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange 256)
    intro i j ne h
    have eq := unique (atI i) (show R (enc i) (BitVec.ofFin j) by rw [h]; exact atI j)
    exact ne (congrArg BitVec.toFin eq)
  intro s
  by_cases inside : s ∈ all.map enc
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp inside
    exact ⟨_,atI i⟩
  have tooMany := List.nodup_cons.mpr ⟨inside,nd⟩
  have cover : s :: all.map enc ⊆ all.map BitVec.ofFin := by
    intro a _; exact List.mem_map.mpr ⟨a.toFin, List.mem_finRange _, rfl⟩
  have impossible := tooMany.length_le_of_subset cover
  simp only [List.length_cons, List.length_map] at impossible
  exact False.elim (Nat.not_succ_le_self _ impossible)

section Tight
variable {r : Steps B}

/-- Storage after starting at zero and feeding x. Probe this state
with any further byte to recover x XOR that byte. -/
private def Mid (r : Steps B) (s x : B) := ∃ t, r.start 0 t ∧ r.feed t x s

private theorem extension (d : Determined r) (good : Triples r)
    {s x : B} (h : Mid r s x) (c : B) : Last r s c (x ^^^ c) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,_,j,k,endAt⟩ := good 0 x c
  cases d.start a j
  cases d.feed b k
  simpa using endAt

private theorem coordinate (d : Determined r) (good : Triples r) :
    ∃ index : B → B, ∀ s, Mid r s (index s) ∧ ∀ b, Last r s b (index s ^^^ b) := by
  have covers : ∀ s, ∃ x, Mid r s x := by
    apply full
    · intro x
      obtain ⟨_,s,h,u,_⟩ := good 0 x 0
      exact ⟨s,_,h,u⟩
    · intro s x y a b
      simpa using d.last (extension d good a 0) (extension d good b 0)
  refine ⟨fun s => Classical.choose (covers s), ?_⟩
  intro s
  have h := Classical.choose_spec (covers s)
  exact ⟨h,extension d good h⟩

/-- Three-byte correctness alone makes every operation total. There is
one byte of freedom: it is added by XOR on each feed, so it cancels on
two consecutive feeds. -/
theorem normal (d : Determined r) (good : Triples r) :
    ∃ k q, Form r k q := by
  obtain ⟨index,coords⟩ := coordinate d good
  obtain ⟨z,_,zero,_,_⟩ := good 0 0 0
  let k := index z
  let q := fun s => k ^^^ index s
  have showValue (s : B) : r.readout s (q s) := by
    obtain ⟨u,first,step⟩ := (coords s).1
    obtain ⟨_,step',out⟩ := (coords z).2 (index s)
    cases d.start zero first
    cases d.feed step step'
    exact out
  refine ⟨k,q,?_,?_,showValue⟩
  · intro a
    obtain ⟨s,t,init,feed,last⟩ := good a 0 0
    have endAt : index t = a := by simpa using d.last ((coords t).2 0) last
    have back : index s = k ^^^ a := by
      have eq := d.last ((coords s).2 0) (show Last r s 0 (q t) from ⟨t,feed,showValue t⟩)
      simpa [q,endAt] using eq
    exact ⟨s,init,by rw [show q s = k ^^^ index s from rfl, back, cancel]⟩
  · intro s b
    obtain ⟨t,step,answer⟩ := (coords s).2 b
    refine ⟨t,step,?_⟩
    rw [d.readout (showValue t) answer, show q s = k ^^^ index s from rfl, cancel]

/-- The readout is a two-sided inverse of start. -/
theorem inverse {k : B} {q : B → B} (d : Determined r) (h : Form r k q) (x s : B) :
    r.start x s ↔ q s = x := by
  have atS : ∀ t, r.start (q t) t := by
    have any (a : B) : ∃ b, q b = a ∧ r.start a b := by
      obtain ⟨b,ok,eq⟩ := h.start a; exact ⟨b,eq,ok⟩
    intro t
    obtain ⟨_,eq,started⟩ := full (fun b a => q b = a ∧ r.start a b) any
      (fun u v => u.1.symm.trans v.1) t
    exact eq.symm ▸ started
  constructor
  · intro yes
    obtain ⟨_,started,eq⟩ := h.start x
    cases d.start yes started
    exact eq
  · rintro rfl; exact atS s

end Tight

variable {k : B} {q : S → B}

theorem Form.triples (h : Form p k q) : Triples p := by
  intro a b c
  obtain ⟨s,first,v⟩ := h.start a
  obtain ⟨t,next,w⟩ := h.feed s b
  obtain ⟨u,last,z⟩ := h.feed t c
  rw [w,v, ← BitVec.xor_assoc k (k ^^^ a) b, cancel] at z
  exact ⟨s,t,first,next,u,last,by rw [← z]; exact h.readout u⟩

theorem Form.probe (h : Form p k q) : Probe p k := by
  obtain ⟨s,first,v⟩ := h.start 0
  obtain ⟨t,next,w⟩ := h.feed s 0
  have eq : q t = k := by simp [w,v]
  exact ⟨s,first,t,next,by rw [← eq]; exact h.readout t⟩

theorem Form.correct (h : Form p 0 q) : Law p (fun s x => q s = x) := by
  refine ⟨h.start, ?_, ?_⟩
  · rintro s _ b rfl
    obtain ⟨t,u,v⟩ := h.feed s b
    exact ⟨t,u,by simpa using v⟩
  · rintro s _ rfl; exact h.readout s

theorem Law.probe {R : S → B → Prop} (h : Law p R) : Probe p 0 := by
  obtain ⟨s,init,x⟩ := h.start 0
  obtain ⟨t,step,y⟩ := h.feed s 0 0 x
  exact ⟨s,init,t,step,by simpa using h.readout _ _ y⟩

/-- The same relation works throughout if and only if the extra
observation is zero. No search for a relation is needed. -/
theorem qualify {r : Steps B} (d : Determined r) (good : Triples r) :
    (∃ R, Law r R) ↔ Probe r 0 := by
  constructor
  · rintro ⟨_,law⟩; exact law.probe
  · intro observation
    obtain ⟨k,q,h⟩ := normal d good
    cases d.probe h.probe observation
    exact ⟨_,h.correct⟩

/-- Whenever a relation exists, it is exactly the readout graph. -/
theorem unique {r : Steps B} (d : Determined r) {R : B → B → Prop} (h : Law r R) (s x : B) :
    R s x ↔ r.readout s x := by
  have covers : ∀ t, ∃ y, R t y := by
    apply full
    · intro y
      obtain ⟨u,_,eq⟩ := h.start y; exact ⟨u,eq⟩
    · exact fun a b => d.readout (h.readout _ _ a) (h.readout _ _ b)
  refine ⟨h.readout s x, ?_⟩
  intro observed
  obtain ⟨y,atS⟩ := covers s
  cases d.readout observed (h.readout _ _ atS)
  exact atS

theorem observe {r : Steps B} (d : Determined r) (good : Triples r) :
    ∃ k, Probe r k ∧ ∀ y, Probe r y → y = k := by
  obtain ⟨k,_,h⟩ := normal d good
  exact ⟨k,h.probe,fun _ v => d.probe v h.probe⟩

/-- The prediction applies also to partial operations. On a successful
set of triples no input remains outside any of their domains. -/
theorem form_iff {r : Steps B} (d : Determined r) : Triples r ↔ ∃ k q, Form r k q :=
  ⟨normal d, fun ⟨_,_,h⟩ => h.triples⟩

/-- A nonempty input has a first byte and then any number of feeds. -/
def More (p : Steps S) : S → List B → B → Prop
  | s, [], y => p.readout s y
  | s, b::bs, y => ∃ t, p.feed s b t ∧ More p t bs y

def Answer (p : Steps S) (a : B) (bs : List B) (y : B) :=
  ∃ s, p.start a s ∧ More p s bs y

private theorem shift (bs : List B) (k a : B) :
    bs.foldl (· ^^^ ·) (k ^^^ a) = k ^^^ bs.foldl (· ^^^ ·) a := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, BitVec.xor_assoc, ih]

private theorem zeroOnLeft (x : B) : (0 : B) ^^^ x = x := by simp

private theorem more (d : Determined p) (h : Form p k q) (s : S) (bs : List B) (y : B) :
    More p s bs y ↔ y = (if bs.length % 2 = 0 then 0 else k) ^^^ bs.foldl (· ^^^ ·) (q s) := by
  induction bs generalizing s with
  | nil =>
    simp only [More, List.length_nil, List.foldl_nil, Nat.zero_mod, ite_true, zeroOnLeft]
    exact ⟨fun a => d.readout a (h.readout s), by rintro rfl; exact h.readout s⟩
  | cons b bs ih =>
    obtain ⟨t,next,eq⟩ := h.feed s b
    have reduced : More p s (b::bs) y ↔ More p t bs y := by
      constructor
      · rintro ⟨u,step,ans⟩; cases d.feed step next; exact ans
      · intro ans; exact ⟨_,next,ans⟩
    rw [reduced, ih, eq, BitVec.xor_assoc, shift, List.length_cons, List.foldl_cons]
    by_cases parity : bs.length % 2 = 0
    · rw [ite_eq_left parity, ite_eq_right (by omega : ¬ (bs.length+1)%2 = 0), zeroOnLeft]
    · rw [ite_eq_right parity, ite_eq_left (by omega : (bs.length+1)%2 = 0), cancel, zeroOnLeft]

theorem allLengths {r : Steps B} (d : Determined r) (good : Triples r) (obs : Probe r k)
    (a : B) (bs : List B) (y : B) :
    Answer r a bs y ↔ y = (if bs.length % 2 = 0 then 0 else k) ^^^ bs.foldl (· ^^^ ·) a := by
  obtain ⟨err,read,h⟩ := normal d good
  cases d.probe obs h.probe
  obtain ⟨s,start,eq⟩ := h.start a
  rw [← eq]
  constructor
  · rintro ⟨t,init,run⟩
    rw [eq] at init
    cases d.start init start
    exact (more d h _ _ y).mp run
  · intro desired
    exact ⟨s,by rw [eq]; exact start,(more d h _ _ y).mpr desired⟩


end OneAnswer

#print axioms OneAnswer.Determined.last
#print axioms OneAnswer.Determined.probe
#print axioms OneAnswer.full
#print axioms OneAnswer.normal
#print axioms OneAnswer.inverse
#print axioms OneAnswer.Form.triples
#print axioms OneAnswer.Form.probe
#print axioms OneAnswer.Form.correct
#print axioms OneAnswer.Law.probe
#print axioms OneAnswer.qualify
#print axioms OneAnswer.unique
#print axioms OneAnswer.observe
#print axioms OneAnswer.form_iff
#print axioms OneAnswer.allLengths
