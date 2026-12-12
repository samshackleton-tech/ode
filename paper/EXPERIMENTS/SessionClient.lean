import XorClient
import SoundTop

/-! An exclusive client of three machine operations. The external caller
chooses the next action and sets up the ABI. Every operation must run to
return, under the specified permissions, from the preceding memory.
The client does not select a representation or use a supplier equation. -/
namespace Session
open Ode
abbrev B := Checksum.Byte

structure Entry where
  p : Program
  c : Contract

structure Kit where
  arm : Bool
  world : List Program
  start : Entry
  feed : Entry
  query : Entry

def addr (side : Bool) : Nat := if side then 1025 else 1024

def cell (s : State) (side : Bool) : B := BitVec.ofFin (s.mem (addr side))

def arg0 (arm : Bool) : Nat := if arm then 0 else 7
def arg1 (arm : Bool) : Nat := if arm then 1 else 6

def top (arm : Bool) : Nat := if arm then 2048 else 2040

/-- The x86 return slot stays ready. On Arm we supply the link in x30.
The two arrangements work with the same starting memory. -/
def Ready (s : State) : Prop := (∀ r, s.reg r < M64) ∧ load s.mem 2040 8 = 3072

def fresh (m : Nat → Ode.Byte) : State :=
  { reg := fun _ => 0, rip := 3072, mem := store m 2040 3072 8,
    data := fun _ => 0, vec := fun _ _ => 0, cf := false, zf := false }

theorem available (m : Nat → Ode.Byte) : Ready (fresh m) := by
  refine ⟨fun _ => by change 0 < M64; decide, ?_⟩
  simp only [fresh]
  rw [load_store_same] <;> decide

structure Args where
  a : Nat
  b : Nat
  x : Nat
  src : Option Nat
  dst : Option Nat

def begin : Args := ⟨addr false, 0, 0, none, some (addr false)⟩

def push (side : Bool) (b : B) : Args :=
  ⟨addr (!side), addr side, b.toNat, some (addr side), some (addr (!side))⟩

def ask (side : Bool) : Args := ⟨addr side, 0, 0, some (addr side), none⟩

def enter (arm : Bool) (p : Program) (a : Args) (s : State) : State :=
  { s with rip := p.base, reg := fun r =>
      if r = RSP then top arm else if r = LINK then 3072 else
      if r = arg0 arm then a.a else if r = arg1 arm then a.b else
      if r = 2 then a.x else s.reg r }

def Access (arm : Bool) (a : Args) (perm : Perm) : Prop :=
  (∀ i, perm.read i = true ↔ a.src = some i ∨ (arm = false ∧ 2040 ≤ i ∧ i < 2048)) ∧
  (∀ i, perm.write i = true ↔ a.dst = some i)

/-- Both the original machine postcondition and what the client needs
for its next action. A query has no destination, so preserves every byte. -/
def Call (k : Kit) (e : Entry) (a : Args) (s : State) (next : State → Prop) : Prop :=
  let i := enter k.arm e.p a s
  findProgram k.world e.p.name = some e.p ∧ Loaded [] i ∧ e.c.clear k.world [] i ∧ e.c.pre e.p i ∧
  Access k.arm a (e.c.perm [] i) ∧ RunsPlain k.world (e.c.perm [] i) e.p
    (fun t => e.c.post [] i t ∧ t.rip = 3072 ∧ t.reg RSP = 2048 ∧ Ready t ∧
      (∀ j, a.dst ≠ some j → t.mem j = s.mem j) ∧ next t) i

theorem Call.bind {k : Kit} {e : Entry} {a : Args} {s : State} {P Q : State → Prop}
    (h : Call k e a s P)
    (step : ∀ t, Ready t → (∀ j, a.dst ≠ some j → t.mem j = s.mem j) → P t → Q t) :
    Call k e a s Q := by
  obtain ⟨loc, l, c, pre, access, run⟩ := h
  refine ⟨loc, l, c, pre, access, runsPlain_mono ?_ run⟩
  rintro t ⟨post, back, sp, ready, frame, after⟩
  exact ⟨post, back, sp, ready, frame, step t ready frame after⟩

/-- The three local obligations all refer to the same representation. -/
structure Joint (k : Kit) (r : B → B → Prop) : Prop where
  start : ∀ s, Ready s → Call k k.start begin s (fun t => r (cell t false) 0)
  feed : ∀ s side x b, Ready s → r (cell s side) x →
    Call k k.feed (push side b) s (fun t => r (cell t (!side)) (x ^^^ b))
  query : ∀ s side x, Ready s → r (cell s side) x →
    Call k k.query (ask side) s (fun t => t.reg 0 = x.toNat)

/-- A finite plan can ask again, stop or feed a byte. The continuation
of a query can depend on the actual byte returned by the machine. -/
inductive Plan where
  | stop
  | feed (b : B) (tail : Plan)
  | query (resume : B → Plan)

def follows (k : Kit) : Plan → State → Bool → B → Prop
  | .stop, _, _, _ => True
  | .feed b more, s, side, x =>
    Call k k.feed (push side b) s (fun t => follows k more t (!side) (x ^^^ b))
  | .query resume, s, side, x =>
    Call k k.query (ask side) s (fun t => t.reg 0 = x.toNat ∧
      follows k (resume (BitVec.ofNat 8 (t.reg 0))) t side x)

def Agreement (k : Kit) : Prop :=
  ∀ s, Ready s → ∀ plan, Call k k.start begin s (fun t => follows k plan t false 0)

theorem joint {k : Kit} {r} (h : Joint k r) : Agreement k := by
  intro initial ready plan
  apply (h.start initial ready).bind
  intro s hs frame0 atStart
  suffices ∀ side x, r (cell s side) x → follows k plan s side x from this false 0 atStart
  clear atStart frame0
  induction plan generalizing s with
  | stop => intros; trivial
  | feed b tail ih =>
    intro side x hx
    exact (h.feed s side x b hs hx).bind (fun t ht _ next => ih t ht _ _ next)
  | query resume ih =>
    intro side x hx
    apply (h.query s side x hs hx).bind
    intro t ht frame ret
    refine ⟨ret, ih _ t ht _ _ ?_⟩
    unfold cell
    rw [frame _ (by simp [ask])]
    exact hx

/-- For operations defined on every byte, the earlier abstract client
supplies the common relation from the history law. -/
structure Implements (k : Kit) (op : Checksum.Ops B) : Prop where
  start : ∀ s, Ready s → Call k k.start begin s (fun t => cell t false = op.init)
  feed : ∀ s side b, Ready s → Call k k.feed (push side b) s
    (fun t => cell t (!side) = op.update (cell s side) b)
  query : ∀ s side, Ready s → Call k k.query (ask side) s
    (fun t => t.reg 0 = (op.finish (cell s side)).toNat)

theorem close {k : Kit} {op : Checksum.Ops B} (machine : Implements k op)
    (law : Checksum.Correct op) : Agreement k := by
  obtain ⟨r, h⟩ := Checksum.history_iff.mp law
  apply joint (r := r)
  constructor
  · intro s ready
    exact (machine.start s ready).bind fun t _ _ eq => by rw [eq]; exact h.start
  · intro s side x b ready hx
    exact (machine.feed s side b ready).bind fun t _ _ eq => by rw [eq]; exact h.step _ _ b hx
  · intro s side x ready hx
    exact (machine.query s side ready).bind fun t _ _ eq => by rw [eq, h.observe _ _ hx]

/-- Compare two calls at the same placement with the same trace so far.
The storage contents and the input byte may differ. A client may of
course choose different *future* calls in response to different answers. -/
def SameTrace (k : Kit) (e : Entry) (a b : Args) : Prop :=
  ∀ s t, Ready s → Ready t → s.data = t.data → s.trace = t.trace →
    ∀ u v, EndsP k.world e.p (enter k.arm e.p a s).plain u →
      EndsP k.world e.p (enter k.arm e.p b t).plain v → u.trace = v.trace

def Delivery (k : Kit) : Prop :=
  Agreement k ∧ SameTrace k k.start begin begin ∧
  (∀ side b b', SameTrace k k.feed (push side b) (push side b')) ∧
  ∀ side, SameTrace k k.query (ask side) (ask side)

end Session

#print axioms Session.available
#print axioms Session.Call.bind
#print axioms Session.joint
#print axioms Session.close
