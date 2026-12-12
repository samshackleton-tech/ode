import SessionClient

/-! The caller can switch services while a checksum is live. It needs the
old answer across the new start, but neither layout nor input history.
The original contract covers fresh sessions only. -/
namespace Session
open Ode

/-- The caller may select the next service based on an earlier answer. -/
inductive Journey (I : Type) where
  | stop
  | feed (b : B) (tail : Journey I)
  | query (resume : B → Journey I)
  | move (next : I) (tail : Journey I)

variable {I : Type} {service : I → Kit}

/-- Each call gets the preceding return state. When moving, the caller
remembers the old query's actual result across the new start. No argument
register is presumed to survive that call. -/
def route (service : I → Kit) : Journey I → I → State → Bool → B → Prop
  | .stop, _, _, _, _ => True
  | .feed b more, i, s, side, x =>
    Call (service i) (service i).feed (push side b) s fun t =>
      route service more i t (!side) (x ^^^ b)
  | .query resume, i, s, side, x =>
    Call (service i) (service i).query (ask side) s fun t =>
      t.reg 0 = x.toNat ∧ route service (resume (BitVec.ofNat 8 (t.reg 0))) i t side x
  | .move j more, i, s, side, x =>
    Call (service i) (service i).query (ask side) s fun t =>
      t.reg 0 = x.toNat ∧ Call (service j) (service j).start begin t fun u =>
        Call (service j) (service j).feed (push false (BitVec.ofNat 8 (t.reg 0))) u fun v =>
          route service more j v true x

/-- What the current service has to do, ending at the next handover. -/
private def segment : Journey I → Plan
  | .stop => .stop
  | .feed b more => .feed b (segment more)
  | .query resume => .query fun x => segment (resume x)
  | .move _ _ => .query fun _ => .stop

/-- A proof for just the first segment suffices. Each move starts a
new ordinary plan, with one input before its first segment. -/
private theorem extend (h : ∀ i, Agreement (service i)) (plan : Journey I) :
    ∀ i s side x, follows (service i) (segment plan) s side x → route service plan i s side x := by
  induction plan with
  | stop => simp [route]
  | feed b tail ih =>
    intro i s side x old
    rw [segment, follows] at old
    rw [route]
    exact old.bind fun t _ _ rest => ih i t _ _ rest
  | query resume ih =>
    intro i s side x old
    rw [segment, follows] at old
    rw [route]
    exact old.bind fun t _ _ answer => ⟨answer.1, ih _ i t side x answer.2⟩
  | move j more ih =>
    intro i s side x old
    rw [segment, follows] at old
    rw [route]
    apply old.bind
    intro t ready _ answer
    let saved := BitVec.ofNat 8 (t.reg 0)
    have same : saved = x := by simp [saved, answer.1]
    refine ⟨answer.1, ?_⟩
    apply (h j t ready (.feed saved (segment more))).bind
    intro u _ _ first
    rw [follows] at first
    apply first.bind
    intro v _ _ rest
    apply ih j v true x
    simpa [same] using rest

/-- The entire functional premise is the old agreement at each index. -/
theorem switches (h : ∀ i, Agreement (service i)) (i : I) (s : State) (ready : Ready s)
    (plan : Journey I) :
    Call (service i) (service i).start begin s (fun t => route service plan i t false 0) :=
  (h i s ready (segment plan)).bind fun t _ _ rest => extend h plan i t false 0 rest

/-- One deployment also requires one machine, one program world and the
original trace property for each operation. Different plans can give
different traces. -/
def Deployment (service : I → Kit) : Prop :=
  (∀ i j, (service i).arm = (service j).arm ∧ (service i).world = (service j).world) ∧
  (∀ i, Delivery (service i)) ∧
  ∀ i s, Ready s → ∀ plan, Call (service i) (service i).start begin s
    (fun t => route service plan i t false 0)

theorem deploy (same : ∀ i j, (service i).arm = (service j).arm ∧ (service i).world = (service j).world)
    (h : ∀ i, Delivery (service i)) : Deployment service :=
  ⟨same, h, switches fun i => (h i).1⟩

end Session

#print axioms Session.switches
#print axioms Session.deploy
