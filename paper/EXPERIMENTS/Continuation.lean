import Std

/-! A caller can feed an input or ask about the prefix so far. The query
does not change the state. What information must a message carry to let
a different implementation continue? No representation appears here. -/
namespace Continuation

variable {A B M : Type} {f : List A → B} {x y : List A} {send : List A → M}

/-- Equality of residuals: any further input gives equal replies. -/
def Same (f : List A → B) (x y : List A) : Prop := ∀ z, f (x ++ z) = f (y ++ z)

theorem Same.now (h : Same f x y) : f x = f y := by simpa using h []

theorem Same.append (h : Same f x y) (u : List A) : Same f (x ++ u) (y ++ u) := by
  intro z; simpa using h (u ++ z)

/-- One live session. A plan can remember replies in its continuation,
including when it chooses to start over with an empty history. -/
inductive Plan (A B M : Type) where
  | done (message : M)
  | feed (a : A) (more : Plan A B M)
  | ask (next : B → Plan A B M)
  | restart (more : Plan A B M)

def Plan.run (p : Plan A B M) (f : List A → B) (x : List A) : M :=
  match p with
  | .done m => m
  | .feed a more => more.run f (x ++ [a])
  | .ask next => (next (f x)).run f x
  | .restart more => more.run f []

theorem Same.run (h : Same f x y) (p : Plan A B M) : p.run f x = p.run f y := by
  induction p generalizing x y with
  | done | restart => rfl
  | feed a _ ih => exact ih (h.append [a])
  | ask next ih => simp only [Plan.run, h.now]; exact ih _ h

def after : List A → Plan A B B
  | [] => .ask .done
  | a :: more => .feed a (after more)

theorem read_after (f : List A → B) (x z : List A) : (after z).run f x = f (x ++ z) := by
  induction z generalizing x with
  | nil => simp [after, Plan.run]
  | cons a z ih => simp [after, Plan.run, ih]

theorem adaptive : Same f x y ↔ ∀ (N : Type) (p : Plan A B N), p.run f x = p.run f y := by
  refine ⟨fun h _ p => h.run p, ?_⟩
  intro h z
  simpa only [read_after] using h B (after z)

/-- A message must not identify two prefixes with different futures. -/
def Sufficient (f : List A → B) (send : List A → M) : Prop :=
  ∀ x y, send x = send y → Same f x y

/-- Also remove every distinction the continuation does not need. -/
def Exact (f : List A → B) (send : List A → M) : Prop :=
  ∀ x y, send x = send y ↔ Same f x y

/-- A fresh receiver can replay one representative of a message. This
existence argument uses choice; it is not a decoder implementation. -/
theorem restart_iff : Sufficient f send ↔
    ∃ restore : M → List A, ∀ x, Same f (restore (send x)) x := by
  constructor
  · intro enough
    classical
    let pick (m : M) := if h : ∃ x, send x = m then h.choose else []
    refine ⟨pick, fun x => enough _ _ ?_⟩
    have existsX : ∃ y, send y = send x := ⟨x, rfl⟩
    unfold pick; rw [dite_eq_left existsX]
    exact existsX.choose_spec
  · rintro ⟨restore, ok⟩ x y eq z
    rw [← ok x z, eq, ok y z]

/-- Arbitrary decoding does not lower the information requirement. -/
theorem message_iff : Sufficient f send ↔
    ∃ receive : M → List A → B, ∀ x z, receive (send x) z = f (x ++ z) := by
  constructor
  · intro enough
    obtain ⟨restore, ok⟩ := restart_iff.mp enough
    exact ⟨fun m z => f (restore m ++ z), ok⟩
  · rintro ⟨receive, ok⟩ x y eq z
    rw [← ok x z, eq, ok y z]

/-- Exactly the required distinctions are those common to all messages
that suffice. Convert the message without obtaining the original prefix. -/
theorem minimum : Exact f send ↔ Sufficient f send ∧
    ∀ (N : Type) (other : List A → N), Sufficient f other →
      ∃ convert : N → M, ∀ x, convert (other x) = send x := by
  constructor
  · intro exactness
    refine ⟨fun x y => (exactness x y).mp, ?_⟩
    intro N other enough
    obtain ⟨restore, ok⟩ := restart_iff.mp enough
    exact ⟨fun m => send (restore m), fun x => (exactness _ _).mpr (ok x)⟩
  · rintro ⟨enough, factor⟩ x y
    refine ⟨enough x y, ?_⟩
    intro same
    let residual := fun u z => f (u ++ z)
    have complete : Sufficient f residual := fun _ _ eq z => congrFun eq z
    obtain ⟨convert, ok⟩ := factor _ residual complete
    exact (ok x).symm.trans ((congrArg convert (funext same)).trans (ok y))

/-- An answer is itself sufficient precisely when it admits an update
using just the old answer and the next input. -/
theorem current (f : List A → B) : Sufficient f f ↔
    ∃ update : B → A → B, ∀ x a, update (f x) a = f (x ++ [a]) := by
  constructor
  · intro enough
    obtain ⟨restore, ok⟩ := restart_iff.mp enough
    exact ⟨fun b a => f (restore b ++ [a]), fun x a => ok x [a]⟩
  · rintro ⟨update, step⟩ x y eq z
    induction z generalizing x y with
    | nil => simpa using eq
    | cons a z ih =>
      have more : f (x ++ [a]) = f (y ++ [a]) := by rw [← step, eq, step]
      simpa using ih _ _ more

/-- Count messages by exhibiting mutually distinguishable prefixes. -/
theorem count {I : Type} (enough : Sufficient f send) (exampleFor : I → List A)
    (sep : ∀ i j, Same f (exampleFor i) (exampleFor j) → i = j)
    (indices : List I) (nd : indices.Nodup)
    (choices : List M) (cover : ∀ i, send (exampleFor i) ∈ choices) :
    indices.length ≤ choices.length := by
  have diff : (indices.map (send ∘ exampleFor)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (sep _ _ (enough _ _ eq))) nd
  have sub : indices.map (send ∘ exampleFor) ⊆ choices := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact cover i
  simpa only [List.length_map] using diff.length_le_of_subset sub

/-- A late sender starts with one live session, no record of the prefix
and just the given operations. The answer now cannot distinguish three
cases. If every first feed merges two of them, even destructive probing
cannot recover all the required distinctions. -/
theorem blocked (x y z : List A) (a : f x = f z) (b : f y = f z)
    (xz : ¬ Same f x z) (yz : ¬ Same f y z)
    (merge : ∀ c, Same f (x ++ [c]) (z ++ [c]) ∨ Same f (y ++ [c]) (z ++ [c]))
    (plan : Plan A B M) : ¬ Sufficient f (plan.run f) := by
  intro enough
  suffices plan.run f x = plan.run f z ∨ plan.run f y = plan.run f z from
    this.elim (fun e => xz (enough x z e)) (fun e => yz (enough y z e))
  clear enough
  induction plan with
  | done | restart => exact Or.inl rfl
  | ask next ih => simp only [Plan.run, a, b]; exact ih _
  | feed c more _ => exact (merge c).imp (fun h => h.run more) (fun h => h.run more)

end Continuation

#print axioms Continuation.Same.now
#print axioms Continuation.Same.append
#print axioms Continuation.Same.run
#print axioms Continuation.read_after
#print axioms Continuation.adaptive
#print axioms Continuation.restart_iff
#print axioms Continuation.message_iff
#print axioms Continuation.minimum
#print axioms Continuation.current
#print axioms Continuation.count
#print axioms Continuation.blocked
