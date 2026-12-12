import Utf8Agreement

/-! Derive the state needed for a handover from the grammar, then test
what a sender can learn with one or two live sessions. -/
namespace Utf8
open Continuation

inductive Phase where
  | ready | failed | one | two | three | e0 | ed | f0 | f4
  deriving DecidableEq, Repr

/-- Number of ordinary continuation bytes still due, or a special range
on the first of them. -/
def lead (a : Octet) : Phase :=
  if a.val < 0x80 then .ready else
  if a.val < 0xC2 then .failed else
  if a.val < 0xE0 then .one else
  if a.val = 0xE0 then .e0 else
  if a.val < 0xED then .two else
  if a.val = 0xED then .ed else
  if a.val < 0xF0 then .two else
  if a.val = 0xF0 then .f0 else
  if a.val < 0xF4 then .three else
  if a.val = 0xF4 then .f4 else .failed

def expect (lo hi : Nat) (next : Phase) (a : Octet) : Phase :=
  if lo ≤ a.val ∧ a.val ≤ hi then next else .failed

def step : Phase → Octet → Phase
  | .ready => lead
  | .failed => fun _ => .failed
  | .one => expect 0x80 0xBF .ready
  | .two => expect 0x80 0xBF .one
  | .three => expect 0x80 0xBF .two
  | .e0 => expect 0xA0 0xBF .one
  | .ed => expect 0x80 0x9F .one
  | .f0 => expect 0x90 0xBF .two
  | .f4 => expect 0x80 0x8F .two

def phase (xs : List Octet) := xs.foldl step .ready

def accepts (xs : List Octet) := decide (phase xs = .ready)

/-! Give a meaning to every phase as a language of suffixes. -/
private def take (p : Octet → Prop) (rest : List Octet → Prop) (xs : List Octet) : Prop :=
  ∃ a ys, xs = a :: ys ∧ p a ∧ rest ys

private def remaining : Phase → List Octet → Prop
  | .ready => Text
  | .failed => fun _ => False
  | .one => take tail Text
  | .two => take tail (take tail Text)
  | .three => take tail (take tail (take tail Text))
  | .e0 => take (band 0xA0 0xBF) (take tail Text)
  | .ed => take (band 0x80 0x9F) (take tail Text)
  | .f0 => take (band 0x90 0xBF) (take tail (take tail Text))
  | .f4 => take (band 0x80 0x8F) (take tail (take tail Text))

private theorem first (a : Octet) (xs : List Octet) : Text (a :: xs) ↔ remaining (lead a) xs := by
  constructor
  · intro h
    cases h
    all_goals
      simp only [band] at *
      unfold lead
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
    · assumption
    · exact ⟨_, _, rfl, by assumption, by assumption⟩
    all_goals refine ⟨_, _, rfl, by assumption, _, _, rfl, by assumption, ?_⟩
    all_goals first | assumption | exact ⟨_, _, rfl, by assumption, by assumption⟩
  · unfold lead
    repeat' split
    · intro h; exact .ascii (by unfold band; omega) h
    · exact False.elim
    · rintro ⟨_, _, rfl, b, h⟩; exact .two (by unfold band; omega) b h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, h⟩; exact .e0 (by omega) b c h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, h⟩; exact .e1 (by unfold band; omega) b c h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, h⟩; exact .ed (by omega) b c h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, h⟩; exact .ee (by unfold band; omega) b c h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, _, _, rfl, d, h⟩; exact .f0 (by omega) b c d h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, _, _, rfl, d, h⟩
      exact .f1 (by unfold band; omega) b c d h
    · rintro ⟨_, _, rfl, b, _, _, rfl, c, _, _, rfl, d, h⟩; exact .f4 (by omega) b c d h
    · exact False.elim

private theorem move (lo hi : Nat) (q : Phase) (a : Octet) (xs : List Octet) :
    remaining (expect lo hi q a) xs ↔ band lo hi a ∧ remaining q xs := by
  unfold expect
  split
  · rename_i h
    exact ⟨fun t => ⟨h, t⟩, And.right⟩
  · rename_i h
    exact ⟨False.elim, fun t => h t.1⟩

private theorem take_cons (p : Octet → Prop) (r : List Octet → Prop) (a : Octet) (xs : List Octet) :
    take p r (a :: xs) ↔ p a ∧ r xs := by
  constructor
  · rintro ⟨b, ys, h, hb, hr⟩; cases h; exact ⟨hb, hr⟩
  · rintro ⟨ha, hr⟩; exact ⟨a, xs, rfl, ha, hr⟩

private theorem shift (q : Phase) (a : Octet) (xs : List Octet) :
    remaining q (a :: xs) ↔ remaining (step q a) xs := by
  cases q with
  | ready => exact first a xs
  | failed => rfl
  | _ => simp only [step, move]; exact take_cons ..

/-- The validator implements the frozen agreement on all finite inputs. -/
theorem implements : Agreement accepts := by
  suffices ∀ q xs, xs.foldl step q = Phase.ready ↔ remaining q xs by
    intro xs
    exact decide_eq_true_iff.trans (this .ready xs)
  intro q xs
  induction xs generalizing q with
  | nil => cases q <;> simp [remaining, take, Text.empty]
  | cons a xs ih => exact (ih _).trans (shift q a xs).symm

/-! Obtain the message by processing the prefix, or by asking questions
of two independent sessions that have already processed it. -/
variable {f g h : List Octet → Bool} {M : Type}

def exampleFor : Phase → List Octet
  | .ready => []
  | .failed => [0x80]
  | .one => [0xC2]
  | .two => [0xE1]
  | .three => [0xF1]
  | .e0 => [0xE0]
  | .ed => [0xED]
  | .f0 => [0xF0]
  | .f4 => [0xF4]

theorem restore (q : Phase) : phase (exampleFor q) = q := by cases q <;> decide

theorem enough (ok : Agreement f) : Sufficient f phase := by
  intro xs ys eq zs
  rw [same_answers ok implements]
  unfold phase at eq
  simp only [accepts, phase, List.foldl_append, eq]

theorem restart (ok : Agreement f) (xs : List Octet) : Same f (exampleFor (phase xs)) xs :=
  enough ok _ _ (restore _)

/-- Each plan gets one session. The first records four answers on a
single path; the second uses a different first continuation byte. -/
def low : Plan Octet Bool (Bool × Bool × Bool × Bool) :=
  .ask fun empty => .feed 0x80 (.ask fun one => .feed 0x80 (.ask fun two =>
    .feed 0x80 (.ask fun three => .done (empty, one, two, three))))

def high : Plan Octet Bool (Bool × Bool) :=
  .feed 0xA0 (.feed 0x80 (.ask fun two => .feed 0x80 (.ask fun three => .done (two, three))))

def identify (left : Bool × Bool × Bool × Bool) (right : Bool × Bool) : Phase :=
  let (complete, one, lowTwo, lowThree) := left
  let (highTwo, highThree) := right
  if complete then .ready else
  if one then .one else
  if lowTwo then (if highTwo then .two else .ed) else
  if highTwo then .e0 else
  if lowThree then (if highThree then .three else .f4) else
  if highThree then .f0 else .failed

def learn (f g : List Octet → Bool) (xs : List Octet) := identify (low.run f xs) (high.run g xs)

private theorem read_example (q : Phase) : learn accepts accepts (exampleFor q) = q := by
  cases q <;> decide

theorem two_sessions (a : Agreement f) (b : Agreement g) (xs : List Octet) :
    learn f g xs = phase xs := by
  have same : learn f g xs = learn f g (exampleFor (phase xs)) := by
    unfold learn
    rw [(restart a xs).run low, (restart b xs).run high]
  rw [same, same_answers a implements, same_answers b implements, read_example]

/-- The two old sessions and the new one need only have the same
agreement. Any later plan, including one that branches on replies,
gives the result it would have given on the original prefix. -/
theorem handover (a : Agreement f) (b : Agreement g) (c : Agreement h)
    (xs : List Octet) (p : Plan Octet Bool M) :
    p.run h (exampleFor (learn f g xs)) = p.run f xs := by
  rw [two_sessions a b, ← same_answers a c]
  exact (restart a xs).run p

/-- Equal phase means equal futures. Conversely, equal futures give
identical answers to both plans, so they must give the same phase. -/
theorem exact_phase (ok : Agreement f) : Exact f phase := by
  intro x y
  refine ⟨enough ok x y, ?_⟩
  intro same
  rw [← two_sessions ok ok x, ← two_sessions ok ok y]
  unfold learn
  rw [same.run low, same.run high]

/-- Any sufficient message determines the phase, even if it also carries
other information about the prefix. -/
theorem recover (ok : Agreement f) {send : List Octet → M} (works : Sufficient f send) :
    ∃ convert : M → Phase, ∀ xs, convert (send xs) = phase xs :=
  (minimum.mp (exact_phase ok)).2 M send works

def messages : List Phase := [.ready, .failed, .one, .two, .three, .e0, .ed, .f0, .f4]

theorem nine : messages.length = 9 ∧ messages.Nodup ∧ ∀ q, q ∈ messages := by
  refine ⟨rfl, by decide, ?_⟩
  intro q; cases q <;> decide

theorem required (ok : Agreement f) {send : List Octet → M} (works : Sufficient f send)
    (choices : List M) (cover : ∀ x, send x ∈ choices) : 9 ≤ choices.length := by
  have distinct (i j) (h : Same f (exampleFor i) (exampleFor j)) : i = j := by
    simpa only [restore] using (exact_phase ok _ _).mpr h
  exact count works exampleFor distinct messages nine.2.1 choices (fun _ => cover _)

theorem eight_fail (ok : Agreement f) (send : List Octet → Fin 8) : ¬ Sufficient f send := by
  intro h
  have length := required ok h (List.finRange 8) (fun _ => List.mem_finRange _)
  simp at length

/-- A first feed always collapses E0 or ED into the failed case. Asking
before feeding does not distinguish either of them from failure. -/
theorem one_session (ok : Agreement f) (plan : Plan Octet Bool M) :
    ¬ Sufficient f (plan.run f) := by
  apply blocked [0xE0] [0xED] [0x80]
  · rw [same_answers ok implements]; decide
  · rw [same_answers ok implements]; decide
  · rw [← exact_phase ok]; decide
  · rw [← exact_phase ok]; decide
  · intro c
    rw [← exact_phase ok, ← exact_phase ok]
    change step .e0 c = .failed ∨ step .ed c = .failed
    simp only [step, expect]
    split <;> split <;> first | exact Or.inl rfl | exact Or.inr rfl | omega

end Utf8

#print axioms Utf8.implements
#print axioms Utf8.restore
#print axioms Utf8.enough
#print axioms Utf8.restart
#print axioms Utf8.two_sessions
#print axioms Utf8.handover
#print axioms Utf8.exact_phase
#print axioms Utf8.recover
#print axioms Utf8.nine
#print axioms Utf8.required
#print axioms Utf8.eight_fail
#print axioms Utf8.one_session

/-! Finite cross-check. The order in `messages` numbers rows only in
this test. It does not prescribe a storage layout or a message format. -/
open Utf8

#eval show IO Unit from do
  for q in messages do
    let xs := exampleFor q
    let word := if xs.isEmpty then "-" else String.intercalate "," (xs.map fun b => toString b.val)
    let (a, b, c, d) := low.run accepts xs
    let (e, f) := high.run accepts xs
    let replies := String.join ([a,b,c,d,e,f].map fun yes => if yes then "1" else "0")
    let row := String.join ((List.finRange 256).map fun x => toString (messages.idxOf (step q x)))
    IO.println s!"{repr q} {word} {replies} {row}"
