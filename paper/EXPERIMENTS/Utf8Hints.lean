import Utf8Transfer

/-! How much extra information does the *sender* need to produce one of
the nine possible messages? A hint can change which actions it takes.
The receiver still sees only the final message. -/
namespace Utf8
open Continuation

abbrev History := List Octet
variable {H M : Type} {f : History → Bool} {hint : History → H}

private theorem lower (ok : Agreement f) {send : History → M} (works : Sufficient f send)
    (choices : List M) (all : ∀ q, send (exampleFor q) ∈ choices) : 9 ≤ choices.length := by
  have distinct (i j) (h : Same f (exampleFor i) (exampleFor j)) : i = j := by
    simpa only [restore] using (exact_phase ok _ _).mpr h
  exact count works exampleFor distinct messages nine.2.1 choices all

private theorem answer (ok : Agreement f) (xs : History) : f xs = true ↔ phase xs = .ready := by
  rw [same_answers ok implements]; exact decide_eq_true_iff

/-- No session: computing a message from a hint cannot add distinctions. -/
theorem alone (ok : Agreement f) (out : H → M) (works : Sufficient f (out ∘ hint))
    (options : List H) (cover : ∀ xs, hint xs ∈ options) : 9 ≤ options.length :=
  required ok (send := hint) (fun x y eq => works x y (congrArg out eq)) options cover

/-- Two sessions: one possible hint (no information) is enough. Any
hint has at least one value, even on the empty prefix alone. -/
theorem without_hint {g : History → Bool} (a : Agreement f) (b : Agreement g)
    (options : List H) (cover : ∀ xs, hint xs ∈ options) :
    Sufficient f (learn f g) ∧ 1 ≤ options.length := by
  constructor
  · intro x y eq
    rw [two_sessions a b, two_sessions a b] at eq
    exact enough a x y eq
  · have h := List.ne_nil_of_mem (cover [])
    cases options <;> simp_all

/-! Repeating a read-only query gives no new information. Let the sender
compute any function of the hint and the Boolean answer. -/

theorem ask_cost (ok : Agreement f) (out : H → Bool → M)
    (works : Sufficient f (fun xs => out (hint xs) (f xs)))
    (options : List H) (cover : ∀ xs, hint xs ∈ options) : 8 ≤ options.length := by
  let send := fun xs => out (hint xs) (f xs)
  let choices := send (exampleFor .ready) :: options.map (fun h => out h false)
  have all (q) : send (exampleFor q) ∈ choices := by
    by_cases h : q = .ready
    · subst q; exact List.mem_cons_self ..
    have no : f (exampleFor q) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      exact h ((restore q).symm.trans ((answer ok _).mp yes))
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨_, cover (exampleFor q), by simp [send, no]⟩
  have size := lower ok works choices all
  simp only [choices, List.length_cons, List.length_map] at size
  omega

/-- Merge the two cases the query can distinguish. -/
def memo (xs : History) : Phase := if phase xs = .ready then .failed else phase xs

theorem ask_eight (ok : Agreement f) :
    messages.tail.length = 8 ∧ (∀ xs, memo xs ∈ messages.tail) ∧
    ∀ xs, (if f xs then Phase.ready else memo xs) = phase xs := by
  refine ⟨rfl, ?_, ?_⟩
  · intro xs; unfold memo; cases phase xs <;> decide
  · intro xs; simp only [memo, answer ok]; split <;> simp_all

/-! A hint selects one arbitrary adaptive plan on one live session. -/

def Guides (f : History → Bool) (hint : History → H) : Prop :=
  ∃ (M : Type) (choose : H → Plan Octet Bool M),
    Sufficient f (fun xs => (choose (hint xs)).run f xs)

private def Hard (xs : History) := phase xs ≠ .ready ∧ phase xs ≠ .one

private theorem next_three (xs : History) (h : Hard xs) (b : Octet) :
    phase (xs ++ [b]) ∈ [Phase.failed, .one, .two] := by
  rw [show phase (xs ++ [b]) = step (phase xs) b by simp [phase]]
  unfold Hard at h
  generalize phase xs = q at *
  cases q with
  | ready => exact (h.1 rfl).elim
  | one => exact (h.2 rfl).elim
  | failed => exact List.mem_cons_self ..
  | _ => simp only [step, expect]; split <;> simp

/-- All seven hard cases answer no. After the first feed only three
phases are possible. Later adaptivity cannot recover lost distinctions. -/
private theorem three (ok : Agreement f) (p : Plan Octet Bool M) :
    ∃ outputs : List M, outputs.length ≤ 3 ∧ ∀ xs, Hard xs → p.run f xs ∈ outputs := by
  induction p with
  | done m => exact ⟨[m], by simp, fun _ _ => List.mem_cons_self ..⟩
  | restart more _ => exact ⟨[more.run f []], by simp, fun _ _ => List.mem_cons_self ..⟩
  | ask next ih =>
    obtain ⟨out, size, all⟩ := ih false
    refine ⟨out, size, fun xs h => ?_⟩
    have no := Bool.eq_false_iff.mpr (mt (answer ok xs).mp h.1)
    rw [Plan.run, no]
    exact all xs h
  | feed b more _ =>
    let possible := [Phase.failed, Phase.one, Phase.two]
    refine ⟨possible.map (fun q => more.run f (exampleFor q)), by simp [possible], ?_⟩
    intro xs h
    exact List.mem_map.mpr ⟨_, next_three xs h b, (restart ok _).run more⟩

private theorem collect (ok : Agreement f) (choose : H → Plan Octet Bool M) (options : List H) :
    ∃ out : List M, out.length ≤ 3 * options.length ∧
      ∀ h ∈ options, ∀ xs, Hard xs → (choose h).run f xs ∈ out := by
  induction options with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons i is ih =>
    obtain ⟨a, size, first⟩ := three ok (choose i)
    obtain ⟨b, bound, rest⟩ := ih
    refine ⟨a ++ b, by rw [List.length_append, List.length_cons]; omega, ?_⟩
    intro j member xs hard
    rw [List.mem_append]
    rcases List.mem_cons.mp member with rfl | later
    · exact Or.inl (first xs hard)
    · exact Or.inr (rest j later xs hard)

theorem guide_cost (ok : Agreement f) (works : Guides f hint)
    (options : List H) (cover : ∀ xs, hint xs ∈ options) : 3 ≤ options.length := by
  obtain ⟨M, choose, enough⟩ := works
  let send := fun xs => (choose (hint xs)).run f xs
  obtain ⟨out, size, contains⟩ := collect ok choose options
  let all := send (exampleFor .ready) :: send (exampleFor .one) :: out
  have allNine (q) : send (exampleFor q) ∈ all := by
    by_cases ready : q = .ready
    · subst q; exact List.mem_cons_self ..
    apply List.mem_cons_of_mem
    by_cases one : q = .one
    · subst q; exact List.mem_cons_self ..
    apply List.mem_cons_of_mem
    exact contains _ (cover _) _ (by unfold Hard; rw [restore]; exact ⟨ready, one⟩)
  have d := lower ok enough all allNine
  simp only [all, List.length_cons] at d
  omega

/-! Three values suffice. A hint tells us whether the lower path, the
upper path, or the lower path interpreted for ordinary continuations
will recover the answer. A permanently failed prefix can use any path. -/
inductive Hint where
  | ordinary | upper | lower
  deriving DecidableEq, Repr

def group (bad : Hint) : Phase → Hint
  | .e0 | .f0 => .upper
  | .ed | .f4 => .lower
  | .failed => bad
  | _ => .ordinary

def saved (bad : Hint) (xs : History) := group bad (phase xs)

private def convert (out : M → Phase) : Plan Octet Bool M → Plan Octet Bool Phase
  | .done m => .done (out m)
  | .ask next => .ask fun b => convert out (next b)
  | .feed a more => .feed a (convert out more)
  | .restart more => .restart (convert out more)

/-- Run just one of the two tests. Fill in the replies we can deduce
from the hint instead of running the other test. -/
def probe : Hint → Plan Octet Bool Phase
  | .ordinary => convert (fun t => identify t (t.2.2.1, t.2.2.2)) low
  | .upper => convert (identify (false, false, false, false)) high
  | .lower => convert (fun t => identify t (false, false)) low

private theorem at_example (d : Hint) (q : Phase) :
    (probe (group d q)).run accepts (exampleFor q) = q := by
  cases q <;> cases d <;> decide

theorem guided (ok : Agreement f) (d : Hint) (xs : History) :
    (probe (saved d xs)).run f xs = phase xs := by
  rw [← (restart ok xs).run, same_answers ok implements]
  exact at_example d _

private theorem guides (ok : Agreement f) (h : History → Hint)
    (rule : ∀ xs, ∃ d, h xs = saved d xs) : Guides f h := by
  have recovers (xs : History) : (probe (h xs)).run f xs = phase xs := by
    obtain ⟨d, eq⟩ := rule xs
    rw [eq]; exact guided ok d xs
  refine ⟨Phase, probe, ?_⟩
  intro x y eq
  exact enough ok x y ((recovers x).symm.trans (eq.trans (recovers y)))

def Clean (f : History → Bool) (hint : History → H) : Prop :=
  ∀ x y, Same f x y → hint x = hint y

theorem three_suffice (ok : Agreement f) (d : Hint) :
    Guides f (saved d) ∧ Clean f (saved d) ∧
    ∀ xs, saved d xs ∈ [Hint.ordinary, .upper, .lower] := by
  refine ⟨guides ok _ (fun _ => ⟨d, rfl⟩), ?_, ?_⟩
  · intro x y same; exact congrArg (group d) ((exact_phase ok x y).mpr same)
  · intro xs; cases saved d xs <;> decide

/-- No hint that is a function of each of these two minimum hints can
suffice, even with a completely different probing algorithm. -/
theorem no_least (ok : Agreement f) (left : Hint → H) (right : Hint → H)
    (a : ∀ x, hint x = left (saved .ordinary x))
    (b : ∀ x, hint x = right (saved .upper x)) : ¬ Guides f hint := by
  intro works
  have same : left .ordinary = left .upper := calc
    left .ordinary = hint [0x80] := (a [0x80]).symm
    _ = hint [0xE0] := (b [0x80]).trans (b [0xE0]).symm
    _ = left .upper := a [0xE0]
  have short := guide_cost ok works [left .ordinary, left .lower] (by
    intro xs; rw [a]
    cases saved .ordinary xs <;> simp [same])
  contradiction

/-! A running hint is updated using just the old hint and the next input.
By `Continuation.current` this is exactly `Sufficient hint hint`. -/

private theorem append_phase (x : History) (c : Octet) :
    phase (x ++ [c]) = step (phase x) c := by simp [phase]

theorem phase_runs : Sufficient phase phase :=
  (current phase).mpr ⟨step, fun x c => (append_phase x c).symm⟩

/-- These two suffixes hide and then recover the current reply. -/
private theorem recover_answer (ok : Agreement f) (x : History) :
    f (x ++ [0xC2]) = false ∧ f ((x ++ [0xC2]) ++ [0x80]) = f x := by
  rw [same_answers ok implements]
  simp only [accepts, append_phase]
  cases phase x <;> decide

/-- A single query at handover saves no states in a running hint. -/
theorem online_ask (ok : Agreement f) (online : Sufficient hint hint) (out : H → Bool → M)
    (works : Sufficient f (fun xs => out (hint xs) (f xs))) : Sufficient f hint := by
  intro x y eq
  obtain ⟨noX, backX⟩ := recover_answer ok x
  obtain ⟨noY, backY⟩ := recover_answer ok y
  have next := works (x ++ [0xC2]) (y ++ [0xC2]) (by simp only [online x y eq [0xC2], noX, noY])
  have now := backX.symm.trans ((next [0x80]).trans backY)
  exact works x y (by simp only [eq, now])

/-- The last byte alone determines the hint. This need not distinguish
an earlier error from a special lead byte at a character boundary. -/
def mark (b : Octet) := group .ordinary (lead b)

def recent (xs : History) : Hint := xs.foldl (fun _ b => mark b) .ordinary

theorem recent_runs : Sufficient recent recent :=
  (current recent).mpr ⟨fun _ b => mark b, by intros; simp [recent]⟩

private theorem last_byte (q : Phase) (b : Octet) : ∃ d, mark b = group d (step q b) := by
  cases q with
  | ready => exact ⟨.ordinary, rfl⟩
  | failed => exact ⟨mark b, rfl⟩
  | _ =>
    simp only [step, expect]
    split
    · have next : lead b = .failed := by
        unfold lead
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact ⟨.ordinary, by rw [mark, next]; rfl⟩
    · exact ⟨mark b, rfl⟩

theorem recent_group (xs : History) : ∃ d, recent xs = saved d xs := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys, b, rfl⟩
  · exact ⟨.ordinary, rfl⟩
  · simp only [List.concat_eq_append, saved, append_phase, recent, List.foldl_append]
    exact last_byte _ _

theorem recent_works (ok : Agreement f) : Guides f recent := guides ok _ recent_group

theorem recent_extra (ok : Agreement f) : ¬ Clean f recent := by
  intro clean
  have eq := clean [0x80] [0x80, 0xE0] (enough ok _ _ rfl)
  revert eq; decide

/-- Asking before feeding the next byte lets the caller instead maintain
the ordinary hint, which splits no phase. -/
theorem ask_first (ok : Agreement f) (xs : History) (b : Octet) :
    (if f xs then mark b else .ordinary) = saved .ordinary (xs ++ [b]) := by
  simp only [answer ok, saved, append_phase]
  cases phase xs <;> simp [mark, step, expect] <;> first | rfl | split <;> rfl

private theorem absorbing (xs : History) : xs.foldl step .failed = .failed := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- An ASCII input after a complete prefix returns to the start phase;
after any other prefix it causes permanent failure. -/
theorem contrast (ok : Agreement f) (online : Sufficient hint hint) :
    Sufficient f hint ∨ ∃ x y, hint x = hint y ∧ phase x = .ready ∧ phase y = .failed := by
  let pair := ∃ x y, hint x = hint y ∧ phase x = .ready ∧ phase y = .failed
  have separate {x y : History} (eq : hint x = hint y) (yes : f x = true) (no : f y = false) : pair := by
    refine ⟨x ++ [0x41], y ++ [0x41], online _ _ eq _, ?_, ?_⟩
    · rw [append_phase, (answer ok x).mp yes]; rfl
    · rw [append_phase]
      have bad := mt (answer ok y).mpr (Bool.eq_false_iff.mp no)
      cases hy : phase y <;> first | rfl | exact (bad hy).elim
  by_cases hit : pair
  · exact Or.inr hit
  left
  intro x y eq z
  have still := online x y eq z
  cases a : f (x ++ z) <;> cases b : f (y ++ z)
  · rfl
  · exact (hit (separate still.symm b a)).elim
  · exact (hit (separate still a b)).elim
  · rfl

private theorem start_again (ok : Agreement f) {x : History} (good : phase x = .ready)
    (z : History) : Same f (x ++ z) z := by
  apply enough ok
  unfold phase at good ⊢
  rw [List.foldl_append, good]

private theorem stays_failed {y : History} (bad : phase y = .failed) (z : History) :
    phase (y ++ z) = .failed := by
  unfold phase at bad ⊢
  rw [List.foldl_append, bad, absorbing]

/-- An online hint that never splits a phase either carries no information
or makes exactly the distinctions that the final receiver needs. -/
theorem dichotomy (ok : Agreement f) (online : Sufficient hint hint) (clean : Clean f hint) :
    (∀ u v, hint u = hint v) ∨ Exact f hint := by
  rcases contrast ok online with enough | ⟨x, y, eq, good, bad⟩
  · exact Or.inr fun _ _ => ⟨enough _ _, clean _ _⟩
  left
  have all (z : History) : hint z = hint [0x80] := by
    have stop : Same f (y ++ z) [0x80] := enough ok _ _ (stays_failed bad z)
    exact (clean _ _ (start_again ok good z)).symm.trans
      ((online _ _ eq z).trans (clean _ _ stop))
  exact fun u v => (all u).trans (all v).symm

/-- Sharper: if the running hint alone does not suffice but one session
makes it work, even permanently failed histories need at least three
distinct hint values. Replay the same suffix after both sides of the
collision. The first side simulates an arbitrary history; the second
stays failed and supplies exactly the same hint. -/
theorem failed_cost (ok : Agreement f) (online : Sufficient hint hint) (works : Guides f hint)
    (short : ¬ Sufficient f hint) (options : List H)
    (cover : ∀ xs, phase xs = .failed → hint xs ∈ options) : 3 ≤ options.length := by
  obtain ⟨x, y, eq, good, bad⟩ := (contrast ok online).resolve_left short
  have shifted : Guides f (fun z => hint (x ++ z)) := by
    obtain ⟨M, choose, valid⟩ := works
    refine ⟨M, choose, ?_⟩
    intro u v same
    have a := start_again ok good u
    have b := start_again ok good v
    have both := valid (x ++ u) (x ++ v)
      ((a.run (choose (hint (x ++ u)))).trans (same.trans (b.run (choose (hint (x ++ v)))).symm))
    exact fun z => (a z).symm.trans ((both z).trans (b z))
  exact guide_cost ok shifted options fun z =>
    (online _ _ eq z).symm ▸ cover (y ++ z) (stays_failed bad z)

theorem all_nine (ok : Agreement f) (online : Sufficient hint hint) (clean : Clean f hint)
    (works : Guides f hint) (options : List H) (cover : ∀ xs, hint xs ∈ options) :
    9 ≤ options.length := by
  rcases dichotomy ok online clean with same | exactness
  · have bad := guide_cost ok works [hint []] (fun xs => List.mem_singleton.mpr (same xs []))
    contradiction
  exact required ok (send := hint) (fun x y => (exactness x y).mp) options cover

end Utf8

#print axioms Utf8.alone
#print axioms Utf8.without_hint
#print axioms Utf8.ask_cost
#print axioms Utf8.ask_eight
#print axioms Utf8.guide_cost
#print axioms Utf8.guided
#print axioms Utf8.three_suffice
#print axioms Utf8.no_least
#print axioms Utf8.phase_runs
#print axioms Utf8.online_ask
#print axioms Utf8.recent_runs
#print axioms Utf8.recent_works
#print axioms Utf8.recent_extra
#print axioms Utf8.ask_first
#print axioms Utf8.dichotomy
#print axioms Utf8.failed_cost
#print axioms Utf8.all_nine

/-! Test rows, not a message format. Give the phase, query-only hint
and three groupings. Each subsequent triple is the last-byte hint, the
result with one live session, and the hint after a pre-feed query. -/
open Utf8

private def code : Hint → String
  | .ordinary => "0"
  | .upper => "1"
  | .lower => "2"

#eval show IO Unit from do
  for q in messages do
    let xs := exampleFor q
    let tags := String.join ([Hint.ordinary, .upper, .lower].map fun d => code (saved d xs))
    let last := String.join ((List.finRange 256).map fun b =>
      let ys := xs ++ [b]
      let h := recent ys
      let result := (probe h).run accepts ys
      let clean := if accepts xs then mark b else .ordinary
      code h ++ toString (messages.idxOf result) ++ code clean)
    IO.println s!"{repr q} {messages.idxOf (memo xs)} {tags} {last}"
