import Utf8Hints

/-! Observe what a caller asks during a handover, not the replies. This
is a list of service operations, not a trace of machine instructions. -/
namespace Utf8
open Continuation

variable {H M : Type} {f : History → Bool} {hint : History → H}

inductive Command where
  | ask | feed (b : Octet) | restart
  deriving DecidableEq, Repr

def commands (p : Plan Octet Bool M) (f : History → Bool) (xs : History) : List Command :=
  match p with
  | .done _ => []
  | .feed b more => .feed b :: commands more f (xs ++ [b])
  | .ask next => .ask :: commands (next (f xs)) f xs
  | .restart more => .restart :: commands more f []

/-- Replace all input arguments by the same value. -/
def kinds (xs : List Command) : List Command :=
  xs.map fun op => match op with | .feed _ => .feed 0 | _ => op

/-- The first test byte, if any, before starting over. -/
def testByte : List Command → Option Octet
  | .ask :: more => testByte more
  | .feed b :: _ => some b
  | _ => none

def seen (f : History → Bool) (hint : History → H) (choose : H → Plan Octet Bool M)
    (xs : History) := commands (choose (hint xs)) f xs

def sent (f : History → Bool) (hint : History → H) (choose : H → Plan Octet Bool M)
    (xs : History) := (choose (hint xs)).run f xs

/-- Both prefixes fail permanently. Even a call count distinguishes them
with the old last-byte strategy. -/
theorem counts (ok : Agreement f) :
    Same f [0x80] [0x80, 0xE0] ∧ (seen f recent probe [0x80]).length = 7 ∧
    (seen f recent probe [0x80, 0xE0]).length = 5 :=
  ⟨enough ok _ _ rfl, rfl, rfl⟩

def path (b : Octet) : List Command := [.ask, .feed b, .ask, .feed 0x80, .ask, .feed 0x80, .ask]

private def questions (b : Octet) (decode : Bool → Bool → Bool → Bool → Phase) :
    Plan Octet Bool Phase :=
  .ask fun a => .feed b (.ask fun c => .feed 0x80 (.ask fun d =>
    .feed 0x80 (.ask fun e => .done (decode a c d e))))

/-- Add two queries to the upper path. Ignore both new answers. -/
def padded : Hint → Plan Octet Bool Phase
  | .upper => questions 0xA0 fun _ _ c d => identify (false, false, false, false) (c, d)
  | h => probe h

theorem equal_reply (d : Hint) (xs : History) (f : History → Bool) :
    (padded d).run f xs = (probe d).run f xs := by cases d <;> rfl

theorem kinds_only (ok : Agreement f) :
    Exact f (sent f recent padded) ∧
    ∀ xs, kinds (seen f recent padded xs) = kinds (path 0) := by
  have same : sent f recent padded = phase := by
    funext xs
    obtain ⟨d, eq⟩ := recent_group xs
    rw [sent, equal_reply, eq]
    exact guided ok d xs
  refine ⟨same.symm ▸ exact_phase ok, ?_⟩
  intro xs; unfold seen; cases recent xs <;> rfl

/-! The first feed must preserve enough information to distinguish any
two cases whose initial replies agree but whose final messages differ. -/
private theorem first_needed {x y : History} (p : Plan Octet Bool M)
    (now : f x = f y) (diff : p.run f x ≠ p.run f y) :
    ∃ b, testByte (commands p f y) = some b ∧ ¬ Same f (x ++ [b]) (y ++ [b]) := by
  induction p with
  | done | restart => exact (diff rfl).elim
  | ask next ih =>
    simp only [Plan.run, now] at diff
    exact ih (f y) diff
  | feed b more _ => exact ⟨b, rfl, fun same => diff (same.run more)⟩

private theorem preserve {x y : History} (ok : Agreement f) (choose : H → Plan Octet Bool M)
    (works : Sufficient f (sent f hint choose)) (same : hint x = hint y)
    (pending : phase x ≠ .ready) (possible : phase x ≠ .failed) (dead : phase y = .failed) :
    ∃ b, testByte (seen f hint choose y) = some b ∧ step (phase x) b ≠ .failed := by
  have now : f x = f y := by rw [same_answers ok implements]; simp [accepts, pending, dead]
  have diff : (choose (hint y)).run f x ≠ (choose (hint y)).run f y := by
    intro eq
    have answers := works x y (by simp only [sent, same, eq])
    exact possible (((exact_phase ok x y).mpr answers).trans dead)
  obtain ⟨b, test, apart⟩ := first_needed _ now diff
  refine ⟨b, test, fun bad => apart (enough ok _ _ ?_)⟩
  simp only [phase, List.foldl_append, List.foldl_cons, List.foldl_nil] at bad dead ⊢
  rw [bad, dead]; rfl

/-- If the running hint alone is insufficient, successful probing must
use disjoint first-byte ranges on two *permanently failed* histories. -/
theorem exposed (ok : Agreement f) (online : Sufficient hint hint)
    (choose : H → Plan Octet Bool M) (works : Sufficient f (sent f hint choose))
    (short : ¬ Sufficient f hint) :
    ∃ u v a b, phase u = .failed ∧ phase v = .failed ∧
      testByte (seen f hint choose u) = some a ∧ testByte (seen f hint choose v) = some b ∧
      band 0xA0 0xBF a ∧ band 0x80 0x9F b := by
  obtain ⟨x, y, same, live, dead⟩ := (contrast ok online).resolve_left short
  have left (c : Octet) : phase (x ++ [c]) = lead c := by
    unfold phase at live ⊢; rw [List.foldl_append, live]; rfl
  have right (c : Octet) : phase (y ++ [c]) = .failed := by
    unfold phase at dead ⊢; rw [List.foldl_append, dead]; rfl
  have force (c : Octet) (pending : lead c ≠ .ready) (legal : lead c ≠ .failed) :=
    preserve ok choose works (online _ _ same [c]) (by rw [left]; exact pending)
      (by rw [left]; exact legal) (right c)
  obtain ⟨a, ha, ga⟩ := force 0xE0 (by decide) (by decide)
  obtain ⟨b, hb, gb⟩ := force 0xED (by decide) (by decide)
  refine ⟨_, _, a, b, right _, right _, ha, hb, ?_, ?_⟩
  · rw [left] at ga
    change expect 0xA0 0xBF .one a ≠ .failed at ga
    unfold expect at ga; split at ga <;> first | assumption | contradiction
  · rw [left] at gb
    change expect 0x80 0x9F .one b ≠ .failed at gb
    unfold expect at gb; split at gb <;> first | assumption | contradiction

theorem visible_cost (ok : Agreement f) (online : Sufficient hint hint)
    (choose : H → Plan Octet Bool M) (works : Sufficient f (sent f hint choose))
    (same : Clean f (seen f hint choose)) (options : List H) (cover : ∀ xs, hint xs ∈ options) :
    9 ≤ options.length := by
  by_cases alone : Sufficient f hint
  · exact required ok alone options cover
  obtain ⟨u, v, a, b, du, dv, ha, hb, high, low⟩ := exposed ok online choose works alone
  have equal := congrArg testByte (same u v (enough ok u v (du.trans dv.symm)))
  rw [ha, hb] at equal
  cases equal
  unfold band at high low; omega

theorem keep_phase (ok : Agreement f) :
    Exact f (sent f phase Plan.done) ∧ ∀ xs, seen f phase Plan.done xs = [] :=
  ⟨exact_phase ok, fun _ => rfl⟩

/-! Alternative: obtain the preceding yes/no reply before each ordinary
input. Change the grouping so one fixed path always suffices. -/
def fixedGroup : Phase → Hint
  | .f0 => .upper
  | .e0 | .ed | .f4 => .lower
  | _ => .ordinary

def prepared (xs : History) := fixedGroup (phase xs)

theorem prepare (ok : Agreement f) : prepared [] = .ordinary ∧
    (∀ xs, prepared xs ∈ [Hint.ordinary, .upper, .lower]) ∧
    ∀ xs b, (if f xs then fixedGroup (lead b) else .ordinary) = prepared (xs ++ [b]) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro xs; cases prepared xs <;> decide
  · intro xs b
    have test : f xs = true ↔ phase xs = .ready := by
      rw [same_answers ok implements]; exact decide_eq_true_iff
    rw [prepared, show phase (xs ++ [b]) = step (phase xs) b by simp [phase]]
    simp only [test]
    cases phase xs <;> simp [step, expect] <;> first | rfl | split <;> rfl

def fixed : Hint → Plan Octet Bool Phase
  | .ordinary => probe .ordinary
  | .upper => questions 0x80 fun _ _ _ _ => .f0
  | .lower => questions 0x80 fun _ _ c d => if c then .ed else if d then .f4 else .e0

private theorem read_fixed (q : Phase) : (fixed (fixedGroup q)).run accepts (exampleFor q) = q := by
  cases q <;> decide

theorem constant_path (ok : Agreement f) :
    Exact f (sent f prepared fixed) ∧ ∀ xs, seen f prepared fixed xs = path 0x80 := by
  have same : sent f prepared fixed = phase := by
    funext xs
    rw [sent, ← (restart ok xs).run, same_answers ok implements]
    exact read_fixed _
  refine ⟨same.symm ▸ exact_phase ok, ?_⟩
  intro xs; unfold seen; cases prepared xs <;> rfl

end Utf8

#print axioms Utf8.counts
#print axioms Utf8.equal_reply
#print axioms Utf8.kinds_only
#print axioms Utf8.exposed
#print axioms Utf8.visible_cost
#print axioms Utf8.keep_phase
#print axioms Utf8.prepare
#print axioms Utf8.constant_path

/-! Report the calls on one representative per phase followed by each
possible input. Q stands for a query and R for a restart. -/
open Utf8

private def report (f : History → Bool) (xs : History) (h : Hint) (choose : Hint → Continuation.Plan Octet Bool Phase) :=
  let cmds := commands (choose h) f xs
  let moves := String.intercalate "," (cmds.map fun cmd => match cmd with
    | .feed b => toString b.val
    | .ask => "Q"
    | .restart => "R")
  s!"{messages.idxOf ((choose h).run f xs)} {moves}"

#eval show IO Unit from do
  for q in messages do
    let x := exampleFor q
    for b in List.finRange 256 do
      let xs := x ++ [b]
      let test := report accepts xs
      let h := if accepts x then fixedGroup (lead b) else .ordinary
      IO.println (String.intercalate " " [toString (messages.idxOf q), toString b.val,
        test (recent xs) probe, test (recent xs) padded, test h fixed])
