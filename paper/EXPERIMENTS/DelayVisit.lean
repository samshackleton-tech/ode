import DelayStack

/-! What the two callers establish before entering any counter, and what
its contract gives them on return. SP below is always the caller's entry
stack pointer. On both targets the supplier starts at SP − 16. -/
namespace DelayVisit
open Ode DelayCode DelayStack DelayMiddle DelayCaller
open CallGuard (arg)

variable {p q : Program} {arm : Bool} {dep : String} {s r t : State} {w : List Program}

def entry (p q : Program) (arm : Bool) (dep : String) (s : State) :=
  afterCall p q (transfer arm dep) (before p arm s)

theorem link : callLink (transfer arm dep) = (count arm).link := by cases arm <;> rfl

theorem localSP : (before p arm s).reg RSP = level arm s := by cases arm <;> rfl

theorem enough (pre : (wait arm).pre p s) : (count arm).slot ≤ (before p arm s).reg RSP := by
  have := room pre
  rw [localSP, level, show (count arm).slot = (if arm then 0 else 8) from rfl]
  split <;> omega

theorem atSP : (entry p q arm dep s).reg RSP = s.reg RSP - 16 := by
  rw [entry, afterCall_rsp link, localSP, level,
      show (count arm).slot = (if arm then 0 else 8) from rfl]
  split <;> omega

theorem inputs :
    (entry p q arm dep s).reg (arg arm) = s.reg (arg arm) ∧
    (entry p q arm dep s).reg (saved arm) = s.reg (arg arm) := by
  cases arm <;> exact ⟨rfl, rfl⟩

theorem backTo (code : Parts p arm dep) (pre : (wait arm).pre p s) :
    (count arm).backTo (entry p q arm dep s) = p.base + resume arm := by
  have h : (transfer arm dep).next = resume arm := by cases arm <;> rfl
  rw [entry, ← h]
  exact afterCall_back link (by rw [h]; exact returns code pre.2.2.2.2.1) (enough pre)

theorem legal (fit : q.fits) (pre : (wait arm).pre p s) :
    (count arm).pre q (entry p q arm dep s) := by
  let c := count arm
  have rooms := room pre
  have top := pre.2.1 RSP
  have cells : c.regions = [] := by cases arm <;> rfl
  have outs : c.outs = [] := by cases arm <;> rfl
  have fixed : c.fixeds = [] := by cases arm <;> rfl
  have vals : c.valArrays = [] := by cases arm <;> rfl
  have small (j : Nat) : (before p arm s).reg j < M64 := by
    have hs := pre.2.1
    simp only [before, level]; split
    · exact hs _
    · split
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) top
      · exact hs _
  change c.pre q (entry p q arm dep s)
  refine ⟨afterCall_rip .., afterCall_small link small, ?_, ?_, fit, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [atSP]; change 16 ≤ s.reg RSP - 16; omega
  · rw [atSP, show c.slot = (if arm then 0 else 8) from rfl]; split <;> omega
  · simp [cells]
  · simp [outs]
  · simp [outs]
  · simp [fixed]
  · simp [show c.bounds = [] from rfl]
  · simp [fixed]
  · simp [Contract.tableAt, fixed]
  · simp [show c.atLeast = [] from rfl]
  · rw [atSP]; change (s.reg RSP - 16) % (if arm then 16 else 8) = 0
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, al, _⟩ := pre
    change s.reg RSP % (if arm then 16 else 8) = 0 at al
    cases arm <;> simp at al ⊢ <;> omega
  · simp [show c.preLines = [] from rfl]
  · simp [vals]
  · simp [show c.aligns = [] from rfl]
  · simp [show c.disjoint = [] from rfl]
  · simp [show c.regBounds = [] from rfl]

private theorem noOut (a : Nat) : (count arm).inOut s a = false := by cases arm <;> rfl

private theorem readAt {e : State} {a : Nat} :
    ((count arm).perm [] e).read a = true ↔ (count arm).inFrame e a = true ∨
      e.reg RSP ≤ a ∧ a < e.reg RSP + (count arm).slot := by
  have fixed : (count arm).inFixed e a = false := by cases arm <;> rfl
  have cells : (count arm).regions = [] := by cases arm <;> rfl
  have arrays : (count arm).inValArray e a = false := by cases arm <;> rfl
  have lanes : (count arm).inLane e a = false := inLane_false rfl _ _
  simp [Contract.perm, inPieces, cells, fixed, arrays, lanes]

private theorem within (pre : (wait arm).pre p s) {a : Nat}
    (inner : ((count arm).perm [] (entry p q arm dep s)).read a = true) :
    (wait arm).inFrame s a = true := by
  have := room pre
  rw [readAt, Contract.inFrame, atSP, show (count arm).slot = (if arm then 0 else 8) from rfl] at inner
  rw [Contract.inFrame]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at inner ⊢
  change (_ - 16 ≤ a ∧ _) ∨ _ at inner
  change s.reg RSP - 32 ≤ a ∧ a < s.reg RSP
  split at inner <;> omega

theorem reads (pre : (wait arm).pre p s) (a : Nat)
    (inner : ((count arm).perm [] (entry p q arm dep s)).read a = true) :
    (space arm s).read a = true := by
  simp [space, Contract.perm, within pre inner]

theorem writes (pre : (wait arm).pre p s) (a : Nat)
    (inner : ((count arm).perm [] (entry p q arm dep s)).write a = true) :
    (space arm s).write a = true := by
  simp only [Contract.perm, noOut, Bool.or_false] at inner
  have h := within pre (q := q) (dep := dep) (a := a) (readAt.mpr (.inl inner))
  simp [space, Contract.perm, h]

theorem apart (pre : (wait arm).pre p s) (outer : (wait arm).clear w [] s) :
    (count arm).clear w [] (entry p q arm dep s) := by
  intro a fixed
  have h : Fixed w [] s a := by
    rcases fixed with data | code
    · simp [inPieces] at data
    · exact Or.inr code
  have no : ¬ ((count arm).perm [] (entry p q arm dep s)).read a = true :=
    fun inner => Bool.eq_false_iff.mp (outer a h).1 (within pre inner)
  rw [readAt, not_or] at no
  exact ⟨Bool.eq_false_iff.mpr no.1, noOut _, no.2⟩

theorem slotReady (pre : (wait arm).pre p s) (stack : callLink (transfer arm dep) = none) :
    8 ≤ (before p arm s).reg RSP ∧
    allowed (space arm s).write ((before p arm s).reg RSP - 8) 8 = true := by
  cases arm
  · have := room pre
    rw [localSP]
    change 8 ≤ s.reg RSP - 8 ∧ allowed _ (s.reg RSP - 8 - 8) 8 = true
    exact ⟨by omega, (access false s).2 _ (by omega) (by omega)⟩
  · cases stack

/-- The trace at entry to the supplier includes the call's own fetch and,
on x86-64, the write of the address to return to. -/
def heading (p : Program) (arm : Bool) (sp : Nat) :=
  firstEvents p arm sp ++ [(p.base + site arm, 0)] ++ if arm then [] else [(sp-16, 8)]

theorem traced : (entry p q arm dep s).trace = s.trace ++ heading p arm (s.reg RSP) := by
  cases arm
  · change (s.trace ++ firstEvents p false (s.reg RSP)) ++
      [(p.base+7,0), (s.reg RSP-8-8,8)] = _
    simp [heading, site, Nat.sub_sub]
  · change (s.trace ++ firstEvents p true (s.reg RSP)) ++ [(p.base+20,0)] = _
    simp [heading, site]

theorem compare (code : Parts p arm dep) (a : (wait arm).pre p s) (b : (wait arm).pre p t)
    (agree : (wait arm).traceAgree [] s t) :
    (count arm).traceAgree [] (entry p q arm dep s) (entry p q arm dep t) := by
  obtain ⟨_, data, tr, sp, _⟩ := agree
  have stack : (entry p q arm dep s).reg RSP = (entry p q arm dep t).reg RSP := by
    rw [atSP, atSP, sp]
  refine ⟨?_, ?_, ?_, stack, ?_, ?_, ?_, ?_, ?_⟩
  · rw [entry, entry, afterCall_rip, afterCall_rip]
  · rw [entry, entry, afterCall_data, afterCall_data]; exact data
  · rw [traced, traced, tr, sp]
  · rw [backTo code a, backTo code b]
  · rw [show (count arm).cleanAtEntry = [RSP] by cases arm <;> rfl]
    simpa using stack
  · simp [show (count arm).regions = [] by cases arm <;> rfl]
  · simp [show (count arm).fixeds = [] by cases arm <;> rfl]
  · simp [show (count arm).traceExprs = [] from rfl]

abbrev Gives (p q : Program) (arm : Bool) (dep : String) (s r : State) :=
  (count arm).post [] (entry p q arm dep s) r

theorem registers (post : Gives p q arm dep s r) :
    ∀ j ∈ keptAt (transfer arm dep), r.reg j = (before p arm s).reg j := by
  have stable : ∀ j ∈ (count arm).keeps, CallKeeps j := by
    unfold CallKeeps; cases arm <;> decide
  rw [show keptAt (transfer arm dep) = (count arm).keeps by cases arm <;> rfl]
  intro j mem
  exact (post.2.2.1 j mem).trans (afterCall_reg link (stable j mem))

theorem values (post : Gives p q arm dep s r) :
    r.reg (saved arm) = s.reg (arg arm) ∧ r.reg 0 = DelayMath.chunks (s.reg (arg arm)) := by
  have data := inputs (p := p) (q := q) (arm := arm) (dep := dep) (s := s)
  have member : saved arm ∈ (count arm).keeps := by cases arm <;> decide
  exact ⟨(post.2.2.1 _ member).trans data.2, by rw [reply post, data.1]⟩

/-- The saved cells and everything outside the caller's frame survive.
The counter may write its own sixteen bytes in any way it likes. -/
theorem survives (pre : (wait arm).pre p s) (post : Gives p q arm dep s r)
    (a : Nat) (outside : a < s.reg RSP - 32 ∨ level arm s ≤ a) :
    r.mem a = savedBytes arm s a := by
  have away : a < s.reg RSP - 32 ∨ s.reg RSP - 16 ≤ a := by
    unfold level at outside; split at outside <;> omega
  have safe : (count arm).inFrame (entry p q arm dep s) a = false := by
    rw [Contract.inFrame, atSP]
    change (decide (s.reg RSP-16-16 ≤ a) && decide (a < s.reg RSP-16)) = false
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [post.2.2.2.1 a safe (noOut a)]
  apply afterCall_mem link (enough pre)
  rw [localSP, level, show (count arm).slot = (if arm then 0 else 8) from rfl]
  unfold level at outside
  cases arm <;> simp only [Bool.false_eq_true, ↓reduceIte] at outside ⊢ <;> omega

theorem outside (pre : (wait arm).pre p s) (post : Gives p q arm dep s r)
    (a : Nat) (free : a < s.reg RSP - 32 ∨ s.reg RSP ≤ a) : r.mem a = s.mem a := by
  have := room pre
  rw [survives pre post a (by unfold level; split <;> omega)]
  unfold savedBytes
  rw [store_other _ _ _ _ _ (by omega)]
  split
  · exact store_other _ _ _ _ _ (by omega)
  · rfl

theorem intact (pre : (wait arm).pre p s) (post : Gives p q arm dep s r) : Intact arm s r := by
  have := room pre
  have same (a : Nat) (upper : level arm s ≤ a) :
      load r.mem a 8 = load (savedBytes arm s) a 8 :=
    load_congr _ _ _ _ (fun x lo _ => survives pre post x (.inr (Nat.le_trans upper lo)))
  constructor
  · rw [post.2.1, atSP, level, show (count arm).slot = (if arm then 0 else 8) from rfl]
    split <;> omega
  · rw [same _ (by unfold level; split <;> omega), savedBytes]
    exact load_store_same _ _ _ _ (pre.2.1 _)
  · intro h; subst arm
    rw [same (s.reg RSP-16) (Nat.le_refl _)]
    simp only [savedBytes, ↓reduceIte]
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact load_store_same _ _ _ _ (pre.2.1 _)
  · intro _
    exact load_congr _ _ _ _ (fun x lo _ => outside pre post x (.inr lo))

end DelayVisit

#print axioms DelayVisit.atSP
#print axioms DelayVisit.inputs
#print axioms DelayVisit.backTo
#print axioms DelayVisit.legal
#print axioms DelayVisit.reads
#print axioms DelayVisit.writes
#print axioms DelayVisit.apart
#print axioms DelayVisit.slotReady
#print axioms DelayVisit.traced
#print axioms DelayVisit.compare
#print axioms DelayVisit.registers
#print axioms DelayVisit.values
#print axioms DelayVisit.survives
#print axioms DelayVisit.outside
#print axioms DelayVisit.intact
