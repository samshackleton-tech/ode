import DelayVisit

/-! Conditional service of the straight delay caller. An entry for the
counter is the only premise about any code outside the caller. -/
namespace DelayService
open Ode CallGuard CallRuns DelayCode DelayCaller DelayMiddle DelayStack DelayVisit

variable {p q : Program} {arm : Bool} {dep name : String} {s r t : State} {w : List Program}

private theorem fits (pre : (wait arm).pre p s) (post : Gives p q arm dep s r) :
    DelayMath.Fits (r.reg (saved arm)) (r.reg 0) := by
  obtain ⟨n, k⟩ := DelayVisit.values post
  rw [n, k]
  exact (DelayMath.correct (pre.2.1 _)).1.1

private theorem restored (post : Gives p q arm dep s r) (e : Effect p arm r t) :
    ∀ j ∈ (wait arm).keeps, (finish p arm s t).reg j = s.reg j := by
  have same : (wait arm).keeps = keptAt (transfer arm dep) := by cases arm <;> rfl
  have other : ∀ j ∈ (wait arm).keeps, j ≠ RSP ∧ j ≠ LINK := by cases arm <;> decide
  intro j mem
  obtain ⟨sp, lr⟩ := other j mem
  by_cases h : j = saved arm
  · simp [finish, regs, h, show saved arm ≠ RSP by cases arm <;> decide]
  have keep := registers post j (by rwa [← same])
  rw [show (before p arm s).reg j = s.reg j from by simp [before, sp, h]] at keep
  simp [finish, regs, h, sp, lr, e.kept j mem, keep]

private theorem bounded (pre : (wait arm).pre p s) (post : Gives p q arm dep s r)
    (e : Effect p arm r t) : ∀ j, (finish p arm s t).reg j < M64 := by
  have small := e.small post.2.2.2.2.2.1 (fits pre post)
  intro j
  simp only [finish, regs]
  split
  · exact pre.2.2.2.1
  split
  · exact pre.2.1 _
  split
  · exact pre.2.1 _
  · exact small _

theorem final (pre : (wait arm).pre p s) (post : Gives p q arm dep s r)
    (e : Effect p arm r t) : (wait arm).post [] s (finish p arm s t) := by
  rw [Contract.post, show (finish p arm s t).rip = (wait arm).backTo s from rfl]
  have keep := restored post e
  have small := bounded pre post e
  refine ⟨rfl, ?_, keep, ?_, ?_, small, ?_, ?_, ?_, ?_⟩
  · simp [finish, regs]
  · intro a free _
    rw [Contract.inFrame, show (wait arm).stackAt s = 32 from rfl] at free
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at free
    change t.mem a = s.mem a
    rw [e.mem]
    exact outside pre post a (by omega)
  · intro expr eq
    have ret : delayExpr = expr := Option.some.inj eq
    have env : (wait arm).env s = [("a0", .int (s.reg (arg arm)))] := by cases arm <;> rfl
    have out : (finish p arm s t).reg (wait arm).retReg = t.reg 0 := by cases arm <;> rfl
    obtain ⟨n, k⟩ := DelayVisit.values post
    rw [← ret, env, out, e.answer n k (pre.2.1 _)]
    exact delayValue [] _
  · simp [show (wait arm).ensures = [] from rfl, show (wait arm).ensuresW = [] from rfl]
  · intro j mem
    have keep : j ∈ (count arm).keepsVec := by cases arm <;> exact mem
    change t.vec j = s.vec j
    rw [e.vec, post.2.2.2.2.2.2.2.1 j keep, entry, afterCall_vec]
    rfl
  · simp [show (wait arm).retBelow = none from rfl]
  · simp [show (wait arm).outBounds = [] from rfl]

/-- The trace after the supplier appends only these events. -/
def suffix (p : Program) (arm : Bool) (sp : Nat) := fetches p arm ++ exitEvents p arm sp

/-- The supplier returns at r and the caller continues at that very r. -/
def Via (w : List Program) (p q : Program) (arm : Bool) (dep : String) (s t : State) :=
  (wait arm).post [] s t ∧ ∃ r, EndsP w q (entry p q arm dep s).plain r ∧
    Gives p q arm dep s r ∧ EndsP w p r t ∧
    t.trace = r.trace ++ suffix p arm (s.reg RSP)

private theorem onward (code : Parts p arm dep) (pre : (wait arm).pre p s)
    (post : Gives p q arm dep s r) :
    Run w (space arm s) p (fun t => (wait arm).post [] s t ∧
      t.trace = r.trace ++ suffix p arm (s.reg RSP)) r := by
  have pos : r.rip = p.base + resume arm := post.1.trans (backTo code pre)
  apply segment (rows := middle arm) (by rw [pos]; exact code.middle)
  intro us
  have words := post.2.2.2.2.2.1
  obtain ⟨t, line, effect⟩ := arithmetic (arm := arm) (words _) pos (fits pre post) (space arm s) us
  have cells := intact pre post
  have ok : Intact arm s t := by
    refine ⟨effect.sp.trans cells.sp, ?_, ?_, ?_⟩ <;> rw [effect.mem]
    · exact cells.value
    · exact cells.link
    · exact cells.addr
  refine ⟨t, line, complete code pre effect.rip ok ⟨final pre post effect, ?_⟩⟩
  simp [finish, State.plain, effect.trace, suffix]

private theorem supplier (pre : (wait arm).pre p s) (clear : (wait arm).clear w [] s)
    (fit : q.fits) (proof : Meets w [] (count arm) [] q) :
    let a := entry p q arm dep s
    RunsPlain w ((count arm).perm [] a) q ((count arm).post [] a) a :=
  proof _ (by simp [Loaded]) (apart pre clear) (legal fit pre)

theorem run (code : Parts p arm dep) (pre : (wait arm).pre p s) (clear : (wait arm).clear w [] s)
    (found : findProgram w dep = some q) (fit : q.fits) (meets : Meets w [] (count arm) [] q) :
    Run w (space arm s) p (Via w p q arm dep s) s := by
  apply segment (rows := front arm) (by rw [pre.1]; exact code.opening)
  intro us
  refine ⟨_, opening pre (access arm s).2 us, ?_⟩
  have inside := supplier (dep := dep) pre clear fit meets
  refine CallRuns.invoke code.call target found (slotReady pre) (reads pre) (writes pre)
    inside (fun _ h => registers h) ?_
  intro r post ran
  apply runsPlain_mono _ (CallRuns.actual (onward code pre post))
  rintro t ⟨⟨ok, events⟩, rest⟩
  exact ⟨ok, r.plain, ran, post_plain rfl post, rest, events⟩

/-- The two inputs need not agree on the guard in the counter's return
expression. They must meet its trace comparison at the call. -/
theorem service (code : Parts p arm dep) (supply : Selected.Entry w [] [] dep (count arm)) :
    Meets w [] (wait arm) [] p ∧ TraceOk w [] (wait arm) [] p := by
  obtain ⟨q, found, fit, _, meets, counterTrace, _⟩ := supply
  have all (s : State) (clear : (wait arm).clear w [] s) (pre : (wait arm).pre p s) :=
    run code pre clear found fit meets
  constructor
  · intro x _ clear pre
    apply runsPlain_mono _ (all x clear pre)
    exact fun t h => post_plain (s1 := t.plain) rfl h.1
  intro a b _ ca pa _ cb pb agree x y xa yb
  obtain ⟨_, r, ra, _, _, tx⟩ := (characterize.mp (all a ca pa)).2 x xa
  obtain ⟨_, t, tb, _, _, ty⟩ := (characterize.mp (all b cb pb)).2 y yb
  have cmp := DelayVisit.compare (q := q) code pa pb agree
  have traces := counterTrace _ _ (by simp [Loaded]) (apart pa ca) (legal fit pa)
    (by simp [Loaded]) (apart pb cb) (legal fit pb) cmp r t ra tb
  refine ⟨?_, ?_⟩
  · rw [tx, ty, traces.1, agree.2.2.2.1]
  · intro h; cases h

/-- The caller can itself be used by a client reasoning from its entry. -/
theorem provides (code : Parts p arm dep) (supply : Selected.Entry w [] [] dep (count arm))
    (found : findProgram w name = some p) (fit : p.fits) :
    Selected.Entry w [] [] name (wait arm) := by
  obtain ⟨meets, trace⟩ := service code supply
  exact ⟨p, found, fit, rfl, meets, trace, fun _ h => by cases h⟩

/-- Identify the returned number for every complete run at a legal entry. -/
theorem recovery (code : Parts p arm dep) (supply : Selected.Entry w [] [] dep (count arm))
    (pre : (wait arm).pre p s) (clear : (wait arm).clear w [] s) (done : EndsP w p s.plain t) :
    t.reg 0 = BlakeMove.delay (s.reg (arg arm)) ∧
    ∀ key mode bytes, BlakeMove.Recoverable key mode (s.reg (arg arm)) bytes ↔
      t.reg 0 ≤ bytes.size := by
  have execution := (service code supply).1 s (by simp [Loaded]) clear pre
  obtain ⟨r, post, rfl⟩ := runsPlain_endsP execution done
  have value : r.plain.reg 0 = BlakeMove.delay (s.reg (arg arm)) := answer post
  refine ⟨value, fun key mode bytes => ?_⟩
  rw [value, BlakeRestore.criterion]

open HelperDelivery (start High)

private theorem clearStart (high : High w) (n : Nat) :
    (wait arm).clear w [] (start arm p n) := by
  intro a fixed
  have above : 4096 ≤ a := by
    rcases fixed with data | ⟨q, mem, row, _, low, _⟩
    · simp [inPieces] at data
    · have := high q mem; omega
  have none : (wait arm).outs = [] := by cases arm <;> rfl
  have endAt : (start arm p n).reg RSP + (wait arm).slot = 2048 := by cases arm <;> rfl
  simp [Contract.inFrame, Contract.inOut, none, endAt]
  omega

private theorem sameStart (x y : Nat) :
    (wait arm).traceAgree [] (start arm p x) (start arm p y) := by
  have ptr : (start arm p x).reg RSP = (start arm p y).reg RSP := by cases arm <;> rfl
  have back (n : Nat) : (wait arm).backTo (start arm p n) = 3072 := by
    cases arm
    · exact load_store_same (fun _ => 0) 2040 3072 8 (by decide)
    · rfl
  rw [Contract.traceAgree, back x, back y]
  refine ⟨rfl, rfl, rfl, ptr, rfl, ?_, ?_, ?_, ?_⟩
  · rw [show (wait arm).cleanAtEntry = [RSP] by cases arm <;> rfl]
    simpa using ptr
  · simp [show (wait arm).regions = [] by cases arm <;> rfl]
  · simp [show (wait arm).fixeds = [] by cases arm <;> rfl]
  · simp [show (wait arm).traceExprs = [] from rfl]

/-- At these placements every length has a complete execution. The trace
at zero works at all other lengths, for this same supplier and placement. -/
theorem available (code : Parts p arm dep) (supply : Selected.Entry w [] [] dep (count arm))
    (high : High w) (fit : p.fits) : ∃ events, ∀ n, n < M64 →
    (∃ t, EndsP w p (start arm p n).plain t) ∧
    (∀ t, EndsP w p (start arm p n).plain t →
      t.reg 0 = BlakeMove.delay n ∧ t.trace = events) := by
  obtain ⟨meets, trace⟩ := service code supply
  have safe (n : Nat) (sm : n < M64) := meets (start arm p n) (by simp [Loaded])
    (clearStart high n) (domain fit sm)
  have zero : 0 < M64 := by decide
  obtain ⟨ref, _, empty⟩ := Reduction.returns (safe 0 zero)
  refine ⟨ref.trace, ?_⟩
  intro n word
  obtain ⟨t, _, done⟩ := Reduction.returns (safe n word)
  refine ⟨⟨t.plain, done⟩, ?_⟩
  intro y endAt
  constructor
  · have a := (recovery code supply (domain fit word) (clearStart high _) endAt).1
    rwa [show (start arm p n).reg (arg arm) = n by cases arm <;> rfl] at a
  · exact (trace _ _ (by simp [Loaded]) (clearStart high n) (domain fit word)
      (by simp [Loaded]) (clearStart high 0) (domain fit zero)
      (sameStart n 0) y _ endAt empty).1

end DelayService

#print axioms DelayService.final
#print axioms DelayService.run
#print axioms DelayService.service
#print axioms DelayService.provides
#print axioms DelayService.recovery
#print axioms DelayService.available
