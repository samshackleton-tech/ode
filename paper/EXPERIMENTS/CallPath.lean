import CallGuard

/-! A proof file can carry loop invariants, joins, and checks, as well as
individual deductions. Follow two inputs through all those choices in a
prefix of ordinary instructions at strictly increasing offsets. -/
namespace CallPath
open Ode CallGuard

variable {ctx : Ctx} {p : Program} {base s g first : Sym} {x y z : State}
  {arm : Bool} {i : Instr} {pl : Place} {items rest : Items} {pc : Nat}

/-- The verifier tracks a base for joins as well as its current state.
The two executions can have different witnesses for the same symbols. -/
def Tracks (ctx : Ctx) (p : Program) (base s : Sym) (x : State) : Prop :=
  ∃ o b t β ρ, Setting ctx p o ∧ Holds ctx o β base b ∧ WF ctx base ∧
    base.nvars ≤ s.nvars ∧ Agree base.nvars β ρ ∧
    Holds ctx o ρ s t ∧ WF ctx s ∧ MarksOk ctx o s.q t ∧ t.plain = x

namespace Tracks

theorem begin (code : p.code = ctx.code) (pieces : ctx.pieces = [])
    (arrays : ctx.contract.valArrays = []) (pre : ctx.contract.pre p x) :
    Tracks ctx p (entrySym ctx) (entrySym ctx) x.plain := by
  have E : Setting ctx p x.plain := by
    refine ⟨code, pre, ?_, ?_, fun _ _ _ _ _ => rfl, ?_⟩
    · refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
      unfold Contract.backQuiet; split
      · rfl
      · intro _ _; rfl
    · simp [pieces, Loaded]
    · simp [pieces, inPieces]
  obtain ⟨ρ, h, wf⟩ := entry_holds E
  refine ⟨_, _, _, ρ, ρ, E, h, wf, Nat.le_refl _, Agree.refl _ _, h, wf, ?_, rfl⟩
  simp only [entrySym, arrays, addValArrayFacts]
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl, CellsOk.nil, FrunsOk.nil, fun _ _ => rfl⟩

theorem input (a : Tracks ctx p base s x) : Input ctx s arm (x.reg (arg arm)) := by
  obtain ⟨o, _, t, _, ρ, _, _, _, _, _, h, wf, _, rfl⟩ := a
  exact ⟨o, ρ, t, h, wf, rfl⟩

theorem rebase (a : Tracks ctx p base s x) (tr : Bool) :
    Tracks ctx p (if tr then s else base) s x := by
  cases tr
  · exact a
  obtain ⟨o, _, t, _, ρ, E, _, _, _, _, h, wf, m, eq⟩ := a
  exact ⟨o, t, t, ρ, ρ, E, h, wf, Nat.le_refl _, Agree.refl _ _, h, wf, m, eq⟩

theorem clear (a : Tracks ctx p base s x)
    (ok : symClears ctx pc CLEARS s items = .ok (g, rest)) : Tracks ctx p base g x := by
  obtain ⟨o, b, t, β, ρ, E, hb, wb, le, ag, h, wf, m, eq⟩ := a
  obtain ⟨v, same, hv, wv, mv, size, _⟩ := symClears_sound E CLEARS ok h wf m
  exact ⟨o, b, v, β, ρ, E, hb, wb, size ▸ le, ag, hv, wv, mv, same.trans eq⟩

theorem step {u : Nat → Nat} (a : Tracks ctx p base s x)
    (ok : symInstr ctx s i items = .ok ([(g, .at i.next)], rest))
    (run : execP Perm.all p i u x = some (.next z)) : Tracks ctx p base g z := by
  obtain ⟨o, b, t, β, ρ, E, hb, wb, le, ag, h, wf, m, rfl⟩ := a
  obtain ⟨out, did, more⟩ := symInstr_sound E ok h wf m u
  rw [exec_plain, exec_all (execQ_exec did), Option.map_some] at run
  obtain ⟨v, rfl, rfl⟩ := outcome_next (Option.some.inj run)
  obtain ⟨_, _, τ, mem, _, c, mv⟩ := more
  cases List.mem_singleton.mp mem
  exact ⟨o, b, v, β, τ, E, hb, wb, Nat.le_trans le c.mono, Agree.trans le ag c.agree,
    c.holds, c.wf, mv, rfl⟩

/-- At the first visit to a loop place the generalized state still
represents this execution. It also becomes the next base. -/
theorem loop {d : Arithmetic.Row} (a : Tracks ctx p base s x)
    (ok : generalize ctx pl s items = .ok ((g, d, first), rest)) :
    let q : SMarks :=
      { regq := placeQuiet ctx pl s.q.regq,
        fq := placeQuietFrame ctx pl s.q.fq, frq := placeQuietFrq pl s.q.frq }
    Tracks ctx p { g with q := q } { g with q := q } x := by
  obtain ⟨o, _, t, _, ρ, E, _, _, _, _, h, wf, m, eq⟩ := a
  obtain ⟨_, _, τ, _, _, arrived, wg, _, _, all⟩ := generalize_sound E pl ok h wf
  obtain ⟨σ, hg, _⟩ := all τ t arrived
  exact ⟨o, t, t, σ, σ, E, hg.q _, wg.q _, Nat.le_refl _, Agree.refl _ _, hg.q _, wg.q _,
    m.fewer (placeQuiet_all ctx pl _) (placeQuietFrame_all ctx pl _) (placeQuietFrq_all pl _), eq⟩

/-- At a join the old base stays in scope. -/
theorem join {arr} (a : Tracks ctx p base s x) (initial : joinFirst ctx base s pl = some first)
    (inbound : arriveJoin ctx pl first s items = .ok arr)
    (ok : generalizeJoin ctx pl first arr.2 = .ok (g, rest)) :
    Tracks ctx p base { g with q := { regq := first.q.regq, fq := first.q.fq, frq := first.q.frq } } x := by
  obtain ⟨o, b, t, β, ρ, E, hb, wb, _, ag, h, wf, m, eq⟩ := a
  obtain ⟨names, size, w, all⟩ := generalizeJoin_sound E pl initial ok hb wb
  have arrived := arriveJoin_sound E pl names inbound h wf w (size.symm ▸ ag)
  obtain ⟨τ, hg, wg, le, carry⟩ := all ρ t arrived
  obtain ⟨regs, frame, runs⟩ := arriveJoin_q inbound
  exact ⟨o, b, t, β, τ, E, hb, wb, le, Agree.trans (Nat.le_refl _) ag carry,
    hg.q _, wg.q _, m.fewer regs frame runs, eq⟩

end Tracks

abbrev Go := Bool → Sym → List Seen → List Nat → List JoinEntry → Sym → Nat → V (List JoinEntry)

/-- On the way to the call there is only one successor. No sibling path
has deposited a join, and all loop headers already seen are behind us. -/
def Pass (ctx : Ctx) (p : Program) (go : Go) (pc : Nat) (x y : State) : Prop :=
  ∃ tr base seen js s items out, (∀ e ∈ seen, e.place.pc ≤ pc) ∧
    Tracks ctx p base s x ∧ Tracks ctx p base s y ∧
    go tr base seen js [] s pc items = .ok out

private theorem follow {go : Go} {tr js out} {seen : List Seen}
    (past : ∀ e ∈ seen, e.place.pc < pc)
    (a : Tracks ctx p base s x) (b : Tracks ctx p base s y)
    (ok : onward ctx tr base seen js go [] (s, .at pc) items = .ok out) :
    Pass ctx p go pc x y := by
  have prior : ∀ e ∈ seen, e.place.pc ≤ pc := fun e mem => Nat.le_of_lt (past e mem)
  simp only [onward] at ok
  cases found : ctx.places.find? (fun pl => pl.pc == pc) with
  | none =>
    simp only [found] at ok
    exact ⟨_, _, _, _, _, _, _, prior, a, b, ok⟩
  | some pl =>
    simp only [found] at ok
    cases kind : pl.isJoin with
    | true =>
      simp only [kind, ↓reduceIte, List.find?_nil] at ok
      split at ok
      · exact (refuse_ok ok).elim
      cases hj : joinFirst ctx base s pl with
      | none => simp only [hj] at ok; exact (refuse_ok ok).elim
      | some first =>
        simp only [hj] at ok
        obtain ⟨_, _, arrive, next⟩ := V.bind_ok ok
        obtain ⟨_, _, gen, next⟩ := V.bind_ok next
        obtain ⟨_, _, onwardOK, _⟩ := V.bind_ok next
        exact ⟨_, _, _, _, _, _, _, prior, a.join hj arrive gen, b.join hj arrive gen, onwardOK⟩
    | false =>
      have miss : seen.find? (fun e => e.place.pc == pc) = none := by
        apply List.find?_eq_none.mpr
        intro e mem
        simpa using (Nat.ne_of_lt (past e mem))
      simp only [kind, Bool.false_eq_true, ↓reduceIte, miss] at ok
      obtain ⟨⟨_, _, _⟩, _, gen, next⟩ := V.bind_ok ok
      obtain ⟨_, _, onwardOK, _⟩ := V.bind_ok next
      refine ⟨_, _, _, _, _, _, _, ?_, a.loop gen, b.loop gen, onwardOK⟩
      intro e mem
      cases mem with
      | head => exact Nat.le_of_eq (by simpa using List.find?_some found)
      | tail _ rest => exact prior e rest

/-- Two concrete paths to a common ordinary call. The paths start at the
same offset, can make different machine choices and need no callee code. -/
inductive Pair (p : Program) (arm : Bool) (dep : String) : Nat → State → State → Prop where
  | site {pc : Nat} {x y : State} {i : Instr}
      (fetch : p.code.lookup pc = some i) (call : callTarget i = some dep)
      (zero : x.reg (arg arm) = 0) (large : 1 < y.reg (arg arm)) : Pair p arm dep pc x y
  | next {pc : Nat} {x y : State} {i : Instr} {u v : Nat → Nat} {x' y' : State}
      (fetch : p.code.lookup pc = some i)
      (ordinary : callTarget i = none) (localStep : tailTarget i = none)
      (plain : shape i.effect = .plain) (forward : pc < i.next)
      (one : execP Perm.all p i u x = some (.next x'))
      (two : execP Perm.all p i v y = some (.next y'))
      (later : Pair p arm dep i.next x' y') : Pair p arm dep pc x y

private theorem single {nexts} (plain : shape i.effect = .plain)
    (ok : symInstr ctx s i items = .ok (nexts, rest)) :
    ∃ g, nexts = [(g, Next.at i.next)] := by
  simp only [symInstr, plain] at ok
  obtain ⟨_, _, _, ok⟩ := V.bind_ok ok
  obtain ⟨_, _, _, ok⟩ := V.bind_ok ok
  exact ⟨_, congrArg Prod.fst (V.pure_ok ok)⟩

variable {dep : String} {stack : Nat} {yes no : SExpr}

/-- Both inputs must survive in the same symbolic state at the call. -/
theorem blocked (code : p.code = ctx.code)
    (find : ctx.callees.lookup dep = some (scalar arm stack (choose yes no)))
    (pair : Pair p arm dep pc x y) (fuel : Nat) : ¬ Pass ctx p (explore ctx fuel) pc x y := by
  induction fuel generalizing pc x y with
  | zero =>
    rintro ⟨_, _, _, _, _, _, _, _, _, _, ok⟩
    simp only [explore] at ok
    exact refuse_ok ok
  | succ fuel ih =>
    rintro ⟨tr, base, seen, js, s, it, out, behind, a, b, ok⟩
    cases hit : ctx.code.lookup pc with
    | none => simp only [explore, hit] at ok; exact refuse_ok ok
    | some i =>
      simp only [explore, hit] at ok
      obtain ⟨sc, _, changed, ok⟩ := V.bind_ok ok
      obtain ⟨_, _, _, ok⟩ := V.bind_ok ok
      obtain ⟨_, tape, step, ok⟩ := V.bind_ok ok
      have left := a.clear changed
      have right := b.clear changed
      cases pair with
      | site got call zero large =>
        rw [code, hit] at got; cases got
        have first := left.input (arm := arm)
        rw [zero] at first
        exact CallGuard.stop first right.input large call find step
      | next got nc nt plain forward one two later =>
        rw [code, hit] at got; cases got
        have ins := symNext_body step
        simp only [symNextBody, nc, nt] at ins
        obtain ⟨g, rfl⟩ := single plain ins
        have past : ∀ e ∈ seen, e.place.pc < i.next :=
          fun e mem => Nat.lt_of_le_of_lt (behind e mem) forward
        apply ih later
        apply follow (tr := tr) (js := js) (out := out) (items := tape) past
          ((left.step ins one).rebase tr) ((right.step ins two).rebase tr)
        cases tr <;> exact ok

/-- This excludes every proof, not just those a particular producer tries.
Neither the branch expressions nor the code after the call have to be
inspected. There is no premise about what the supplier does. -/
theorem denied (code : p.code = ctx.code) (pieces : ctx.pieces = [])
    (arrays : ctx.contract.valArrays = [])
    (find : ctx.callees.lookup dep = some (scalar arm stack (choose yes no)))
    (a : ctx.contract.pre p x) (b : ctx.contract.pre p y)
    (pair : Pair p arm dep 0 x.plain y.plain) (proof : List Item) :
    verdict ctx proof ≠ none := by
  intro good
  cases pass : verdictOne ctx proof with
  | some why => simp [verdict, pass] at good
  | none =>
    obtain ⟨_, _, _, _, ok⟩ := verdictOne_ok pass
    unfold verify at ok
    obtain ⟨_, _, run, _⟩ := V.bind_ok ok
    exact blocked code find pair PATH ⟨true, _, [], [], _, _, _, by simp,
      Tracks.begin code pieces arrays a, Tracks.begin code pieces arrays b, run⟩

/-- Fix the caller's instructions and promise. A candidate may supply any
places, checks and proof items. Other imports and definitions may vary. -/
theorem refused {f : Fn} {done : List (String × Contract)}
    (code : p.code = f.code) (flat : f.contract.decreases = none)
    (arrays : f.contract.valArrays = [])
    (find : done.lookup dep = some (scalar arm stack (choose yes no)))
    (a : f.contract.pre p x) (b : f.contract.pre p y)
    (pair : Pair p arm dep 0 x.plain y.plain) (defs : List Def) (more : List Fn) :
    verdictFrom [] defs done (f :: more) ≠ none := by
  intro good
  simp only [verdictFrom, flat, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at good
  split at good
  · cases good
  split at good
  · cases good
  next pass => exact denied code rfl arrays find a b pair f.proof pass

end CallPath

#print axioms CallPath.Tracks.begin
#print axioms CallPath.Tracks.clear
#print axioms CallPath.Tracks.step
#print axioms CallPath.Tracks.loop
#print axioms CallPath.Tracks.join
#print axioms CallPath.blocked
#print axioms CallPath.denied
#print axioms CallPath.refused
