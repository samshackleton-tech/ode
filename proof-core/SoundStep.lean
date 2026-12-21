import SoundState
/-!
# Why the verifier's yes is right, 3: an instruction on symbols and the instruction on the machine
-/
namespace Ode
open Arithmetic

/-- The setting of every lemma here: the verifier's `ctx` is of the program `p`, and `s0` is a state at the
function's entry of which the caller has seen to what the contract asks; the program is loaded there, and
no byte of its files' read-only data is one the function may write. -/
structure Setting (ctx : Ctx) (p : Program) (s0 : State) : Prop where
  code : p.code = ctx.code
  pre : ctx.contract.pre p s0
  quiet : ctx.contract.quietAt s0
  loaded : Loaded ctx.pieces s0
  dataQuiet : ∀ k pc, ctx.pieces[k]? = some pc → ∀ j, j < pc.bytes.length → s0.marks.mem (s0.data k + j) = false
  apart : ∀ a, inPieces ctx.pieces s0 a = true → ctx.contract.inFrame s0 a = false ∧ ctx.contract.inOut s0 a = false

namespace Setting
variable {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
include E
theorem rip : s0.rip = p.base := E.pre.1
theorem small (r : Nat) : s0.reg r < M64 := E.pre.2.1 r
theorem stackAt : ctx.contract.stackAt s0 ≤ s0.reg RSP := E.pre.2.2.1
theorem stack : ctx.contract.stack ≤ s0.reg RSP := Nat.le_trans (Contract.stack_le_stackAt _ _) E.stackAt
theorem above : s0.reg RSP + ctx.contract.slot < M64 := E.pre.2.2.2.1
theorem fits {o : Nat} {i : Instr} (h : (o, i) ∈ p.code) : p.base + i.next < M64 := E.pre.2.2.2.2.1 (o, i) h
theorem regionAt {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) :
    s0.reg r + l.val s0 ≤ M64 ∧ (s0.reg r + l.val s0 ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) :=
  E.pre.2.2.2.2.2.1 r l h
theorem region {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) :
    s0.reg r + l.val s0 ≤ M64 ∧ (s0.reg r + l.val s0 ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) := by
  obtain ⟨h1, h2⟩ := E.regionAt h
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact ⟨h1, h2.elim (fun ha => Or.inl (by omega)) Or.inr⟩
theorem byte {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) (k : Nat) (hk : k < l.val s0) : (s0.mem (s0.reg r + k)).val < 256 :=
  (s0.mem _).isLt
/-- A run given to write: in memory, and apart from the frame and the address to return to. -/
theorem outAt {x : String} {r n : Nat} (h : (x, r, n) ∈ ctx.contract.outs) :
    s0.reg r + n ≤ M64 ∧ (s0.reg r + n ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) :=
  ⟨(E.pre.2.2.2.2.2.2.1 x r n h).1, (E.pre.2.2.2.2.2.2.1 x r n h).2.1⟩
theorem out {x : String} {r n : Nat} (h : (x, r, n) ∈ ctx.contract.outs) :
    s0.reg r + n ≤ M64 ∧ (s0.reg r + n ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) := by
  obtain ⟨h1, h2⟩ := E.outAt h
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact ⟨h1, h2.elim (fun ha => Or.inl (by omega)) Or.inr⟩
theorem outRegion {x : String} {r n : Nat} (h : (x, r, n) ∈ ctx.contract.outs) {r' : Nat} {l : RegionLen} (h' : (r', l) ∈ ctx.contract.regions) :
    s0.reg r + n ≤ s0.reg r' ∨ s0.reg r' + l.val s0 ≤ s0.reg r := (E.pre.2.2.2.2.2.2.1 x r n h).2.2 r' l h'
/-- Two runs given to write, not the same one, lie apart. -/
theorem outOut {i j : Nat} {x x' : String} {r n r' n' : Nat} (hi : ctx.contract.outs[i]? = some (x, r, n))
    (hj : ctx.contract.outs[j]? = some (x', r', n')) (ne : i ≠ j) :
    s0.reg r + n ≤ s0.reg r' ∨ s0.reg r' + n' ≤ s0.reg r := by
  have P := List.pairwise_iff_getElem.mp E.pre.2.2.2.2.2.2.2.1
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := P i j li lj lt
    rw [ei, ej] at this
    exact this
  · have := P j i lj li gt
    rw [ei, ej] at this
    exact this.symm
/-- An address in a run given to read is in no run given to write. -/
theorem region_notOut {r : Nat} {l : RegionLen} (h : (r, l) ∈ ctx.contract.regions) {a : Nat} (h1 : s0.reg r ≤ a) (h2 : a < s0.reg r + l.val s0) :
    ctx.contract.inOut s0 a = false := by
  unfold Contract.inOut
  rw [List.any_eq_false]
  intro ⟨x, r', n⟩ hm
  have := E.outRegion hm h
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega
theorem frame_notOutAt {a : Nat} (h1 : s0.reg RSP - ctx.contract.stackAt s0 ≤ a) (h2 : a < s0.reg RSP + ctx.contract.slot) :
    ctx.contract.inOut s0 a = false := by
  unfold Contract.inOut
  rw [List.any_eq_false]
  intro ⟨x, r', n⟩ hm
  have := (E.outAt hm).2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega
/-- An address of the frame, or of the address to return to, is in no run given to write. -/
theorem frame_notOut {a : Nat} (h1 : s0.reg RSP - ctx.contract.stack ≤ a) (h2 : a < s0.reg RSP + ctx.contract.slot) :
    ctx.contract.inOut s0 a = false := by
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact E.frame_notOutAt (by omega) h2
end Setting

theorem indexOf_lt (name : String) : ∀ (l : List String) (k r : Nat), indexOf name l k = some r → r < k + l.length
  | [], _, _, h => by simp [indexOf] at h
  | n :: ns, k, r, h => by
    simp only [indexOf] at h
    split at h
    · injection h with h; subst h; simp
    · have := indexOf_lt name ns (k + 1) r h
      simp only [List.length_cons]; omega

/-- A register's number, by its name on either machine, is below thirty-two. -/
theorem regIndex_lt {name : String} {r : Nat} (h : regIndex name = some r) : r < 32 := by
  unfold regIndex at h
  split at h
  next r' e =>
    injection h with h; subst h
    have := indexOf_lt name regNames 0 r' e
    simp [regNames] at this
    omega
  next =>
    have := indexOf_lt name regNamesArm 0 r h
    simpa [regNamesArm] using this

theorem regOf_lt {bind : Bind} {n : String} {r : Nat} (h : regOf bind n = some r) : r < 32 := by
  unfold regOf at h
  split at h
  · cases hb : bind.lookup n with
    | none => simp [hb] at h
    | some x => simp [hb] at h; exact regIndex_lt h
  · exact regIndex_lt h

/-- The register the verifier reads a name as: the register the machine reads it as, and one the function's
machine has. -/
theorem Ctx.regOf_some {ctx : Ctx} {bind : Bind} {n : String} {r : Nat} (h : ctx.regOf bind n = some r) :
    Ode.regOf bind n = some r ∧ r < ctx.nreg := by
  unfold Ctx.regOf at h
  cases hr : Ode.regOf bind n with
  | none => rw [hr] at h; cases h
  | some r' =>
    rw [hr] at h
    simp only [Option.filter] at h
    split at h
    next hlt => injection h with h; subst h; exact ⟨rfl, of_decide_eq_true hlt⟩
    next => cases h

theorem regOfIn_mem (name : String) : ∀ (args : List (String × Kind)) (regs : List Nat) (r : Nat),
    regOfIn name args regs = some r → r ∈ regs
  | [], _, _, h => by simp [regOfIn] at h
  | _ :: _, [], _, h => by simp [regOfIn] at h
  | (n, _) :: args, x :: regs, r, h => by
    simp only [regOfIn] at h
    split at h
    · injection h with h; subst h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (regOfIn_mem name args regs r h)

theorem regionsIn_mem (c : Contract) : ∀ (args : List (String × Kind)) (regs : List Nat) (b : Nat) (l : RegionLen),
    (b, l) ∈ regionsIn c args regs → b ∈ regs ∧ ∀ lr, l = .reg lr → ∃ len, c.regOf len = some lr
  | [], _, _, _, h => by simp [regionsIn] at h
  | _ :: _, [], _, _, h => by simp [regionsIn] at h
  | (_, .number) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    have := regionsIn_mem c args regs b l h
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .out _) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    have := regionsIn_mem c args regs b l h
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .fixed _) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    have := regionsIn_mem c args regs b l h
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .inout _) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    have := regionsIn_mem c args regs b l h
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .valArray _ _ _) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    have := regionsIn_mem c args regs b l h
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .bytesConst cnt) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    cases h with
    | head => exact ⟨List.mem_cons_self .., fun _ hlr => nomatch hlr⟩
    | tail _ h =>
      have := regionsIn_mem c args regs b l h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .bytes len) :: args, x :: regs, b, l, h => by
    simp only [regionsIn] at h
    split at h
    next l' hl =>
      cases h with
      | head => exact ⟨List.mem_cons_self .., fun lr hlr => by injection hlr with hlr; subst hlr; exact ⟨len, hl⟩⟩
      | tail _ h =>
        have := regionsIn_mem c args regs b l h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    next =>
      have := regionsIn_mem c args regs b l h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- A register an argument is in is a register of the function's machine. -/
theorem argRegs_lt {c : Contract} {r : Nat} (h : r ∈ c.argRegs) : r < c.regs := (argRegs_spec h).1

theorem regions_lt {c : Contract} {b : Nat} {l : RegionLen} (h : (b, l) ∈ c.regions) :
    b < c.regs ∧ ∀ lr, l = .reg lr → lr < c.regs := by
  obtain ⟨hb, hl⟩ := regionsIn_mem c c.args c.argRegs b l h
  refine ⟨argRegs_lt hb, fun lr hlr => ?_⟩
  obtain ⟨len, hlen⟩ := hl lr hlr
  exact argRegs_lt (regOfIn_mem len c.args c.argRegs lr hlen)

theorem signed_ev (ρ : Nat → Int) (r : Row) : ev ρ (signed r) = ev ρ r ∨ ev ρ (signed r) = ev ρ r - 2 ^ 64 := by
  unfold signed
  split
  next k hk =>
    split
    · right; rw [ev_isConst hk]; simp
    · left; rfl
  next => left; rfl

theorem lookupByte_mem {r : Nat} {o : Row} : ∀ {l : List (Nat × Nat × Row)} {v : Nat}, lookupByte r o l = some v → (v, r, o) ∈ l
  | [], _, h => by simp [lookupByte] at h
  | (v', r', o') :: rest, v, h => by
    simp only [lookupByte] at h
    split at h
    next e => injection h with h; subst h; rw [e.1, e.2]; exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (lookupByte_mem h)

/-- From one state of the verifier to a later one: the unknowns in use keep their values, and what the
later state holds is so. -/
structure Carried (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (ρ' : Nat → Int) (s' : Sym) (st' : State) : Prop where
  agree : Agree s.nvars ρ ρ'
  mono : s.nvars ≤ s'.nvars
  holds : Holds ctx s0 ρ' s' st'
  wf : WF ctx s'

theorem Carried.here {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    Carried ctx s0 ρ s ρ s st := ⟨Agree.refl _ _, Nat.le_refl _, H, wf⟩

theorem Carried.then {ctx : Ctx} {s0 : State} {ρ ρ1 ρ2 : Nat → Int} {s s1 s2 : Sym} {st1 st2 : State}
    (a : Carried ctx s0 ρ s ρ1 s1 st1) (b : Carried ctx s0 ρ1 s1 ρ2 s2 st2) : Carried ctx s0 ρ s ρ2 s2 st2 :=
  ⟨Agree.trans a.mono a.agree b.agree, Nat.le_trans a.mono b.mono, b.holds, b.wf⟩

/-- The unknowns with one more given a value. -/
def extend (ρ : Nat → Int) (n : Nat) (x : Int) : Nat → Int := fun k => if k = n then x else ρ k

theorem extend_new (ρ : Nat → Int) (n : Nat) (x : Int) : extend ρ n x n = x := by simp [extend]

theorem extend_agree (ρ : Nat → Int) (n : Nat) (x : Int) : Agree n ρ (extend ρ n x) := fun k hk => by
  show ρ k = if k = n then x else ρ k
  rw [if_neg (by omega)]

/-- One more unknown, with facts of it and one thing known of it: what the state held stays so, where the
facts and the thing known are so of the value the unknown is given. -/
theorem Carried.fresh {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (x : Int) (rows : List Row) (k : Known)
    (hb : ∀ f ∈ rows, bounded (s.nvars + 1) f) (hk : k.wf (s.nvars + 1) s.terms.length)
    (hrows : ∀ f ∈ rows, f.holds (extend ρ s.nvars x)) (hknown : k.holds ctx s0 (extend ρ s.nvars x) s.terms) :
    Carried ctx s0 ρ s (extend ρ s.nvars x) { s with nvars := s.nvars + 1, known := k :: s.known, facts := rows ++ s.facts } st := by
  have ag := extend_agree ρ s.nvars x
  have H' := H.agree wf ag
  have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
  refine ⟨ag, le, ?_, ?_⟩
  · exact {
      range := H'.range
      vecIntact := H'.vecIntact
      muts := H'.muts
      mutBytes := H'.mutBytes
      entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns, bytes := H'.bytes,
      spec := H'.spec, mem := H'.mem, wrote := H'.wrote, words := H'.words,
      facts := fun f m => (List.mem_append.mp m).elim (hrows f) (H'.facts f),
      known := fun k' m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hknown
        · exact H'.known k' m }
  · exact {
      range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩
      muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m)
      mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩
      noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange
      base := Nat.le_trans wf.base le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      frame := fun o v m => bounded_mono le (wf.frame o v m)
      frameW := wf.frameW
      frameB := fun o v m => bounded_mono le (wf.frameB o v m)
      frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)
      bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩
      words := wf.words.mono rfl rfl rfl le
      facts := fun f m => (List.mem_append.mp m).elim (hb f) (fun m => bounded_mono le (wf.facts f m))
      known := fun k' m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hk
        · exact Known.wf_mono le (Nat.le_refl _) (wf.known k' m) }

/-- More unknowns at once, with facts of them and one thing known of them: what the state held stays so,
where the facts and the thing known are so of the values the unknowns are given. -/
theorem Carried.more {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (m : Nat) (ag : Agree s.nvars ρ ρ') (rows : List Row) (k : Known)
    (hb : ∀ f ∈ rows, bounded (s.nvars + m) f) (hk : k.wf (s.nvars + m) s.terms.length)
    (hrows : ∀ f ∈ rows, f.holds ρ') (hknown : k.holds ctx s0 ρ' s.terms) :
    Carried ctx s0 ρ s ρ' { s with nvars := s.nvars + m, known := k :: s.known, facts := rows ++ s.facts } st := by
  have H' := H.agree wf ag
  have le : s.nvars ≤ s.nvars + m := Nat.le_add_right _ _
  refine ⟨ag, le, ?_, ?_⟩
  · exact {
      range := H'.range
      vecIntact := H'.vecIntact
      muts := H'.muts
      mutBytes := H'.mutBytes
      entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns, bytes := H'.bytes,
      spec := H'.spec, mem := H'.mem, wrote := H'.wrote, words := H'.words,
      facts := fun f m => (List.mem_append.mp m).elim (hrows f) (H'.facts f),
      known := fun k' m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hknown
        · exact H'.known k' m }
  · exact {
      range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩
      muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m)
      mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩
      noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange
      base := Nat.le_trans wf.base le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      frame := fun o v m => bounded_mono le (wf.frame o v m)
      frameW := wf.frameW
      frameB := fun o v m => bounded_mono le (wf.frameB o v m)
      frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)
      bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩
      words := wf.words.mono rfl rfl rfl le
      facts := fun f m => (List.mem_append.mp m).elim (hb f) (fun m => bounded_mono le (wf.facts f m))
      known := fun k' m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact hk
        · exact Known.wf_mono le (Nat.le_refl _) (wf.known k' m) }

/-- More unknowns at once, of which nothing is said: what the state held stays so. -/
theorem Carried.unknowns {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (m : Nat) (ag : Agree s.nvars ρ ρ') :
    Carried ctx s0 ρ s ρ' { s with nvars := s.nvars + m } st := by
  have H' := H.agree wf ag
  have le : s.nvars ≤ s.nvars + m := Nat.le_add_right _ _
  refine ⟨ag, le, ?_, ?_⟩
  · exact {
      range := H'.range
      vecIntact := H'.vecIntact
      muts := H'.muts
      mutBytes := H'.mutBytes
      entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns, bytes := H'.bytes,
      spec := H'.spec, mem := H'.mem, wrote := H'.wrote, words := H'.words, facts := H'.facts, known := H'.known }
  · exact {
      range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩
      muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m)
      mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩
      noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange
      base := Nat.le_trans wf.base le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      frame := fun o v m => bounded_mono le (wf.frame o v m)
      frameW := wf.frameW
      frameB := fun o v m => bounded_mono le (wf.frameB o v m)
      frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)
      bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩
      words := wf.words.mono rfl rfl rfl le
      facts := fun f m => bounded_mono le (wf.facts f m)
      known := fun k' m => Known.wf_mono le (Nat.le_refl _) (wf.known k' m) }

/-- The register with a table's count of blocks is one of the machine's. -/
theorem tableAt_lt {c : Contract} {j : Nat} {x : String} {r count l : Nat} (h : c.tableAt j = some (x, r, count, l)) : l < c.regs := by
  unfold Contract.tableAt at h
  cases hj : c.fixeds[j]? with
  | none => rw [hj] at h; cases h
  | some t =>
    obtain ⟨x', r', n⟩ := t
    rw [hj] at h
    simp only at h
    cases hl : c.lanes.lookup x' with
    | none => rw [hl] at h; cases h
    | some y =>
      rw [hl] at h
      simp only at h
      cases hr : c.regOf y with
      | none => rw [hr] at h; cases h
      | some l' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h
        exact argRegs_lt (regOfIn_mem y c.args c.argRegs l' hr)

theorem lookupByteVar_mem {v r : Nat} {o : Row} : ∀ {l : List (Nat × Nat × Row)}, lookupByteVar v r l = some o → (v, r, o) ∈ l
  | [], h => by simp [lookupByteVar] at h
  | (v', r', o') :: rest, h => by
    unfold lookupByteVar at h
    split at h
    next he =>
      injection h with h; subst h; obtain ⟨rfl, rfl⟩ := he
      exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (lookupByteVar_mem h)

theorem readByte_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {r : Nat} {o v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readByte ctx s r o items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : bounded s.nvars o) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars v ∧
      ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ 0 ≤ ev ρ' o ∧ ev ρ' o < len.val s0 ∧
        ev ρ' v = s0.mem (s0.reg base + (ev ρ' o).toNat) := by
  cases hreg : ctx.contract.regions[r]? with
  | none => simp only [readByte, hreg] at h; exact (refuse_ok h).elim
  | some bl =>
    obtain ⟨base, len⟩ := bl
    simp only [readByte, hreg] at h
    obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
    have g1 := entail_sound e1 ρ H.facts
    have g2 := entail_sound e2 ρ H.facts
    have hlen := (regions_lt (List.mem_of_getElem? hreg)).2
    simp only [ev_sub, ev_const] at g2
    rw [RegionLen.ev_row H.entry len hlen] at g2
    cases hv : lookupByte r o s.bytes with
    | some v0 =>
      simp only [hv] at h
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      have m := lookupByte_mem hv
      obtain ⟨base', len', hr', _, _, h4⟩ := H.bytes v0 r o m
      rw [hreg] at hr'
      injection hr' with hr'
      injection hr' with hb1 hb2
      subst hb1 hb2
      refine ⟨ρ, Carried.here H wf, bounded_var (wf.bytes v0 r o m).1, base, len, rfl, g1, by omega, ?_⟩
      rw [ev_var]; exact h4
    | none =>
      simp only [hv] at h
      obtain ⟨opt, r3, _, h⟩ := V.bind_ok h
      cases opt with
      | some v0 =>
        cases hlv : lookupByteVar v0 r s.bytes with
        | none => simp only [hlv] at h; exact (refuse_ok h).elim
        | some o' =>
          simp only [hlv] at h
          obtain ⟨_, r4, e3, h⟩ := V.bind_ok h
          obtain ⟨_, r5, e4, h⟩ := V.bind_ok h
          have hp := V.pure_ok h; injection hp with hp _; injection hp with h1 h2; subst h1 h2
          have m := lookupByteVar_mem hlv
          obtain ⟨base', len', hr', _, _, h4⟩ := H.bytes v0 r o' m
          rw [hreg] at hr'; injection hr' with hr'; injection hr' with hb1 hb2; subst hb1 hb2
          have g3 := entail_sound e3 ρ H.facts
          have g4 := entail_sound e4 ρ H.facts
          simp only [ev_sub] at g3 g4
          have heq : ev ρ o = ev ρ o' := by omega
          refine ⟨ρ, Carried.here H wf, bounded_var (wf.bytes v0 r o' m).1, base, len, rfl, g1, by omega, ?_⟩
          rw [ev_var, heq]; exact h4
      | none =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      let ρ' : Nat → Int := fun k => if k = s.nvars then (s0.mem (s0.reg base + (ev ρ o).toNat) : Int) else ρ k
      have ag : Agree s.nvars ρ ρ' := fun k hk => by
        show ρ k = if k = s.nvars then _ else ρ k
        rw [if_neg (by omega)]
      have H' := H.agree wf ag
      have eo : ev ρ' o = ev ρ o := (ev_agree hb ag).symm
      have new : ρ' s.nvars = (s0.mem (s0.reg base + (ev ρ o).toNat) : Int) := by
        show (if s.nvars = s.nvars then _ else ρ s.nvars) = _
        rw [if_pos rfl]
      have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
      refine ⟨ρ', ⟨ag, le, ?_, ?_⟩, bounded_var (Nat.lt_succ_self _), base, len, rfl, by rw [eo]; exact g1, by rw [eo]; omega, ?_⟩
      · exact {
          range := H'.range
          vecIntact := H'.vecIntact
          muts := H'.muts
          mutBytes := H'.mutBytes
          entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns,
          spec := H'.spec, mem := H'.mem, wrote := H'.wrote, words := H'.words, known := H'.known,
          facts := by
            intro f hf
            simp only [List.mem_cons] at hf
            rcases hf with rfl | rfl | hf
            · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
            · rw [holds_iff, ev_sub, ev_const, ev_var, new]
              have := E.byte (List.mem_of_getElem? hreg) (ev ρ o).toNat (by omega)
              omega
            · exact H'.facts f hf
          bytes := by
            intro v1 r1 o1 hm
            simp only [List.mem_cons] at hm
            rcases hm with heq | hm
            · injection heq with h1 h2
              injection h2 with h2 h3
              subst h1 h2 h3
              exact ⟨base, len, hreg, by rw [eo]; exact g1, by rw [eo]; omega, by rw [new, eo]⟩
            · exact H'.bytes v1 r1 o1 hm }
      · exact {
          range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩
          muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m)
          mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩
          noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange
          base := Nat.le_trans wf.base le
          reg := fun r hr => bounded_mono le (wf.reg r hr)
          zf := Flag.bounded_mono le wf.zf
          cf := Flag.bounded_mono le wf.cf
          frame := fun o v m => bounded_mono le (wf.frame o v m)
          frameW := wf.frameW
          frameB := fun o v m => bounded_mono le (wf.frameB o v m)
          frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)
          spec := fun f m => SFact.bounded_mono le (wf.spec f m)
          wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩
          words := wf.words.mono rfl rfl rfl le
          known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m)
          facts := by
            intro f hf
            simp only [List.mem_cons] at hf
            rcases hf with rfl | rfl | hf
            · exact bounded_var (Nat.lt_succ_self _)
            · exact bounded_sub (bounded_const _ _) (bounded_var (Nat.lt_succ_self _))
            · exact bounded_mono le (wf.facts f hf)
          bytes := by
            intro v1 r1 o1 hm
            simp only [List.mem_cons] at hm
            rcases hm with heq | hm
            · injection heq with h1 h2
              injection h2 with h2 h3
              subst h1 h2 h3
              exact ⟨Nat.lt_succ_self _, bounded_mono le hb⟩
            · exact ⟨Nat.lt_of_lt_of_le (wf.bytes v1 r1 o1 hm).1 le, bounded_mono le (wf.bytes v1 r1 o1 hm).2⟩ }
      · rw [ev_var, new, eo]

/-! ## The value of an effect's expression -/

/-- What a value on symbols says of the number `x` the machine works out. -/
def EV.sem (ρ : Nat → Int) (n : Nat) (x : Nat) : EV → Prop
  | .lin r => x < M64 ∧ (x : Int) = ev ρ r ∧ bounded n r
  | .equal a b => x = (if ev ρ a = ev ρ b then 1 else 0) ∧ bounded n a ∧ bounded n b
  | .below a b => x = (if ev ρ a < ev ρ b then 1 else 0) ∧ bounded n a ∧ bounded n b

theorem EV.sem_agree {ρ ρ' : Nat → Int} {n m x : Nat} {v : EV} (h : EV.sem ρ n x v) (a : Agree n ρ ρ') (le : n ≤ m) : EV.sem ρ' m x v := by
  cases v with
  | lin r => exact ⟨h.1, by rw [← ev_agree h.2.2 a]; exact h.2.1, bounded_mono le h.2.2⟩
  | equal x y => exact ⟨by rw [← ev_agree h.2.1 a, ← ev_agree h.2.2 a]; exact h.1, bounded_mono le h.2.1, bounded_mono le h.2.2⟩
  | below x y => exact ⟨by rw [← ev_agree h.2.1 a, ← ev_agree h.2.2 a]; exact h.1, bounded_mono le h.2.1, bounded_mono le h.2.2⟩

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a', b') :: rest, a, b, h => by
    simp only [List.lookup] at h
    split at h
    next e =>
      injection h with h; subst h
      have : a = a' := by simpa using e
      subst this
      exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (lookup_mem h)

theorem findRegion_spec {addr : Row} : ∀ {l : List (Nat × RegionLen)} {k : Nat} {w : Where}, findRegion addr l k = some w →
    ∃ r o base len, w = .region r o ∧ k ≤ r ∧ l[r - k]? = some (base, len) ∧ o = Lin.sub addr (Lin.var base)
  | [], _, _, h => by simp [findRegion] at h
  | (base, len) :: more, k, w, h => by
    simp only [findRegion] at h
    split at h
    next =>
      injection h with h; subst h
      exact ⟨k, _, base, len, rfl, Nat.le_refl _, by simp, rfl⟩
    next =>
      obtain ⟨r, o, b, l, hw, hk, hr, ho⟩ := findRegion_spec h
      refine ⟨r, o, b, l, hw, by omega, ?_, ho⟩
      have : r - k = (r - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

theorem findOut_spec {addr : Row} : ∀ {l : List (String × Nat × Nat)} {k : Nat} {w : Where}, findOut addr l k = some w →
    ∃ r o name base n, w = .out r o ∧ k ≤ r ∧ l[r - k]? = some (name, base, n) ∧ o = Lin.sub addr (Lin.var base)
  | [], _, _, h => by simp [findOut] at h
  | (name, base, n) :: more, k, w, h => by
    simp only [findOut] at h
    split at h
    next =>
      injection h with h; subst h
      exact ⟨k, _, name, base, n, rfl, Nat.le_refl _, by simp, rfl⟩
    next =>
      obtain ⟨r, o, nm, b, n', hw, hk, hr, ho⟩ := findOut_spec h
      refine ⟨r, o, nm, b, n', hw, by omega, ?_, ho⟩
      have : r - k = (r - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

theorem outsIn_mem : ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r n : Nat),
    (x, r, n) ∈ outsIn args regs → r ∈ regs
  | [], _, _, _, _, h => by simp [outsIn] at h
  | _ :: _, [], _, _, _, h => by simp [outsIn] at h
  | (name, .out k) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn, List.mem_cons] at h
    rcases h with e | h
    · injection e with _ e; injection e with e _; rw [e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)
  | (name, .number) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn] at h
    exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)
  | (name, .bytes _) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn] at h
    exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)
  | (name, .bytesConst _) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn] at h
    exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)
  | (name, .fixed _) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn] at h
    exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)
  | (name, .inout k) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn, List.mem_cons] at h
    rcases h with e | h
    · injection e with _ e; injection e with e _; rw [e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)
  | (name, .valArray _ _ _) :: args, reg :: regs, x, r, n, h => by
    simp only [outsIn] at h
    exact List.mem_cons_of_mem _ (outsIn_mem args regs x r n h)

theorem outs_lt {c : Contract} {x : String} {r n : Nat} (h : (x, r, n) ∈ c.outs) : r < c.regs :=
  argRegs_lt (outsIn_mem c.args c.argRegs x r n h)

/-- What `keepWrote` keeps was known before, and is of another run or of another place of this run. -/
theorem keepWrote_spec {w : Nat} {o : Row} : ∀ {l rest : List (Nat × Row × Row)}, keepWrote w o l = some rest →
    ∀ w' o' x', (w', o', x') ∈ rest → (w', o', x') ∈ l ∧ (w' ≠ w ∨ w' = w ∧ ∃ k, Lin.isConst (Lin.sub o o') = some k ∧ k ≠ 0)
  | [], rest, h => by
    simp only [keepWrote] at h
    injection h with h; subst h
    intro _ _ _ m; cases m
  | (w1, o1, x1) :: more, rest, h => by
    simp only [keepWrote] at h
    cases hr : keepWrote w o more with
    | none => simp [hr] at h
    | some rest' =>
      simp only [hr] at h
      have ih := keepWrote_spec hr
      intro w' o' x' m
      split at h
      next ne =>
        injection h with h; subst h
        rcases List.mem_cons.mp m with e | m
        · injection e with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
          exact ⟨List.mem_cons_self .., Or.inl ne⟩
        · exact ⟨List.mem_cons_of_mem _ (ih w' o' x' m).1, (ih w' o' x' m).2⟩
      next eq =>
        have eq : w1 = w := Decidable.of_not_not eq
        split at h
        next k hk =>
          split at h
          next k0 => injection h with h; subst h; exact ⟨List.mem_cons_of_mem _ (ih w' o' x' m).1, (ih w' o' x' m).2⟩
          next kne =>
            injection h with h; subst h
            rcases List.mem_cons.mp m with e | m
            · injection e with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
              exact ⟨List.mem_cons_self .., Or.inr ⟨eq, k, hk, kne⟩⟩
            · exact ⟨List.mem_cons_of_mem _ (ih w' o' x' m).1, (ih w' o' x' m).2⟩
        next => cases h

theorem locate_frame {ctx : Ctx} {addr : Row} {c : Int} (h : locate ctx addr = some (.frame c)) :
    Lin.isConst (Lin.sub addr (Lin.var RSP)) = some c := by
  cases hk : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c' => simp only [locate, hk] at h; injection h with h; injection h with h; rw [h]
  | none =>
    cases hd : dataOff ctx addr with
    | some c' => simp only [locate, hk, hd] at h; injection h with h; cases h
    | none =>
      simp only [locate, hk, hd] at h
      cases hf : findRegion addr ctx.contract.regions 0 with
      | some w =>
        simp only [hf] at h
        obtain ⟨r, o, b, l, hw, _⟩ := findRegion_spec hf
        injection h with h; rw [hw] at h; cases h
      | none =>
        simp only [hf] at h
        obtain ⟨r, o, nm, b, n, hw, _⟩ := findOut_spec h
        cases hw

theorem locate_region {ctx : Ctx} {addr : Row} {r : Nat} {o : Row} (h : locate ctx addr = some (.region r o)) :
    ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ o = Lin.sub addr (Lin.var base) := by
  cases hk : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c' => simp only [locate, hk] at h; injection h with h; cases h
  | none =>
    cases hd : dataOff ctx addr with
    | some c' => simp only [locate, hk, hd] at h; injection h with h; cases h
    | none =>
      simp only [locate, hk, hd] at h
      cases hf : findRegion addr ctx.contract.regions 0 with
      | some w =>
        simp only [hf] at h
        injection h with h
        subst h
        obtain ⟨r', o', b, l, hw, _, hr, ho⟩ := findRegion_spec hf
        injection hw with h1 h2
        subst h1 h2
        exact ⟨b, l, by simpa using hr, ho⟩
      | none =>
        simp only [hf] at h
        obtain ⟨r', o', nm, b, n, hw, _⟩ := findOut_spec h
        cases hw

theorem locate_out {ctx : Ctx} {addr : Row} {w : Nat} {o : Row} (h : locate ctx addr = some (.out w o)) :
    ∃ name base n, ctx.contract.outs[w]? = some (name, base, n) ∧ o = Lin.sub addr (Lin.var base) := by
  cases hk : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c' => simp only [locate, hk] at h; injection h with h; cases h
  | none =>
    cases hd : dataOff ctx addr with
    | some c' => simp only [locate, hk, hd] at h; injection h with h; cases h
    | none =>
      simp only [locate, hk, hd] at h
      cases hf : findRegion addr ctx.contract.regions 0 with
      | some w' =>
        simp only [hf] at h
        injection h with h
        subst h
        obtain ⟨r', o', b, l, hw, _⟩ := findRegion_spec hf
        cases hw
      | none =>
        simp only [hf] at h
        obtain ⟨r', o', nm, b, n, hw, _, hr, ho⟩ := findOut_spec h
        injection hw with h1 h2
        subst h1 h2
        exact ⟨nm, b, n, by simpa using hr, ho⟩

/-- An address the verifier places in the file's data: the function's file has data, and the address is the
unknown that is the data's address, plus that number. -/
theorem locate_data {ctx : Ctx} {addr : Row} {c : Int} (h : locate ctx addr = some (.data c)) :
    ctx.data ≠ [] ∧ Lin.isConst (Lin.sub addr (Lin.var (dataVar ctx))) = some c := by
  cases hk : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
  | some c' => simp only [locate, hk] at h; injection h with h; cases h
  | none =>
    cases hd : dataOff ctx addr with
    | some c' =>
      simp only [locate, hk, hd] at h
      injection h with h; injection h with h; subst h
      unfold dataOff at hd
      split at hd
      · cases hd
      next he => exact ⟨fun e => he (by rw [e]; rfl), hd⟩
    | none =>
      simp only [locate, hk, hd] at h
      cases hf : findRegion addr ctx.contract.regions 0 with
      | some w =>
        simp only [hf] at h
        obtain ⟨r, o, b, l, hw, _⟩ := findRegion_spec hf
        injection h with h; rw [hw] at h; cases h
      | none =>
        simp only [hf] at h
        obtain ⟨r, o, nm, b, n, hw, _⟩ := findOut_spec h
        cases hw

theorem inFrame_spec {ctx : Ctx} {s : Sym} {c : Int} (h : inFrame ctx s c = true) :
    ∃ sp, s.sp = some sp ∧ sp ≤ c ∧ c + 8 ≤ 0 ∧ -(ctx.contract.stack : Int) ≤ c := by
  unfold inFrame at h
  split at h
  next sp hsp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨sp, hsp, h.1.1, h.1.2, h.2⟩
  next => contradiction

theorem inFrameB_spec {ctx : Ctx} {s : Sym} {c : Int} (h : inFrameB ctx s c = true) :
    ∃ sp, s.sp = some sp ∧ sp ≤ c ∧ c + 1 ≤ 0 ∧ -(ctx.contract.stack : Int) ≤ c := by
  unfold inFrameB at h
  split at h
  next sp hsp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨sp, hsp, h.1.1, h.1.2, h.2⟩
  next => contradiction

theorem pow8 : (256 : Nat) ^ 8 = M64 := by decide

/-- One byte of the frame, at `c` from where the stack pointer was at entry: where it is, and that the
function may read and write it. -/
theorem frameB_address {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {c : Int}
    (h1 : -(ctx.contract.stack : Int) ≤ c) (h2 : c + 1 ≤ 0) (a : Nat) (ha : (a : Int) = (s0.reg RSP : Int) + c) :
    allowed (ctx.contract.perm ctx.pieces s0).read a 1 = true ∧ allowed (ctx.contract.perm ctx.pieces s0).write a 1 = true ∧
    ((s0.reg RSP : Int) + c).toNat = a := by
  have hs := E.stack
  have hle := Contract.stack_le_stackAt ctx.contract s0
  refine ⟨allowed_of _ _ _ ?_, allowed_of _ _ _ ?_, by omega⟩
  · intro x hx1 hx2
    simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; left; left; left; left; omega
  · intro x hx1 hx2
    simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; omega

/-- Eight bytes of the frame, at `c` from where the stack pointer was at entry: where they are, and that the
function may read and write them. -/
theorem frame_address {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {c : Int}
    (h1 : -(ctx.contract.stack : Int) ≤ c) (h2 : c + 8 ≤ 0) (a : Nat) (ha : (a : Int) = (s0.reg RSP : Int) + c) :
    allowed (ctx.contract.perm ctx.pieces s0).read a 8 = true ∧ allowed (ctx.contract.perm ctx.pieces s0).write a 8 = true ∧
    ((s0.reg RSP : Int) + c).toNat = a := by
  have hs := E.stack
  have hle := Contract.stack_le_stackAt ctx.contract s0
  refine ⟨allowed_of _ _ _ ?_, allowed_of _ _ _ ?_, by omega⟩
  · intro x hx1 hx2
    simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; left; left; left; left; omega
  · intro x hx1 hx2
    simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; omega

/-! ## Runs of a fixed count -/

namespace Setting
variable {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
include E
/-- A run of a fixed count given to read: in memory, apart from the frame and the address to return to,
holding bytes, and apart from every run given to write. -/
theorem fixedAt {x : String} {r n : Nat} (h : (x, r, n) ∈ ctx.contract.fixeds) :
    s0.reg r + n ≤ M64 ∧ (s0.reg r + n ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) ∧
    (∀ k, k < n → (s0.mem (s0.reg r + k)).val < 256) ∧
    ∀ x' r' n', (x', r', n') ∈ ctx.contract.outs → s0.reg r + n ≤ s0.reg r' ∨ s0.reg r' + n' ≤ s0.reg r :=
  have h' := E.pre.2.2.2.2.2.2.2.2.1 x r n h
  ⟨h'.1, h'.2.1, fun _ _ => (s0.mem _).isLt, h'.2.2⟩
theorem fixed {x : String} {r n : Nat} (h : (x, r, n) ∈ ctx.contract.fixeds) :
    s0.reg r + n ≤ M64 ∧ (s0.reg r + n ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) ∧
    (∀ k, k < n → (s0.mem (s0.reg r + k)).val < 256) ∧
    ∀ x' r' n', (x', r', n') ∈ ctx.contract.outs → s0.reg r + n ≤ s0.reg r' ∨ s0.reg r' + n' ≤ s0.reg r := by
  obtain ⟨h1, h2, h3, h4⟩ := E.fixedAt h
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact ⟨h1, h2.elim (fun ha => Or.inl (by omega)) Or.inr, h3, h4⟩
theorem inoutByte {x : String} {r n : Nat} (h : (x, r, n) ∈ ctx.contract.inouts) {k : Nat} (hk : k < n) :
    (s0.mem (s0.reg r + k)).val < 256 := (s0.mem _).isLt

/-- A number the contract bounds is below its bound at entry. -/
theorem bound {x : String} {b r : Nat}
    (h : (x, b) ∈ ctx.contract.bounds) (hr : ctx.contract.regOf x = some r) : s0.reg r < b :=
  E.pre.2.2.2.2.2.2.2.2.2.1 x b h r hr

/-- A number in memory the contract bounds (the eight bytes at a place of a run given to read) is below its
bound at entry. -/
theorem mbound {x : String} {off b r n : Nat}
    (h : (x, off, b) ∈ ctx.contract.mbounds) (hf : (x, r, n) ∈ ctx.contract.fixeds) : load s0.mem (s0.reg r + off) 8 < b :=
  E.pre.2.2.2.2.2.2.2.2.2.2.1 x off b h r n hf

/-- The blocks an address of a table points to: in memory, apart from the frame and the address to return
to, holding bytes, and apart from every run given to write. -/
theorem laneAt {j : Nat} {x : String} {r count l : Nat} (h : ctx.contract.tableAt j = some (x, r, count, l)) {i : Nat} (hi : i < count) :
    lanePtr s0 r i + 64 * s0.reg l ≤ M64 ∧
    (lanePtr s0 r i + 64 * s0.reg l ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ lanePtr s0 r i) ∧
    (∀ k, k < 64 * s0.reg l → (s0.mem (lanePtr s0 r i + k)).val < 256) ∧
    ∀ x' r' n', (x', r', n') ∈ ctx.contract.outs → lanePtr s0 r i + 64 * s0.reg l ≤ s0.reg r' ∨ s0.reg r' + n' ≤ lanePtr s0 r i :=
  have h' := E.pre.2.2.2.2.2.2.2.2.2.2.2.1 j x r count l h i hi
  ⟨h'.1, h'.2.1, fun _ _ => (s0.mem _).isLt, h'.2.2⟩
theorem lane {j : Nat} {x : String} {r count l : Nat} (h : ctx.contract.tableAt j = some (x, r, count, l)) {i : Nat} (hi : i < count) :
    lanePtr s0 r i + 64 * s0.reg l ≤ M64 ∧
    (lanePtr s0 r i + 64 * s0.reg l ≤ s0.reg RSP - ctx.contract.stack ∨ s0.reg RSP + ctx.contract.slot ≤ lanePtr s0 r i) ∧
    (∀ k, k < 64 * s0.reg l → (s0.mem (lanePtr s0 r i + k)).val < 256) ∧
    ∀ x' r' n', (x', r', n') ∈ ctx.contract.outs → lanePtr s0 r i + 64 * s0.reg l ≤ s0.reg r' ∨ s0.reg r' + n' ≤ lanePtr s0 r i := by
  obtain ⟨h1, h2, h3, h4⟩ := E.laneAt h hi
  have hle := Contract.stack_le_stackAt ctx.contract s0
  exact ⟨h1, h2.elim (fun ha => Or.inl (by omega)) Or.inr, h3, h4⟩

/-- A number the contract asks to be no less than another is so at entry. -/
theorem atLeast {x : String} {k r : Nat} (h : (x, k) ∈ ctx.contract.atLeast) (hr : ctx.contract.regOf x = some r) : k ≤ s0.reg r :=
  E.pre.2.2.2.2.2.2.2.2.2.2.2.2.1 x k h r hr
/-- On AArch64 the stack pointer is a multiple of 16 at entry. -/
theorem alignedSp : s0.reg RSP % (if ctx.contract.arm64 then 16 else 8) = 0 := E.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem aligned (h : ctx.contract.arm64 = true) : s0.reg RSP % 16 = 0 := by simpa [h] using E.alignedSp
/-- Each multi-variable linear entry precondition holds at entry. -/
theorem preLine {k : Int} {ts : List (String × Int)} (h : (k, ts) ∈ ctx.contract.preLines) :
    0 ≤ preLineVal ctx.contract s0 k ts := E.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k ts h
/-- Each read-only `valArray` lies below 2^64, apart from the frame and every output run. -/
theorem valArray {x : String} {r l ch el : Nat} (h : (x, r, l, ch, el) ∈ ctx.contract.valArrays) :
    s0.reg r + el * (s0.reg l / ch) < M64 ∧
    (s0.reg r + el * (s0.reg l / ch) ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r) ∧
    ∀ x' r' n', (x', r', n') ∈ ctx.contract.outs → s0.reg r + el * (s0.reg l / ch) ≤ s0.reg r' ∨ s0.reg r' + n' ≤ s0.reg r :=
  E.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x r l ch el h
/-- Each declared parameter alignment precondition holds at entry. -/
theorem align {x : String} {al r : Nat} (h : (x, al) ∈ ctx.contract.aligns) (hpos : 0 < al) (hr : ctx.contract.regOf x = some r) :
    s0.reg r % al = 0 :=
  E.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x al h hpos r hr
/-- Each declared granule-disjointness precondition holds at entry. -/
theorem disjoint {x y : String} {L bx lx by_ ly : Nat} (h : (x, y, L) ∈ ctx.contract.disjoint) (hL : 0 < L)
    (hx : ctx.contract.bufSpan s0 x = some (bx, lx)) (hy : ctx.contract.bufSpan s0 y = some (by_, ly)) :
    ∀ i < lx, ∀ j < ly, (bx + i) / L ≠ (by_ + j) / L :=
  E.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x y L h hL bx lx by_ ly hx hy
/-- Each declared `rbelow` upper bound on a `.bytesConst` region holds at entry. -/
theorem regBound {x : String} {off sz b r n : Nat}
    (h : (x, off, sz, b) ∈ ctx.contract.regBounds) (hr : (x, r, n) ∈ ctx.contract.bytesConsts) (hle : off + sz ≤ n) :
    load s0.mem (s0.reg r + off) sz < b :=
  E.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x off sz b h r n hr hle
/-- The read-only data of the function's own file, where it has any, ends below 2^64. -/
theorem data_fits (hd : ctx.data ≠ []) : ctx.own s0 + ctx.data.length < M64 := by
  obtain ⟨k, pc, hk, hq, e⟩ := Ctx.data_piece hd
  rw [Ctx.own_eq hk, e]
  exact (E.loaded k pc hq).1
/-- An address in the data of the function's own file is in the read-only data of the program. -/
theorem data_in (hd : ctx.data ≠ []) {a : Nat} (h1 : ctx.own s0 ≤ a) (h2 : a < ctx.own s0 + ctx.data.length) :
    inPieces ctx.pieces s0 a = true := by
  obtain ⟨k, pc, hk, hq, e⟩ := Ctx.data_piece hd
  rw [Ctx.own_eq hk] at h1 h2
  rw [e] at h2
  exact inPieces_iff.mpr ⟨k, pc, hq, h1, h2⟩
/-- An address in the file's data is not in the frame. -/
theorem data_notFrame (hd : ctx.data ≠ []) {a : Nat} (h1 : ctx.own s0 ≤ a) (h2 : a < ctx.own s0 + ctx.data.length) :
    ctx.contract.inFrame s0 a = false := (E.apart a (E.data_in hd h1 h2)).1
/-- An address in the file's data is in no run given to write. -/
theorem data_notOut (hd : ctx.data ≠ []) {a : Nat} (h1 : ctx.own s0 ≤ a) (h2 : a < ctx.own s0 + ctx.data.length) :
    ctx.contract.inOut s0 a = false := (E.apart a (E.data_in hd h1 h2)).2
/-- At entry each byte of the file's data is in memory where the data lies. -/
theorem data_byte (hd : ctx.data ≠ []) {k : Nat} (hk : k < ctx.data.length) :
    s0.mem (ctx.own s0 + k) = ctx.data.getD k 0 := by
  obtain ⟨j, pc, hj, hq, e⟩ := Ctx.data_piece hd
  have hk' : k < pc.bytes.length := by rw [← e]; exact hk
  rw [Ctx.own_eq hj, (E.loaded j pc hq).2.2 k hk', e]
  simp [List.getD, List.getElem?_eq_getElem hk']
/-- At entry no byte of the file's data is marked. -/
theorem data_quiet (hd : ctx.data ≠ []) {k : Nat} (hk : k < ctx.data.length) :
    s0.marks.mem (ctx.own s0 + k) = false := by
  obtain ⟨j, pc, hj, hq, e⟩ := Ctx.data_piece hd
  have hk' : k < pc.bytes.length := by rw [← e]; exact hk
  rw [Ctx.own_eq hj]
  exact E.dataQuiet j pc hq k hk'
end Setting

theorem fixedsIn_mem : ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r n : Nat),
    (x, r, n) ∈ fixedsIn args regs → r ∈ regs
  | [], _, _, _, _, h => by simp [fixedsIn] at h
  | _ :: _, [], _, _, _, h => by simp [fixedsIn] at h
  | (name, .fixed k) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn, List.mem_cons] at h
    rcases h with e | h
    · injection e with _ e; injection e with e _; rw [e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)
  | (name, .number) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn] at h
    exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)
  | (name, .bytes _) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn] at h
    exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)
  | (name, .bytesConst _) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn] at h
    exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)
  | (name, .out _) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn] at h
    exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)
  | (name, .inout _) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn] at h
    exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)
  | (name, .valArray _ _ _) :: args, reg :: regs, x, r, n, h => by
    simp only [fixedsIn] at h
    exact List.mem_cons_of_mem _ (fixedsIn_mem args regs x r n h)

theorem fixeds_lt {c : Contract} {x : String} {r n : Nat} (h : (x, r, n) ∈ c.fixeds) : r < c.regs :=
  argRegs_lt (fixedsIn_mem c.args c.argRegs x r n h)

theorem valArraysIn_mem (c : Contract) : ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r l ch el : Nat),
    (x, r, l, ch, el) ∈ valArraysIn c args regs → r ∈ regs ∧ 0 < ch ∧ 0 < el ∧ el % 4 = 0 ∧ ∃ len, c.regOf len = some l
  | [], _, _, _, _, _, _, h => by simp [valArraysIn] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [valArraysIn] at h
  | (nm, .valArray len ch' el') :: args, reg :: regs, x, r, l, ch, el, h => by
    simp only [valArraysIn] at h
    cases hl : c.regOf len with
    | none => simp only [hl] at h; have := valArraysIn_mem c args regs x r l ch el h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    | some l' =>
      simp only [hl] at h
      split at h
      next hc =>
        simp only [List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl, rfl, rfl⟩ | h
        · exact ⟨List.mem_cons_self .., hc.1, hc.2.1, hc.2.2, len, hl⟩
        · have := valArraysIn_mem c args regs x r l ch el h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
      next => have := valArraysIn_mem c args regs x r l ch el h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
  | (_, .number) :: args, _ :: regs, x, r, l, ch, el, h
  | (_, .bytes _) :: args, _ :: regs, x, r, l, ch, el, h
  | (_, .bytesConst _) :: args, _ :: regs, x, r, l, ch, el, h
  | (_, .out _) :: args, _ :: regs, x, r, l, ch, el, h
  | (_, .fixed _) :: args, _ :: regs, x, r, l, ch, el, h
  | (_, .inout _) :: args, _ :: regs, x, r, l, ch, el, h => by
    simp only [valArraysIn] at h
    have := valArraysIn_mem c args regs x r l ch el h
    exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem valArrays_lt {c : Contract} {x : String} {r l ch el : Nat} (h : (x, r, l, ch, el) ∈ c.valArrays) :
    r < c.regs ∧ l < c.regs ∧ 0 < ch ∧ 0 < el ∧ el % 4 = 0 := by
  obtain ⟨hr, hch, hel, h4, len, hl⟩ := valArraysIn_mem c c.args c.argRegs x r l ch el h
  exact ⟨argRegs_lt hr, argRegs_lt (regOfIn_mem len c.args c.argRegs l hl), hch, hel, h4⟩

theorem knownLoad_mem {j c : Nat} : ∀ {l : List Known} {v : Nat}, knownLoad j c l = some v → Known.load v j c ∈ l
  | [], _, h => by simp [knownLoad] at h
  | k :: more, v, h => by
    cases k with
    | load v' j' c' =>
      simp only [knownLoad] at h
      split at h
      next e =>
        injection h with h
        obtain ⟨e1, e2⟩ := e
        subst h e1 e2
        exact List.mem_cons_self ..
      next => exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | or _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | and _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | xor _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | mul64 _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | held _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | heldB _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | div _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | block _ _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | use _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | record _ _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | word32 _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)
    | termVal _ _ => simp only [knownLoad] at h; exact List.mem_cons_of_mem _ (knownLoad_mem h)

/-- Soundness contract for word-backed scalar 4/8-byte loads (`symLoadWordScalar`), proved in SoundVec.lean. -/
abbrev LoadWordOk {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0) : Prop :=
  ∀ {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State} (a : Nat),
    symLoadWordScalar ctx s addr size items = .ok ((v, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    a < M64 → (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64 →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm ctx.pieces s0).read a size = true ∧
      EV.sem ρ' s'.nvars (load st.mem a size) v

/-- Soundness contract for 4-byte scalar stores (`symStore4`), proved in SoundCallW.lean. -/
abbrev Store4Ok {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0) : Prop :=
  ∀ {s s' : Sym} {addr xr : Row} {items rest : Items} {ρ : Nat → Int} {st : State} (a x : Nat),
    symStore4 ctx s addr xr items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    a < M64 → (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64 →
    EV.sem ρ s.nvars x (.lin xr) →
    allowed (ctx.contract.perm ctx.pieces s0).write a 4 = true ∧
      (∀ k mv bc, (k, (mv, bc)) ∈ s'.muts → (k, (mv, bc)) ∈ s.muts) ∧
      (∀ k mv bc base n, (k, (mv, bc)) ∈ s'.muts → k.loc ctx s0 base n → a + 4 ≤ base ∨ base + n ≤ a) ∧
      ∃ ρ', Carried ctx s0 ρ s ρ' s' { st with mem := store st.mem a x 4 }

/-- Eight bytes read of a run of a fixed count given to read: the number the state knows there. The run is
as it was at entry (the function may not write it), so the number is what `load` reads there at entry. -/
theorem pickFrameRun_mem {facts : List Row} {off : Row} {size : Nat} {runs : List FrameRun} {fr : FrameRun}
    (h : pickFrameRun facts off size runs = some fr) : fr ∈ runs := by
  unfold pickFrameRun at h
  dsimp only at h
  cases h1 : runs.find? _ with
  | some fr1 =>
    rw [h1] at h; injection h with h; subst h
    exact List.mem_of_find?_eq_some h1
  | none =>
    rw [h1] at h
    cases h2 : runs.find? _ with
    | some fr2 =>
      rw [h2] at h; injection h with h; subst h
      exact List.mem_of_find?_eq_some h2
    | none =>
      rw [h2] at h
      exact List.mem_of_find?_eq_some h

theorem holdCallRow_frameRuns (s : Sym) (c : SCall) (hi : Option Nat) :
    (holdCallRow s c hi).2.frameRuns = s.frameRuns := by
  unfold holdCallRow
  cases knownValue s.spec c <;> rfl

theorem holdCallRow_frameRun_sound {ctx : Ctx} {s0 : State} {fr : FrameRun}
    {s : Sym} {idx : Row} {ρ : Nat → Int} {st : State} {k a : Nat}
    (hmem : fr ∈ s.frameRuns) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hidx_b : bounded s.nvars idx) (hk_eq : (k : Int) = ev ρ idx)
    (hk_lt : k < fr.len) (ha_eq : a = ((s0.reg RSP : Int) + fr.off + (k * fr.elemBytes : Nat)).toNat) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (holdCallRow s (fr.callAt idx) (some (256 ^ fr.elemBytes))).2 st ∧
      ev ρ' (holdCallRow s (fr.callAt idx) (some (256 ^ fr.elemBytes))).1 = (load st.mem a fr.elemBytes : Int) ∧
      bounded (holdCallRow s (fr.callAt idx) (some (256 ^ fr.elemBytes))).2.nvars
        (holdCallRow s (fr.callAt idx) (some (256 ^ fr.elemBytes))).1 := by
  obtain ⟨_, _, heb_or, hfr_valid, hfrval, _⟩ := H.frameRuns fr hmem
  let x : Nat := load st.mem a fr.elemBytes
  have hx_lt : x < 256 ^ fr.elemBytes := load_lt_pow256 st.mem fr.elemBytes a
  have hpow_pos : 0 < 256 ^ fr.elemBytes := Nat.pow_pos (by decide)
  have hcv_k := hfrval k hk_lt
  rw [← ha_eq] at hcv_k
  have hcv_idx0 : CallValue ctx s0 ρ (fr.callAt idx) (.int x) := by
    unfold CallValue at hcv_k ⊢
    have hf1 : (fr.callAt idx).f = fr.f := rfl
    have hf2 : (fr.callAt (Lin.const k)).f = fr.f := rfl
    rw [hf1]; rw [hf2] at hcv_k
    cases hfd : findDef ctx.defs fr.f with
    | none => rw [hfd] at hcv_k; exact hcv_k
    | some d =>
      rw [hfd] at hcv_k
      have hmap : (fr.callAt idx).args.map (semv ctx s0 ρ) =
          (fr.callAt (Lin.const k)).args.map (semv ctx s0 ρ) := by
        simp only [FrameRun.callAt, List.map_map]
        apply List.map_congr_left
        intro fa _
        cases fa with
        | some sv => rfl
        | none =>
          show semv ctx s0 ρ (.lin idx) = semv ctx s0 ρ (.lin (Lin.const k))
          simp only [semv, ev_const]
          exact congrArg Val.int hk_eq.symm
      rw [hmap]
      exact hcv_k
  obtain ⟨m, hm_eq⟩ : ∃ m : Nat, 256 ^ fr.elemBytes = m + 1 := ⟨256 ^ fr.elemBytes - 1, by omega⟩
  unfold holdCallRow
  cases hkv : knownValue s.spec (fr.callAt idx) with
  | some rv =>
    have hm := knownValue_mem hkv
    have hsp := (H.spec _ hm).2
    have hrv_b := (wf.spec _ hm).2
    have heq_val : Val.int (ev ρ rv) = Val.int x := CallValue.unique hsp hcv_idx0
    injection heq_val with heq
    refine ⟨ρ, ⟨fun _ _ => rfl, Nat.le_refl _, ?_, ?_⟩, heq, hrv_b⟩
    · exact { H with
        facts := fun f hf => by
          rw [hm_eq] at hf
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · rw [holds_iff, heq]; exact Int.natCast_nonneg _
          · rw [holds_iff, ev_sub, ev_const, heq]; omega
          · exact H.facts f hf }
    · exact { wf with
        words := wf.words.mono rfl rfl rfl (Nat.le_refl _),
        facts := fun f hf => by
          rw [hm_eq] at hf
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · exact hrv_b
          · exact bounded_sub (bounded_const _ _) hrv_b
          · exact wf.facts f hf }
  | none =>
    let ρ' := extend ρ s.nvars x
    have ag := extend_agree ρ s.nvars x
    have new : ρ' s.nvars = x := extend_new ρ s.nvars x
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have H' := H.agree wf ag
    have hcv_idx : CallValue ctx s0 ρ' (fr.callAt idx) (.int x) :=
      (CallValue_agree (FrameRun.callAt_bounded (wf.frameRuns fr hmem) hidx_b) ag _).mp hcv_idx0
    refine ⟨ρ', ⟨ag, le, ?_, ?_⟩, by rw [ev_var, new], bounded_var (Nat.lt_succ_self _)⟩
    · exact {
        range := H'.range, vecIntact := H'.vecIntact,
        muts := H'.muts, mutBytes := H'.mutBytes,
        entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf,
        frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns,
        bytes := H'.bytes, mem := H'.mem, wrote := H'.wrote, words := H'.words, known := H'.known,
        facts := fun f hf => by
          rw [hm_eq] at hf
          simp only [holdBds, List.cons_append, List.nil_append, List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
          · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
          · exact H'.facts f hf,
        spec := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · refine ⟨?_, ?_⟩
            · intro v hv
              obtain ⟨oa, moa, rfl⟩ := List.mem_map.mp hv
              cases oa with
              | some sv => exact (SVal.valid_agree (wf.frameRuns fr hmem sv moa) ag).mp (hfr_valid sv moa)
              | none => trivial
            · show CallValue ctx s0 ρ' _ (.int (ev ρ' (Lin.var s.nvars)))
              rw [ev_var, new]; exact hcv_idx
          · exact H'.spec f hf }
    · exact {
        range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩,
        muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m),
        mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩,
        noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange,
        base := Nat.le_trans wf.base le,
        reg := fun r hr => bounded_mono le (wf.reg r hr),
        zf := Flag.bounded_mono le wf.zf,
        cf := Flag.bounded_mono le wf.cf,
        frame := fun o v m => bounded_mono le (wf.frame o v m),
        frameW := wf.frameW,
        frameB := fun o v m => bounded_mono le (wf.frameB o v m),
        frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m),
        bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩,
        wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩,
        words := wf.words.mono rfl rfl rfl le,
        known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
        facts := fun f hf => by
          rw [hm_eq] at hf
          simp only [holdBds, List.cons_append, List.nil_append, List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · exact bounded_var (Nat.lt_succ_self _)
          · exact bounded_sub (bounded_const _ _) (bounded_var (Nat.lt_succ_self _))
          · exact bounded_mono le (wf.facts f hf),
        spec := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨FrameRun.callAt_bounded (FrameRun.bounded_mono le (wf.frameRuns fr hmem)) (bounded_mono le hidx_b),
                   bounded_var (Nat.lt_succ_self _)⟩
          · exact SFact.bounded_mono le (wf.spec f hf) }

theorem holdFrameRunBytes_sound {ctx : Ctx} {s0 : State} {fr : FrameRun} (heb1 : fr.elemBytes = 1) :
    ∀ (n : Nat) {s : Sym} {idx : Row} {ρ : Nat → Int} {st : State} {k a : Nat},
    fr ∈ s.frameRuns → Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars idx →
    (k : Int) = ev ρ idx → k + n ≤ fr.len → (s0.reg RSP : Int) + fr.off + k ≥ 0 →
    a = ((s0.reg RSP : Int) + fr.off + k).toNat →
    ∃ ρ', Carried ctx s0 ρ s ρ' (holdFrameRunBytes fr idx s n).2 st ∧
      ev ρ' (holdFrameRunBytes fr idx s n).1 = (load st.mem a n : Int) ∧
      bounded (holdFrameRunBytes fr idx s n).2.nvars (holdFrameRunBytes fr idx s n).1
  | 0, _, _, ρ, _, _, _, _, H, wf, _, _, _, _, _ =>
    ⟨ρ, Carried.here H wf, by simp [holdFrameRunBytes, load, ev_const], bounded_const _ _⟩
  | 1, s, idx, ρ, st, k, a, hmem, H, wf, hidx_b, hk_eq, hk_le, _, ha_eq => by
    have h1 := holdCallRow_frameRun_sound hmem H wf hidx_b hk_eq (by omega) (a := a) (by rw [heb1, Nat.mul_one]; exact ha_eq)
    rw [heb1] at h1
    obtain ⟨ρ1, c1, hev1, hbd1⟩ := h1
    exact ⟨ρ1, c1, by simpa [holdFrameRunBytes] using hev1, by simpa [holdFrameRunBytes] using hbd1⟩
  | n + 2, s, idx, ρ, st, k, a, hmem, H, wf, hidx_b, hk_eq, hk_le, hpos, ha_eq => by
    have h1 := holdCallRow_frameRun_sound hmem H wf hidx_b hk_eq (by omega) (a := a) (by rw [heb1, Nat.mul_one]; exact ha_eq)
    rw [heb1] at h1
    obtain ⟨ρ1, c1, hev1, hbd1⟩ := h1
    have hmem1 : fr ∈ (holdCallRow s (fr.callAt idx) (some 256)).2.frameRuns := by
      rw [holdCallRow_frameRuns]; exact hmem
    have hidx1_b : bounded (holdCallRow s (fr.callAt idx) (some 256)).2.nvars (Lin.add idx (Lin.const 1)) :=
      bounded_add (bounded_mono c1.mono hidx_b) (bounded_const _ _)
    have hk1_eq : ((k + 1 : Nat) : Int) = ev ρ1 (Lin.add idx (Lin.const 1)) := by
      rw [ev_add, ev_const, ← ev_agree hidx_b c1.agree, ← hk_eq]; omega
    have ha1_eq : a + 1 = ((s0.reg RSP : Int) + fr.off + (k + 1 : Nat)).toNat := by omega
    obtain ⟨ρ2, c2, hev2, hbd2⟩ :=
      holdFrameRunBytes_sound heb1 (n + 1) hmem1 c1.holds c1.wf hidx1_b hk1_eq (by omega) (by omega) ha1_eq
    refine ⟨ρ2, c1.then c2, ?_, ?_⟩
    · simp only [holdFrameRunBytes, ev_add, ev_scale, ← ev_agree hbd1 c2.agree, hev1, hev2, load,
                 Nat.mul_zero, Nat.add_zero, Int.natCast_add, Int.natCast_mul]
      rfl
    · simp only [holdFrameRunBytes]
      exact bounded_add (bounded_mono c2.mono hbd1) (bounded_scale _ hbd2)

theorem symLoadFrameRun_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symLoadFrameRun s addr size items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hba : bounded s.nvars addr) (a : Nat) (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm ctx.pieces s0).read a size = true ∧
      EV.sem ρ' s'.nvars (load st.mem a size) v := by
  unfold symLoadFrameRun at h
  split at h
  · exact (refuse_ok h).elim
  · next hsz =>
    have hsz_or : size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8 := by
      cases hb : decide (size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8)
      · simp [hb] at hsz
      · exact of_decide_eq_true hb
    have hsz_le : size ≤ 8 := by omega
    cases hp : pickFrameRun s.facts (Lin.sub addr (Lin.var RSP)) size s.frameRuns with
    | none => simp only [hp] at h; exact (refuse_ok h).elim
    | some fr =>
      simp only [hp] at h
      obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
      have hmem := pickFrameRun_mem hp
      obtain ⟨hfr1, hfr2, _, _, _, hfrb⟩ := H.frameRuns fr hmem
      have g1 := entail_sound e1 ρ H.facts
      have g2 := entail_sound e2 ρ H.facts
      simp only [ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at g1 g2
      have hstack := E.stackAt
      have habove := E.above
      have haddr : (a : Int) = ev ρ addr := by unfold M64 at hlt habove; omega
      let off := Lin.sub addr (Lin.var RSP)
      let rel := Lin.sub off (Lin.const fr.off)
      let hi := Lin.sub (Lin.const (fr.off + (fr.byteLen : Int) - (size : Int))) off
      have hread : allowed (ctx.contract.perm ctx.pieces s0).read a size = true := by
        apply allowed_of
        intro x hx1 hx2
        simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        left; left; left; left; omega
      have hoff_b : bounded s.nvars off :=
        bounded_sub hba (bounded_var (Nat.lt_of_lt_of_le ctx.rsp_lt wf.regs))
      have hrel_b : bounded s.nvars rel := bounded_sub hoff_b (bounded_const _ _)
      have hhi_b : bounded s.nvars hi := bounded_sub (bounded_const _ _) hoff_b
      have hlt64 : load st.mem a size < M64 := by
        have lt := load_lt st.mem a size
        have le : 256 ^ size ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hsz_le
        unfold M64
        have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
        omega
      have finish : ∀ {rv : Row} {s1 : Sym} {ρ' : Nat → Int} {bfacts : List Row},
          v = .lin rv → s' = { s1 with facts := bfacts ++ rel :: hi :: s1.facts } →
          Carried ctx s0 ρ s ρ' s1 st → ev ρ' rv = (load st.mem a size : Int) → bounded s1.nvars rv →
          (∀ f ∈ bfacts, f.holds ρ' ∧ bounded s1.nvars f) →
          ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm ctx.pieces s0).read a size = true ∧
            EV.sem ρ' s'.nvars (load st.mem a size) v := by
        intro rv s1 ρ' bfacts hv hs' c' hev hbd hbf
        subst hv hs'
        refine ⟨ρ', ⟨c'.agree, c'.mono, ?_, ?_⟩, hread, ⟨hlt64, hev.symm, hbd⟩⟩
        · exact { c'.holds with
            facts := fun f hf => by
              rcases List.mem_append.mp hf with hbm | hf
              · exact (hbf f hbm).1
              · rcases List.mem_cons.mp hf with rfl | hf
                · change 0 ≤ ev ρ' rel
                  rw [← ev_agree hrel_b c'.agree]
                  simp only [rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt]; exact g1
                · rcases List.mem_cons.mp hf with rfl | hf
                  · change 0 ≤ ev ρ' hi
                    rw [← ev_agree hhi_b c'.agree]
                    simp only [hi, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt]; exact g2
                  · exact c'.holds.facts f hf }
        · exact { c'.wf with
            words := c'.wf.words.mono rfl rfl rfl (Nat.le_refl _),
            facts := fun f hf => by
              rcases List.mem_append.mp hf with hbm | hf
              · exact (hbf f hbm).2
              · rcases List.mem_cons.mp hf with rfl | hf
                · exact bounded_mono c'.mono hrel_b
                · rcases List.mem_cons.mp hf with rfl | hf
                  · exact bounded_mono c'.mono hhi_b
                  · exact c'.wf.facts f hf }
      have bfacts_ok : ∀ {rv : Row} {s1 : Sym} {ρ' : Nat → Int},
          fr.elemBytes = size → ev ρ' rv = (load st.mem a size : Int) → bounded s1.nvars rv →
          ∀ f ∈ (match Lin.isConst rel with
            | some oc => fr.bounds.filterMap fun (p : Nat × Nat) =>
                if (p.1 : Int) == oc then some (Lin.sub (Lin.const ((p.2 : Int) - 1)) rv) else none
            | none => []), f.holds ρ' ∧ bounded s1.nvars f := by
        intro rv s1 ρ' hebs_eq hev hbd f hf
        cases hoc : Lin.isConst rel with
        | none => simp only [hoc] at hf; cases hf
        | some oc =>
          simp only [hoc] at hf
          obtain ⟨⟨bo, bd⟩, hbm, hfm⟩ := List.mem_filterMap.mp hf
          dsimp only at hfm
          split at hfm
          next heq =>
            injection hfm with hfm; subst hfm
            have hbo_eq : (bo : Int) = oc := beq_iff_eq.mp heq
            have hoc_ev : ev ρ rel = oc := ev_isConst hoc
            have hrel_g2 : ev ρ rel + (size : Int) ≤ (fr.byteLen : Int) := by
              simp only [rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at g2 ⊢; omega
            have hbo_le : bo + fr.elemBytes ≤ fr.byteLen := by omega
            have ha_bo : a = ((s0.reg RSP : Int) + fr.off + (bo : Int)).toNat := by
              simp only [rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at hoc_ev; omega
            have hlt_bd := hfrb bo bd hbm hbo_le
            rw [← ha_bo, hebs_eq] at hlt_bd
            exact ⟨by rw [holds_iff, ev_sub, ev_const, hev]; omega, bounded_sub (bounded_const _ _) hbd⟩
          next => cases hfm
      split at h
      · next heb1 =>
        have heb1' : fr.elemBytes = 1 := beq_iff_eq.mp heb1
        have hpure := V.pure_ok h
        injection hpure with hpair _
        injection hpair with hv hs'
        let k : Nat := (ev ρ rel).toNat
        have hk_eq : (k : Int) = ev ρ rel := by
          simp only [k, rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt]; omega
        have hk_le : k + size ≤ fr.len := by
          have hb : fr.byteLen = fr.len := by simp [FrameRun.byteLen, heb1']
          simp only [k, rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at hk_eq ⊢
          omega
        have hpos : (s0.reg RSP : Int) + fr.off + k ≥ 0 := by omega
        have ha_eq : a = ((s0.reg RSP : Int) + fr.off + k).toNat := by
          simp only [k, rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at hk_eq ⊢; omega
        obtain ⟨ρ', c', hev, hbd⟩ := holdFrameRunBytes_sound heb1' size hmem H wf hrel_b hk_eq hk_le hpos ha_eq
        refine finish hv hs' c' hev hbd ?_
        by_cases hsz1 : size = 1
        · have hbeq1 : (size == 1) = true := beq_iff_eq.mpr hsz1
          simp only [hbeq1, ↓reduceIte]
          exact bfacts_ok (heb1'.trans hsz1.symm) hev hbd
        · have hbeq1 : (size == 1) = false := beq_false_of_ne hsz1
          simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
          intro f hf; cases hf
      · split at h
        · next hebs =>
          have hebs' : fr.elemBytes = size := beq_iff_eq.mp hebs
          split at h
          · next hrem0 =>
            have hrem0' : Lin.isConst (Lin.splitMod rel (fr.elemBytes : Int)).2 = some 0 := beq_iff_eq.mp hrem0
            have hpure := V.pure_ok h
            injection hpure with hpair _
            injection hpair with hv hs'
            let q := (Lin.splitMod rel (fr.elemBytes : Int)).1
            have hq_b : bounded s.nvars q :=
              Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hrel_b)
            have hsm := ev_splitMod ρ rel (fr.elemBytes : Int)
            have hrem_ev : ev ρ (Lin.splitMod rel (fr.elemBytes : Int)).2 = 0 := ev_isConst hrem0'
            have hrel_ev : ev ρ rel = (fr.elemBytes : Int) * ev ρ q := by
              rw [hrem_ev, Int.add_zero] at hsm; exact hsm
            have hrel_nn : 0 ≤ ev ρ rel := by
              simp only [rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt]; exact g1
            have hq_nn : 0 ≤ ev ρ q := by
              have hsz_e : fr.elemBytes = size := hebs'
              rcases hsz_or with rfl | rfl | rfl | rfl <;> rw [hsz_e] at hrel_ev <;> omega
            let k : Nat := (ev ρ q).toNat
            have hk_eq : (k : Int) = ev ρ q := by omega
            have hk_lt : k < fr.len := by
              have hhi_ev : ev ρ rel + (size : Int) ≤ (fr.byteLen : Int) := by
                simp only [rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at g2 ⊢; omega
              have hbl : fr.byteLen = fr.len * size := by simp [FrameRun.byteLen, hebs']
              have hrel_k : ev ρ rel = (k : Int) * (size : Int) := by
                rw [hrel_ev, hebs', ← hk_eq, Int.mul_comm]
              have hmul : (k + 1) * size ≤ fr.len * size := by
                rcases hsz_or with rfl | rfl | rfl | rfl <;> simp only [hbl, Int.natCast_mul] at hhi_ev <;> omega
              exact Nat.lt_of_mul_lt_mul_right (show k * size < fr.len * size by rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
            have ha_eq : a = ((s0.reg RSP : Int) + fr.off + (k * fr.elemBytes : Nat)).toNat := by
              have h1 : (k * fr.elemBytes : Int) = ev ρ rel := by
                rw [hrel_ev, ← hk_eq, Int.mul_comm]
              simp only [rel, off, ev_sub, ev_const, ev_var, H.entry RSP ctx.rsp_lt] at h1
              have hcast : ((k * fr.elemBytes : Nat) : Int) = (k : Int) * (fr.elemBytes : Int) := Int.natCast_mul k fr.elemBytes
              omega
            have h1 := holdCallRow_frameRun_sound hmem H wf hq_b hk_eq hk_lt ha_eq
            rw [hebs'] at h1
            obtain ⟨ρ', c', hev, hbd⟩ := h1
            exact finish hv hs' c' hev hbd (bfacts_ok hebs' hev hbd)
          · exact (refuse_ok h).elim
        · exact (refuse_ok h).elim

theorem symLoadFixed_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (hlw : LoadWordOk E)
    {s s' : Sym} {addr : Row} {size : Nat} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symLoadFixed ctx s addr size items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hba : bounded s.nvars addr) (a : Nat) (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm ctx.pieces s0).read a size = true ∧ EV.sem ρ' s'.nvars (load st.mem a size) v := by
  unfold symLoadFixed at h
  cases hf : findOut addr ctx.contract.fixeds 0 with
  | none =>
    simp only [hf] at h
    split at h
    · exact hlw a h H wf hlt ha
    · split at h
      next => exact symLoadFrameRun_sound E h H wf hba a hlt ha
      next => exact (refuse_ok h).elim
  | some w =>
    obtain ⟨j, off, name, base, count, hw, _, hj, ho⟩ := findOut_spec hf
    subst hw
    simp only [hf] at h
    split at h
    next h4 =>
      subst h4
      exact hlw a h H wf hlt ha
    next =>
    have hj' : ctx.contract.fixeds[j]? = some (name, base, count) := by simpa using hj
    cases hc : Lin.isConst off with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some c =>
      simp only [hc, hj'] at h
      split at h
      next hcond =>
        obtain ⟨hsize, c0, cle⟩ := hcond
        subst hsize
        have hm := List.mem_of_getElem? hj'
        have b16 := fixeds_lt hm
        obtain ⟨fit, apart, _, outs⟩ := E.fixedAt hm
        have e := ev_isConst (ρ := ρ) hc
        rw [ho, ev_sub, ev_var, H.entry base b16] at e
        unfold M64 at hlt fit
        have hadr : a = s0.reg base + c.toNat := by omega
        -- the run is as it was at entry
        have same : ∀ x, s0.reg base ≤ x → x < s0.reg base + count → st.mem x = s0.mem x := by
          intro x h1 h2
          apply H.mem
          · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          · unfold Contract.inOut
            rw [List.any_eq_false]
            intro ⟨x', r', n'⟩ hm'
            have := outs x' r' n' hm'
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
        have hload : load st.mem a 8 = load s0.mem (s0.reg base + c.toNat) 8 := by
          rw [hadr]
          exact load_congr _ _ _ _ fun x h1 h2 => same x (by omega) (by omega)
        have hread : allowed (ctx.contract.perm ctx.pieces s0).read a 8 = true := by
          apply allowed_of
          intro x h1 h2
          simp only [Contract.perm, Contract.inFixed, Bool.or_eq_true]
          left; left; left; right; left
          exact List.any_eq_true.mpr ⟨(name, base, count), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        have lt := load_lt s0.mem (s0.reg base + c.toNat) 8
        have lt2 : load s0.mem (s0.reg base + c.toNat) 8 < 2 ^ 64 := by have := lt; rw [pow8] at this; unfold M64 at this; exact this
        rw [pow8] at lt
        cases hk : knownLoad j c.toNat s.known with
        | some v0 =>
          simp only [hk] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have m := knownLoad_mem hk
          obtain ⟨x', r', n', g1, _, g3⟩ := H.known _ m
          rw [hj'] at g1
          injection g1 with g1; injection g1 with _ g1; injection g1 with g1 _
          subst g1
          exact ⟨ρ, Carried.here H wf, hread, by rw [hload]; exact lt, by rw [ev_var, g3, hload], bounded_var (wf.known _ m)⟩
        | none =>
          simp only [hk] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have new := extend_new ρ s.nvars (load s0.mem (s0.reg base + c.toNat) 8 : Nat)
          have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
          refine ⟨_, Carried.fresh H wf (load s0.mem (s0.reg base + c.toNat) 8 : Nat) _ (.load s.nvars j c.toNat) ?_ (Nat.lt_succ_self _) ?_
            ⟨name, base, count, hj', by omega, new⟩, hread, by rw [hload]; exact lt, by rw [ev_var, new, hload], bv⟩
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · obtain ⟨⟨x, o, b⟩, _, e⟩ := List.mem_filterMap.mp m
              split at e
              · injection e with e; subst e
                exact bounded_sub (bounded_const _ _) bv
              · cases e
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
            · obtain ⟨⟨x, o, b⟩, mb, e⟩ := List.mem_filterMap.mp m
              split at e
              next hx =>
                injection e with e; subst e
                obtain ⟨hx1, hx2⟩ := hx
                have hx1' : x = name := by simpa using hx1
                subst hx1' hx2
                have := E.mbound mb hm
                rw [holds_iff, ev_sub, ev_const, ev_var, new]
                omega
              next => cases e
      next => exact (refuse_ok h).elim

/-- An address the verifier places in the file's data, some bytes from it lying within the data: the
machine's address is the data's address plus that number. -/
theorem dataAddr {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {addr : Row} {c : Int} {size : Nat}
    (hl : locate ctx addr = some (.data c)) (h0 : 0 ≤ c) (h1 : c + size ≤ ctx.data.length)
    {a : Nat} (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ctx.data ≠ [] ∧ a = ctx.own s0 + c.toNat := by
  obtain ⟨hd, hc⟩ := locate_data hl
  have e := ev_isConst (ρ := ρ) hc
  rw [ev_sub, ev_var] at e
  have pin : ρ (dataVar ctx) = ctx.own s0 := H.data.1
  have fit := E.data_fits hd
  unfold M64 at hlt fit
  refine ⟨hd, ?_⟩
  omega

theorem bytesConstsIn_mem_regions (c : Contract) :
    ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r n : Nat),
      (x, r, n) ∈ bytesConstsIn args regs → (r, .const n) ∈ regionsIn c args regs
  | [], _, _, _, _, m => by simp [bytesConstsIn] at m
  | _ :: _, [], _, _, _, m => by simp [bytesConstsIn] at m
  | (x', .bytesConst n') :: args, r' :: regs, x, r, n, m => by
    simp only [bytesConstsIn, regionsIn, List.mem_cons, Prod.mk.injEq] at m ⊢
    rcases m with ⟨rfl, rfl, rfl⟩ | m
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (bytesConstsIn_mem_regions c args regs x r n m)
  | (_, .bytes len) :: args, _ :: regs, x, r, n, m => by
    simp only [bytesConstsIn, regionsIn] at m ⊢
    cases c.regOf len with
    | none => exact bytesConstsIn_mem_regions c args regs x r n m
    | some l => exact List.mem_cons_of_mem _ (bytesConstsIn_mem_regions c args regs x r n m)
  | (_, .number) :: args, _ :: regs, x, r, n, m
  | (_, .out _) :: args, _ :: regs, x, r, n, m
  | (_, .fixed _) :: args, _ :: regs, x, r, n, m
  | (_, .inout _) :: args, _ :: regs, x, r, n, m
  | (_, .valArray _ _ _) :: args, _ :: regs, x, r, n, m =>
    bytesConstsIn_mem_regions c args regs x r n m

theorem bytesConstsIn_argRegs :
    ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r n : Nat),
      (x, r, n) ∈ bytesConstsIn args regs → r ∈ regs
  | [], _, _, _, _, m => by simp [bytesConstsIn] at m
  | _ :: _, [], _, _, _, m => by simp [bytesConstsIn] at m
  | (x', .bytesConst n') :: args, r' :: regs, x, r, n, m => by
    simp only [bytesConstsIn, List.mem_cons, Prod.mk.injEq] at m ⊢
    rcases m with ⟨rfl, rfl, rfl⟩ | m
    · exact Or.inl rfl
    · exact Or.inr (bytesConstsIn_argRegs args regs x r n m)
  | (_, .bytes _) :: args, _ :: regs, x, r, n, m
  | (_, .number) :: args, _ :: regs, x, r, n, m
  | (_, .out _) :: args, _ :: regs, x, r, n, m
  | (_, .fixed _) :: args, _ :: regs, x, r, n, m
  | (_, .inout _) :: args, _ :: regs, x, r, n, m
  | (_, .valArray _ _ _) :: args, _ :: regs, x, r, n, m =>
    List.mem_cons_of_mem _ (bytesConstsIn_argRegs args regs x r n m)

theorem regBoundFacts_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {r base : Nat} {len : RegionLen} (hreg : ctx.contract.regions[r]? = some (base, len))
    {o v : Row} {size : Nat} {ρ' : Nat → Int} {nvars : Nat}
    (hbv : bounded nvars v)
    (heq : ev ρ' v = load s0.mem (s0.reg base + (ev ρ' o).toNat) size) :
    (∀ f ∈ regBoundFacts ctx r o v size, Row.holds ρ' f) ∧
    (∀ f ∈ regBoundFacts ctx r o v size, bounded nvars f) := by
  unfold regBoundFacts
  cases hoc : Lin.isConst o with
  | none => simp
  | some oc =>
    simp only [hreg]
    cases len with
    | reg _ => simp
    | const cnt =>
      simp only
      split
      next hbounds =>
        cases hbc : ctx.contract.bytesConsts.find? (fun p => p.2.1 == base && p.2.2 == cnt) with
        | none => simp
        | some bc =>
          obtain ⟨name, r', n'⟩ := bc
          simp only
          have hmem := List.mem_of_find?_eq_some hbc
          have hcond := List.find?_some hbc
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hr', hn'⟩ := hcond
          rw [hr', hn'] at hmem
          have eo := ev_isConst (ρ := ρ') hoc
          constructor
          · intro f hf
            obtain ⟨⟨x, bo, sz, bd⟩, hrb, hfm⟩ := List.mem_filterMap.mp hf
            dsimp only at hfm
            split at hfm
            next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨hx, hbo⟩, hsz⟩ := hc
              rw [hx, hbo, hsz] at hrb
              injection hfm with hfm; subst hfm
              have hlt : load s0.mem (s0.reg base + oc.toNat) size < bd :=
                E.regBound hrb hmem (by omega)
              rw [holds_iff, ev_sub, ev_const, heq, eo]
              omega
            next => cases hfm
          · intro f hf
            obtain ⟨⟨x, bo, sz, bd⟩, _, hfm⟩ := List.mem_filterMap.mp hf
            dsimp only at hfm
            split at hfm
            next =>
              injection hfm with hfm; subst hfm
              exact bounded_sub (bounded_const _ _) hbv
            next => cases hfm
      next => simp

theorem carried_addFacts {ctx : Ctx} {s0 st : State} {ρ ρ' : Nat → Int} {s s1 : Sym}
    (c1 : Carried ctx s0 ρ s ρ' s1 st) {rows : List Row}
    (h1 : ∀ f ∈ rows, Row.holds ρ' f) (h2 : ∀ f ∈ rows, bounded s1.nvars f) :
    Carried ctx s0 ρ s ρ' { s1 with facts := rows ++ s1.facts } st := by
  refine ⟨c1.agree, c1.mono, ?_, ?_⟩
  · exact { c1.holds with facts := fun f m => (List.mem_append.mp m).elim (h1 f) (c1.holds.facts f) }
  · exact { c1.wf with
      words := c1.wf.words.mono rfl rfl rfl (Nat.le_refl _),
      facts := fun f m => (List.mem_append.mp m).elim (h2 f) (c1.wf.facts f) }

theorem readBytes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {r base : Nat} {len : RegionLen}
    (hreg : ctx.contract.regions[r]? = some (base, len)) :
    ∀ (n : Nat) {s s' : Sym} {o v : Row} {items rest : Items} {ρ : Nat → Int} {st : State},
    readBytes ctx s r o n items = .ok ((v, s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars o →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars v ∧
      (∀ k, k < n → 0 ≤ ev ρ' o + k ∧ ev ρ' o + k < len.val s0) ∧
      (0 < n → ev ρ' v = load s0.mem (s0.reg base + (ev ρ' o).toNat) n) ∧
      (n = 0 → ev ρ' v = 0)
  | 0, s, s', o, v, items, rest, ρ, st, h, H, wf, _ => by
    simp only [readBytes] at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
    exact ⟨ρ, Carried.here H wf, bounded_const _ _, fun _ hk => by omega, fun hk => by omega, fun _ => ev_const _ _⟩
  | n + 1, s, s', o, v, items, rest, ρ, st, h, H, wf, hbo => by
    simp only [readBytes] at h
    obtain ⟨⟨b, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨hi, s2⟩, r2, e2, h⟩ := V.bind_ok h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
    obtain ⟨ρ1, c1, hbb, base1, len1, hreg1, g1, g2, g3⟩ := readByte_sound E e1 H wf hbo
    rw [hreg] at hreg1; injection hreg1 with hreg1; injection hreg1 with hb1 hl1; subst hb1 hl1
    have hbo1 : bounded s1.nvars (Lin.add o (Lin.const 1)) :=
      bounded_add (bounded_mono c1.mono hbo) (bounded_const _ _)
    obtain ⟨ρ2, c2, hbhi, hbounds, hloadn, hz⟩ := readBytes_sound E hreg n e2 c1.holds c1.wf hbo1
    have c12 := Carried.then c1 c2
    have eo12 : ev ρ2 o = ev ρ1 o := (ev_agree (bounded_mono c1.mono hbo) c2.agree).symm
    have eo1 : ev ρ2 (Lin.add o (Lin.const 1)) = ev ρ2 o + 1 := by rw [ev_add, ev_const]
    have eb12 : ev ρ2 b = ev ρ1 b := (ev_agree hbb c2.agree).symm
    have hbv : bounded s'.nvars (Lin.add b (Lin.scale 256 hi)) :=
      bounded_add (bounded_mono c2.mono hbb) (bounded_scale _ hbhi)
    refine ⟨ρ2, c12, hbv, ?_, ?_, fun h0 => by omega⟩
    · intro k hk
      cases k with
      | zero => rw [eo12]; omega
      | succ k' =>
        have hk' := hbounds k' (by omega)
        rw [eo1] at hk'; omega
    · intro _
      rw [ev_add, ev_scale, eb12, g3, ← eo12]
      cases n with
      | zero =>
        rw [hz rfl]
        simp only [load, Nat.mul_zero, Nat.add_zero, Int.mul_zero, Int.add_zero]
      | succ m =>
        have hl := hloadn (by omega)
        rw [hl, eo1]
        have hpos : 0 ≤ ev ρ2 o := by rw [eo12]; exact g1
        have hidx : s0.reg base + (ev ρ2 o + 1).toNat = s0.reg base + (ev ρ2 o).toNat + 1 := by omega
        rw [hidx]
        have hld : load s0.mem (s0.reg base + (ev ρ2 o).toNat) (m + 2) =
            (s0.mem (s0.reg base + (ev ρ2 o).toNat)).val + 256 * load s0.mem (s0.reg base + (ev ρ2 o).toNat + 1) (m + 1) := rfl
        rw [hld, Int.natCast_add, Int.natCast_mul]
        rfl

theorem lookupMutByte_spec {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ)
    {mv : SVal} {o : Row} :
    ∀ {l : List (Nat × SVal × Row)} {v : Nat},
      lookupMutByte facts mv o l = some v →
      ∃ o', (v, mv, o') ∈ l ∧ ev ρ o = ev ρ o'
  | [], _, h => by simp [lookupMutByte] at h
  | (v', mv', o') :: rest, v, h => by
    unfold lookupMutByte at h
    by_cases hm : (mv == mv' && (o == o' || (plain facts (Lin.sub o o') && plain facts (Lin.sub o' o)))) = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, ho⟩ := hm
      refine ⟨o', List.mem_cons_self .., ?_⟩
      rcases ho with rfl | ⟨p1, p2⟩
      · rfl
      · have e1 := plain_sound p1 ρ hf; have e2 := plain_sound p2 ρ hf
        simp only [ev_sub] at e1 e2; omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o'', hm'', heq⟩ := lookupMutByte_spec hf h
      exact ⟨o'', List.mem_cons_of_mem _ hm'', heq⟩

/-- Soundness of `readBaseMutByte`: byte at offset `o` of a valid base mutable byte-list `SVal`. -/
theorem readBaseMutByte_sound {ctx : Ctx} {s0 : State}
    {s s' : Sym} {mv : SVal} {n : Nat} {bs : List Nat} {o b : Row} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readBaseMutByte s mv n o items = .ok ((b, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hbmv : mv.bounded s.nvars) (hbo : bounded s.nvars o)
    (hml : mutValLen ctx mv = some n) (hval : mv.valid ctx s0 ρ)
    (hsem : semv ctx s0 ρ mv = .bytes bs) (hblen : bs.length = n) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧
      0 ≤ ev ρ' o ∧ ev ρ' o < n ∧ ev ρ' b = (bs.getD (ev ρ' o).toNat 0 : Int) := by
  unfold readBaseMutByte at h
  obtain ⟨_, _, g1, h⟩ := V.bind_ok h
  obtain ⟨_, _, g2, h⟩ := V.bind_ok h
  have h1 := entail_sound g1 ρ H.facts
  have h2 := entail_sound g2 ρ H.facts
  simp only [ev_sub, ev_const] at h2
  cases hl : lookupMutByte s.facts mv o s.mutBytes with
  | some v =>
    simp only [hl] at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hb hs; subst hb; subst s'
    obtain ⟨o', hmem, eo⟩ := lookupMutByte_spec H.facts hl
    obtain ⟨n', bs', hml', _, hsem', _, _, _, hrv⟩ := H.mutBytes v mv o' hmem
    rw [hsem] at hsem'; have hbs := Val.bytes_inj hsem'; subst hbs
    refine ⟨ρ, Carried.here H wf, bounded_var (wf.mutBytes v mv o' hmem).1, h1, by omega, ?_⟩
    rw [ev_var, hrv, ← eo]
  | none =>
    simp only [hl] at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hb hs; subst hb; subst s'
    have hlt_bs : (ev ρ o).toNat < bs.length := by rw [hblen]; omega
    obtain ⟨bs0, _, hblt0, hsem0⟩ := SVal.mut_bytes hml hval
    rw [hsem] at hsem0; have hbs0 := Val.bytes_inj hsem0; subst hbs0
    have hbyte_lt : bs[(ev ρ o).toNat]'hlt_bs < 256 := hblt0 _ (List.getElem_mem hlt_bs)
    let ρ' : Nat → Int := extend ρ s.nvars ((bs[(ev ρ o).toNat]'hlt_bs : Nat) : Int)
    have ag : Agree s.nvars ρ ρ' := extend_agree ρ s.nvars _
    have H' := H.agree wf ag
    have eo : ev ρ' o = ev ρ o := (ev_agree hbo ag).symm
    have new : ρ' s.nvars = ((bs[(ev ρ o).toNat]'hlt_bs : Nat) : Int) := extend_new ρ s.nvars _
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    refine ⟨ρ', ⟨ag, le, ?_, ?_⟩, bounded_var (Nat.lt_succ_self _), by rw [eo]; exact h1, by rw [eo]; omega, ?_⟩
    · exact {
        entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf,
        frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns,
        bytes := H'.bytes, spec := H'.spec, mem := H'.mem, wrote := H'.wrote, words := H'.words,
        known := H'.known, range := H'.range, vecIntact := H'.vecIntact, muts := H'.muts,
        facts := fun f hf => by
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
          · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
          · exact H'.facts f hf,
        mutBytes := fun v1 mv1 o1 hm => by
          rcases List.mem_cons.mp hm with heq | hm
          · injection heq with h1' h2'; injection h2' with h2' h3'; subst h1' h2' h3'
            refine ⟨n, bs, hml, (SVal.valid_agree hbmv ag).mp hval,
              (semv_agree hbmv ag).symm.trans hsem, hblen, by rw [eo]; exact h1, by rw [eo]; omega, ?_⟩
            rw [new, eo]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_bs]
          · exact H'.mutBytes v1 mv1 o1 hm }
    · exact {
        base := Nat.le_trans wf.base le,
        reg := fun r hr => bounded_mono le (wf.reg r hr),
        zf := Flag.bounded_mono le wf.zf, cf := Flag.bounded_mono le wf.cf,
        frame := fun o v m => bounded_mono le (wf.frame o v m), frameW := wf.frameW,
        frameB := fun o v m => bounded_mono le (wf.frameB o v m),
        frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m),
        bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩,
        spec := fun f m => SFact.bounded_mono le (wf.spec f m),
        wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩,
        words := wf.words.mono rfl rfl rfl le,
        known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
        range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩,
        muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m),
        noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange,
        facts := fun f hf => by
          simp only [List.mem_cons] at hf
          rcases hf with rfl | rfl | hf
          · exact bounded_var (Nat.lt_succ_self _)
          · exact bounded_sub (bounded_const _ _) (bounded_var (Nat.lt_succ_self _))
          · exact bounded_mono le (wf.facts f hf),
        mutBytes := fun v1 mv1 o1 hm => by
          rcases List.mem_cons.mp hm with heq | hm
          · injection heq with h1' h2'; injection h2' with h2' h3'; subst h1' h2' h3'
            exact ⟨Nat.lt_succ_self _, SVal.bounded_mono le hbmv, bounded_mono le hbo⟩
          · exact ⟨Nat.lt_of_lt_of_le (wf.mutBytes v1 mv1 o1 hm).1 le, SVal.bounded_mono le (wf.mutBytes v1 mv1 o1 hm).2.1, bounded_mono le (wf.mutBytes v1 mv1 o1 hm).2.2⟩ }
    · rw [ev_var, new, eo]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_bs]

/-- Soundness of `readInRunByte`: entry byte of mutable output run `w` at offset `o`. -/
theorem readInRunByte_sound {ctx : Ctx} {p : Program} {s0 : State} (_E : Setting ctx p s0)
    {s s' : Sym} {w : Nat} {o b : Row} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : readInRunByte ctx s w o items = .ok ((b, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hbo : bounded s.nvars o) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧
      ∃ nm base n, ctx.contract.outs[w]? = some (nm, base, n) ∧
        0 ≤ ev ρ' o ∧ ev ρ' o < n ∧ ev ρ' b = (s0.mem (s0.reg base + (ev ρ' o).toNat)).val := by
  unfold readInRunByte at h
  cases ho : ctx.contract.outs[w]? with
  | none => simp only [ho] at h; exact (refuse_ok h).elim
  | some rn =>
    rcases rn with ⟨nm, base, n⟩
    simp only [ho] at h
    let bs := (List.range n).map fun k => (s0.mem (s0.reg base + k)).val
    obtain ⟨ρ', c, hbb, ho0, holt, hval⟩ := readBaseMutByte_sound (mv := .inRun w) (bs := bs) h H wf
      trivial hbo (by simp [mutValLen, ho]) (by simp [SVal.valid, ho]) (by simp [semv, ho, bs]) (by simp [bs])
    refine ⟨ρ', c, hbb, nm, base, n, rfl, ho0, holt, ?_⟩
    rw [hval]
    have hlt : (ev ρ' o).toNat < bs.length := by simp [bs]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, bs]

/-- Soundness of `readMutByte`: returns the byte at `idx` of mutable byte-list `SVal` `mv`. -/
theorem readMutByte_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) :
    ∀ {mv : SVal} {n : Nat} {bs : List Nat} {s s' : Sym} {idx b : Row} {items rest : Items} {ρ : Nat → Int} {st : State},
      readMutByte ctx s mv idx items = .ok ((b, s'), rest) →
      Holds ctx s0 ρ s st → WF ctx s →
      mv.bounded s.nvars → bounded s.nvars idx →
      mutValLen ctx mv = some n → mv.valid ctx s0 ρ →
      semv ctx s0 ρ mv = .bytes bs → (hblen : bs.length = n) →
      (hi0 : 0 ≤ ev ρ idx) → (hilt : ev ρ idx < n) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧
        ev ρ' b = (bs[(ev ρ idx).toNat]'(by rw [hblen]; omega) : Int)
  | .inRun w, n, bs, s, s', idx, b, items, rest, ρ, st, h, H, wf, _, hbi, hlen, _, hsem, hblen, hi0, hilt => by
    simp only [readMutByte] at h
    obtain ⟨ρ', c, hbb, nm, base, n', ho, _, _, hval⟩ := readInRunByte_sound E h H wf hbi
    simp only [mutValLen, ho, Option.map_some, Option.some.injEq] at hlen; subst hlen
    simp only [semv, ho] at hsem
    have hbs := Val.bytes_inj hsem; subst hbs
    have eidx : ev ρ' idx = ev ρ idx := (ev_agree hbi c.agree).symm
    refine ⟨ρ', c, hbb, ?_⟩
    rw [hval, eidx]
    simp only [List.getElem_map, List.getElem_range]
  | .mutCall len f args, n, bs, s, s', idx, b, items, rest, ρ, st, h, H, wf, hbmv, hbi, hlen, hval, hsem, hblen, hi0, hilt => by
    simp only [readMutByte] at h
    simp only [mutValLen, Option.some.injEq] at hlen; subst hlen
    obtain ⟨ρ', c, hbb, _, _, hev⟩ := readBaseMutByte_sound h H wf hbmv hbi rfl hval hsem hblen
    have eidx : ev ρ' idx = ev ρ idx := (ev_agree hbi c.agree).symm
    refine ⟨ρ', c, hbb, ?_⟩
    rw [hev, eidx]
    have hlt : (ev ρ idx).toNat < bs.length := by rw [hblen]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  | .put baseRow pv vv cl, n, bs, s, s', idx, b, items, rest, ρ, st, h, H, wf, hbmv, hbi, hlen, hval, hsem, hblen, hi0, hilt => by
    simp only [mutValLen] at hlen
    simp only [SVal.valid, hlen] at hval
    obtain ⟨hvbase, hp0, hplt, hvv0, hvvlt⟩ := hval
    obtain ⟨bs0, hlen0, _, hsem0⟩ := SVal.mut_bytes hlen hvbase
    have hsem_eq : semv ctx s0 ρ (.put baseRow pv vv cl) = .bytes (bs0.set (ev ρ pv).toNat (ev ρ vv).toNat) := by
      simp only [semv, hsem0, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg hvv0]
    rw [hsem_eq] at hsem
    have hbs : bs0.set (ev ρ pv).toNat (ev ρ vv).toNat = bs := Val.bytes_inj hsem
    have hadd_facts : ∀ (rs : List Row), (∀ f ∈ rs, f.holds ρ) → (∀ f ∈ rs, bounded s.nvars f) →
        Holds ctx s0 ρ { s with facts := rs ++ s.facts } st ∧ WF ctx { s with facts := rs ++ s.facts } := fun rs hr hbr =>
      ⟨⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns,
        fun f m => (List.mem_append.mp m).elim (hr f) (H.facts f), H.bytes, H.spec, H.mem, H.wrote,
        H.words, H.known, H.range, H.vecIntact, H.muts, H.mutBytes⟩,
       ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns,
        fun f m => (List.mem_append.mp m).elim (hbr f) (wf.facts f), wf.bytes, wf.spec, wf.wrote,
        wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known, wf.range, wf.muts, wf.mutBytes,
        wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩⟩
    simp only [readMutByte] at h
    split at h
    · next heq =>
      have hp := V.pure_ok h; injection hp with hp _; injection hp with hb hs; subst hb hs
      simp only [Bool.and_eq_true] at heq
      have g1 := plain_sound heq.1 ρ H.facts
      have g2 := plain_sound heq.2 ρ H.facts
      simp only [ev_sub] at g1 g2
      have hidx_eq : (ev ρ idx).toNat = (ev ρ pv).toNat := by omega
      refine ⟨ρ, Carried.here H wf, hbmv.2.2, ?_⟩
      subst hbs
      simp only [hidx_eq, List.getElem_set_self]
      omega
    · next _ =>
      split at h
      · next hne =>
        simp only [Bool.or_eq_true] at hne
        have hidx_ne : (ev ρ idx).toNat ≠ (ev ρ pv).toNat := by
          rcases hne with h1 | h2
          · have g := plain_sound h1 ρ H.facts; simp only [ev_sub, ev_add, ev_const] at g; omega
          · have g := plain_sound h2 ρ H.facts; simp only [ev_sub, ev_add, ev_const] at g; omega
        obtain ⟨ρ', c, hbb, hev⟩ := readMutByte_sound E h H wf hbmv.1 hbi hlen hvbase hsem0 hlen0 hi0 hilt
        refine ⟨ρ', c, hbb, ?_⟩
        subst hbs
        rw [hev, List.getElem_set_ne (Ne.symm hidx_ne)]
      · next _ =>
        obtain ⟨ord, _, hcmp, hrest⟩ := V.bind_ok h
        have hcs := compare_sound hcmp ρ H.facts
        cases ord with
        | eq =>
          have heq : ev ρ idx = ev ρ pv := hcs.2.1 rfl
          have hp := V.pure_ok hrest; injection hp with hp _; injection hp with hb hs; subst hb hs
          have h1 : (Lin.sub pv idx).holds ρ := by rw [holds_iff, ev_sub]; omega
          have h2 : (Lin.sub idx pv).holds ρ := by rw [holds_iff, ev_sub]; omega
          have ⟨H1, wf1⟩ := hadd_facts [Lin.sub pv idx, Lin.sub idx pv]
            (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; exact h1; rcases List.mem_cons.mp hf with rfl | hf; exact h2; cases hf)
            (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; exact bounded_sub hbmv.2.1 hbi; rcases List.mem_cons.mp hf with rfl | hf; exact bounded_sub hbi hbmv.2.1; cases hf)
          refine ⟨ρ, ⟨Agree.refl _ _, Nat.le_refl _, H1, wf1⟩, hbmv.2.2, ?_⟩
          have hidx_eq : (ev ρ idx).toNat = (ev ρ pv).toNat := by omega
          subst hbs; simp only [hidx_eq, List.getElem_set_self]; omega
        | lt =>
          have hlt : ev ρ idx < ev ρ pv := hcs.1 rfl
          have hr1 : (Lin.sub pv (Lin.add idx (Lin.const 1))).holds ρ := by rw [holds_iff, ev_sub, ev_add, ev_const]; omega
          have hb1 : bounded s.nvars (Lin.sub pv (Lin.add idx (Lin.const 1))) := bounded_sub hbmv.2.1 (bounded_add hbi (bounded_const _ _))
          have ⟨H1, wf1⟩ := hadd_facts [Lin.sub pv (Lin.add idx (Lin.const 1))]
            (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; exact hr1; cases hf)
            (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; exact hb1; cases hf)
          obtain ⟨ρ', c, hbb, hev⟩ := readMutByte_sound E hrest H1 wf1 hbmv.1 hbi hlen hvbase hsem0 hlen0 hi0 hilt
          refine ⟨ρ', ⟨c.agree, c.mono, c.holds, c.wf⟩, hbb, ?_⟩
          have hidx_ne : (ev ρ idx).toNat ≠ (ev ρ pv).toNat := by omega
          subst hbs; rw [hev, List.getElem_set_ne (Ne.symm hidx_ne)]
        | gt =>
          have hgt : ev ρ pv < ev ρ idx := hcs.2.2 rfl
          have hr1 : (Lin.sub idx (Lin.add pv (Lin.const 1))).holds ρ := by rw [holds_iff, ev_sub, ev_add, ev_const]; omega
          have hb1 : bounded s.nvars (Lin.sub idx (Lin.add pv (Lin.const 1))) := bounded_sub hbi (bounded_add hbmv.2.1 (bounded_const _ _))
          have ⟨H1, wf1⟩ := hadd_facts [Lin.sub idx (Lin.add pv (Lin.const 1))]
            (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; exact hr1; cases hf)
            (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf; exact hb1; cases hf)
          obtain ⟨ρ', c, hbb, hev⟩ := readMutByte_sound E hrest H1 wf1 hbmv.1 hbi hlen hvbase hsem0 hlen0 hi0 hilt
          refine ⟨ρ', ⟨c.agree, c.mono, c.holds, c.wf⟩, hbb, ?_⟩
          have hidx_ne : (ev ρ idx).toNat ≠ (ev ρ pv).toNat := by omega
          subst hbs; rw [hev, List.getElem_set_ne (Ne.symm hidx_ne)]
  | .lin _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _
  | .region _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _
  | .slice _ _ _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _
  | .bool _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _
  | .seq _ _ _ _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by
    simp only [readMutByte] at h; exact (refuse_ok h).elim

/-- Soundness of `readMutBytes`: `k`-byte little-endian load from a mutable byte array at `baseAddr`. -/
theorem readMutBytes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) :
    ∀ {k n : Nat} {mv : SVal} {bs : List Nat} {baseAddr : Nat} {s s' : Sym} {o v : Row} {items rest : Items} {ρ : Nat → Int} {st : State},
      readMutBytes ctx s mv o k items = .ok ((v, s'), rest) →
      Holds ctx s0 ρ s st → WF ctx s →
      mv.bounded s.nvars → bounded s.nvars o →
      mutValLen ctx mv = some n → mv.valid ctx s0 ρ →
      semv ctx s0 ρ mv = .bytes bs → bs.length = n →
      (∀ j (hj : j < bs.length), (st.mem (baseAddr + j)).val = bs[j]) →
      0 ≤ ev ρ o → ev ρ o + k ≤ n →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars v ∧
        ev ρ' v = (load st.mem (baseAddr + (ev ρ o).toNat) k : Int)
  | 0, _, _, _, _, s, s', _, v, _, _, ρ, st, h, H, wf, _, _, _, _, _, _, _, _, _ => by
    simp only [readMutBytes] at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
    exact ⟨ρ, Carried.here H wf, bounded_const _ _, by simp [ev_const, load]⟩
  | k + 1, n, mv, bs, baseAddr, s, s', o, v, items, rest, ρ, st, h, H, wf, hbmv, hbo, hlen, hval, hsem, hblen, hmem, ho0, hok => by
    simp only [readMutBytes] at h
    obtain ⟨⟨b, s1⟩, _, hb_ok, hrest⟩ := V.bind_ok h
    obtain ⟨⟨hi, s2⟩, _, hhi_ok, hpure⟩ := V.bind_ok hrest
    have hp := V.pure_ok hpure; injection hp with hp _; injection hp with hv hs; subst hv hs
    obtain ⟨ρ1, c1, hbb, hbv⟩ := readMutByte_sound E hb_ok H wf hbmv hbo hlen hval hsem hblen ho0 (by omega)
    have hbo1 : bounded s1.nvars (Lin.add o (Lin.const 1)) :=
      bounded_add (bounded_mono c1.mono hbo) (bounded_const _ _)
    have eo1 : ev ρ1 (Lin.add o (Lin.const 1)) = ev ρ o + 1 := by
      rw [ev_add, ev_const, (ev_agree hbo c1.agree).symm]
    obtain ⟨ρ2, c2, hbhi, hhiv⟩ := readMutBytes_sound E hhi_ok c1.holds c1.wf
      (SVal.bounded_mono c1.mono hbmv) hbo1 hlen
      ((SVal.valid_agree hbmv c1.agree).mp hval)
      ((semv_agree hbmv c1.agree).symm.trans hsem) hblen hmem
      (by rw [eo1]; omega) (by rw [eo1]; omega)
    have c12 := c1.then c2
    have hb_eq : ev ρ2 b = ev ρ1 b := (ev_agree hbb c2.agree).symm
    have h0 : (st.mem (baseAddr + (ev ρ o).toNat)).val = bs[(ev ρ o).toNat]'(by omega) := hmem _ (by omega)
    have hidx1 : baseAddr + (ev ρ1 (Lin.add o (Lin.const 1))).toNat = baseAddr + (ev ρ o).toNat + 1 := by
      rw [eo1]; omega
    refine ⟨ρ2, c12, bounded_add (bounded_mono c2.mono hbb) (bounded_scale _ hbhi), ?_⟩
    rw [ev_add, ev_scale, hb_eq, hbv, hhiv, hidx1, ← h0]
    simp only [load]; omega

private theorem symLoadFrameMut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {s s' : Sym} {addr : Row} {c : Int} {size : Nat} {v : EV} {act : V (EV × Sym)}
    {items rest : Items} {ρ : Nat → Int} {st : State} (a : Nat)
    (hl : locate ctx addr = some (.frame c))
    (hopt : symLoadFrameMut ctx s c size = some act)
    (hact : act items = .ok ((v, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm ctx.pieces s0).read a size = true ∧
      EV.sem ρ' s'.nvars (load st.mem a size) v := by
  unfold symLoadFrameMut at hopt
  split at hopt
  next hsize =>
    split at hopt
    next cw n mv bc hfd =>
      injection hopt with hopt; subst hopt
      have hmem := List.mem_of_find?_eq_some hfd
      have hpred := List.find?_some hfd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      obtain ⟨base, n', bs, hloc, hmvlen, hval, hsem, hblen, hstmem⟩ := H.muts (.frame cw n) mv bc hmem
      obtain ⟨rfl, _, hcw_lo, hcw_hi, rfl⟩ := hloc
      obtain ⟨⟨v', s1⟩, _, hrmb, hpure⟩ := V.bind_ok hact
      have hp := V.pure_ok hpure; injection hp with hp _; injection hp with hv hs; subst hv hs
      have hstack := E.stack
      have hle := Contract.stack_le_stackAt ctx.contract s0
      have habove := E.above
      have hrsp : ρ RSP = s0.reg RSP := H.entry RSP ctx.rsp_lt
      have e := ev_isConst (ρ := ρ) (locate_frame hl)
      simp only [ev_sub, ev_var, hrsp] at e
      unfold M64 at hlt habove
      have hadr : a = ((s0.reg RSP : Int) + cw).toNat + (ev ρ (Lin.const (c - cw))).toNat := by
        rw [ev_const]; omega
      obtain ⟨ρ', c1, hbv, hload⟩ := readMutBytes_sound E hrmb H wf (wf.muts (.frame cw n') mv bc hmem)
        (bounded_const _ _) hmvlen hval hsem hblen hstmem (by rw [ev_const]; omega) (by rw [ev_const]; omega)
      have hperm : allowed (ctx.contract.perm ctx.pieces s0).read a size = true := by
        apply allowed_of; intro y hy1 hy2
        simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        left; left; left; left; left; left; omega
      have hltload : load st.mem a size < M64 := by
        have l1 := load_lt st.mem a size
        have l2 : 256 ^ size ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by rcases hsize with rfl | rfl | rfl | rfl <;> omega)
        have e8 : (256 : Nat) ^ 8 = M64 := by unfold M64; decide
        omega
      exact ⟨ρ', c1, hperm, hltload, by rw [hadr, ← hload], hbv⟩
    next => cases hopt
  next => cases hopt

theorem symLoad_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (hlw : LoadWordOk E)
    {s s' : Sym} {addr : Row} {size : Nat} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symLoad ctx s addr size items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : bounded s.nvars addr)
    (a : Nat) (hlt : a < M64) (ha : (a : Int) % 2 ^ 64 = ev ρ addr % 2 ^ 64) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ allowed (ctx.contract.perm ctx.pieces s0).read a size = true ∧ EV.sem ρ' s'.nvars (load st.mem a size) v := by
  have hstack := E.stack
  have habove := E.above
  have hrsp : ρ RSP = s0.reg RSP := H.entry RSP ctx.rsp_lt
  unfold M64 at hlt habove
  cases hl : locate ctx addr with
  | none =>
    simp only [symLoad, hl] at h
    exact symLoadFixed_sound E hlw h H wf hb a (by unfold M64; exact hlt) ha
  | some w =>
    cases w with
    | out w o =>
      simp only [symLoad, hl] at h
      split at h
      · next hmr =>
        cases hlk : s.muts.lookup (.out w) with
        | none => simp only [hlk] at h; exact (refuse_ok h).elim
        | some pmb =>
          rcases pmb with ⟨mv, bc⟩
          cases ho : ctx.contract.outs[w]? with
          | none => simp only [hlk, ho] at h; exact (refuse_ok h).elim
          | some rn =>
            rcases rn with ⟨nm, base0, n⟩
            simp only [hlk, ho] at h
            split at h
            · next hsize =>
              obtain ⟨_, _, g1, h⟩ := V.bind_ok h
              obtain ⟨_, _, g2, h⟩ := V.bind_ok h
              obtain ⟨⟨v', s1⟩, _, hrmb, hpure⟩ := V.bind_ok h
              have hp := V.pure_ok hpure; injection hp with hp _; injection hp with hv hs; subst hv hs
              have h1 := entail_sound g1 ρ H.facts
              have h2 := entail_sound g2 ρ H.facts
              simp only [ev_sub, ev_const] at h2
              have hmem_mut : (.out w, (mv, bc)) ∈ s.muts := lookup_mem hlk
              obtain ⟨base, n', bs, hloc, hmvlen, hval, hsem, hblen, hstmem⟩ := H.muts (.out w) mv bc hmem_mut
              obtain ⟨_, nm', r', ho', rfl⟩ := hloc
              rw [ho] at ho'; injection ho' with ho'; injection ho' with _ ho'; injection ho' with hr' hn'; subst hr' hn'
              obtain ⟨_, base1, n1, ho1, heq_o⟩ := locate_out hl
              rw [ho] at ho1; injection ho1 with ho1; injection ho1 with _ ho1; injection ho1 with hb1 hn1; subst hb1 hn1
              have hm := List.mem_of_getElem? ho
              have hbase : ρ base0 = s0.reg base0 := H.entry base0 (outs_lt hm)
              have hfit := (E.out hm).1
              have eo : ev ρ o = ev ρ addr - s0.reg base0 := by rw [heq_o, ev_sub, ev_var, hbase]
              unfold M64 at hfit
              have hadr : a = s0.reg base0 + (ev ρ o).toNat := by omega
              have hbo : bounded s.nvars o := by
                rw [heq_o]; exact bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le (outs_lt hm) wf.regs))
              let s_bd : Sym := { s with facts := o :: Lin.sub (Lin.const ((n : Int) - (size : Int))) o :: s.facts }
              have hH_bd_f : ∀ f ∈ s_bd.facts, f.holds ρ := fun f hf => by
                rcases List.mem_cons.mp hf with rfl | hf
                · exact h1
                · rcases List.mem_cons.mp hf with rfl | hf
                  · show 0 ≤ ev ρ (Lin.sub (Lin.const ((n : Int) - (size : Int))) o); rw [ev_sub, ev_const]; omega
                  · exact H.facts f hf
              have hW_bd_f : ∀ f ∈ s_bd.facts, bounded s_bd.nvars f := fun f hf => by
                rcases List.mem_cons.mp hf with rfl | hf
                · exact hbo
                · rcases List.mem_cons.mp hf with rfl | hf
                  · exact bounded_sub (bounded_const _ _) hbo
                  · exact wf.facts f hf
              have H_bd : Holds ctx s0 ρ s_bd st := { H with facts := hH_bd_f }
              have wf_bd : WF ctx s_bd := { wf with facts := hW_bd_f, words := wf.words.mono rfl rfl rfl (Nat.le_refl _) }
              obtain ⟨ρ', c, hbv, hload⟩ := readMutBytes_sound E hrmb H_bd wf_bd (wf.muts (.out w) mv bc hmem_mut) hbo hmvlen hval hsem hblen hstmem h1 (by omega)
              have hperm : allowed (ctx.contract.perm ctx.pieces s0).read a size = true := by
                have hinout : (nm, base0, n) ∈ ctx.contract.inouts := by
                  simp only [mutRun, ho, Bool.and_eq_true] at hmr
                  exact List.contains_iff_mem.mp hmr.1.1.1.1
                apply allowed_of; intro y hy1 hy2
                have hfix : ctx.contract.inFixed s0 y = true := by
                  unfold Contract.inFixed
                  simp only [Bool.or_eq_true]
                  right
                  exact List.any_eq_true.mpr ⟨(nm, base0, n), hinout, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
                simp [Contract.perm, hfix]
              have hltload : load st.mem a size < M64 := by
                have hlp := load_lt_pow256 st.mem size a
                have : 256 ^ size ≤ M64 := by rcases hsize with rfl | rfl | rfl | rfl <;> decide
                omega
              exact ⟨ρ', ⟨c.agree, c.mono, c.holds, c.wf⟩, hperm, hltload, by rw [hadr, ← hload], hbv⟩
            · exact (refuse_ok h).elim
      · next _ =>
        split at h
        · exact hlw a h H wf (by unfold M64; exact hlt) ha
        · exact (refuse_ok h).elim
    | data c =>
      -- the file's read-only data: memory there is as at entry, and at entry it holds the file's bytes
      simp only [symLoad, hl] at h
      split at h
      next hok =>
        obtain ⟨hsize, h0, h1⟩ := hok
        have := V.pure_ok h
        injection this with hp _
        injection hp with hv hs
        subst hv hs
        obtain ⟨hd, hadr⟩ := dataAddr E H hl h0 h1 (by unfold M64; exact hlt) ha
        have hload : load st.mem a size = dataWord ctx.data c.toNat size := by
          rw [hadr]
          unfold dataWord
          exact load_list _ _ size _ _ fun k hk => by
            rw [H.mem _ (E.data_notFrame hd (by omega) (by omega)) (E.data_notOut hd (by omega) (by omega))]
            rw [Nat.add_assoc]
            exact E.data_byte hd (by omega)
        refine ⟨ρ, Carried.here H wf, allowed_of _ _ _ (fun x x1 x2 => ?_), ?_, ?_, bounded_const _ _⟩
        · simp only [Contract.perm, Bool.or_eq_true]
          right
          exact E.data_in hd (by omega) (by omega)
        · rw [hload]
          have lt := load_lt (fun x => ⟨ctx.data.getD x 0 % 256, Nat.mod_lt _ (by decide)⟩) c.toNat size
          have le : 256 ^ size ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
          unfold dataWord M64
          have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
          omega
        · rw [hload, ev_const]
      next => exact (refuse_ok h).elim
    | frame c =>
      simp only [symLoad, hl] at h
      split at h
      next hc =>
        obtain ⟨hsize, hin⟩ := hc
        subst hsize
        obtain ⟨sp, _, _, h8, hst⟩ := inFrame_spec hin
        have e := ev_isConst (ρ := ρ) (locate_frame hl)
        simp only [ev_sub, ev_var, hrsp] at e
        have hadr : (a : Int) = (s0.reg RSP : Int) + c := by omega
        obtain ⟨hr, _, hn⟩ := frame_address E hst h8 a hadr
        split at h
        · exact symLoadFrameRun_sound E h H wf hb a (by unfold M64; exact hlt) ha
        · cases hf : s.frame.lookup c with
        | none =>
          simp only [hf] at h
          split at h
          · exact hlw a h H wf (by unfold M64; exact hlt) ha
          · cases hfm : symLoadFrameMut ctx s c 8 with
            | some act => simp only [hfm] at h; exact symLoadFrameMut_sound E a hl hfm h H wf (by unfold M64; exact hlt) ha
            | none => simp only [hfm] at h; exact (refuse_ok h).elim
        | some v0 =>
          simp only [hf] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have m := lookup_mem hf
          obtain ⟨_, _, hv⟩ := H.frame c v0 m
          rw [hn] at hv
          have lt := load_lt st.mem a 8
          rw [pow8] at lt
          exact ⟨ρ, Carried.here H wf, hr, lt, hv, wf.frame c v0 m⟩
      next =>
        split at h
        next h4 =>
          subst h4
          split at h
          · exact hlw a h H wf (by unfold M64; exact hlt) ha
          · split at h
            · exact symLoadFrameRun_sound E h H wf hb a (by unfold M64; exact hlt) ha
            · cases hfm : symLoadFrameMut ctx s c 4 with
              | some act => simp only [hfm] at h; exact symLoadFrameMut_sound E a hl hfm h H wf (by unfold M64; exact hlt) ha
              | none => simp only [hfm] at h; exact hlw a h H wf (by unfold M64; exact hlt) ha
        next =>
          split at h
          next hb1 =>
            obtain ⟨hsize1, hin1⟩ := hb1
            subst hsize1
            obtain ⟨sp, _, _, h1', hst⟩ := inFrameB_spec hin1
            have e := ev_isConst (ρ := ρ) (locate_frame hl)
            simp only [ev_sub, ev_var, hrsp] at e
            have hadr : (a : Int) = (s0.reg RSP : Int) + c := by omega
            obtain ⟨hr, _, hn⟩ := frameB_address E hst h1' a hadr
            cases hf : s.frameB.lookup c with
            | none =>
              simp only [hf] at h
              split at h
              · exact symLoadFrameRun_sound E h H wf hb a (by unfold M64; exact hlt) ha
              · cases hfm : symLoadFrameMut ctx s c 1 with
                | some act => simp only [hfm] at h; exact symLoadFrameMut_sound E a hl hfm h H wf (by unfold M64; exact hlt) ha
                | none => simp only [hfm] at h; exact (refuse_ok h).elim
            | some v0 =>
              simp only [hf] at h
              have := V.pure_ok h
              injection this with hp _
              injection hp with h1 h2
              subst h1 h2
              have m := lookup_mem hf
              obtain ⟨_, _, hv⟩ := H.frameB c v0 m
              rw [hn] at hv
              have lt1 := load_lt st.mem a 1
              have lt : load st.mem a 1 < M64 := by unfold M64; omega
              exact ⟨ρ, Carried.here H wf, hr, lt, hv, wf.frameB c v0 m⟩
          next =>
            split at h
            · exact symLoadFrameRun_sound E h H wf hb a (by unfold M64; exact hlt) ha
            · cases hfm : symLoadFrameMut ctx s c size with
              | some act => simp only [hfm] at h; exact symLoadFrameMut_sound E a hl hfm h H wf (by unfold M64; exact hlt) ha
              | none => simp only [hfm] at h; exact (refuse_ok h).elim
    | region r o =>
      simp only [symLoad, hl] at h
      obtain ⟨base, len, hreg, ho⟩ := locate_region hl
      have hmem := List.mem_of_getElem? hreg
      have hbl := regions_lt hmem
      split at h
      next hsize =>
        subst hsize
        obtain ⟨⟨v0, s1⟩, r1, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have hbo : bounded s.nvars o := by
          rw [ho]; exact bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le hbl.1 wf.regs))
        obtain ⟨ρ', c1, bv, base', len', hreg', g1, g2, g3⟩ := readByte_sound E e1 H wf hbo
        rw [hreg] at hreg'
        injection hreg' with hreg'
        injection hreg' with hb1 hb2
        subst hb1 hb2
        have eo : ev ρ' o = ev ρ addr - s0.reg base := by
          rw [← ev_agree hbo c1.agree, ho, ev_sub, ev_var, H.entry base hbl.1]
        obtain ⟨hfit, hapart⟩ := E.regionAt hmem
        unfold M64 at hfit
        have hadr : a = s0.reg base + (ev ρ' o).toNat := by omega
        have hmem0 : st.mem a = s0.mem a := by
          apply c1.holds.mem
          · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            omega
          · exact E.region_notOut hmem (by omega) (by omega)
        have hbyte := E.byte hmem (ev ρ' o).toNat (by omega)
        rw [← hadr] at hbyte
        have hbf := regBoundFacts_sound E hreg (o := o) (v := v0) (size := 1) bv (by rw [g3]; simp [load])
        have c1' := carried_addFacts c1 hbf.1 hbf.2
        refine ⟨ρ', c1', ?_, ?_, ?_, bv⟩
        · simp only [allowed, Bool.and_true, Contract.perm, Bool.or_eq_true]
          left; left; left; left; right
          exact List.any_eq_true.mpr ⟨(base, len), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · simp only [load]; unfold M64; omega
        · rw [g3, ← hadr]; simp only [load, hmem0]; omega
      next hne1 =>
        split at h
        next hsz =>
          obtain ⟨⟨v0, s1⟩, r1, e1, h⟩ := V.bind_ok h
          have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
          have hbo : bounded s.nvars o := by
            rw [ho]; exact bounded_sub hb (bounded_var (Nat.lt_of_lt_of_le hbl.1 wf.regs))
          obtain ⟨ρ', c1, bv, hbounds, hloadn, _⟩ := readBytes_sound E hreg size e1 H wf hbo
          have hpos : 0 < size := by rcases hsz with rfl | rfl | rfl <;> decide
          have hle8 : size ≤ 8 := by rcases hsz with rfl | rfl | rfl <;> decide
          have hb0 := hbounds 0 hpos
          have eo : ev ρ' o = ev ρ addr - s0.reg base := by
            rw [← ev_agree hbo c1.agree, ho, ev_sub, ev_var, H.entry base hbl.1]
          obtain ⟨hfit, hapart⟩ := E.regionAt hmem
          unfold M64 at hfit
          have hadr : a = s0.reg base + (ev ρ' o).toNat := by omega
          have hmem_eq : load st.mem a size = load s0.mem a size := by
            have hstep : ∀ (n : Nat) (k : Nat), (∀ j, j < n → a + k + j < s0.reg base + len.val s0 ∧ s0.reg base ≤ a + k + j) →
                load st.mem (a + k) n = load s0.mem (a + k) n := by
              intro n
              induction n with
              | zero => intro _ _; rfl
              | succ m ih =>
                intro k hkj
                simp only [load]
                have h0 := hkj 0 (by omega)
                have hm0 : st.mem (a + k) = s0.mem (a + k) := by
                  apply c1.holds.mem
                  · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  · exact E.region_notOut hmem (by omega) (by omega)
                rw [hm0]
                have hnext := ih (k + 1) (fun j hj => by
                  have := hkj (j + 1) (by omega)
                  have heq : a + (k + 1) + j = a + k + (j + 1) := by omega
                  rw [heq]; exact this)
                have ha1 : a + k + 1 = a + (k + 1) := by omega
                rw [ha1, hnext]
            have := hstep size 0 (fun j hj => by
              have hbj := hbounds j hj
              omega)
            simpa using this
          have hbf := regBoundFacts_sound E hreg (o := o) (v := v0) (size := size) bv (hloadn hpos)
          have c1' := carried_addFacts c1 hbf.1 hbf.2
          refine ⟨ρ', c1', allowed_of _ _ _ (fun x x1 x2 => ?_), ?_, ?_, bv⟩
          · have hbj := hbounds (x - a) (by omega)
            simp only [Contract.perm, Bool.or_eq_true]
            left; left; left; left; right
            exact List.any_eq_true.mpr ⟨(base, len), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          · have lt := load_lt st.mem a size
            have le : 256 ^ size ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hle8
            have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
            unfold M64; omega
          · rw [hmem_eq, hadr, hloadn hpos]
        next => exact (refuse_ok h).elim

/-- What `divided` finds is a division the state knows. -/
theorem divided_known {s : Sym} {x : Row} {m : Int} {q : Nat} (hd : divided s x m = some q) : Known.div x m q ∈ s.known := by
  obtain ⟨k, hk, e⟩ := List.mem_filterMap.mp (leastNat_mem hd)
  cases k with
  | div x' m' q' =>
    simp only at e
    split at e
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Lin.same_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      injection e with e; subst e
      exact hk
    next => cases e
  | load _ _ _ => cases e
  | or _ _ _ => cases e
  | and _ _ _ => cases e
  | xor _ _ _ => cases e
  | mul64 _ _ _ => cases e
  | held _ _ _ => cases e
  | heldB _ _ _ => cases e
  | block _ _ _ _ => cases e
  | use _ _ _ => cases e
  | record _ _ _ => cases e
  | word32 _ _ => cases e
  | termVal _ _ => cases e

/-- A number divided by a number above zero: the two new unknowns can be the quotient and the remainder. -/
theorem divide_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.divide x m) st ∧ ρ' s.nvars = ev ρ x / m ∧ ρ' (s.nvars + 1) = ev ρ x % m := by
  let ρ' : Nat → Int := fun k => if k = s.nvars then ev ρ x / m else if k = s.nvars + 1 then ev ρ x % m else ρ k
  have ag : Agree s.nvars ρ ρ' := fun k hk => by
    show ρ k = if k = s.nvars then _ else if k = s.nvars + 1 then _ else ρ k
    rw [if_neg (by omega), if_neg (by omega)]
  have H' := H.agree wf ag
  have ex : ev ρ' x = ev ρ x := (ev_agree hx ag).symm
  have nq : ρ' s.nvars = ev ρ x / m := by
    show (if s.nvars = s.nvars then _ else _) = _
    rw [if_pos rfl]
  have nr : ρ' (s.nvars + 1) = ev ρ x % m := by
    show (if s.nvars + 1 = s.nvars then _ else if s.nvars + 1 = s.nvars + 1 then _ else _) = _
    rw [if_neg (by omega), if_pos rfl]
  have le : s.nvars ≤ s.nvars + 2 := Nat.le_add_right _ _
  have bq : bounded (s.nvars + 2) (Lin.var s.nvars) := bounded_var (by omega)
  have br : bounded (s.nvars + 2) (Lin.var (s.nvars + 1)) := bounded_var (by omega)
  have bd : bounded (s.nvars + 2) (Lin.sub x (Lin.add (Lin.scale m (Lin.var s.nvars)) (Lin.var (s.nvars + 1)))) :=
    bounded_sub (bounded_mono le hx) (bounded_add (bounded_scale _ bq) br)
  have dv : ev ρ' (Lin.sub x (Lin.add (Lin.scale m (Lin.var s.nvars)) (Lin.var (s.nvars + 1)))) = 0 := by
    rw [ev_sub, ev_add, ev_scale, ev_var, ev_var, nq, nr, ex]
    have := Int.mul_ediv_add_emod (ev ρ x) m
    omega
  refine ⟨ρ', ⟨ag, le, ?_, ?_⟩, nq, nr⟩
  · exact {
      range := H'.range
      vecIntact := H'.vecIntact
      muts := H'.muts
      mutBytes := H'.mutBytes
      entry := H'.entry, data := H'.data, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, frame := H'.frame, frameW := H'.frameW, frameB := H'.frameB, frameRuns := H'.frameRuns,
      spec := H'.spec, mem := H'.mem, bytes := H'.bytes, wrote := H'.wrote, words := H'.words,
      known := by
        intro k hk
        simp only [Sym.divide, List.mem_cons] at hk
        rcases hk with rfl | hk
        · intro _
          exact ⟨by rw [nq, ex], by rw [nr, ex]⟩
        · exact H'.known k hk
      facts := by
        intro f hf
        simp only [Sym.divide, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | rfl | hf
        · rw [holds_iff, dv]; omega
        · rw [holds_iff, ev_scale, dv]; omega
        · rw [holds_iff, ev_var, nr]; exact Int.emod_nonneg _ (by omega)
        · rw [holds_iff, ev_sub, ev_const, ev_var, nr]
          have := Int.emod_lt_of_pos (ev ρ x) pos
          omega
        · exact H'.facts f hf }
  · exact {
      range := fun rg hr => ⟨bounded_mono le (wf.range rg hr).1, fun v hv => SVal.bounded_mono le ((wf.range rg hr).2 v hv)⟩
      muts := fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m)
      mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩
      noMutWrote := wf.noMutWrote, noMutWroteW := wf.noMutWroteW, noMutRange := wf.noMutRange
      base := Nat.le_trans wf.base le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      frame := fun o v m => bounded_mono le (wf.frame o v m)
      frameW := wf.frameW
      frameB := fun o v m => bounded_mono le (wf.frameB o v m)
      frameRuns := fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m)
      spec := fun f m => SFact.bounded_mono le (wf.spec f m)
      wrote := fun w o x m => ⟨bounded_mono le (wf.wrote w o x m).1, bounded_mono le (wf.wrote w o x m).2⟩
      words := wf.words.mono rfl rfl rfl le
      known := by
        intro k hk
        simp only [Sym.divide, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact ⟨bounded_mono le hx, show s.nvars + 1 < s.nvars + 2 by omega⟩
        · exact Known.wf_mono le (Nat.le_refl _) (wf.known k hk)
      bytes := fun v r o m => ⟨Nat.lt_of_lt_of_le (wf.bytes v r o m).1 le, bounded_mono le (wf.bytes v r o m).2⟩
      facts := by
        intro f hf
        simp only [Sym.divide, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | rfl | hf
        · exact bd
        · exact bounded_scale _ bd
        · exact br
        · exact bounded_sub (bounded_const _ _) br
        · exact bounded_mono le (wf.facts f hf) }

/-- A number of the machine divided by a number above zero: what `symDivide` gives is the quotient and the
remainder. -/
theorem symDivide_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symDivide s x m).2.2 st ∧
      ev ρ' (symDivide s x m).1 = ev ρ x / m ∧ ev ρ' (symDivide s x m).2.1 = ev ρ x % m ∧
      bounded (symDivide s x m).2.2.nvars (symDivide s x m).1 ∧ bounded (symDivide s x m).2.2.nvars (symDivide s x m).2.1 := by
  cases hd : divided s x m with
  | some q =>
    simp only [symDivide, hd]
    have u := H.known _ (divided_known hd) pos
    have b := wf.known _ (divided_known hd)
    exact ⟨ρ, Carried.here H wf, by rw [ev_var]; exact u.1, by rw [ev_var]; exact u.2,
           bounded_var (Nat.lt_of_succ_lt b.2), bounded_var b.2⟩
  | none =>
    simp only [symDivide, hd]
    obtain ⟨ρ', c, hq, hr⟩ := divide_sound (ctx := ctx) (s0 := s0) H wf hx pos
    have le : s.nvars ≤ s.nvars + 2 := Nat.le_add_right _ _
    have bq : bounded (s.nvars + 2) (Lin.var s.nvars) := bounded_var (by omega)
    have br : bounded (s.nvars + 2) (Lin.var (s.nvars + 1)) := bounded_var (by omega)
    refine ⟨ρ', ⟨c.agree, c.mono, ?_, ?_⟩, by rw [ev_var]; exact hq, by rw [ev_var]; exact hr, bq, br⟩
    · exact {
        range := c.holds.range
        vecIntact := c.holds.vecIntact
        muts := c.holds.muts
        mutBytes := c.holds.mutBytes
        entry := c.holds.entry, data := c.holds.data, reg := c.holds.reg, small := c.holds.small, zf := c.holds.zf, cf := c.holds.cf,
        frame := c.holds.frame, frameW := c.holds.frameW, frameB := c.holds.frameB, frameRuns := c.holds.frameRuns, spec := c.holds.spec, mem := c.holds.mem, bytes := c.holds.bytes, wrote := c.holds.wrote, words := c.holds.words, known := c.holds.known,
        facts := by
          intro f hf
          rcases List.mem_append.mp hf with hb | hf
          · -- the quotient's bound
            unfold quotientBound at hb
            split at hb
            next k hk =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
              rw [holds_iff, ev_sub, ev_const, ev_var, hq]
              have le := Int.ediv_le_ediv pos (boundOf_sound hk ρ H.facts)
              omega
            next => cases hb
          · simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · rw [holds_iff, ev_var, hq]; exact Int.ediv_nonneg x0 (by omega)
            · exact c.holds.facts f hf }
    · exact {
        range := c.wf.range
        muts := c.wf.muts, mutBytes := c.wf.mutBytes,
        noMutWrote := c.wf.noMutWrote, noMutWroteW := c.wf.noMutWroteW, noMutRange := c.wf.noMutRange,
        base := c.wf.base, reg := c.wf.reg, zf := c.wf.zf, cf := c.wf.cf, frame := c.wf.frame, frameW := c.wf.frameW, frameB := c.wf.frameB, frameRuns := c.wf.frameRuns, spec := c.wf.spec,
        bytes := c.wf.bytes, wrote := c.wf.wrote, words := c.wf.words.mono rfl rfl rfl (Nat.le_refl _), known := c.wf.known,
        facts := by
          intro f hf
          rcases List.mem_append.mp hf with hb | hf
          · unfold quotientBound at hb
            split at hb
            next k hk =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
              exact bounded_sub (bounded_const _ _) bq
            next => cases hb
          · simp only [List.mem_cons] at hf
            rcases hf with rfl | hf
            · exact bq
            · exact c.wf.facts f hf }

theorem varIdx_dot : ∀ (cs : List Int) (k v : Nat) (ρ : Nat → Int), varIdx cs k = some v →
    Arithmetic.dot cs (fun i => ρ (k + i)) = ρ v
  | [], _, _, _, h => by simp [varIdx] at h
  | c :: xs, k, v, ρ, h => by
    unfold varIdx at h
    split at h
    next hc0 =>
      have hc : c = 0 := beq_iff_eq.mp hc0
      subst hc
      have ih := varIdx_dot xs (k + 1) v ρ h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add]
      have e : (fun i => ρ (k + (i + 1))) = (fun i => ρ (k + 1 + i)) := funext fun i => by congr 1; omega
      rw [e]; exact ih
    next =>
      split at h
      next hc1 =>
        have hc : c = 1 := beq_iff_eq.mp hc1
        subst hc
        split at h
        next hz =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Arithmetic.dot, Int.one_mul, Nat.add_zero, Arithmetic.dot_allZero xs _ hz, Int.add_zero]
        next => cases h
      next => cases h

theorem inWord32_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {T : List Node} {v : Nat} :
    ∀ {ks : List Known}, (∀ k ∈ ks, k.holds ctx s0 ρ T) → inWord32 v ks = true → 0 ≤ ρ v ∧ ρ v < W32i
  | [], _, h => by simp [inWord32] at h
  | k :: rest, hk, h => by
    cases k with
    | word32 lo hi =>
      simp only [inWord32, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact hk (.word32 lo hi) (List.mem_cons_self ..) v h1 h2
      · exact inWord32_sound (fun k' m => hk k' (List.mem_cons_of_mem _ m)) h
    | load _ _ _ | or _ _ _ | and _ _ _ | xor _ _ _ | mul64 _ _ _ | held _ _ _ | heldB _ _ _ | div _ _ _ | block _ _ _ _ | use _ _ _ | record _ _ _ | termVal _ _ =>
      simp only [inWord32] at h
      exact inWord32_sound (fun k' m => hk k' (List.mem_cons_of_mem _ m)) h

theorem isWord32_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {r : Row} (h : isWord32 s r = true) :
    0 ≤ ev ρ r ∧ ev ρ r < W32i := by
  unfold isWord32 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, hv⟩ := h
  cases hvi : varIdx r.coeff 0 with
  | none => simp [hvi] at hv
  | some v =>
    simp only [hvi] at hv
    have hd := varIdx_dot r.coeff 0 v ρ hvi
    have e : ev ρ r = ρ v := by
      show Arithmetic.dot r.coeff ρ + r.constant = ρ v
      rw [hc, Int.add_zero]
      simpa using hd
    rw [e]
    exact inWord32_sound H.known hv

/-- A row seen at once to be no less than zero is no less than zero. -/
theorem knownNonneg_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {r : Row} (h : knownNonneg s r = true) : 0 ≤ ev ρ r := by
  unfold knownNonneg at h
  split at h
  next k hk => rw [ev_isConst hk]; simpa using h
  next =>
    simp only [Bool.or_eq_true] at h
    rcases h with hw | ha
    · exact (isWord32_sound H hw).1
    · have := H.facts r (among_iff.mp ha)
      rw [holds_iff] at this; exact this

theorem isWord32Row_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {r : Row} (h : isWord32Row s r = true) :
    0 ≤ ev ρ r ∧ ev ρ r < W32i := by
  unfold isWord32Row at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hw | ⟨h0, h1⟩
  · exact isWord32_sound H hw
  · have a0 := knownNonneg_sound H h0
    have a1 := plain_sound h1 ρ H.facts
    simp only [ev_sub, ev_const] at a1
    unfold W32i at a1 ⊢
    omega

/-- Any number divided by a number above zero: what `Sym.quotRem` gives is the quotient and the remainder. -/
theorem quotRem_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (s.quotRem x m).2.2 st ∧
      ev ρ' (s.quotRem x m).1 = ev ρ x / m ∧ ev ρ' (s.quotRem x m).2.1 = ev ρ x % m ∧
      bounded (s.quotRem x m).2.2.nvars (s.quotRem x m).1 ∧ bounded (s.quotRem x m).2.2.nvars (s.quotRem x m).2.1 := by
  cases hn : knownNonneg s x with
  | true =>
    simp only [Sym.quotRem, hn, ↓reduceIte]
    exact symDivide_sound (ctx := ctx) (s0 := s0) H wf hx pos (knownNonneg_sound H hn)
  | false =>
  cases hd : divided s x m with
  | some q =>
    simp only [Sym.quotRem, hn, hd, Bool.false_eq_true, ↓reduceIte]
    have u := H.known _ (divided_known hd) pos
    have b := wf.known _ (divided_known hd)
    exact ⟨ρ, Carried.here H wf, by rw [ev_var]; exact u.1, by rw [ev_var]; exact u.2,
           bounded_var (Nat.lt_of_succ_lt b.2), bounded_var b.2⟩
  | none =>
    simp only [Sym.quotRem, hn, hd, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ρ', c, hq, hr⟩ := divide_sound (ctx := ctx) (s0 := s0) H wf hx pos
    exact ⟨ρ', c, by rw [ev_var]; exact hq, by rw [ev_var]; exact hr,
           bounded_var (show s.nvars < s.nvars + 2 by omega), bounded_var (show s.nvars + 1 < s.nvars + 2 by omega)⟩

theorem rowUpperAux_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : List Row} {known : List Known} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T) :
    ∀ (cs : List Int) (i : Nat) {u : Int}, rowUpperAux facts known cs i = some u →
      0 ≤ dot cs (fun k => ρ (i + k)) ∧ dot cs (fun k => ρ (i + k)) ≤ u
  | [], _, _, h => by simp only [rowUpperAux, Option.some.injEq] at h; subst h; simp [dot]
  | c :: cs, i, u, h => by
    unfold rowUpperAux at h
    split at h
    · next hc =>
      have hc0 : c = 0 := beq_iff_eq.mp hc
      have ih := rowUpperAux_sound hf hk cs (i + 1) h
      simp only [dot, hc0, Int.zero_mul, Int.zero_add]
      have hfn : (fun k => ρ (i + (k + 1))) = (fun k => ρ (i + 1 + k)) := by funext k; congr 1; omega
      rw [hfn]; exact ih
    · next hc =>
      split at h
      · cases h
      · next hneg =>
        dsimp only at h
        have hbi : ∀ ub : Int,
            (if plain facts (Lin.var i) then
              match boundOf facts (Lin.var i) with
              | some u => some u
              | none => if inWord32 i known then some (W32i - 1) else none
             else if inWord32 i known then some (W32i - 1) else none) = some ub →
            0 ≤ ρ i ∧ ρ i ≤ ub := by
          intro ub hub
          split at hub
          · next hp =>
            have hlo := plain_sound hp ρ hf; rw [ev_var] at hlo
            cases hb : boundOf facts (Lin.var i) with
            | some u' =>
              simp only [hb, Option.some.injEq] at hub; subst hub
              have hhi := boundOf_sound hb ρ hf; rw [ev_var] at hhi
              exact ⟨hlo, hhi⟩
            | none =>
              simp only [hb] at hub
              split at hub
              · next hw =>
                simp only [Option.some.injEq] at hub; subst hub
                have hw' := inWord32_sound hk hw; omega
              · cases hub
          · split at hub
            · next hw =>
              simp only [Option.some.injEq] at hub; subst hub
              have hw' := inWord32_sound hk hw; omega
            · cases hub
        generalize hub_e : (if plain facts (Lin.var i) = true then
            match boundOf facts (Lin.var i) with
            | some u => some u
            | none => if inWord32 i known = true then some (W32i - 1) else none
          else if inWord32 i known = true then some (W32i - 1) else none) = ubo at h
        cases ubo with
        | none => cases h
        | some ub =>
          cases hr : rowUpperAux facts known cs (i + 1) with
          | none => simp [hr] at h
          | some rest =>
            simp only [hr, Option.some.injEq] at h
            subst h
            obtain ⟨hlo, hhi⟩ := hbi ub hub_e
            have ih := rowUpperAux_sound hf hk cs (i + 1) hr
            have hfn : (fun k => ρ (i + (k + 1))) = (fun k => ρ (i + 1 + k)) := by funext k; congr 1; omega
            have h0 : 0 ≤ c * ρ i := Int.mul_nonneg (by omega) hlo
            have h1 : c * ρ i ≤ c * ub := Int.mul_le_mul_of_nonneg_left hhi (by omega)
            simp only [dot, Nat.add_zero, hfn]
            omega

theorem rowUpper_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : List Row} {known : List Known} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T)
    {r : Row} {u : Int} (h : rowUpper facts known r = some u) : 0 ≤ ev ρ r ∧ ev ρ r ≤ u := by
  unfold rowUpper at h
  split at h
  · cases h
  · next hneg =>
    cases ha : rowUpperAux facts known r.coeff 0 with
    | none => simp [ha] at h
    | some v =>
      simp only [ha, Option.map_some, Option.some.injEq] at h
      subst h
      have ih := rowUpperAux_sound hf hk r.coeff 0 ha
      have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
      rw [hfn] at ih
      simp only [ev]
      omega

theorem symSplit_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : List Row} {known : List Known} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T)
    {n : Nat} {x q r : Row} {m : Int} (hx : bounded n x) (pos : 0 < m)
    (h : symSplit facts known x m = some (q, r)) :
    ev ρ q = ev ρ x / m ∧ ev ρ r = ev ρ x % m ∧ bounded n q ∧ bounded n r := by
  unfold symSplit at h
  cases hu : rowUpper facts known (Lin.splitMod x m).2 with
  | none => simp [hu] at h
  | some u =>
    simp only [hu] at h
    split at h
    · next hlt =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hq, hr⟩ := h
      subst hq hr
      have hb := rowUpper_sound hf hk hu
      have hev := ev_splitMod ρ x m
      have hdiv : ev ρ x / m = ev ρ (Lin.splitMod x m).1 := by
        rw [hev, Int.mul_add_ediv_left _ _ (Int.ne_of_gt pos), Int.ediv_eq_zero_of_lt hb.1 (by omega), Int.add_zero]
      have hmod : ev ρ x % m = ev ρ (Lin.splitMod x m).2 := by
        rw [hev, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hb.1 (by omega)]
      refine ⟨hdiv.symm, hmod.symm, ?_, ?_⟩
      · exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
      · exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
    · cases h

private theorem dot_all_zero {ρ : Nat → Int} :
    ∀ (cs : List Int) (base : Nat), cs.all (· == 0) = true → Arithmetic.dot cs (fun t => ρ (base + t)) = 0
  | [], _, _ => rfl
  | c :: cs, base, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hshift : Arithmetic.dot cs (fun t => ρ (base + (t + 1))) =
        Arithmetic.dot cs (fun t => ρ (base + 1 + t)) := by
      apply congrArg (Arithmetic.dot cs); funext t; congr 1; omega
    simp only [Arithmetic.dot, h.1, Int.zero_mul, Int.zero_add, hshift]
    exact dot_all_zero cs (base + 1) h.2

private theorem dot_isSingleCoeff {ρ : Nat → Int} {target : Int} {i : Nat} :
    ∀ (cs : List Int) (base : Nat),
      isSingleCoeff target i cs base = true →
      Arithmetic.dot cs (fun t => ρ (base + t)) = target * ρ i
  | [], _, h => by simp [isSingleCoeff] at h
  | c :: cs, base, h => by
    unfold isSingleCoeff at h
    have hshift : Arithmetic.dot cs (fun t => ρ (base + (t + 1))) =
        Arithmetic.dot cs (fun t => ρ (base + 1 + t)) := by
      apply congrArg (Arithmetic.dot cs); funext t; congr 1; omega
    split at h
    next heq =>
      have hbi : base = i := beq_iff_eq.mp heq
      subst hbi
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [Arithmetic.dot, Nat.add_zero, h.1, hshift, dot_all_zero cs (base + 1) h.2, Int.add_zero]
    next _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [Arithmetic.dot, h.1, Int.zero_mul, Int.zero_add, hshift]
      exact dot_isSingleCoeff cs (base + 1) h.2

private theorem varUpper_foldl {ρ : Nat → Int} {i : Nat} :
    ∀ (facts : List Row) (acc : Option Int),
      (∀ f ∈ facts, f.holds ρ) →
      (∀ b, acc = some b → ρ i ≤ b) →
      ∀ u, facts.foldl (fun best f =>
        if isSingleCoeff (-1) i f.coeff 0 then
          match best with | none => some f.constant | some b => some (min b f.constant)
        else best) acc = some u → ρ i ≤ u
  | [], acc, _, hacc, u, h => hacc u h
  | f :: more, acc, hf, hacc, u, h => by
    simp only [List.foldl_cons] at h
    apply varUpper_foldl more _ (fun g mg => hf g (List.mem_cons_of_mem _ mg)) _ u h
    intro b hb
    split at hb
    next hcond =>
      have hd := dot_isSingleCoeff (ρ := ρ) f.coeff 0 hcond
      have hfn : (fun t => ρ (0 + t)) = ρ := by funext t; simp
      rw [hfn] at hd
      have hu := hf f (List.mem_cons_self ..)
      rw [holds_iff, ev, hd] at hu
      cases acc with
      | none =>
        simp only [Option.some.injEq] at hb; subst hb; omega
      | some prev =>
        simp only [Option.some.injEq] at hb; subst hb
        have hp := hacc prev rfl
        omega
    next => exact hacc b hb

private theorem varLower_foldl {ρ : Nat → Int} {i : Nat} :
    ∀ (facts : List Row) (acc : Option Int),
      (∀ f ∈ facts, f.holds ρ) →
      (∀ b, acc = some b → b ≤ ρ i) →
      ∀ l, facts.foldl (fun best f =>
        if isSingleCoeff (1 : Int) i f.coeff 0 then
          match best with | none => some (-f.constant) | some b => some (max b (-f.constant))
        else best) acc = some l → l ≤ ρ i
  | [], acc, _, hacc, l, h => hacc l h
  | f :: more, acc, hf, hacc, l, h => by
    simp only [List.foldl_cons] at h
    apply varLower_foldl more _ (fun g mg => hf g (List.mem_cons_of_mem _ mg)) _ l h
    intro b hb
    split at hb
    next hcond =>
      have hd := dot_isSingleCoeff (ρ := ρ) f.coeff 0 hcond
      have hfn : (fun t => ρ (0 + t)) = ρ := by funext t; simp
      rw [hfn] at hd
      have hl := hf f (List.mem_cons_self ..)
      rw [holds_iff, ev, hd] at hl
      cases acc with
      | none =>
        simp only [Option.some.injEq] at hb; subst hb; omega
      | some prev =>
        simp only [Option.some.injEq] at hb; subst hb
        have hp := hacc prev rfl
        omega
    next => exact hacc b hb

private theorem rowUpperBoundAux_sound {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ (cs : List Int) (i : Nat) {u : Int}, rowUpperBoundAux facts cs i = some u →
      Arithmetic.dot cs (fun k => ρ (i + k)) ≤ u
  | [], _, _, h => by simp only [rowUpperBoundAux, Option.some.injEq] at h; subst h; simp [Arithmetic.dot]
  | c :: cs, i, u, h => by
    simp only [rowUpperBoundAux] at h
    have shift_dot : Arithmetic.dot cs (fun k => ρ (i + (k + 1))) = Arithmetic.dot cs (fun k => ρ (i + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    split at h
    next hc0 =>
      have hc : c = 0 := by simpa using hc0
      subst hc
      have ih := rowUpperBoundAux_sound hf cs (i + 1) h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add, shift_dot]
      exact ih
    next hc0 =>
      split at h
      next hcpos =>
        cases hu : varUpper facts i with
        | none => simp [hu] at h
        | some ui =>
          cases hr : rowUpperBoundAux facts cs (i + 1) with
          | none => simp [hu, hr] at h
          | some rest =>
            simp only [hu, hr, Option.some.injEq] at h; subst h
            have hui := varUpper_foldl facts none hf (fun _ hc => by cases hc) ui hu
            have ih := rowUpperBoundAux_sound hf cs (i + 1) hr
            have hmul : c * ρ i ≤ c * ui := Int.mul_le_mul_of_nonneg_left hui (by omega)
            simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
            omega
      next hcnotpos =>
        cases hl : varLower facts i with
        | none => simp [hl] at h
        | some li =>
          cases hr : rowUpperBoundAux facts cs (i + 1) with
          | none => simp [hl, hr] at h
          | some rest =>
            simp only [hl, hr, Option.some.injEq] at h; subst h
            have hli := varLower_foldl facts none hf (fun _ hc => by cases hc) li hl
            have ih := rowUpperBoundAux_sound hf cs (i + 1) hr
            have hcneg : 0 ≤ -c := by omega
            have hmul' : (-c) * li ≤ (-c) * ρ i := Int.mul_le_mul_of_nonneg_left hli hcneg
            have hmul : c * ρ i ≤ c * li := by
              have h1 : (-c) * li = -(c * li) := Int.neg_mul c li
              have h2 : (-c) * ρ i = -(c * ρ i) := Int.neg_mul c (ρ i)
              omega
            simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
            omega

private theorem rowUpperBound_sound {facts : List Row} {r : Row} {u : Int} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : rowUpperBound facts r = some u) : ev ρ r ≤ u := by
  unfold rowUpperBound at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  have ih := rowUpperBoundAux_sound hf r.coeff 0 ha
  have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
  rw [hfn] at ih
  simp only [ev]
  omega

theorem rowBoundedBy_sound {facts : List Row} {r : Row} {hi : Int} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : rowBoundedBy facts r hi = true) : ev ρ r ≤ hi := by
  unfold rowBoundedBy at h
  simp only [Bool.or_eq_true] at h
  rcases h with hp | hub
  · have g := plain_sound hp ρ hf
    rw [ev_sub, ev_const] at g
    omega
  · cases hu : rowUpperBound facts r with
    | none => simp [hu] at hub
    | some u =>
      simp only [hu, Bool.and_eq_true, decide_eq_true_eq] at hub
      exact Int.le_trans (rowUpperBound_sound hf hu) hub.2

private theorem bitCeiling_sound {facts : List Row} {r : Row} {u : Int} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : bitCeiling facts r = some u) : ev ρ r ≤ u := by
  unfold bitCeiling at h
  split at h
  next c hc => injection h with e; rw [ev_isConst hc, e]; exact Int.le_refl _
  next =>
    split at h
    · rcases List.mem_append.mp (least_mem h) with hd | hi
      · exact boundOf_sound (Option.mem_toList.mp hd) ρ hf
      · exact rowUpperBound_sound hf (Option.mem_toList.mp hi)
    · exact boundOf_sound h ρ hf

private theorem commonWidth_sound {facts : List Row} {x y : Row} {k xa xb : Nat} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) (h : commonWidth facts x y = some k)
    (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y) : xa < 2 ^ k ∧ xb < 2 ^ k := by
  unfold commonWidth at h
  split at h
  next a b ha hb =>
    dsimp only at h
    split at h
    · injection h with e
      subst k
      have ax := bitCeiling_sound hf ha
      have by' := bitCeiling_sound hf hb
      have lt := Nat.lt_log2_self (n := (max a b).toNat)
      omega
    · cases h
  next => cases h

theorem symLow_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symLow s x m).2 st ∧ ev ρ' (symLow s x m).1 = ev ρ x % m ∧
      bounded (symLow s x m).2.nvars (symLow s x m).1 := by
  cases hk : (x.coeff.all fun c => c % m == 0) with
  | true =>
    simp only [symLow, hk, ↓reduceIte]
    exact ⟨ρ, Carried.here H wf, by rw [ev_const, ev_low_exact hk], bounded_const _ _⟩
  | false =>
    cases hw : (m == W32i && isWord32Row s x) with
    | true =>
      simp only [symLow, hk, hw, Bool.false_eq_true, ↓reduceIte]
      have hwb := Bool.and_eq_true_iff.mp hw
      have hm : m = W32i := beq_iff_eq.mp hwb.1
      have ⟨_, hlt⟩ := isWord32Row_sound H hwb.2
      exact ⟨ρ, Carried.here H wf, (Int.emod_eq_of_lt x0 (by omega)).symm, hx⟩
    | false =>
      cases hp : rowBoundedBy s.facts x (m - 1) with
      | true =>
        -- a number seen at once to be below the divisor is its own remainder
        simp only [symLow, hk, hw, hp, Bool.false_eq_true, ↓reduceIte]
        have g := rowBoundedBy_sound H.facts hp
        exact ⟨ρ, Carried.here H wf, (Int.emod_eq_of_lt x0 (by omega)).symm, hx⟩
      | false =>
        cases hs : symSplit s.facts s.known x m with
        | some qr =>
          obtain ⟨q, r⟩ := qr
          simp only [symLow, hk, hw, hp, hs, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, hr, _, br⟩ := symSplit_sound H.facts H.known hx pos hs
          exact ⟨ρ, Carried.here H wf, hr, br⟩
        | none =>
          simp only [symLow, hk, hw, hp, hs, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ρ', c, _, hr, _, br⟩ := symDivide_sound (ctx := ctx) (s0 := s0) H wf hx pos x0
          exact ⟨ρ', c, hr, br⟩

theorem symQuot_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {m : Int} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (pos : 0 < m) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symQuot s x m).2 st ∧ ev ρ' (symQuot s x m).1 = ev ρ x / m ∧
      bounded (symQuot s x m).2.nvars (symQuot s x m).1 := by
  cases hk : (x.coeff.all fun c => c % m == 0) with
  | true =>
    simp only [symQuot, hk, ↓reduceIte]
    refine ⟨ρ, Carried.here H wf, ev_quot_exact pos hk, ?_⟩
    exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
  | false =>
    cases hs : symSplit s.facts s.known x m with
    | some qr =>
      obtain ⟨q, r⟩ := qr
      simp only [symQuot, hk, hs, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hq, _, bq, _⟩ := symSplit_sound H.facts H.known hx pos hs
      exact ⟨ρ, Carried.here H wf, hq, bq⟩
    | none =>
      simp only [symQuot, hk, hs, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ρ', c, hq, _, bq, _⟩ := symDivide_sound (ctx := ctx) (s0 := s0) H wf hx pos x0
      exact ⟨ρ', c, hq, bq⟩

theorem knownOr_mem {x y : Row} : ∀ {l : List Known} {v : Nat}, knownOr x y l = some v → Known.or v x y ∈ l ∨ Known.or v y x ∈ l
  | [], _, h => by simp [knownOr] at h
  | k :: more, v, h => by
    cases k with
    | or v' x' y' =>
      simp only [knownOr] at h
      split at h
      next e =>
        injection h with h
        subst h
        rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · subst e1 e2; exact Or.inl (List.mem_cons_self ..)
        · subst e1 e2; exact Or.inr (List.mem_cons_self ..)
      next => exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | load _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | and _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | xor _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | mul64 _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | held _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | heldB _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | div _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | block _ _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | use _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | record _ _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | word32 _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | termVal _ _ => simp only [knownOr] at h; exact (knownOr_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- A bit set in both inputs appears once in each term on the left. -/
private theorem or_and_sum (a b : Nat) : (a ||| b) + (a &&& b) = a + b := by
  by_cases ha : a = 0
  · simp [ha]
  have ih := or_and_sum (a / 2) (b / 2)
  rw [← Nat.or_div_two, ← Nat.and_div_two] at ih
  have hor := Nat.or_mod_two_eq_one (a := a) (b := b)
  have hand := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)

private theorem bitWidthBound_wf {facts : List Row} {x y : Row} {v n : Nat} (hv : v < n) :
    ∀ f ∈ bitWidthBound facts x y v, bounded n f := by
  intro f m
  unfold bitWidthBound at m
  split at m
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m; subst m
    exact bounded_sub (bounded_const _ _) (bounded_var hv)
  · cases m

private theorem bitWidthBound_holds {facts : List Row} {x y : Row} {v : Nat} {ρ : Nat → Int}
    (hf : ∀ g ∈ facts, g.holds ρ) {xa xb z : Nat}
    (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y) (hv : ρ v = (z : Int))
    (hstep : ∀ k : Nat, xa < 2 ^ k → xb < 2 ^ k → z < 2 ^ k) :
    ∀ f ∈ bitWidthBound facts x y v, f.holds ρ := by
  intro f m
  unfold bitWidthBound at m
  split at m
  next k hfind =>
    obtain ⟨hxa, hxb⟩ := commonWidth_sound hf hfind hx hy
    have hpow : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by simp
    have hz : z < 2 ^ k := hstep k hxa hxb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at m; subst m
    rw [holds_iff, ev_sub, ev_const, ev_var, hv]; omega
  · cases m

theorem symOrKnown_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOrKnown s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have lt : xa ||| xb < M64 := by unfold M64 at *; exact Nat.or_lt_two_pow hx1 hy1
  unfold symOrKnown at h
  cases hk : knownOr x y s.known with
  | some v0 =>
    simp only [hk] at h
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    rcases knownOr_mem hk with m | m
    · obtain ⟨_, _, g⟩ := H.known _ m
      refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_var (wf.known _ m).1⟩
      rw [ev_var, g, ← hx2, ← hy2]; simp
    · obtain ⟨_, _, g⟩ := H.known _ m
      refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_var (wf.known _ m).1⟩
      rw [ev_var, g, ← hx2, ← hy2]; simp [Nat.or_comm]
  | none =>
    simp only [hk] at h
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    have new := extend_new ρ s.nvars ((xa ||| xb : Nat) : Int)
    have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have ag := extend_agree ρ s.nvars ((xa ||| xb : Nat) : Int)
    have ex : ev (extend ρ s.nvars ((xa ||| xb : Nat) : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
    have ey : ev (extend ρ s.nvars ((xa ||| xb : Nat) : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
    have bx := bounded_mono le hx3
    have by' := bounded_mono le hy3
    have l1 : xa ≤ xa ||| xb := Nat.left_le_or
    have l2 : xb ≤ xa ||| xb := Nat.right_le_or
    have sum := or_and_sum xa xb
    have lt2 : xa ||| xb < 2 ^ 64 := by have := lt; unfold M64 at this; exact this
    refine ⟨_, Carried.fresh H wf ((xa ||| xb : Nat) : Int) _ (.or s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx, by'⟩ ?_ ?_, lt, lt, by rw [ev_var, new], bv⟩
    · intro f m
      rcases List.mem_append.mp m with m | m
      · rcases List.mem_append.mp m with m | m
        · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl
          · exact bv
          · exact bounded_sub (bounded_const _ _) bv
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl | rfl
          · exact bounded_sub bv bx
          · exact bounded_sub bv by'
          · exact bounded_sub (bounded_add bx by') bv
      · exact bitWidthBound_wf (Nat.lt_succ_self _) f m
    · intro f m
      rcases List.mem_append.mp m with m | m
      · rcases List.mem_append.mp m with m | m
        · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl
          · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
          · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
          rcases m with rfl | rfl | rfl
          · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
          · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
          · rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey]; omega
      · exact bitWidthBound_holds
          (fun g mg => by rw [holds_iff, ← ev_agree (wf.facts g mg) ag, ← holds_iff]; exact H.facts g mg)
          ex.symm ey.symm new (fun _ ha hb => Nat.or_lt_two_pow ha hb) f m
    · refine ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, ?_⟩
      rw [new, ex, ey]; simp

/-- The bits of a number below 2^j and of any number, put together: the second number's bits from bit j on,
and what the first number's bits and the second's lower bits make. -/
theorem or_small {x k j : Nat} (hx : x < 2 ^ j) : x ||| k = 2 ^ j * (k / 2 ^ j) + (x ||| k % 2 ^ j) := by
  have h := (Nat.div_add_mod (x ||| k) (2 ^ j)).symm
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.zero_or] at h
  exact h

/-- What `smallBits` finds: the number lies from 0 to below 2^j, and j is at most 32. -/
theorem smallBits_sound {facts : List Row} {x : Row} {j : Nat} (h : smallBits facts x = some j) (ρ : Nat → Int)
    (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ ev ρ x ∧ ev ρ x < (2 : Int) ^ j ∧ j ≤ 32 := by
  unfold smallBits at h
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true] at hp
  have g1 := plain_sound hp.1 ρ hf
  have g2 := plain_sound hp.2 ρ hf
  simp only [ev_sub, ev_const] at g2
  refine ⟨g1, by omega, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> decide

/-- The remainder by 2^j of a number that is no less than zero, as a number of the machine. -/
theorem emod_two_pow_toNat {k : Int} (k0 : 0 ≤ k) (j : Nat) : k % (2 : Int) ^ j = ((k.toNat % 2 ^ j : Nat) : Int) := by
  rw [Int.natCast_emod, Int.toNat_of_nonneg k0]; simp

/-- What `orParts` finds: the second number is that number of the table, which is 2^j or more; the first lies
from 0 to below 2^j; and j is at most 32. -/
theorem orParts_sound {facts : List Row} {x y : Row} {k : Int} {j : Nat} (h : orParts facts x y = some (k, j)) (ρ : Nat → Int)
    (hf : ∀ f ∈ facts, f.holds ρ) : ev ρ y = k ∧ 0 ≤ ev ρ x ∧ ev ρ x < (2 : Int) ^ j ∧ j ≤ 32 := by
  unfold orParts at h
  cases hc : constOf facts y with
  | none => simp [hc] at h
  | some k' =>
    cases hj : smallBits facts x with
    | none => simp [hc, hj] at h
    | some j' =>
      simp only [hc, hj] at h
      split at h
      next =>
        injection h with h
        injection h with h1 h2
        subst h1 h2
        exact ⟨constOf_sound hc ρ hf, smallBits_sound hj ρ hf⟩
      next => cases h

/-- The bits of a small number and of a number of the table that is 2^j or more, put together: what
`symOrSmall` gives is that number. -/
theorem symOrSmall_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x : Row} {k : Int} {j : Nat} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOrSmall s x k j items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hk : (xb : Int) = k) (hb : xb < M64)
    (small : xa < 2 ^ j) (j32 : j ≤ 32) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  have lt : xa ||| xb < M64 := by unfold M64 at *; exact Nat.or_lt_two_pow hx.1 hb
  have split := or_small (k := xb) small
  have k0 : 0 ≤ k := by rw [← hk]; exact Int.natCast_nonneg _
  have kn : k.toNat = xb := by rw [← hk]; exact Int.toNat_natCast xb
  have kmod : k % (2 : Int) ^ j = ((xb % 2 ^ j : Nat) : Int) := by rw [emod_two_pow_toNat k0, kn]
  have whole := Nat.div_add_mod xb (2 ^ j)
  unfold symOrSmall at h
  split at h
  next h0 =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    have m0 : xb % 2 ^ j = 0 := by rw [kmod] at h0; exact Int.natCast_eq_zero.mp h0
    have e : xa ||| xb = xa + xb := by rw [split, m0, Nat.or_zero]; omega
    refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_add hx.2.2 (bounded_const _ _)⟩
    rw [ev_add, ev_const, ← hx.2.1, ← hk, e]; omega
  next h0 =>
    obtain ⟨⟨u, s1⟩, r1, hor, h⟩ := V.bind_ok h
    have plt : 2 ^ j ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) j32
    have k0lt : xb % 2 ^ j < M64 := by
      have := Nat.mod_lt xb (Nat.two_pow_pos j)
      unfold M64; omega
    have hy0 : EV.sem ρ s.nvars (xb % 2 ^ j) (.lin (Lin.const (k % 2 ^ j))) := ⟨k0lt, by rw [ev_const, kmod], bounded_const _ _⟩
    obtain ⟨ρ', c, _, sem⟩ := symOrKnown_sound hor H wf xa (xb % 2 ^ j) hx hy0
    cases u with
    | lin ur =>
      simp only at h
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      refine ⟨ρ', c, lt, lt, ?_, bounded_add sem.2.2 (bounded_const _ _)⟩
      rw [ev_add, ev_const, ← sem.2.1, split, kmod, ← hk]; omega
    | equal _ _ => exact (refuse_ok h).elim
    | below _ _ => exact (refuse_ok h).elim

/-- If `disjointOr facts known x y = some j`, then `y < 2^j` and `x` is a multiple of `2^j`, so `xa ||| xb = xa + xb`. -/
theorem disjointOr_sound {ctx : Ctx} {s0 : State} {T : List Node} {facts : List Row} {known : List Known} {x y : Row} {j : Nat} {ρ : Nat → Int}
    (h : disjointOr facts known x y = some j) (hf : ∀ f ∈ facts, f.holds ρ) (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T)
    (xa xb : Nat) (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y) :
    xa ||| xb = xa + xb := by
  unfold disjointOr at h
  cases hu : rowUpper facts known y with
  | none => simp [hu] at h
  | some u =>
    simp only [hu] at h
    split at h
    · cases h
    · obtain ⟨_, k, _, _, hk2, _⟩ := List.findSome?_eq_some_iff.mp h
      split at hk2
      next hcond =>
        injection hk2 with hj; subst hj
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨⟨hult, hc0⟩, hall⟩ := hcond
        have hb := rowUpper_sound hf hk hu
        have hblt : xb < 2 ^ (k + 1) := Int.ofNat_lt.mp (by rw [hy]; exact Int.lt_of_le_of_lt hb.2 hult)
        have hamod_int : ev ρ x % ((2 : Int) ^ (k + 1)) = 0 := by rw [ev_low_exact hall, hc0]
        have hamod : xa % 2 ^ (k + 1) = 0 := by
          have hmod := emod_two_pow_toNat (k := (xa : Int)) (j := k + 1) (Int.natCast_nonneg xa)
          rw [Int.toNat_natCast, hx, hamod_int] at hmod
          exact Int.ofNat_eq_zero.mp hmod.symm
        have hsplit := or_small (k := xa) hblt
        have hwhole := Nat.div_add_mod xa (2 ^ (k + 1))
        rw [Nat.or_comm, hsplit, hamod, Nat.or_zero]; omega
      next => cases hk2

/-- Two numbers' bits put together, one of the two being the number zero or neither. -/
private theorem orValue_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : orValue s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  unfold orValue at h
  split at h
  next hy0 =>
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    have e := ev_isConst (ρ := ρ) hy0
    have xb0 : xb = 0 := by have := hy.2.1; omega
    subst xb0
    rw [Nat.or_zero]
    exact ⟨ρ, Carried.here H wf, hx.1, hx⟩
  next =>
    split at h
    next hx0 =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      have e := ev_isConst (ρ := ρ) hx0
      have xa0 : xa = 0 := by have := hx.2.1; omega
      subst xa0
      rw [Nat.zero_or]
      exact ⟨ρ, Carried.here H wf, hy.1, hy⟩
    next =>
      split at h
      next hdisj =>
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have lt : xa ||| xb < M64 := by unfold M64 at *; exact Nat.or_lt_two_pow hx.1 hy.1
        have heq : xa ||| xb = xa + xb := by
          simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hdisj
          rcases hdisj with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact disjointOr_sound hj H.facts H.known xa xb hx.2.1 hy.2.1
          · rw [Nat.or_comm, Nat.add_comm]; exact disjointOr_sound hj H.facts H.known xb xa hy.2.1 hx.2.1
        refine ⟨ρ, Carried.here H wf, lt, lt, ?_, bounded_add hx.2.2 hy.2.2⟩
        rw [heq, Int.natCast_add, ev_add, hx.2.1, hy.2.1]
      next =>
        cases hp : orParts s.facts x y with
        | some kj =>
          obtain ⟨k, j⟩ := kj
          simp only [hp] at h
          obtain ⟨ek, x0, xlt, j32⟩ := orParts_sound hp ρ H.facts
          have small : xa < 2 ^ j := Int.ofNat_lt.mp (by rw [hx.2.1]; simpa using xlt)
          exact symOrSmall_sound h H wf xa xb hx (by rw [hy.2.1, ek]) hy.1 small j32
        | none =>
          simp only [hp] at h
          cases hq : orParts s.facts y x with
          | some kj =>
            obtain ⟨k, j⟩ := kj
            simp only [hq] at h
            obtain ⟨ek, y0, ylt, j32⟩ := orParts_sound hq ρ H.facts
            have small : xb < 2 ^ j := Int.ofNat_lt.mp (by rw [hy.2.1]; simpa using ylt)
            rw [Nat.or_comm]
            exact symOrSmall_sound h H wf xb xa hy (by rw [hx.2.1, ek]) hx.1 small j32
          | none =>
            simp only [hq] at h
            exact symOrKnown_sound h H wf xa xb hx hy

/-- The 64-bit mask ending in six zero bits rounds an address down to a multiple of 64. -/
theorem align64_mask {x : Nat} (hx : x < M64) : x &&& (M64 - 64) = 64 * (x / 64) := by
  have div : (x &&& (M64 - 64)) / 64 = x / 64 := by
    change (x &&& (M64 - 64)) / 2 ^ 6 = _
    rw [Nat.and_div_two_pow, show (M64 - 64) / (2 ^ 6) = 2 ^ 58 - 1 by decide]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by unfold M64 at hx; omega)
  have rem : (x &&& (M64 - 64)) % 64 = 0 := by
    change (x &&& (M64 - 64)) % (2 ^ 6) = 0
    rw [Nat.and_mod_two_pow, show (M64 - 64) % (2 ^ 6) = 0 by decide, Nat.and_zero]
  omega

theorem maskSpan_spec {m : Int} {k w : Nat} (h : maskSpan m = some (k, w)) :
    k < 64 ∧ 1 ≤ w ∧ k + w ≤ 64 ∧ m = (((2 ^ w - 1) * 2 ^ k : Nat) : Int) := by
  unfold maskSpan at h
  split at h
  · dsimp only at h
    split at h
    · next range =>
      cases h
      exact ⟨by omega,range.1,range.2.1,range.2.2⟩
    · contradiction
  · contradiction

theorem and_maskSpan (xa k w : Nat) :
    xa &&& ((2 ^ w - 1) * 2 ^ k) = ((xa / 2 ^ k) % 2 ^ w) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hki : k ≤ i
  · simp only [decide_eq_true hki, Bool.true_and, Nat.testBit_two_pow_sub_one,
               Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    rw [Nat.sub_add_cancel hki, Bool.and_comm]
  · simp [hki]

private theorem dot_emod_zero {al : Nat} {ρ : Nat → Int} :
    ∀ (cs : List Int) (base : Nat),
      (∀ i, i < cs.length → cs.getD i 0 % (al : Int) = 0 ∨ ρ (base + i) % (al : Int) = 0) →
      Arithmetic.dot cs (fun k => ρ (base + k)) % (al : Int) = 0
  | [], _, _ => by simp [Arithmetic.dot]
  | c :: cs, base, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at h0
    have hrest : ∀ i, i < cs.length → cs.getD i 0 % (al : Int) = 0 ∨ ρ (base + 1 + i) % (al : Int) = 0 := by
      intro i hi
      have h' := h (i + 1) (Nat.succ_lt_succ hi)
      have heq : base + (i + 1) = base + 1 + i := by omega
      rw [heq] at h'
      simpa [List.getD] using h'
    have ih := dot_emod_zero cs (base + 1) hrest
    have hshift : Arithmetic.dot cs (fun k => ρ (base + (k + 1))) = Arithmetic.dot cs (fun k => ρ (base + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    simp only [Arithmetic.dot, Nat.add_zero, hshift]
    have hterm : (c * ρ base) % (al : Int) = 0 := by
      rcases h0 with hc | hr
      · rw [Int.mul_emod, hc, Int.zero_mul, Int.zero_emod]
      · rw [Int.mul_emod, hr, Int.mul_zero, Int.zero_emod]
    rw [Int.add_emod, hterm, ih, Int.add_zero, Int.zero_emod]

theorem isAligned_sound_of {c : Contract} {ρ : Nat → Int} {addr : Row} {al : Nat}
    (halign : ∀ x a0, (x, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x = some r → ρ r % (a0 : Int) = 0)
    (hsp : ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : isAligned c addr al = true) :
    0 < al ∧ ev ρ addr % (al : Int) = 0 := by
  unfold isAligned at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hpos, hc0⟩, hall⟩ := h
  refine ⟨hpos, ?_⟩
  have hdot := dot_emod_zero (al := al) (ρ := ρ) addr.coeff 0 fun i hi => by
    have hi' := hall i hi
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    rcases hi' with (hc | ⟨⟨x, a0⟩, hmem, ⟨ha0, hdvd⟩, hreg⟩) | ⟨hrsp, hsp_dvd⟩
    · exact Or.inl hc
    · right
      have hρ := halign x a0 hmem ha0 i hreg
      have hm : (a0 : Int) % (al : Int) = 0 := by exact_mod_cast hdvd
      have hd : (al : Int) ∣ (a0 : Int) := Int.dvd_of_emod_eq_zero hm
      have hd2 : (a0 : Int) ∣ ρ i := Int.dvd_of_emod_eq_zero hρ
      simpa using Int.emod_eq_zero_of_dvd (Int.dvd_trans hd hd2)
    · right
      subst hrsp
      have hm : ((if c.arm64 then 16 else 8 : Nat) : Int) % (al : Int) = 0 := by exact_mod_cast hsp_dvd
      have hd : (al : Int) ∣ ((if c.arm64 then 16 else 8 : Nat) : Int) := Int.dvd_of_emod_eq_zero hm
      have hd2 : ((if c.arm64 then 16 else 8 : Nat) : Int) ∣ ρ RSP := Int.dvd_of_emod_eq_zero hsp
      simpa using Int.emod_eq_zero_of_dvd (Int.dvd_trans hd hd2)
  have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
  rw [hfn] at hdot
  show (Arithmetic.dot addr.coeff ρ + addr.constant) % (al : Int) = 0
  rw [Int.add_emod, hdot, hc0, Int.add_zero, Int.zero_emod]

theorem isAligned_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {addr : Row} {al : Nat} (h : isAligned ctx.contract addr al = true) :
    0 < al ∧ ev ρ addr % (al : Int) = 0 :=
  isAligned_sound_of
    (fun x a0 hm ha0 r hr => by
      have hrlt : r < ctx.nreg := argRegs_lt (regOfIn_mem x ctx.contract.args ctx.contract.argRegs r hr)
      rw [H.entry r hrlt]
      exact_mod_cast E.align hm ha0 hr)
    (by
      rw [H.entry RSP ctx.rsp_lt]
      exact_mod_cast E.alignedSp)
    h

theorem extractField_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Int} {v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : extractField oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hxb : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) (.lin v) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hx1' : xa < M64 := hx1
  unfold extractField at h
  split at h
  next hm0 =>
    simp only [beq_iff_eq] at hm0
    have hxb0 : xb = 0 := by omega
    subst hxb0
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
    simp [ev_const]
  next =>
    cases hms : maskSpan m with
    | none => simp only [hms] at h; exact (refuse_ok h).elim
    | some kw =>
      rcases kw with ⟨k, w⟩
      obtain ⟨hk64, hw1, hkw64, hmeq⟩ := maskSpan_spec hms
      have hxb_eq : xb = (2 ^ w - 1) * 2 ^ k := by omega
      subst hxb_eq
      have hand := and_maskSpan xa k w
      have hlt : ((xa / 2 ^ k) % 2 ^ w) * 2 ^ k < M64 := by
        have h1 : (xa / 2 ^ k) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
        have h2 : ((xa / 2 ^ k) % 2 ^ w) * 2 ^ k < 2 ^ w * 2 ^ k :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
        have h3 : 2 ^ w * 2 ^ k ≤ M64 := by
          rw [← Nat.pow_add]; unfold M64; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      cases k with
      | zero =>
        simp only [hms] at h
        split at h
        next hal =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have ⟨c, hoc, hal'⟩ : ∃ c, oc = some c ∧ isAligned c x (2 ^ w) = true := by
            cases oc with
            | none => simp at hal
            | some c => exact ⟨c, rfl, by simpa using hal⟩
          have ⟨_, hmod0⟩ := isAligned_sound_of (halign c hoc) (harm c hoc) hal'
          rw [← hx2] at hmod0
          have hna : xa % 2 ^ w = 0 := by exact_mod_cast hmod0
          refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
          rw [hand, Nat.pow_zero, Nat.div_one, Nat.mul_one, hna, Nat.zero_mod, ev_const]; rfl
        next =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have posw : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
          obtain ⟨ρ', cr, hr, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ w) H wf hx3 posw (by rw [← hx2]; omega)
          have castw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
          refine ⟨ρ', cr, Nat.mod_lt _ (by decide), ?_, br⟩
          rw [hand, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt (by simpa using hlt),
              hr, ← hx2, Int.natCast_emod, castw]
      | succ k' =>
        simp only [hms] at h
        split at h
        next h64 =>
          simp only [beq_iff_eq] at h64
          split at h
          next hal =>
            have := V.pure_ok h
            injection this with hp _
            injection hp with h1 h2
            subst v s'
            have ⟨c, hoc, hal'⟩ : ∃ c, oc = some c ∧ isAligned c x (2 ^ (k' + 1)) = true := by
              cases oc with
              | none => simp at hal
              | some c => exact ⟨c, rfl, by simpa using hal⟩
            have ⟨_, hmod0⟩ := isAligned_sound_of (halign c hoc) (harm c hoc) hal'
            rw [← hx2] at hmod0
            have hna : xa % 2 ^ (k' + 1) = 0 := by exact_mod_cast hmod0
            have hdiv_lt : xa / 2 ^ (k' + 1) < 2 ^ w := by
              have hm64 : M64 = 2 ^ w * 2 ^ (k' + 1) := by
                rw [← Nat.pow_add, show w + (k' + 1) = 64 by omega]; rfl
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hm64]
              exact hx1'
            have heq_xa : (xa / 2 ^ (k' + 1)) * 2 ^ (k' + 1) = xa := by
              have := Nat.div_add_mod xa (2 ^ (k' + 1)); rw [hna, Nat.add_zero, Nat.mul_comm] at this; exact this
            refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, hx3⟩
            rw [hand, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdiv_lt, heq_xa, hx2]
          next =>
            have := V.pure_ok h
            injection this with hp _
            injection hp with h1 h2
            subst h1 h2
            have posk : (0 : Int) < (2 : Int) ^ (k' + 1) := Int.pow_pos (by decide)
            obtain ⟨ρ', cr, hq, bq⟩ := symQuot_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ (k' + 1)) H wf hx3 posk (by rw [← hx2]; omega)
            have castk : ((2 ^ (k' + 1) : Nat) : Int) = (2 : Int) ^ (k' + 1) := by simp
            have hdiv_lt : xa / 2 ^ (k' + 1) < 2 ^ w := by
              have hm64 : M64 = 2 ^ w * 2 ^ (k' + 1) := by
                rw [← Nat.pow_add, show w + (k' + 1) = 64 by omega]; rfl
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hm64]
              exact hx1'
            refine ⟨ρ', cr, Nat.mod_lt _ (by decide), ?_, bounded_scale _ bq⟩
            rw [hand, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hdiv_lt, ev_scale, hq, ← hx2,
                Int.natCast_mul, Int.natCast_ediv, castk, Int.mul_comm]
        next =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have posk : (0 : Int) < (2 : Int) ^ (k' + 1) := Int.pow_pos (by decide)
          have posw : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
          obtain ⟨ρ1, c1, hq1, bq1⟩ := symQuot_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ (k' + 1)) H wf hx3 posk (by rw [← hx2]; omega)
          have hq1_nn : 0 ≤ ev ρ1 (symQuot s x ((2 : Int) ^ (k' + 1))).1 := by
            rw [hq1, ← hx2]; exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.le_of_lt posk)
          obtain ⟨ρ2, c2, hr2, br2⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (2 : Int) ^ w) c1.holds c1.wf bq1 posw hq1_nn
          have castk : ((2 ^ (k' + 1) : Nat) : Int) = (2 : Int) ^ (k' + 1) := by simp
          have castw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
          refine ⟨ρ2, c1.then c2, Nat.mod_lt _ (by decide), ?_, bounded_scale _ br2⟩
          rw [hand, Nat.mod_eq_of_lt hlt, ev_scale, hr2, hq1, ← hx2,
              Int.natCast_mul, Int.natCast_emod, Int.natCast_ediv, castk, castw, Int.mul_comm]

/-- Splitting the mask at any bit splits the answer into two disjoint
parts. This identity needs no assumption about the choice of the cut. -/
private theorem and_parts (a m n : Nat) :
    a &&& m = (a &&& (m % 2^n)) + (a &&& (m - m % 2^n)) := by
  have low : a &&& (m % 2^n) = (a &&& m) % 2^n := by
    have below := Nat.and_lt_two_pow a (Nat.mod_lt m (Nat.two_pow_pos n))
    rw [← Nat.mod_eq_of_lt below, Nat.and_mod_two_pow, Nat.mod_mod, Nat.and_mod_two_pow]
  have rest : m - m % 2^n = 2^n * (m / 2^n) := by have := Nat.mod_add_div m (2^n); omega
  have high := Nat.mod_add_div (a &&& (2^n * (m / 2^n))) (2^n)
  rw [Nat.and_mod_two_pow, Nat.mul_mod_right, Nat.and_zero, Nat.zero_add,
      Nat.and_div_two_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)] at high
  rw [low, rest, ← high, ← Nat.and_div_two_pow, Nat.mod_add_div]

theorem Holds.more {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (rows : List Row) (hr : ∀ r ∈ rows, r.holds ρ) : Holds ctx s0 ρ { s with facts := rows ++ s.facts } st :=
  ⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns,
   fun f m => (List.mem_append.mp m).elim (hr f) (H.facts f), H.bytes, H.spec, H.mem, H.wrote, H.words, H.known, H.range, H.vecIntact, H.muts, H.mutBytes⟩

theorem WF.more {ctx : Ctx} {s : Sym} (wf : WF ctx s) (rows : List Row) (hb : ∀ r ∈ rows, bounded s.nvars r) : WF ctx { s with facts := rows ++ s.facts } :=
  ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, fun f m => (List.mem_append.mp m).elim (hb f) (wf.facts f), wf.bytes, wf.spec, wf.wrote, wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known, wf.range, wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩

private theorem maskDividend_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {x a : Row} {d limit : Int} (h : maskDividend s x limit = (a,d))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (b : bounded s.nvars x) :
    0 < d ∧ bounded s.nvars a ∧ ev ρ x % limit = ev ρ a / d % limit := by
  unfold maskDividend at h
  generalize hf : List.findSome? _ _ = hit at h
  cases hit with
  | none =>
    change (x, (1 : Int)) = (a,d) at h
    cases h
    exact ⟨by decide, b, by rw [Int.ediv_one]⟩
  | some pair =>
    change pair = (a,d) at h
    subst pair
    obtain ⟨l, k, r, lk, pick, _⟩ := List.findSome?_eq_some_iff.mp hf
    have mem : k ∈ s.known := by rw [lk]; simp
    cases k with
    | div u m q =>
      dsimp only at pick
      split at pick
      next hm =>
        injection pick with eq
        cases eq
        exact ⟨hm.1, (wf.known _ mem).1, by rw [hm.2, ev_var, (H.known _ mem hm.1).1]⟩
      next =>
        split at pick
        next hm =>
          injection pick with eq
          cases eq
          refine ⟨by decide, bounded_scale _ (wf.known _ mem).1, ?_⟩
          rw [congrArg (ev ρ) hm.2.2.1, ev_scale, ev_var, (H.known _ mem hm.1).2, ev_scale, Int.ediv_one,
              Int.emod_def (ev ρ u) m, Int.mul_sub, ← Int.mul_assoc, Int.sub_emod,
              Int.emod_eq_zero_of_dvd (Int.dvd_mul_of_dvd_left hm.2.2.2), Int.sub_zero, Int.emod_emod]
        next => cases pick
    | _ => cases pick

private theorem lowCeiling_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {x : Row} (hx : 0 ≤ ev ρ x) (bx : bounded s.nvars x)
    {m : Int} (pos : 0 < m) :
    ev ρ x % m ≤ ev ρ (lowCeiling s x m) ∧ bounded s.nvars (lowCeiling s x m) := by
  have rem {z : Int} (hz : 0 ≤ z) : z % m ≤ z := by
    rw [Int.emod_def]
    exact Int.sub_le_self _ (Int.mul_nonneg (Int.le_of_lt pos) (Int.ediv_nonneg hz (Int.le_of_lt pos)))
  unfold lowCeiling
  rcases h : maskDividend s x m with ⟨a,d⟩
  obtain ⟨hd, ba, eq⟩ := maskDividend_sound h H wf bx
  dsimp only
  split
  next good =>
    obtain ⟨_, bound⟩ := Option.isSome_iff_exists.mp good
    have nn := (rowUpper_sound H.facts H.known bound).1
    refine ⟨?_, Nat.le_trans (strip_length _) (by rw [List.length_map]; exact ba)⟩
    rw [eq, ev_splitMod ρ a (d*m), Int.mul_assoc, Int.mul_add_ediv_left _ _ (Int.ne_of_gt hd),
        Int.mul_add_emod_self_left]
    exact Int.le_trans (rem (Int.ediv_nonneg nn (Int.le_of_lt hd))) (Int.ediv_le_self d nn)
  next => exact ⟨rem hx, bx⟩

private theorem unionFacts_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    {x v : Row} {u m : Nat} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx : EV.sem ρ s.nvars u (.lin x)) (hv : EV.sem ρ s.nvars ((u &&& m) % M64) (.lin v))
    (f : Row) (hf : f ∈ unionFacts s x v m) : f.holds ρ ∧ bounded s.nvars f := by
  unfold unionFacts at hf
  split at hf
  · cases hf
  generalize hp : List.findSome? _ _ = pair at hf
  rcases pair with _ | ⟨a,b⟩
  · cases hf
  have src : ∃ q, Known.or q a b ∈ s.known ∧ x = Lin.var q := by
    obtain ⟨l, k, r, lk, pick, _⟩ := List.findSome?_eq_some_iff.mp hp
    have mem : k ∈ s.known := by rw [lk]; simp
    cases k with
    | or q y z =>
      dsimp only at pick
      split at pick
      next h => injection pick with eq; cases eq; exact ⟨q, mem, h⟩
      next => cases pick
    | _ => cases pick
  obtain ⟨q, mem, rfl⟩ := src
  obtain ⟨ha,hb,hq⟩ := H.known _ mem
  obtain ⟨_,ba,bb⟩ := wf.known _ mem
  have eu := hx.2.1
  rw [ev_var, hq] at eu
  let k := m.log2 + 1
  have lim : m < 2^k := Nat.lt_log2_self
  have cut : (u &&& m) % M64 ≤ (ev ρ a).toNat % 2^k + (ev ρ b).toNat % 2^k := by
    refine Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (m := u % 2^k) ?_ ?_)
    · rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow u lim), Nat.and_mod_two_pow]
      exact Nat.and_le_left
    · rw [Int.ofNat_inj.mp eu, Nat.or_mod_two_pow]
      have := or_and_sum ((ev ρ a).toNat % 2^k) ((ev ρ b).toNat % 2^k)
      omega
  have le := Int.ofNat_le.mpr cut
  rw [hv.2.1, Int.natCast_add, Int.natCast_emod, Int.natCast_emod,
      Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at le
  have pos : 0 < (2 : Int)^k := Int.pow_pos (by decide)
  obtain ⟨la,ra⟩ := lowCeiling_sound H wf ha ba pos
  obtain ⟨lb,rb⟩ := lowCeiling_sound H wf hb bb pos
  simp only [Int.toNat_natCast, List.mem_singleton] at hf
  subst f
  refine ⟨?_,bounded_sub (bounded_add ra rb) hv.2.2⟩
  rw [holds_iff, ev_sub, ev_add]
  have pow : ((2^k : Nat) : Int) = (2 : Int)^k := by simp
  rw [pow] at le
  exact Int.sub_nonneg.mpr (Int.le_trans le (Int.add_le_add la lb))

theorem symAndField_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Int} {v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndField oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hxb : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) (.lin v) := by
  unfold symAndField at h
  obtain ⟨⟨r,t⟩, _, field, done⟩ := V.bind_ok h
  have hp := V.pure_ok done
  injection hp with eq _; injection eq with rv es; subst rv es
  obtain ⟨σ,c,hv⟩ := extractField_sound halign harm field H wf xa xb hx hxb
  subst m
  have facts := unionFacts_sound c.holds c.wf (EV.sem_agree hx c.agree c.mono) hv
  refine ⟨σ,⟨c.agree,c.mono,c.holds.more _ ?_,c.wf.more _ ?_⟩,hv⟩
  · exact fun f mem => (facts f mem).1
  · exact fun f mem => (facts f mem).2

theorem symAndFields_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Nat} {v : Row}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndFields oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& m) % M64) (.lin v) := by
  rw [symAndFields] at h
  dsimp only at h
  split at h
  · have lt := Nat.mod_lt m (Nat.two_pow_pos (maskEnd m))
    have enough : 1 < 2^maskEnd m := by omega
    cases cut : symSplit s.facts s.known x ((2^maskEnd m : Nat) : Int) with
    | some pair =>
      obtain ⟨q,r⟩ := pair
      simp only [cut] at h
      obtain ⟨eq,er,bq,br⟩ := symSplit_sound H.facts H.known hx.2.2 (by omega) cut
      have qr : EV.sem ρ s.nvars (xa / 2^maskEnd m) (.lin q) :=
        ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx.1, by rw [eq, ← hx.2.1, Int.natCast_ediv],bq⟩
      have rr : EV.sem ρ s.nvars (xa % 2^maskEnd m) (.lin r) :=
        ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx.1, by rw [er, ← hx.2.1, Int.natCast_emod],br⟩
      obtain ⟨⟨a,t⟩, _, lo, more⟩ := V.bind_ok h
      obtain ⟨⟨b,u⟩, _, hi, done⟩ := V.bind_ok more
      have hp := V.pure_ok done
      injection hp with hp _; injection hp with evv es; subst evv es
      obtain ⟨ρ1,c1,first⟩ := symAndField_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        lo H wf _ _ rr rfl
      obtain ⟨ρ2,c2,other⟩ := symAndFields_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        hi c1.holds c1.wf _ (EV.sem_agree qr c1.agree c1.mono)
      have same := EV.sem_agree first c2.agree c2.mono
      have fits : (xa &&& m) < M64 := Nat.lt_of_le_of_lt Nat.and_le_left hx.1
      refine ⟨ρ2,c1.then c2,Nat.mod_lt _ (by decide),?_,bounded_add same.2.2 (bounded_scale _ other.2.2)⟩
      rw [ev_add, ev_scale, ← same.2.1, ← other.2.1, ← Nat.and_mod_two_pow, ← Nat.and_div_two_pow,
          Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) fits),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits),
          ← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div]
    | none =>
      simp only [cut] at h
      obtain ⟨⟨a,t⟩, _, lo, more⟩ := V.bind_ok h
      obtain ⟨⟨b,u⟩, _, hi, done⟩ := V.bind_ok more
      have hp := V.pure_ok done
      injection hp with hp _; injection hp with er es; subst er es
      obtain ⟨ρ1,c1,first⟩ := symAndField_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        lo H wf xa _ hx rfl
      obtain ⟨ρ2,c2,other⟩ := symAndFields_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
        hi c1.holds c1.wf xa (EV.sem_agree hx c1.agree c1.mono)
      have same := EV.sem_agree first c2.agree c2.mono
      have fits (v : Nat) : (xa &&& v) % M64 = xa &&& v :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx.1)
      refine ⟨ρ2,c1.then c2,Nat.mod_lt _ (by decide),?_,bounded_add same.2.2 other.2.2⟩
      rw [ev_add, ← same.2.1, ← other.2.1, fits, fits, fits, and_parts xa m (maskEnd m), Int.natCast_add]
  · exact symAndField_sound halign harm h H wf xa m hx rfl
termination_by m
decreasing_by all_goals first | omega | exact Nat.div_lt_self (by omega) (by omega)

private theorem maskOverlap_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {r x : Row} {w m : Int}
    {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : maskOverlap w s r x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (a b z : Nat) (hx : EV.sem ρ s.nvars a (.lin x)) (hb : b < M64) (hm : (b : Int) = m)
    (hr : EV.sem ρ s.nvars z (.lin r)) (sum : (z : Int) + w * ↑(a &&& b) = ↑a + ↑b) :
    ∃ σ, Carried ctx s0 ρ s σ s' st ∧ EV.sem σ s'.nvars z v := by
  unfold maskOverlap at h
  rw [← hm, Int.toNat_natCast, Nat.mod_eq_of_lt hb] at h
  obtain ⟨⟨both,t⟩, _, fields, done⟩ := V.bind_ok h
  have hp := V.pure_ok done
  injection hp with hp _; injection hp with evv es; subst evv es
  obtain ⟨σ,c,over⟩ := symAndFields_sound (fun _ eq => by cases eq) (fun _ eq => by cases eq)
    fields H wf _ hx
  have left := EV.sem_agree hr c.agree c.mono
  have right := EV.sem_agree hx c.agree c.mono
  let d := Lin.sub (Lin.add r (Lin.scale w both)) (Lin.add x (Lin.const b))
  have bd : bounded t.nvars d := bounded_sub (bounded_add left.2.2 (bounded_scale w over.2.2))
    (bounded_add right.2.2 (bounded_const _ _))
  have zero : ev σ d = 0 := by
    unfold d
    rw [ev_sub, ev_add, ev_scale, ev_add, ev_const, ← left.2.1, ← over.2.1, ← right.2.1,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx.1), sum, Int.sub_self]
  let rows := [d, Lin.scale (-1) d]
  refine ⟨σ, ⟨c.agree, c.mono, c.holds.more rows ?_, c.wf.more rows ?_⟩, left⟩
  · intro f mem
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [holds_iff, ev_scale, zero]
  · intro f mem
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact bd
    · exact bounded_scale _ bd

private theorem withOverlap_sound {ctx : Ctx} {s0 : State} {s t s' : Sym} {x y : Row} {w : Int}
    {u v : EV} {items rest : Items} {ρ σ : Nat → Int} {st : State}
    (h : withOverlap w s.nvars x y u t items = .ok ((v,s'),rest)) (c : Carried ctx s0 ρ s σ t st)
    (a b z : Nat) (hx : EV.sem ρ s.nvars a (.lin x)) (hy : EV.sem ρ s.nvars b (.lin y))
    (hz : EV.sem σ t.nvars z u) (sum : (z : Int) + w * ↑(a &&& b) = ↑a + ↑b) :
    ∃ ν, Carried ctx s0 ρ s ν s' st ∧ EV.sem ν s'.nvars z v := by
  have keep (h : (pure (u,t) : V (EV × Sym)) items = .ok ((v,s'),rest)) :
      ∃ ν, Carried ctx s0 ρ s ν s' st ∧ EV.sem ν s'.nvars z v := by
    have h := V.pure_ok h; injection h with hp _; cases hp; exact ⟨σ,c,hz⟩
  unfold withOverlap at h
  split at h
  · exact keep h
  · cases u with
    | lin r =>
      cases ey : Lin.isConst y with
      | some m =>
        simp only [ey] at h
        have hm := hy.2.1.trans (ev_isConst (ρ := ρ) ey)
        obtain ⟨ν,c',v'⟩ := maskOverlap_sound h c.holds c.wf a b z
          (EV.sem_agree hx c.agree c.mono) hy.1 hm hz sum
        exact ⟨ν,c.then c',v'⟩
      | none =>
        cases ex : Lin.isConst x with
        | some m =>
          simp only [ex,ey] at h
          have hm := hx.2.1.trans (ev_isConst (ρ := ρ) ex)
          obtain ⟨ν,c',v'⟩ := maskOverlap_sound h c.holds c.wf b a z
            (EV.sem_agree hy c.agree c.mono) hx.1 hm hz (by rw [Nat.and_comm, sum, Int.add_comm])
          exact ⟨ν,c.then c',v'⟩
        | none => simp only [ex,ey] at h; exact keep h
    | _ => exact keep h

theorem symOr_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOr s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ||| xb < M64 ∧ EV.sem ρ' s'.nvars (xa ||| xb) v := by
  unfold symOr at h
  obtain ⟨⟨u,t⟩, _, hu, tail⟩ := V.bind_ok h
  obtain ⟨σ,c,lt,res⟩ := orValue_sound hu H wf xa xb hx hy
  have sum := or_and_sum xa xb
  obtain ⟨ν,c',v'⟩ := withOverlap_sound tail c xa xb _ hx hy res (by omega)
  exact ⟨ν,c',lt,v'⟩

theorem symAndConst_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x : Row} {m : Int} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAndConst oc s x m items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hxb : (xb : Int) = m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAndConst at h
  split at h
  · exact (refuse_ok h).elim
  · obtain ⟨⟨a,t⟩, _, fields, done⟩ := V.bind_ok h
    have hp := V.pure_ok done
    injection hp with hp _; injection hp with er es; subst er es
    rw [← hxb, Int.toNat_natCast] at fields
    exact symAndFields_sound halign harm fields H wf xa hx

theorem knownAnd_mem {x y : Row} : ∀ {l : List Known} {v : Nat}, knownAnd x y l = some v → Known.and v x y ∈ l ∨ Known.and v y x ∈ l
  | [], _, h => by simp [knownAnd] at h
  | .and v' x' y' :: more, v, h => by
    simp only [knownAnd] at h
    split at h
    next eq =>
      injection h with hv; subst hv
      rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_self ..)
    next =>
      rcases knownAnd_mem h with m | m
      · exact Or.inl (List.mem_cons_of_mem _ m)
      · exact Or.inr (List.mem_cons_of_mem _ m)
  | .load .. :: _, _, h | .or .. :: _, _, h | .xor .. :: _, _, h | .mul64 .. :: _, _, h | .held .. :: _, _, h | .heldB .. :: _, _, h
  | .div .. :: _, _, h | .block .. :: _, _, h | .use .. :: _, _, h | .record .. :: _, _, h
  | .word32 .. :: _, _, h | .termVal .. :: _, _, h => by
    simp only [knownAnd] at h
    rcases knownAnd_mem h with m | m
    · exact Or.inl (List.mem_cons_of_mem _ m)
    · exact Or.inr (List.mem_cons_of_mem _ m)

theorem symAndBitKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx0 : 0 ≤ ev ρ x) (hx1 : ev ρ x ≤ 1) (bx : bounded s.nvars x)
    (hy0 : 0 ≤ ev ρ y) (hy1 : ev ρ y ≤ 1) (by' : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symAndBitKnown s x y).2 st ∧
      bounded (symAndBitKnown s x y).2.nvars (symAndBitKnown s x y).1 ∧
      ev ρ' (symAndBitKnown s x y).1 = (((ev ρ x).toNat &&& (ev ρ y).toNat : Nat) : Int) := by
  have xa1 : (ev ρ x).toNat ≤ 1 := by omega
  have xb1 : (ev ρ y).toNat ≤ 1 := by omega
  have hbit : (ev ρ x).toNat &&& (ev ρ y).toNat ≤ 1 ∧
      (ev ρ x).toNat &&& (ev ρ y).toNat ≤ (ev ρ x).toNat ∧
      (ev ρ x).toNat &&& (ev ρ y).toNat ≤ (ev ρ y).toNat ∧
      (ev ρ x).toNat + (ev ρ y).toNat ≤ ((ev ρ x).toNat &&& (ev ρ y).toNat) + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;>
    simp [h1, h2]
  unfold symAndBitKnown
  by_cases cy1 : Lin.isConst y = some 1
  · simp only [cy1, ite_true]
    have ey : ev ρ y = 1 := ev_isConst cy1
    refine ⟨ρ, Carried.here H wf, bx, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1] <;> omega
  · simp only [cy1, ite_false]
    by_cases cx1 : Lin.isConst x = some 1
    · simp only [cx1, ite_true]
      have ex : ev ρ x = 1 := ev_isConst cx1
      refine ⟨ρ, Carried.here H wf, by', ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2] <;> omega
    · simp only [cx1, ite_false]
      by_cases c0 : (Lin.isConst y = some 0 || Lin.isConst x = some 0) = true
      · simp only [c0, ite_true]
        refine ⟨ρ, Carried.here H wf, bounded_const _ _, ?_⟩
        rw [ev_const]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at c0
        rcases c0 with hyc | hxc
        · have ey : ev ρ y = 0 := ev_isConst hyc; simp [ey]
        · have ex : ev ρ x = 0 := ev_isConst hxc; simp [ex]
      · simp only [c0, Bool.false_eq_true, ite_false]
        cases hk : knownAnd x y s.known with
        | some v0 =>
          simp only [hk]
          rcases knownAnd_mem hk with m | m
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g]⟩
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g, Nat.and_comm]⟩
        | none =>
          simp only [hk]
          let val : Int := (((ev ρ x).toNat &&& (ev ρ y).toNat : Nat) : Int)
          have new := extend_new ρ s.nvars val
          have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
          have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
          have ag := extend_agree ρ s.nvars val
          have ex : ev (extend ρ s.nvars val) x = ev ρ x := (ev_agree bx ag).symm
          have ey : ev (extend ρ s.nvars val) y = ev ρ y := (ev_agree by' ag).symm
          have bx' := bounded_mono le bx
          have by'' := bounded_mono le by'
          refine ⟨extend ρ s.nvars val, Carried.fresh H wf val _ (.and s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx', by''⟩ ?_ ?_, bv, by rw [ev_var, new]⟩
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · exact bounded_sub (bounded_const _ _) bv
              · exact bounded_sub bx' bv
              · exact bounded_sub by'' bv
              · exact bounded_sub (bounded_add bv (bounded_const _ _)) (bounded_add bx' by'')
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
              · rw [holds_iff, ev_sub, ev_add, ev_add, ev_var, ev_const, new, ex, ey]; omega
          · exact ⟨by rw [ex]; exact hx0, by rw [ey]; exact hy0, by rw [new, ex, ey]⟩

theorem symOrBitKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx0 : 0 ≤ ev ρ x) (hx1 : ev ρ x ≤ 1) (bx : bounded s.nvars x)
    (hy0 : 0 ≤ ev ρ y) (hy1 : ev ρ y ≤ 1) (by' : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symOrBitKnown s x y).2 st ∧
      bounded (symOrBitKnown s x y).2.nvars (symOrBitKnown s x y).1 ∧
      ev ρ' (symOrBitKnown s x y).1 = (((ev ρ x).toNat ||| (ev ρ y).toNat : Nat) : Int) := by
  have xa1 : (ev ρ x).toNat ≤ 1 := by omega
  have xb1 : (ev ρ y).toNat ≤ 1 := by omega
  have hbit : (ev ρ x).toNat ||| (ev ρ y).toNat ≤ 1 ∧
      (ev ρ x).toNat ≤ (ev ρ x).toNat ||| (ev ρ y).toNat ∧
      (ev ρ y).toNat ≤ (ev ρ x).toNat ||| (ev ρ y).toNat ∧
      (ev ρ x).toNat ||| (ev ρ y).toNat ≤ (ev ρ x).toNat + (ev ρ y).toNat := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;>
    simp [h1, h2]
  unfold symOrBitKnown
  by_cases cy0 : Lin.isConst y = some 0
  · simp only [cy0, ite_true]
    have ey : ev ρ y = 0 := ev_isConst cy0
    refine ⟨ρ, Carried.here H wf, bx, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1] <;> omega
  · simp only [cy0, ite_false]
    by_cases cx0 : Lin.isConst x = some 0
    · simp only [cx0, ite_true]
      have ex : ev ρ x = 0 := ev_isConst cx0
      refine ⟨ρ, Carried.here H wf, by', ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2] <;> omega
    · simp only [cx0, ite_false]
      by_cases c1 : (Lin.isConst y = some 1 || Lin.isConst x = some 1) = true
      · simp only [c1, ite_true]
        refine ⟨ρ, Carried.here H wf, bounded_const _ _, ?_⟩
        rw [ev_const]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at c1
        rcases c1 with hyc | hxc
        · have ey : ev ρ y = 1 := ev_isConst hyc
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1]
        · have ex : ev ρ x = 1 := ev_isConst hxc
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2]
      · simp only [c1, Bool.false_eq_true, ite_false]
        cases hk : knownOr x y s.known with
        | some v0 =>
          simp only [hk]
          rcases knownOr_mem hk with m | m
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g]⟩
          · obtain ⟨_, _, g⟩ := H.known _ m
            exact ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, by rw [ev_var, g, Nat.or_comm]⟩
        | none =>
          simp only [hk]
          let val : Int := (((ev ρ x).toNat ||| (ev ρ y).toNat : Nat) : Int)
          have new := extend_new ρ s.nvars val
          have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
          have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
          have ag := extend_agree ρ s.nvars val
          have ex : ev (extend ρ s.nvars val) x = ev ρ x := (ev_agree bx ag).symm
          have ey : ev (extend ρ s.nvars val) y = ev ρ y := (ev_agree by' ag).symm
          have bx' := bounded_mono le bx
          have by'' := bounded_mono le by'
          refine ⟨extend ρ s.nvars val, Carried.fresh H wf val _ (.or s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx', by''⟩ ?_ ?_, bv, by rw [ev_var, new]⟩
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · exact bounded_sub bv bx'
              · exact bounded_sub bv by''
              · exact bounded_sub (bounded_const _ _) bv
              · exact bounded_sub (bounded_add bx' by'') bv
          · intro f m
            rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [top]; omega
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl | rfl | rfl
              · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
              · rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey]; omega
          · exact ⟨by rw [ex]; exact hx0, by rw [ey]; exact hy0, by rw [new, ex, ey]⟩

theorem plainEq_sound {facts : List Row} {a b : Row} (h : plainEq facts a b = true)
    (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) : ev ρ a = ev ρ b := by
  unfold plainEq at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hs | ⟨h1, h2⟩
  · rw [Lin.same_iff.mp hs]
  · have g1 := plain_sound h1 ρ hf
    have g2 := plain_sound h2 ρ hf
    simp only [ev_sub] at g1 g2
    omega

theorem knownXorEq_mem {facts : List Row} {x y : Row} :
    ∀ {l : List Known} {v : Nat}, knownXorEq facts x y l = some v →
      ∃ x' y', Known.xor v x' y' ∈ l ∧
        ((plainEq facts x' x = true ∧ plainEq facts y' y = true) ∨
         (plainEq facts x' y = true ∧ plainEq facts y' x = true))
  | [], _, h => by simp [knownXorEq] at h
  | .xor v' x' y' :: more, v, h => by
    simp only [knownXorEq] at h
    split at h
    next eq =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at eq
      exact ⟨x', y', List.mem_cons_self .., eq⟩
    next =>
      obtain ⟨xa, ya, hm, heq⟩ := knownXorEq_mem h
      exact ⟨xa, ya, List.mem_cons_of_mem _ hm, heq⟩
  | .load .. :: _, _, h | .or .. :: _, _, h | .and .. :: _, _, h | .mul64 .. :: _, _, h | .held .. :: _, _, h | .heldB .. :: _, _, h
  | .div .. :: _, _, h | .block .. :: _, _, h | .use .. :: _, _, h | .record .. :: _, _, h
  | .word32 .. :: _, _, h | .termVal .. :: _, _, h => by
    simp only [knownXorEq] at h
    obtain ⟨xa, ya, hm, heq⟩ := knownXorEq_mem h
    exact ⟨xa, ya, List.mem_cons_of_mem _ hm, heq⟩

theorem knownXor_mem {x y : Row} : ∀ {l : List Known} {v : Nat}, knownXor x y l = some v → Known.xor v x y ∈ l ∨ Known.xor v y x ∈ l
  | [], _, h => by simp [knownXor] at h
  | .xor v' x' y' :: more, v, h => by
    simp only [knownXor] at h
    split at h
    next eq =>
      simp only [Option.some.injEq] at h; subst h
      rcases eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_self ..)
    next =>
      rcases knownXor_mem h with m | m
      · exact Or.inl (List.mem_cons_of_mem _ m)
      · exact Or.inr (List.mem_cons_of_mem _ m)
  | .load .. :: _, _, h | .or .. :: _, _, h | .and .. :: _, _, h | .mul64 .. :: _, _, h | .held .. :: _, _, h | .heldB .. :: _, _, h
  | .div .. :: _, _, h | .block .. :: _, _, h | .use .. :: _, _, h | .record .. :: _, _, h
  | .word32 .. :: _, _, h | .termVal .. :: _, _, h => by
    simp only [knownXor] at h
    rcases knownXor_mem h with m | m
    · exact Or.inl (List.mem_cons_of_mem _ m)
    · exact Or.inr (List.mem_cons_of_mem _ m)

private theorem varIdx_ev_eq : ∀ (cs : List Int) (k v : Nat) (ρ : Nat → Int),
    varIdx cs k = some v → Arithmetic.dot cs (fun j => ρ (k + j)) = ρ v
  | [], _, _, _, h => by simp [varIdx] at h
  | c :: cs, k, v, ρ, h => by
    unfold varIdx at h
    split at h
    next hc0 =>
      have hc : c = 0 := by simpa using hc0
      subst hc
      have ih := varIdx_ev_eq cs (k + 1) v ρ h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add]
      have : (fun j => ρ (k + (j + 1))) = (fun j => ρ (k + 1 + j)) := by funext j; congr 1; omega
      rw [this]; exact ih
    next =>
      split at h
      next hc1 =>
        have hc : c = 1 := by simpa using hc1
        subst hc
        split at h
        next haz =>
          simp only [Option.some.injEq] at h; subst h
          have hz : Arithmetic.dot cs (fun j => ρ (k + (j + 1))) = 0 := by
            clear hc1
            induction cs generalizing k with
            | nil => rfl
            | cons d ds ihd =>
              simp only [Arithmetic.allZero, Bool.and_eq_true, beq_iff_eq] at haz
              simp only [Arithmetic.dot, haz.1, Int.zero_mul, Int.zero_add]
              have := ihd (k + 1) haz.2
              have hfun : (fun j => ρ (k + (j + 1 + 1))) = (fun j => ρ (k + 1 + (j + 1))) := by funext j; congr 1; omega
              rw [hfun]; exact this
          simp only [Arithmetic.dot, Int.one_mul, Nat.add_zero, hz, Int.add_zero]
        next => cases h
      next => cases h

theorem knownXorParts_mem {r a b : Row} {known : List Known}
    (h : knownXorParts r known = some (a, b)) :
    ∃ v, Known.xor v a b ∈ known ∧ ∀ ρ, ev ρ r = ρ v := by
  unfold knownXorParts at h
  by_cases hc0 : (r.constant == 0) = true
  · simp only [hc0, ite_true] at h
    have hrc : r.constant = 0 := by simpa using hc0
    cases hvi : varIdx r.coeff 0 with
    | none => simp [hvi] at h
    | some v =>
      simp only [hvi] at h
      have hfind : ∃ k ∈ known, (match k with | .xor v' a' b' => if v' == v then some (a', b') else none | _ => none) = some (a, b) := by
        obtain ⟨l₁, k, l₂, rfl, he, _⟩ := List.findSome?_eq_some_iff.mp h
        exact ⟨k, by simp, he⟩
      obtain ⟨k, hk, he⟩ := hfind
      cases k with
      | xor v' a' b' =>
        simp only at he
        by_cases hv : (v' == v) = true
        · simp only [hv, ite_true, Option.some.injEq, Prod.mk.injEq] at he
          have hv' : v' = v := by simpa using hv
          rcases he with ⟨rfl, rfl⟩
          rw [hv'] at hk
          refine ⟨v, hk, fun ρ => ?_⟩
          have hd := varIdx_ev_eq r.coeff 0 v ρ hvi
          simp only [Nat.zero_add] at hd
          show Arithmetic.dot r.coeff ρ + r.constant = ρ v
          rw [hrc, Int.add_zero]; exact hd
        · simp only [hv, ite_false] at he; cases he
      | _ => simp at he
  · simp only [hc0, ite_false] at h; cases h

private theorem xor_and_sum (a b : Nat) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  by_cases ha : a = 0
  · simp [ha]
  have ih := xor_and_sum (a / 2) (b / 2)
  rw [← Nat.xor_div_two, ← Nat.and_div_two] at ih
  have hxor := Nat.xor_mod_two_eq_one (a := a) (b := b)
  have hand := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega
termination_by a
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)

private theorem nat_xor_le_add (a b : Nat) : a ^^^ b ≤ a + b := by
  have := xor_and_sum a b
  omega

theorem symXorBitKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hx0 : 0 ≤ ev ρ x) (hx1 : ev ρ x ≤ 1) (bx : bounded s.nvars x)
    (hy0 : 0 ≤ ev ρ y) (hy1 : ev ρ y ≤ 1) (by' : bounded s.nvars y) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symXorBitKnown s x y).2 st ∧
      bounded (symXorBitKnown s x y).2.nvars (symXorBitKnown s x y).1 ∧
      ev ρ' (symXorBitKnown s x y).1 = (((ev ρ x).toNat ^^^ (ev ρ y).toNat : Nat) : Int) := by
  have xa1 : (ev ρ x).toNat ≤ 1 := by omega
  have xb1 : (ev ρ y).toNat ≤ 1 := by omega
  have hbit : (ev ρ x).toNat ^^^ (ev ρ y).toNat ≤ 1 ∧
      (ev ρ x).toNat ≤ ((ev ρ x).toNat ^^^ (ev ρ y).toNat) + (ev ρ y).toNat ∧
      (ev ρ y).toNat ≤ ((ev ρ x).toNat ^^^ (ev ρ y).toNat) + (ev ρ x).toNat ∧
      (ev ρ x).toNat ^^^ (ev ρ y).toNat ≤ (ev ρ x).toNat + (ev ρ y).toNat ∧
      ((ev ρ x).toNat ^^^ (ev ρ y).toNat) + (ev ρ x).toNat + (ev ρ y).toNat ≤ 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;>
    simp [h1, h2]
  unfold symXorBitKnown
  by_cases cy0 : Lin.isConst y = some 0
  · simp only [cy0, ite_true]
    have ey : ev ρ y = 0 := ev_isConst cy0
    refine ⟨ρ, Carried.here H wf, bx, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1] <;> omega
  · simp only [cy0, ite_false]
    by_cases cx0 : Lin.isConst x = some 0
    · simp only [cx0, ite_true]
      have ex : ev ρ x = 0 := ev_isConst cx0
      refine ⟨ρ, Carried.here H wf, by', ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2] <;> omega
    · simp only [cx0, ite_false]
      by_cases cy1 : Lin.isConst y = some 1
      · simp only [cy1, ite_true]
        have ey : ev ρ y = 1 := ev_isConst cy1
        refine ⟨ρ, Carried.here H wf, bounded_sub (bounded_const _ _) bx, ?_⟩
        rw [ev_sub, ev_const]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xa1 with h1 | h1 <;> simp [ey, h1] <;> omega
      · simp only [cy1, ite_false]
        by_cases cx1 : Lin.isConst x = some 1
        · simp only [cx1, ite_true]
          have ex : ev ρ x = 1 := ev_isConst cx1
          refine ⟨ρ, Carried.here H wf, bounded_sub (bounded_const _ _) by', ?_⟩
          rw [ev_sub, ev_const]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp xb1 with h2 | h2 <;> simp [ex, h2] <;> omega
        · simp only [cx1, ite_false]
          by_cases hsm : Lin.same x y = true
          · simp only [hsm, ite_true]
            have es : x = y := Lin.same_iff.mp hsm
            subst es
            refine ⟨ρ, Carried.here H wf, bounded_const _ _, ?_⟩
            rw [ev_const, Nat.xor_self]; rfl
          · simp only [hsm, ite_false]
            cases hk : knownXor x y s.known with
            | some v =>
              simp only [hk]
              rcases knownXor_mem hk with m | m
              · obtain ⟨_, _, g⟩ := H.known _ m
                refine ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, ?_⟩
                show ev ρ (Lin.var v) = _; rw [ev_var, g]
              · obtain ⟨_, _, g⟩ := H.known _ m
                refine ⟨ρ, Carried.here H wf, bounded_var (wf.known _ m).1, ?_⟩
                show ev ρ (Lin.var v) = _; rw [ev_var, g, Nat.xor_comm]
            | none =>
              simp only [hk]
              let z : Nat := (ev ρ x).toNat ^^^ (ev ρ y).toNat
              have new := extend_new ρ s.nvars (z : Int)
              have ag := extend_agree ρ s.nvars (z : Int)
              have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
              have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
              have bx1 := bounded_mono le bx
              have by1 := bounded_mono le by'
              have ex : ev (extend ρ s.nvars (z : Int)) x = ev ρ x := (ev_agree bx ag).symm
              have ey : ev (extend ρ s.nvars (z : Int)) y = ev ρ y := (ev_agree by' ag).symm
              refine ⟨_, Carried.fresh H wf (z : Int) _ (.xor s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, bv, ?_⟩
              · intro f m
                rcases List.mem_append.mp m with m | m
                · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl
                  · exact bv
                  · exact bounded_sub (bounded_const _ _) bv
                · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl | rfl | rfl | rfl
                  · exact bounded_sub (bounded_const _ _) bv
                  · exact bounded_sub bv (bounded_sub bx1 by1)
                  · exact bounded_sub bv (bounded_sub by1 bx1)
                  · exact bounded_sub (bounded_add bx1 by1) bv
                  · exact bounded_sub (bounded_sub (bounded_const _ _) (bounded_add bx1 by1)) bv
              · intro f m
                have hz1 : z ≤ 1 := hbit.1
                have hz2 : (ev ρ x).toNat ≤ z + (ev ρ y).toNat := hbit.2.1
                have hz3 : (ev ρ y).toNat ≤ z + (ev ρ x).toNat := hbit.2.2.1
                have hz4 : z ≤ (ev ρ x).toNat + (ev ρ y).toNat := hbit.2.2.2.1
                have hz5 : z + (ev ρ x).toNat + (ev ρ y).toNat ≤ 2 := hbit.2.2.2.2
                rcases List.mem_append.mp m with m | m
                · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl
                  · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
                  · rw [holds_iff, ev_sub, ev_const, ev_var, new]; unfold top; omega
                · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                  rcases m with rfl | rfl | rfl | rfl | rfl
                  · rw [holds_iff, ev_sub, ev_const, ev_var, new]; omega
                  · rw [holds_iff, ev_sub, ev_sub, ev_var, new, ex, ey]; omega
                  · rw [holds_iff, ev_sub, ev_sub, ev_var, new, ex, ey]; omega
                  · rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey]; omega
                  · rw [holds_iff, ev_sub, ev_sub, ev_const, ev_add, ev_var, new, ex, ey]; omega
              · exact ⟨by rw [ex]; exact hx0, by rw [ey]; exact hy0, by rw [new, ex, ey]⟩
              · show ev (extend ρ s.nvars (z : Int)) (Lin.var s.nvars) = _; rw [ev_var, new]

private theorem xorCancelOne_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y r : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {xa xb : Nat}
    (hx : (xa : Int) = ev ρ x) (hy : (xb : Int) = ev ρ y)
    (h : xorCancelOne s x y = some r) :
    bounded s.nvars r ∧ ((xa ^^^ xb : Nat) : Int) = ev ρ r := by
  unfold xorCancelOne at h
  cases hpx : knownXorParts x s.known with
  | none => rw [hpx] at h; cases h
  | some p =>
    obtain ⟨a, b⟩ := p
    rw [hpx] at h
    obtain ⟨v, hkm, hrv⟩ := knownXorParts_mem hpx
    obtain ⟨ha0, hb0, hv_eq⟩ := H.known _ hkm
    have hkw := wf.known _ hkm
    by_cases h1 : (plainEq s.facts b y && plain s.facts (Lin.sub (Lin.const (M64 - 1)) a)) = true
    · simp only [h1, ite_true, Option.some.injEq] at h
      simp only [Bool.and_eq_true] at h1
      have hby : ev ρ b = ev ρ y := plainEq_sound h1.1 ρ H.facts
      have hxa_eq : xa = (ev ρ a).toNat ^^^ (ev ρ b).toNat := by have := hrv ρ; omega
      have hxb_eq : xb = (ev ρ b).toNat := by omega
      rw [← h]
      refine ⟨hkw.2.1, ?_⟩
      rw [hxa_eq, hxb_eq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; omega
    · simp only [h1, ite_false] at h
      by_cases h2 : (plainEq s.facts a y && plain s.facts (Lin.sub (Lin.const (M64 - 1)) b)) = true
      · simp only [h2, ite_true] at h
        injection h with h
        simp only [Bool.and_eq_true] at h2
        have hay : ev ρ a = ev ρ y := plainEq_sound h2.1 ρ H.facts
        have hxa_eq : xa = (ev ρ a).toNat ^^^ (ev ρ b).toNat := by have := hrv ρ; omega
        have hxb_eq : xb = (ev ρ a).toNat := by omega
        rw [← h]
        refine ⟨hkw.2.2, ?_⟩
        have hcancel : ((ev ρ a).toNat ^^^ (ev ρ b).toNat) ^^^ (ev ρ a).toNat = (ev ρ b).toNat := by
          rw [Nat.xor_comm (ev ρ a).toNat (ev ρ b).toNat, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [hxa_eq, hxb_eq, hcancel]; omega
      · simp only [h2, ite_false] at h; cases h

private def xorFold (ρ : Nat → Int) : List Row → Nat
  | [] => 0
  | r :: more => (ev ρ r).toNat ^^^ xorFold ρ more

private theorem xorFold_append (ρ : Nat → Int) :
    ∀ (l1 l2 : List Row), xorFold ρ (l1 ++ l2) = xorFold ρ l1 ^^^ xorFold ρ l2
  | [], l2 => by simp [xorFold]
  | a :: l1, l2 => by simp [xorFold, xorFold_append ρ l1 l2, Nat.xor_assoc]

private theorem eraseSame_sound {ρ : Nat → Int} {r : Row} :
    ∀ {l l' : List Row}, eraseSame r l = some l' →
      xorFold ρ l = xorFold ρ l' ^^^ (ev ρ r).toNat ∧ ∀ x ∈ l', x ∈ l
  | [], _, h => by simp [eraseSame] at h
  | a :: more, l', h => by
    unfold eraseSame at h
    by_cases he : Lin.same a r = true
    · simp only [he, ite_true, Option.some.injEq] at h; subst h
      have eeq : a = r := Lin.same_iff.mp he
      subst eeq
      refine ⟨?_, fun x hx => List.mem_cons_of_mem _ hx⟩
      simp only [xorFold, Nat.xor_comm]
    · simp only [he, Bool.false_eq_true, ite_false] at h
      cases hsub : eraseSame r more with
      | none => simp [hsub] at h
      | some m' =>
        simp only [hsub, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hx, hmem⟩ := eraseSame_sound (ρ := ρ) hsub
        refine ⟨?_, ?_⟩
        · simp only [xorFold, hx, Nat.xor_assoc]
        · intro x xm
          rcases List.mem_cons.mp xm with rfl | xm
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hmem x xm)

private theorem xorInsert_sound {ρ : Nat → Int} (r : Row) (acc : List Row) :
    xorFold ρ (xorInsert r acc) = xorFold ρ acc ^^^ (ev ρ r).toNat ∧
    ∀ x ∈ xorInsert r acc, x = r ∨ x ∈ acc := by
  unfold xorInsert
  by_cases hz : (Lin.isConst r == some 0) = true
  · simp only [hz, ite_true]
    have hrc : Lin.isConst r = some 0 := by simpa using hz
    have er0 : ev ρ r = 0 := ev_isConst hrc
    exact ⟨by simp [er0], fun x hx => Or.inr hx⟩
  · simp only [hz, Bool.false_eq_true, ite_false]
    cases he : eraseSame r acc with
    | some acc' =>
      obtain ⟨hx_er, hmem_er⟩ := eraseSame_sound (ρ := ρ) he
      refine ⟨?_, fun x hx => Or.inr (hmem_er x hx)⟩
      rw [hx_er, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    | none =>
      refine ⟨by simp [xorFold, Nat.xor_comm], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr hx

private theorem xorLookup_mem {xors : List (Nat × Row × Row)} {v : Nat} {a b : Row}
    (h : xorLookup xors v = some (a, b)) : (v, a, b) ∈ xors := by
  unfold xorLookup at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l1, ⟨v', a', b'⟩, l2, hsplit, heq, _⟩ := h
  by_cases hv : (v' == v) = true
  · simp only [hv, ite_true, Option.some.injEq, Prod.mk.injEq] at heq
    have hv' : v' = v := by simpa using hv
    rcases heq with ⟨rfl, rfl⟩
    subst hv'
    rw [hsplit]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · simp [hv] at heq

private theorem xorPickMax_fold_mem {xors : List (Nat × Row × Row)} :
    ∀ (l : List Row) (best : Option (Nat × Row × Row)) {v : Nat} {a b : Row},
      (∀ v0 a0 b0, best = some (v0, a0, b0) → (v0, a0, b0) ∈ xors) →
      l.foldl (fun best r =>
        match rowVarIdx r with
        | some v =>
          match xorLookup xors v with
          | some (a, b) =>
            match best with
            | some (v0, _, _) => if v > v0 then some (v, a, b) else best
            | none => some (v, a, b)
          | none => best
        | none => best) best = some (v, a, b) →
      (v, a, b) ∈ xors
  | [], best, v, a, b, hbest, h => hbest v a b h
  | r :: more, best, v, a, b, hbest, h => by
    simp only [List.foldl_cons] at h
    apply xorPickMax_fold_mem more _ _ h
    intro v0 a0 b0 hstep
    cases hvr : rowVarIdx r with
    | none => simp only [hvr] at hstep; exact hbest v0 a0 b0 hstep
    | some vr =>
      simp only [hvr] at hstep
      cases hlk : xorLookup xors vr with
      | none => simp only [hlk] at hstep; exact hbest v0 a0 b0 hstep
      | some ab =>
        obtain ⟨aa, bb⟩ := ab
        simp only [hlk] at hstep
        cases best with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl⟩
          exact xorLookup_mem hlk
        | some prev =>
          obtain ⟨vp, ap, bp⟩ := prev
          by_cases hgt : vr > vp
          · simp only [hgt, ite_true, Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact xorLookup_mem hlk
          · simp only [hgt, ite_false] at hstep
            exact hbest v0 a0 b0 hstep

private theorem xorPickMax_mem {xors : List (Nat × Row × Row)} {bag : List Row} {v : Nat} {a b : Row}
    (h : xorPickMax xors bag = some (v, a, b)) : (v, a, b) ∈ xors :=
  xorPickMax_fold_mem bag none (fun _ _ _ hb => by cases hb) h

private theorem xorReduce_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {xors : List (Nat × Row × Row)}
    (hxors : ∀ t ∈ xors, Known.xor t.1 t.2.1 t.2.2 ∈ s.known) :
    ∀ (fuel : Nat) (bag : List Row),
      (∀ r ∈ bag, 0 ≤ ev ρ r ∧ bounded s.nvars r) →
      xorFold ρ (xorReduce xors fuel bag) = xorFold ρ bag ∧
      ∀ r ∈ xorReduce xors fuel bag, 0 ≤ ev ρ r ∧ bounded s.nvars r
  | 0, bag, hbag => ⟨rfl, hbag⟩
  | _ + 1, [], hbag => ⟨rfl, hbag⟩
  | _ + 1, [r], hbag => ⟨rfl, hbag⟩
  | fuel + 1, r1 :: r2 :: rest, hbag => by
    unfold xorReduce
    split
    · exact ⟨rfl, hbag⟩
    · cases hpick : xorPickMax xors (r1 :: r2 :: rest) with
      | none => dsimp only; exact ⟨rfl, hbag⟩
      | some vab =>
        obtain ⟨v, a, b⟩ := vab
        dsimp only
        cases her : eraseSame (Lin.var v) (r1 :: r2 :: rest) with
        | none => dsimp only; exact ⟨rfl, hbag⟩
        | some bag' =>
          dsimp only
          have hmem_x := xorPickMax_mem hpick
          have hk : Known.xor v a b ∈ s.known := hxors (v, a, b) hmem_x
          obtain ⟨ha0, hb0, hv_eq⟩ := H.known _ hk
          have hkw := wf.known _ hk
          obtain ⟨hx_er, hmem_er⟩ := eraseSame_sound (ρ := ρ) her
          obtain ⟨hx_a, hmem_a⟩ := xorInsert_sound (ρ := ρ) a bag'
          obtain ⟨hx_b, hmem_b⟩ := xorInsert_sound (ρ := ρ) b (xorInsert a bag')
          have hbag_next : ∀ r ∈ xorInsert b (xorInsert a bag'), 0 ≤ ev ρ r ∧ bounded s.nvars r := by
            intro r hr
            rcases hmem_b r hr with rfl | hr
            · exact ⟨hb0, hkw.2.2⟩
            · rcases hmem_a r hr with rfl | hr
              · exact ⟨ha0, hkw.2.1⟩
              · exact hbag r (hmem_er r hr)
          obtain ⟨hx_rec, hmem_rec⟩ := xorReduce_sound H wf hxors fuel _ hbag_next
          refine ⟨?_, hmem_rec⟩
          rw [hx_rec, hx_b, hx_a, hx_er, ev_var, hv_eq]
          simp only [Int.toNat_natCast, Nat.xor_assoc]

private theorem knownXorFlatLoop_mem {xors : List (Nat × Row × Row)} {x y : Row} :
    ∀ {l : List (Nat × Row × Row)} {v : Nat}, knownXorFlatLoop xors x y l = some v →
      (∃ a b, (v, a, b) ∈ l) ∧ (xorReduce xors 12 (xorInsert y (xorInsert x [Lin.var v]))).isEmpty = true
  | [], _, h => by simp [knownXorFlatLoop] at h
  | (v', a', b') :: more, v, h => by
    unfold knownXorFlatLoop at h
    by_cases he : (xorReduce xors 12 (xorInsert y (xorInsert x [Lin.var v']))).isEmpty = true
    · simp only [he, ite_true, Option.some.injEq] at h; subst h
      exact ⟨⟨a', b', List.mem_cons_self ..⟩, he⟩
    · simp only [he, ite_false] at h
      obtain ⟨⟨a, b, hm⟩, hred⟩ := knownXorFlatLoop_mem h
      exact ⟨⟨a, b, List.mem_cons_of_mem _ hm⟩, hred⟩

private theorem knownXorFlat_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y r : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {xa xb : Nat}
    (hx2 : (xa : Int) = ev ρ x) (hx3 : bounded s.nvars x)
    (hy2 : (xb : Int) = ev ρ y) (hy3 : bounded s.nvars y)
    (h : knownXorFlat s x y = some r) :
    bounded s.nvars r ∧ ((xa ^^^ xb : Nat) : Int) = ev ρ r := by
  have hx0 : 0 ≤ ev ρ x := by omega
  have hy0 : 0 ≤ ev ρ y := by omega
  unfold knownXorFlat at h
  dsimp only at h
  generalize hxdef : knownXors s.known = xors at h
  have hxors : ∀ t ∈ xors, Known.xor t.1 t.2.1 t.2.2 ∈ s.known := by
    intro t ht
    rw [← hxdef, knownXors, List.mem_filterMap] at ht
    obtain ⟨k, hk, hmap⟩ := ht
    cases k <;> simp at hmap
    rcases hmap with rfl
    exact hk
  by_cases hskip : (((rowVarIdx x).bind (xorLookup xors)).isNone && ((rowVarIdx y).bind (xorLookup xors)).isNone) = true
  · simp only [hskip, ite_true] at h; cases h
  simp only [hskip, Bool.false_eq_true, ite_false] at h
  have hxy_bag : ∀ q ∈ xorInsert y (xorInsert x []), 0 ≤ ev ρ q ∧ bounded s.nvars q := by
    intro q hq
    obtain ⟨_, hm_y⟩ := xorInsert_sound (ρ := ρ) y (xorInsert x [])
    obtain ⟨_, hm_x⟩ := xorInsert_sound (ρ := ρ) x []
    rcases hm_y q hq with rfl | hq
    · exact ⟨hy0, hy3⟩
    · rcases hm_x q hq with rfl | hq
      · exact ⟨hx0, hx3⟩
      · cases hq
  have hxy_val : xorFold ρ (xorInsert y (xorInsert x [])) = xa ^^^ xb := by
    obtain ⟨hsy, _⟩ := xorInsert_sound (ρ := ρ) y (xorInsert x [])
    obtain ⟨hsx, _⟩ := xorInsert_sound (ρ := ρ) x []
    rw [hsy, hsx]; simp [xorFold, ← hx2, ← hy2]
  obtain ⟨hred_eq, hred_inv⟩ := xorReduce_sound H wf hxors 12 _ hxy_bag
  generalize hbg : xorReduce xors 12 (xorInsert y (xorInsert x [])) = bag at h hred_eq hred_inv
  match bag with
  | [] =>
    simp only [Option.some.injEq] at h; subst h
    simp only [xorFold] at hred_eq
    refine ⟨bounded_const _ _, ?_⟩
    rw [← hxy_val, ← hred_eq, ev_const]; rfl
  | [a] =>
    simp only [Option.some.injEq] at h; subst h
    simp only [xorFold, Nat.xor_zero] at hred_eq
    have ⟨ha0, hab⟩ := hred_inv a (List.mem_cons_self ..)
    refine ⟨hab, ?_⟩
    rw [← hxy_val, ← hred_eq]; omega
  | a :: b :: more =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hloop, rfl⟩ := h
    obtain ⟨⟨va, vb, hvmem⟩, hemp⟩ := knownXorFlatLoop_mem hloop
    have hk : Known.xor v va vb ∈ s.known := hxors (v, va, vb) hvmem
    obtain ⟨_, _, hv_eq⟩ := H.known _ hk
    have hkw := wf.known _ hk
    have hv0 : 0 ≤ ev ρ (Lin.var v) := by rw [ev_var, hv_eq]; omega
    have hbagv : ∀ q ∈ xorInsert y (xorInsert x [Lin.var v]), 0 ≤ ev ρ q ∧ bounded s.nvars q := by
      intro q hq
      obtain ⟨_, hm_y⟩ := xorInsert_sound (ρ := ρ) y (xorInsert x [Lin.var v])
      obtain ⟨_, hm_x⟩ := xorInsert_sound (ρ := ρ) x [Lin.var v]
      rcases hm_y q hq with rfl | hq
      · exact ⟨hy0, hy3⟩
      · rcases hm_x q hq with rfl | hq
        · exact ⟨hx0, hx3⟩
        · simp at hq; subst hq; exact ⟨hv0, bounded_var hkw.1⟩
    obtain ⟨hredv_eq, _⟩ := xorReduce_sound H wf hxors 12 _ hbagv
    have hemp_list : xorReduce xors 12 (xorInsert y (xorInsert x [Lin.var v])) = [] :=
      List.isEmpty_iff.mp hemp
    rw [hemp_list] at hredv_eq
    obtain ⟨hsy, _⟩ := xorInsert_sound (ρ := ρ) y (xorInsert x [Lin.var v])
    obtain ⟨hsx, _⟩ := xorInsert_sound (ρ := ρ) x [Lin.var v]
    rw [hsy, hsx] at hredv_eq
    simp only [xorFold, Nat.xor_zero, ← hx2, ← hy2, Int.toNat_natCast] at hredv_eq
    have hv_nat : (ev ρ (Lin.var v)).toNat = xa ^^^ xb := by
      have h0 : 0 = (ev ρ (Lin.var v)).toNat ^^^ (xa ^^^ xb) := by
        simpa [Nat.xor_assoc] using hredv_eq
      have h1 := congrArg (· ^^^ (xa ^^^ xb)) h0
      simpa [Nat.xor_assoc, Nat.xor_self] using h1.symm
    refine ⟨bounded_var hkw.1, ?_⟩
    omega

theorem symXorKnown_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symXorKnown s x y).2 st ∧
      xa ^^^ xb < M64 ∧ EV.sem ρ' (symXorKnown s x y).2.nvars (xa ^^^ xb) (.lin (symXorKnown s x y).1) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hlt : xa ^^^ xb < M64 := by unfold M64 at *; exact Nat.xor_lt_two_pow hx1 hy1
  unfold symXorKnown
  by_cases hsm : plainEq s.facts x y = true
  · simp only [hsm, ite_true]
    have es : ev ρ x = ev ρ y := plainEq_sound hsm ρ H.facts
    have hab : xa = xb := by omega
    subst hab
    refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, bounded_const _ _⟩
    rw [Nat.xor_self, ev_const]; rfl
  · simp only [hsm, ite_false]
    by_cases cy0 : (Lin.isConst y = some 0 || constOf s.facts y = some 0) = true
    · simp only [cy0, ite_true]
      have ey : ev ρ y = 0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at cy0
        rcases cy0 with h | h
        · exact ev_isConst h
        · exact constOf_sound h ρ H.facts
      have hxb0 : xb = 0 := by omega
      subst hxb0
      refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, hx3⟩
      rw [Nat.xor_zero]; exact hx2
    · simp only [cy0, ite_false]
      by_cases cx0 : (Lin.isConst x = some 0 || constOf s.facts x = some 0) = true
      · simp only [cx0, ite_true]
        have ex : ev ρ x = 0 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at cx0
          rcases cx0 with h | h
          · exact ev_isConst h
          · exact constOf_sound h ρ H.facts
        have hxa0 : xa = 0 := by omega
        subst hxa0
        refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, hy3⟩
        rw [Nat.zero_xor]; exact hy2
      · simp only [cy0, cx0, hsm, Bool.false_eq_true, ite_false]
        cases hcf : xorConstFold s.facts x y with
        | some r =>
          simp only [hcf]
          unfold xorConstFold at hcf
          have hrc : r = Lin.const (((xa ^^^ xb) % M64 : Nat) : Int) := by
            cases hcx : constOf s.facts x <;> cases hcy : constOf s.facts y <;> simp [hcx, hcy] at hcf
            next cx cy =>
              have ex := constOf_sound hcx ρ H.facts
              have ey := constOf_sound hcy ρ H.facts
              have e1 : cx.toNat = xa := by omega
              have e2 : cy.toNat = xb := by omega
              rw [← hcf.2, e1, e2]; simp
          subst hrc
          refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, bounded_const _ _⟩
          show ((xa ^^^ xb : Nat) : Int) = ev ρ (Lin.const _)
          rw [ev_const, Nat.mod_eq_of_lt hlt]
        | none =>
          simp only [hcf]
          cases hcan : xorCancel s x y with
          | some r =>
            simp only [hcan]
            unfold xorCancel at hcan
            have hc_ok : bounded s.nvars r ∧ ((xa ^^^ xb : Nat) : Int) = ev ρ r := by
              cases h1 : xorCancelOne s x y with
              | some r1 =>
                rw [h1] at hcan; injection hcan with hcan; subst hcan
                exact xorCancelOne_sound H wf hx2 hy2 h1
              | none =>
                rw [h1] at hcan
                have h2 := xorCancelOne_sound H wf hy2 hx2 hcan
                rw [Nat.xor_comm xb xa] at h2
                exact h2
            exact ⟨ρ, Carried.here H wf, hlt, hlt, hc_ok.2, hc_ok.1⟩
          | none =>
            simp only [hcan]
            by_cases hbit : (isBit s.facts x && isBit s.facts y) = true
            · simp only [hbit, ite_true]
              simp only [Bool.and_eq_true, isBit] at hbit
              have g1 := plain_sound hbit.1.1 ρ H.facts
              have g2 := plain_sound hbit.1.2 ρ H.facts
              have g3 := plain_sound hbit.2.1 ρ H.facts
              have g4 := plain_sound hbit.2.2 ρ H.facts
              simp only [ev_sub, ev_const] at g2 g4
              obtain ⟨ρ', c', brv, erv⟩ := symXorBitKnown_sound H wf g1 (by omega) hx3 g3 (by omega) hy3
              refine ⟨ρ', c', hlt, hlt, ?_, brv⟩
              show ((xa ^^^ xb : Nat) : Int) = ev ρ' (symXorBitKnown s x y).1
              rw [erv, ← hx2, ← hy2]; simp
            · simp only [hbit, ite_false]
              cases hk : knownXorEq s.facts x y s.known with
              | some v =>
                obtain ⟨x', y', m, heq⟩ := knownXorEq_mem hk
                obtain ⟨_, _, g⟩ := H.known _ m
                refine ⟨ρ, Carried.here H wf, hlt, hlt, ?_, bounded_var (wf.known _ m).1⟩
                show ((xa ^^^ xb : Nat) : Int) = ev ρ (Lin.var v)
                rcases heq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
                · have ex' := plainEq_sound hx' ρ H.facts
                  have ey' := plainEq_sound hy' ρ H.facts
                  rw [ev_var, g, ex', ey', ← hx2, ← hy2]; simp
                · have ex' := plainEq_sound hx' ρ H.facts
                  have ey' := plainEq_sound hy' ρ H.facts
                  rw [ev_var, g, ex', ey', ← hx2, ← hy2]; simp [Nat.xor_comm]
              | none =>
                cases hfl : knownXorFlat s x y with
                | some r =>
                  obtain ⟨hbr, her⟩ := knownXorFlat_sound H wf hx2 hx3 hy2 hy3 hfl
                  exact ⟨ρ, Carried.here H wf, hlt, hlt, her, hbr⟩
                | none =>
                  let z : Nat := xa ^^^ xb
                  have new := extend_new ρ s.nvars (z : Int)
                  have ag := extend_agree ρ s.nvars (z : Int)
                  have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
                  have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
                  have bx1 := bounded_mono le hx3
                  have by1 := bounded_mono le hy3
                  have ex : ev (extend ρ s.nvars (z : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
                  have ey : ev (extend ρ s.nvars (z : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
                  have hle_add : z ≤ xa + xb := nat_xor_le_add xa xb
                  have hxz : xa ≤ z + xb := by simpa [z, Nat.xor_assoc] using nat_xor_le_add z xb
                  have hyz : xb ≤ z + xa := by simpa [show z = xb ^^^ xa from Nat.xor_comm _ _, Nat.xor_assoc] using nat_xor_le_add z xa
                  refine ⟨_, Carried.fresh H wf (z : Int) _ (.xor s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, hlt, hlt, ?_, bv⟩
                  · intro f m
                    rcases List.mem_append.mp m with m | m
                    · rcases List.mem_append.mp m with m | m
                      · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
                        rcases m with rfl | rfl
                        · exact bv
                        · exact bounded_sub (bounded_const _ _) bv
                      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                        rcases m with rfl | rfl | rfl
                        · exact bounded_sub (bounded_add bx1 by1) bv
                        · exact bounded_sub (bounded_add bv bx1) by1
                        · exact bounded_sub (bounded_add bv by1) bx1
                    · exact bitWidthBound_wf (Nat.lt_succ_self _) f m
                  · intro f m
                    rcases List.mem_append.mp m with m | m
                    · rcases List.mem_append.mp m with m | m
                      · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
                        rcases m with rfl | rfl
                        · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
                        · rw [holds_iff, ev_sub, ev_const, ev_var, new]; unfold top M64 at *; omega
                      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                        rcases m with rfl | rfl | rfl <;>
                          rw [holds_iff, ev_sub, ev_add, ev_var, new, ex, ey] <;> omega
                    · exact bitWidthBound_holds
                        (fun g mg => by rw [holds_iff, ← ev_agree (wf.facts g mg) ag, ← holds_iff]; exact H.facts g mg)
                        ex.symm ey.symm new (fun k h1 h2 => Nat.xor_lt_two_pow h1 h2) f m
                  · exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, by rw [new, ex, ey]; simp [z]⟩
                  · show ((xa ^^^ xb : Nat) : Int) = ev (extend ρ s.nvars (z : Int)) (Lin.var s.nvars)
                    rw [ev_var, new]

theorem xorValue_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : xorValue s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ^^^ xb < M64 ∧ EV.sem ρ' s'.nvars (xa ^^^ xb) v := by
  obtain ⟨σ,c,lt,res⟩ := symXorKnown_sound H wf xa xb hx hy
  have sum := xor_and_sum xa xb
  unfold xorValue at h
  obtain ⟨ν,c',v'⟩ := withOverlap_sound h c xa xb _ hx hy res (by omega)
  exact ⟨ν,c',lt,v'⟩

theorem symXor_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symXor s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ xa ^^^ xb < M64 ∧ EV.sem ρ' s'.nvars (xa ^^^ xb) v := by
  unfold symXor at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  exact xorValue_sound h H wf xa xb hx hy

theorem knownMul64Eq_mem {facts : List Row} {x y : Row} :
    ∀ {l : List Known} {v : Nat}, knownMul64Eq facts x y l = some v →
      ∃ x' y', Known.mul64 v x' y' ∈ l ∧
        ((plainEq facts x' x = true ∧ plainEq facts y' y = true) ∨
         (plainEq facts x' y = true ∧ plainEq facts y' x = true))
  | [], _, h => by simp [knownMul64Eq] at h
  | .mul64 v' x' y' :: more, v, h => by
    simp only [knownMul64Eq] at h
    split at h
    next eq =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at eq
      exact ⟨x', y', List.mem_cons_self .., eq⟩
    next =>
      obtain ⟨xa, ya, hm, heq⟩ := knownMul64Eq_mem h
      exact ⟨xa, ya, List.mem_cons_of_mem _ hm, heq⟩
  | .load .. :: _, _, h | .or .. :: _, _, h | .and .. :: _, _, h | .xor .. :: _, _, h
  | .held .. :: _, _, h | .heldB .. :: _, _, h | .div .. :: _, _, h | .block .. :: _, _, h
  | .use .. :: _, _, h | .record .. :: _, _, h | .word32 .. :: _, _, h | .termVal .. :: _, _, h => by
    simp only [knownMul64Eq] at h
    obtain ⟨xa, ya, hm, heq⟩ := knownMul64Eq_mem h
    exact ⟨xa, ya, List.mem_cons_of_mem _ hm, heq⟩

private theorem symMul64Cache_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    let res := match knownMul64Eq s.facts x y s.known with
      | some v => (Lin.var v, s)
      | none =>
        let v := s.nvars
        (Lin.var v, { s with nvars := v + 1, known := .mul64 v x y :: s.known, facts := ranged v ++ s.facts })
    ∃ ρ', Carried ctx s0 ρ s ρ' res.2 st ∧
      EV.sem ρ' res.2.nvars ((xa * xb) % M64) (.lin res.1) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hlt : (xa * xb) % M64 < M64 := Nat.mod_lt _ (by decide)
  dsimp only
  cases hkm : knownMul64Eq s.facts x y s.known with
  | some v =>
    obtain ⟨x', y', hmem, heq⟩ := knownMul64Eq_mem hkm
    have hv := H.known _ hmem
    have hw := wf.known _ hmem
    refine ⟨ρ, Carried.here H wf, hlt, ?_, bounded_var hw.1⟩
    rw [ev_var, hv.2.2]
    rcases heq with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · have ex' := plainEq_sound hx' ρ H.facts
      have ey' := plainEq_sound hy' ρ H.facts
      have hxa' : (ev ρ x').toNat = xa := by omega
      have hyb' : (ev ρ y').toNat = xb := by omega
      rw [hxa', hyb']
    · have ex' := plainEq_sound hx' ρ H.facts
      have ey' := plainEq_sound hy' ρ H.facts
      have hxa' : (ev ρ x').toNat = xb := by omega
      have hyb' : (ev ρ y').toNat = xa := by omega
      rw [hxa', hyb', Nat.mul_comm]
  | none =>
    let z : Nat := (xa * xb) % M64
    have new := extend_new ρ s.nvars (z : Int)
    have ag := extend_agree ρ s.nvars (z : Int)
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have bx1 := bounded_mono le hx3
    have by1 := bounded_mono le hy3
    have ex : ev (extend ρ s.nvars (z : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
    have ey : ev (extend ρ s.nvars (z : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
    refine ⟨_, Carried.fresh H wf (z : Int) _ (.mul64 s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, hlt, ?_, bv⟩
    · intro f m
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
      rcases m with rfl | rfl
      · exact bv
      · exact bounded_sub (bounded_const _ _) bv
    · intro f m
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
      rcases m with rfl | rfl
      · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
      · rw [holds_iff, ev_sub, ev_const, ev_var, new]; simp only [z, top, M64] at hlt ⊢; omega
    · exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, by rw [new, ex, ey]; simp [z]⟩
    · show ((z : Nat) : Int) = ev (extend ρ s.nvars (z : Int)) (Lin.var s.nvars)
      rw [ev_var, new]

theorem symMul64Known_sound {ctx : Ctx} {s0 : State} {s : Sym} {x y : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symMul64Known s x y).2 st ∧
      EV.sem ρ' (symMul64Known s x y).2.nvars ((xa * xb) % M64) (.lin (symMul64Known s x y).1) := by
  have scaled (u : Row) (a b : Nat) (e : EV.sem ρ s.nvars b (.lin u)) :
      let d := symLow s (Lin.scale a u) M64
      ∃ σ, Carried ctx s0 ρ s σ d.2 st ∧ EV.sem σ d.2.nvars ((a * b) % M64) (.lin d.1) := by
    have eq : ev ρ (Lin.scale a u) = ((a * b : Nat) : Int) := by rw [ev_scale, ← e.2.1, Int.natCast_mul]
    obtain ⟨σ, c, r, br⟩ := symLow_sound (m := (M64 : Int)) H wf (bounded_scale a e.2.2)
      (by decide) (by rw [eq]; omega)
    exact ⟨σ, c, Nat.mod_lt _ (by decide), by rw [r, eq, Int.natCast_emod], br⟩
  unfold symMul64Known
  cases cx : constOf s.facts x <;> cases cy : constOf s.facts y <;> dsimp only
  · exact symMul64Cache_sound H wf xa xb hx hy
  · rw [← constOf_sound cy ρ H.facts, ← hy.2.1, Nat.mul_comm]
    exact scaled x xb xa hx
  · rw [← constOf_sound cx ρ H.facts, ← hx.2.1]
    exact scaled y xa xb hy
  · refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
    rw [ev_const, ← constOf_sound cx ρ H.facts, ← constOf_sound cy ρ H.facts,
        ← hx.2.1, ← hy.2.1, Int.natCast_emod, Int.natCast_mul]

theorem symMul64_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symMul64 s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa * xb) % M64) v := by
  unfold symMul64 at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  have := V.pure_ok h
  injection this with hp _
  injection hp with hv hs
  subst hv hs
  exact symMul64Known_sound H wf xa xb hx hy

theorem symAndVar_sound {ctx : Ctx} {s0 : State} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symAndVar s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAndVar at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hlt : xa &&& xb < M64 := by unfold M64 at *; exact Nat.and_lt_two_pow xa hy1
  have hmod : (xa &&& xb) % M64 = xa &&& xb := Nat.mod_eq_of_lt hlt
  rw [hmod]
  by_cases hbit : (isBit s.facts x && isBit s.facts y) = true
  · simp only [hbit, ite_true] at h
    have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
    simp only [Bool.and_eq_true, isBit] at hbit
    have g1 := plain_sound hbit.1.1 ρ H.facts
    have g2 := plain_sound hbit.1.2 ρ H.facts
    have g3 := plain_sound hbit.2.1 ρ H.facts
    have g4 := plain_sound hbit.2.2 ρ H.facts
    simp only [ev_sub, ev_const] at g2 g4
    obtain ⟨ρ', c', brv, erv⟩ := symAndBitKnown_sound H wf g1 (by omega) hx3 g3 (by omega) hy3
    refine ⟨ρ', c', hlt, ?_, brv⟩
    show ((xa &&& xb : Nat) : Int) = ev ρ' (symAndBitKnown s x y).1
    rw [erv, ← hx2, ← hy2]; simp
  · simp only [hbit, ite_false] at h
    by_cases hsm : Lin.same x y = true
    · simp only [hsm, ite_true] at h
      have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
      have es : x = y := Lin.same_iff.mp hsm
      subst es
      have hab : xa = xb := by omega
      subst hab
      refine ⟨ρ, Carried.here H wf, hlt, ?_, hx3⟩
      rw [Nat.and_self]; exact hx2
    · simp only [hsm, ite_false] at h
      cases hk : knownAnd x y s.known with
      | some v0 =>
        simp only [hk] at h
        have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
        rcases knownAnd_mem hk with m | m
        · obtain ⟨_, _, g⟩ := H.known _ m
          refine ⟨ρ, Carried.here H wf, hlt, ?_, bounded_var (wf.known _ m).1⟩
          rw [ev_var, g, ← hx2, ← hy2]; simp
        · obtain ⟨_, _, g⟩ := H.known _ m
          refine ⟨ρ, Carried.here H wf, hlt, ?_, bounded_var (wf.known _ m).1⟩
          rw [ev_var, g, ← hx2, ← hy2]; simp [Nat.and_comm]
      | none =>
        simp only [hk] at h
        have := V.pure_ok h; injection this with hp _; injection hp with hv hs; subst hv hs
        let z : Nat := xa &&& xb
        have new := extend_new ρ s.nvars (z : Int)
        have ag := extend_agree ρ s.nvars (z : Int)
        have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
        have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
        have bx1 := bounded_mono le hx3
        have by1 := bounded_mono le hy3
        have ex : ev (extend ρ s.nvars (z : Int)) x = xa := by rw [← ev_agree hx3 ag]; exact hx2.symm
        have ey : ev (extend ρ s.nvars (z : Int)) y = xb := by rw [← ev_agree hy3 ag]; exact hy2.symm
        have hle1 : z ≤ xa := Nat.and_le_left
        have hle2 : z ≤ xb := Nat.and_le_right
        refine ⟨_, Carried.fresh H wf (z : Int) _ (.and s.nvars x y) ?_ ⟨Nat.lt_succ_self _, bx1, by1⟩ ?_ ?_, hlt, by rw [ev_var, new], bv⟩
        · intro f m
          rcases List.mem_append.mp m with m | m
          · rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bv
              · exact bounded_sub (bounded_const _ _) bv
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · exact bounded_sub bx1 bv
              · exact bounded_sub by1 bv
          · exact bitWidthBound_wf (Nat.lt_succ_self _) f m
        · intro f m
          rcases List.mem_append.mp m with m | m
          · rcases List.mem_append.mp m with m | m
            · simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_var, new]; exact Int.natCast_nonneg _
              · rw [holds_iff, ev_sub, ev_const, ev_var, new]; unfold top M64 at *; omega
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl
              · rw [holds_iff, ev_sub, ev_var, new, ex]; omega
              · rw [holds_iff, ev_sub, ev_var, new, ey]; omega
          · exact bitWidthBound_holds
              (fun g mg => by rw [holds_iff, ← ev_agree (wf.facts g mg) ag, ← holds_iff]; exact H.facts g mg)
              ex.symm ey.symm new (fun k _ h2 => Nat.and_lt_two_pow xa h2) f m
        · exact ⟨by rw [ex]; exact Int.natCast_nonneg _, by rw [ey]; exact Int.natCast_nonneg _, by rw [new, ex, ey]; simp [z]⟩

theorem symAnd_sound {ctx : Ctx} {s0 : State} {oc : Option Contract} {s s' : Sym} {x y : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (halign : ∀ c, oc = some c → ∀ x0 a0, (x0, a0) ∈ c.aligns → 0 < a0 → ∀ r, c.regOf x0 = some r → ρ r % (a0 : Int) = 0)
    (harm : ∀ c, oc = some c → ρ RSP % ((if c.arm64 then 16 else 8 : Nat) : Int) = 0)
    (h : symAnd oc s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EV.sem ρ' s'.nvars ((xa &&& xb) % M64) v := by
  unfold symAnd at h
  cases hcx : constOf s.facts x with
  | some cx =>
    cases hcy : constOf s.facts y with
    | some cy =>
      simp only [hcx, hcy] at h
      have ex := constOf_sound hcx ρ H.facts
      have ey := constOf_sound hcy ρ H.facts
      have hx2 := hx.2.1
      have hy2 := hy.2.1
      have hnn : 0 ≤ cx ∧ 0 ≤ cy := ⟨by omega, by omega⟩
      simp only [hnn, ite_true] at h
      have := V.pure_ok h; injection this with hp _; injection hp with h1 h2; subst h1 h2
      have e1 : cx.toNat = xa := by omega
      have e2 : cy.toNat = xb := by omega
      refine ⟨ρ, Carried.here H wf, Nat.mod_lt _ (by decide), ?_, bounded_const _ _⟩
      rw [ev_const, e1, e2]
    | none =>
      simp only [hcx, hcy] at h
      have ex := constOf_sound hcx ρ H.facts
      have := symAndConst_sound halign harm h H wf xb xa hy (by rw [hx.2.1, ex])
      rwa [Nat.and_comm] at this
  | none =>
    cases hcy : constOf s.facts y with
    | some cy =>
      simp only [hcx, hcy] at h
      have ey := constOf_sound hcy ρ H.facts
      exact symAndConst_sound halign harm h H wf xa xb hx (by rw [hy.2.1, ey])
    | none =>
      simp only [hcx, hcy] at h
      exact symAndVar_sound h H wf xa xb hx hy

theorem rowWord32UpperAux_sound {ctx : Ctx} {s0 : State} {T : List Node} {known : List Known} {ρ : Nat → Int}
    (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T) :
    ∀ (cs : List Int) (i : Nat) {u : Int}, rowWord32UpperAux known cs i = some u →
      0 ≤ Arithmetic.dot cs (fun k => ρ (i + k)) ∧ Arithmetic.dot cs (fun k => ρ (i + k)) ≤ u
  | [], _, _, h => by simp only [rowWord32UpperAux, Option.some.injEq] at h; subst h; simp [Arithmetic.dot]
  | c :: cs, i, u, h => by
    simp only [rowWord32UpperAux] at h
    have shift_dot : Arithmetic.dot cs (fun k => ρ (i + (k + 1))) = Arithmetic.dot cs (fun k => ρ (i + 1 + k)) := by
      apply congrArg (Arithmetic.dot cs); funext k; congr 1; omega
    split at h
    next hc0 =>
      have hc : c = 0 := by simpa using hc0
      subst hc
      have ih := rowWord32UpperAux_sound hk cs (i + 1) h
      simp only [Arithmetic.dot, Int.zero_mul, Int.zero_add, shift_dot]
      exact ih
    next hc0 =>
      split at h
      · cases h
      next hok =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
        obtain ⟨hpos, hw⟩ := hok
        have hcne : c ≠ 0 := by simpa using hc0
        have hcpos : 0 < c := by omega
        cases hr : rowWord32UpperAux known cs (i + 1) with
        | none => simp [hr] at h
        | some rest =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          subst h
          have ih := rowWord32UpperAux_sound hk cs (i + 1) hr
          have ⟨hv0, hv1⟩ := inWord32_sound hk hw
          simp only [Arithmetic.dot, Nat.add_zero, shift_dot]
          have h1 : 0 ≤ c * ρ i := Int.mul_nonneg (by omega) hv0
          have h2 : c * ρ i ≤ c * (W32i - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega

theorem rowWord32Upper_sound {ctx : Ctx} {s0 : State} {T : List Node} {known : List Known} {ρ : Nat → Int}
    (hk : ∀ kn ∈ known, kn.holds ctx s0 ρ T) {r : Row} {u : Int} (h : rowWord32Upper known r = some u) :
    0 ≤ ev ρ r ∧ ev ρ r ≤ u := by
  unfold rowWord32Upper at h
  split at h
  · cases h
  · next hok =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
    cases ha : rowWord32UpperAux known r.coeff 0 with
    | none => simp [ha] at h
    | some v =>
      simp only [ha, Option.map_some, Option.some.injEq] at h
      subst h
      have ih := rowWord32UpperAux_sound hk r.coeff 0 ha
      have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
      rw [hfn] at ih
      simp only [ev]
      omega

theorem inRangeFast_sound {ctx : Ctx} {s0 : State} {s : Sym} {ρ : Nat → Int} {st : State} {r : Row}
    (H : Holds ctx s0 ρ s st) (h : inRangeFast s r = true) : 0 ≤ ev ρ r ∧ ev ρ r < M64 := by
  unfold inRangeFast at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hlo, hhi⟩ | hup
  · have a0 := plain_sound hlo ρ H.facts
    have a1 := plain_sound hhi ρ H.facts
    simp only [ev_sub, ev_const, M64] at a1 ⊢
    omega
  · cases hu : rowWord32Upper s.known r with
    | none => simp [hu] at hup
    | some u =>
      simp only [hu, decide_eq_true_eq] at hup
      have ⟨a0, a1⟩ := rowWord32Upper_sound H.known hu
      omega

theorem symPrim_sound {ctx : Ctx} {s0 : State} {f : String} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symPrim f s x y items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa xb : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) (hy : EV.sem ρ s.nvars xb (.lin y)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim f [xa, xb] = some z ∧ EV.sem ρ' s'.nvars z v := by
  have hf := H.facts
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hx1' : xa < M64 := hx1
  have sx := signed_ev ρ x
  have sy := signed_ev ρ y
  unfold M64 at hx1 hy1
  unfold symPrim at h
  split at h
  next hc =>
    dsimp only at h
    split at h
    next hraw =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      have ⟨_, hhi⟩ := inRangeFast_sound H hraw
      simp only [ev_add] at hhi
      have hlt : xa + xb < M64 := by unfold M64 at hhi ⊢; omega
      refine ⟨ρ, Carried.here H wf, (xa + xb) % M64, by simp only [prim]; rw [if_pos hc], Nat.mod_lt _ (by decide), ?_, bounded_add hx3 hy3⟩
      rw [Nat.mod_eq_of_lt hlt, Int.natCast_add, ev_add, hx2, hy2]
    next =>
      obtain ⟨w, r0, _, h⟩ := V.bind_ok h
      cases w with
      | true =>
        simp only [ite_true] at h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have hpos : (0 : Int) < (M64 : Int) := by decide
        have hnn : 0 ≤ ev ρ (Lin.add x y) := by rw [ev_add, ← hx2, ← hy2]; omega
        obtain ⟨ρ', hc', er, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (M64 : Int)) H wf
          (bounded_add hx3 hy3) hpos hnn
        refine ⟨ρ', hc', (xa + xb) % M64, by simp only [prim]; rw [if_pos hc], Nat.mod_lt _ (by decide), ?_, br⟩
        rw [er, ev_add, ← hx2, ← hy2, Int.natCast_emod, Int.natCast_add]
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
        unfold inRange at e1
        obtain ⟨_, r2, e2, e3⟩ := V.bind_ok e1
        have g1 := entail_sound e2 ρ hf
        have g2 := entail_sound e3 ρ hf
        simp only [ev_sub, ev_add, ev_const, top] at g1 g2
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        refine ⟨ρ, Carried.here H wf, (xa + xb) % M64, by simp only [prim]; rw [if_pos hc], ?_, ?_, bounded_add (bounded_signed hx3) (bounded_signed hy3)⟩
        · exact Nat.mod_lt _ (by decide)
        · rw [ev_add]; unfold M64; omega
  next hc =>
    split at h
    next hc2 =>
      dsimp only at h
      split at h
      next hraw =>
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have ⟨hlo, hhi⟩ := inRangeFast_sound H hraw
        simp only [ev_sub] at hlo hhi
        have hbmod : xb % M64 = xb := Nat.mod_eq_of_lt (by unfold M64; exact hy1)
        refine ⟨ρ, Carried.here H wf, (xa + (M64 - xb % M64)) % M64, by simp only [prim]; rw [if_neg hc, if_pos hc2], Nat.mod_lt _ (by decide), ?_, bounded_sub hx3 hy3⟩
        rw [hbmod, ev_sub, ← hx2, ← hy2]; unfold M64 at hhi ⊢; omega
      next =>
        obtain ⟨w, r0, _, h⟩ := V.bind_ok h
        cases w with
        | true =>
          simp only [ite_true] at h
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have hpos : (0 : Int) < (M64 : Int) := by decide
          have hnn : 0 ≤ ev ρ (Lin.add (Lin.sub x y) (Lin.const (M64 : Int))) := by
            rw [ev_add, ev_sub, ev_const, ← hx2, ← hy2]; unfold M64; omega
          obtain ⟨ρ', hc', er, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := (M64 : Int)) H wf
            (bounded_add (bounded_sub hx3 hy3) (bounded_const s.nvars _)) hpos hnn
          refine ⟨ρ', hc', (xa + (M64 - xb % M64)) % M64, by simp only [prim]; rw [if_neg hc, if_pos hc2], Nat.mod_lt _ (by decide), ?_, br⟩
          rw [er, ev_add, ev_sub, ev_const, ← hx2, ← hy2]
          have hbmod : xb % M64 = xb := Nat.mod_eq_of_lt (by unfold M64; exact hy1)
          rw [hbmod, Int.natCast_emod]
          have hcast : ((xa + (M64 - xb) : Nat) : Int) = (xa : Int) - (xb : Int) + (M64 : Int) := by
            unfold M64; omega
          rw [hcast]
        | false =>
          simp only [Bool.false_eq_true, ite_false] at h
          obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
          unfold inRange at e1
          obtain ⟨_, r2, e2, e3⟩ := V.bind_ok e1
          have g1 := entail_sound e2 ρ hf
          have g2 := entail_sound e3 ρ hf
          simp only [ev_sub, ev_const, top] at g1 g2
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          refine ⟨ρ, Carried.here H wf, (xa + (M64 - xb % M64)) % M64, by simp only [prim]; rw [if_neg hc, if_pos hc2], ?_, ?_, bounded_sub hx3 (bounded_signed hy3)⟩
          · exact Nat.mod_lt _ (by decide)
          · rw [ev_sub]; unfold M64; omega
    next hc2 =>
      split at h
      next hc3 =>
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        have fe : f = "equal" := by simpa using hc3
        subst fe
        refine ⟨ρ, Carried.here H wf, (if xa % M64 = xb % M64 then 1 else 0), by simp [prim], ?_, hx3, hy3⟩
        unfold M64
        rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1, ← hx2, ← hy2]
        simp only [Int.natCast_inj]
      next hc3 =>
        split at h
        next hc4 =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with h1 h2
          subst h1 h2
          have fe : f = "below" := by simpa using hc4
          subst fe
          refine ⟨ρ, Carried.here H wf, (if xa % M64 < xb % M64 then 1 else 0), by simp [prim], ?_, hx3, hy3⟩
          unfold M64
          rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1, ← hx2, ← hy2]
          simp only [Int.ofNat_lt]
        next hc4 =>
          split at h
          next hc5 =>
            have fe : f = "shl64" := by simpa using hc5
            subst fe
            cases hk : constOf s.facts y with
            | none => simp only [hk] at h; exact (refuse_ok h).elim
            | some k =>
              simp only [hk] at h
              split at h
              next hk2 =>
                have yk : (xb : Int) = k := by rw [hy2]; exact constOf_sound hk ρ hf
                have e : xb = k.toNat := by omega
                subst e
                have k64 : k.toNat < 64 := by omega
                have cast : ((2 ^ k.toNat : Nat) : Int) = (2 : Int) ^ k.toNat := by simp
                have castm : ((2 ^ (64 - k.toNat) : Nat) : Int) = (2 : Int) ^ (64 - k.toNat) := by simp
                have full : 2 ^ (64 - k.toNat) * 2 ^ k.toNat = M64 := by
                  rw [← Nat.pow_add, show 64 - k.toNat + k.toNat = 64 by omega]; rfl
                split at h
                · next hkw =>
                  have hkw' := Bool.and_eq_true_iff.mp hkw
                  have hk32 : k.toNat ≤ 32 := by have := decide_eq_true_eq.mp hkw'.1; omega
                  have ⟨_, hlt⟩ := isWord32Row_sound H hkw'.2
                  have hxa32 : xa < 2 ^ 32 := Int.ofNat_lt.mp (by rw [hx2]; unfold W32i at hlt; simpa using hlt)
                  have small : xa < 2 ^ (64 - k.toNat) := Nat.lt_of_lt_of_le hxa32 (Nat.pow_le_pow_right (by decide) (by omega))
                  obtain ⟨kept, rest1, ek, h⟩ := V.bind_ok h
                  have ekept : kept = true := by
                    have := V.pure_ok ek; simp only [Prod.mk.injEq] at this; exact this.1
                  subst ekept
                  simp only [if_true] at h
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with h1 h2
                  subst h1 h2
                  have lt : xa * 2 ^ k.toNat < M64 := by
                    rw [← full]; exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
                  refine ⟨ρ, Carried.here H wf, (xa <<< k.toNat) % M64, by simp [prim], Nat.mod_lt _ (by decide), ?_, bounded_scale _ hx3⟩
                  rw [ev_scale, ← hx2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt, Int.natCast_mul, cast, Int.mul_comm]
                · next =>
                  obtain ⟨kept, rest1, ek, h⟩ := V.bind_ok h
                  cases kept with
                  | true =>
                    -- the number is shown to be small enough: the doublings stay below 2^64
                    have g2 := staysBelow_sound ek ρ hf
                    simp only [if_true] at h
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with h1 h2
                    subst h1 h2
                    have small : xa < 2 ^ (64 - k.toNat) := by
                      have : ((xa : Nat) : Int) < ((2 ^ (64 - k.toNat) : Nat) : Int) := by rw [castm, hx2]; omega
                      exact Int.ofNat_lt.mp this
                    have lt : xa * 2 ^ k.toNat < M64 := by
                      rw [← full]; exact Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (by decide))
                    refine ⟨ρ, Carried.here H wf, (xa <<< k.toNat) % M64, by simp [prim], Nat.mod_lt _ (by decide), ?_, bounded_scale _ hx3⟩
                    rw [ev_scale, ← hx2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt, Int.natCast_mul, cast, Int.mul_comm]
                  | false =>
                    -- else: so many doublings of the remainder by 2^(64 - k)
                    simp only [Bool.false_eq_true, if_false] at h
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with h1 h2
                    subst h1 h2
                    have pos : (0 : Int) < 2 ^ (64 - k.toNat) := Int.pow_pos (by decide)
                    obtain ⟨ρ', hc, er, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 2 ^ (64 - k.toNat)) H wf hx3 pos (by rw [← hx2]; omega)
                    refine ⟨ρ', hc, (xa <<< k.toNat) % M64, by simp [prim], Nat.mod_lt _ (by decide), ?_, bounded_scale _ br⟩
                    rw [ev_scale, er, ← hx2, Nat.shiftLeft_eq, ← full, Nat.mul_mod_mul_right, Int.natCast_mul, cast, Int.natCast_emod, castm,
                      Int.mul_comm]
              next => exact (refuse_ok h).elim
          next hc5 =>
            split at h
            next hc6 =>
              have fe : f = "shr64" := by simpa using hc6
              subst fe
              cases hk : constOf s.facts y with
              | none => simp only [hk] at h; exact (refuse_ok h).elim
              | some k =>
                simp only [hk] at h
                split at h
                next hk2 =>
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with h1 h2
                  subst h1 h2
                  have yk : (xb : Int) = k := by rw [hy2]; exact constOf_sound hk ρ hf
                  have e : xb = k.toNat := by omega
                  subst e
                  have pos : (0 : Int) < 2 ^ k.toNat := Int.pow_pos (by decide)
                  obtain ⟨ρ', c, hq, bq⟩ := symQuot_sound (ctx := ctx) (s0 := s0) H wf hx3 pos (by rw [← hx2]; omega)
                  have cast : ((2 ^ k.toNat : Nat) : Int) = (2 : Int) ^ k.toNat := by simp
                  refine ⟨ρ', c, (xa % M64) >>> k.toNat, by simp [prim], ?_, ?_, bq⟩
                  · rw [Nat.mod_eq_of_lt hx1', Nat.shiftRight_eq_div_pow]
                    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx1'
                  · rw [hq, ← hx2, Nat.mod_eq_of_lt hx1', Nat.shiftRight_eq_div_pow, Int.natCast_ediv, cast]
                next => exact (refuse_ok h).elim
            next hc6 =>
              split at h
              next hc7 =>
                have fe : f = "and64" := by simpa using hc7
                subst fe
                obtain ⟨ρ', c, hsem⟩ := symAnd_sound (fun _ hc => by cases hc) (fun _ hc => by cases hc) h H wf xa xb ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
                exact ⟨ρ', c, (xa &&& xb) % M64, by simp [prim], hsem⟩
              next =>
                split at h
                next hc8 =>
                  have fe : f = "sub8" := by simpa using hc8
                  subst fe
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with h1 h2
                  subst h1 h2
                  obtain ⟨ρ1, c1, e1, b1⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256) H wf hy3 (by decide) (by rw [← hy2]; omega)
                  have ex : ev ρ1 x = ev ρ x := (ev_agree hx3 c1.agree).symm
                  obtain ⟨ρ2, c2, e2, b2⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256)
                    (x := Lin.sub (Lin.add x (Lin.const 256)) (symLow s y 256).1)
                    c1.holds c1.wf (bounded_sub (bounded_add (bounded_mono c1.mono hx3) (bounded_const _ _)) b1)
                    (by decide) (by
                      rw [ev_sub, ev_add, ev_const, ex, e1, ← hx2]
                      have := Int.emod_lt_of_pos (ev ρ y) (show (0 : Int) < 256 by decide)
                      omega)
                  refine ⟨ρ2, c1.then c2, (xa + (256 - xb % 256)) % 256, by simp [prim], ?_, ?_, b2⟩
                  · have := Nat.mod_lt (xa + (256 - xb % 256)) (show 0 < 256 by decide)
                    unfold M64; omega
                  · rw [e2, ev_sub, ev_add, ev_const, ex, e1, ← hx2, ← hy2]
                    omega
                next =>
                  split at h
                  next hc9 =>
                    have fe : f = "setlow8" := by simpa using hc9
                    subst fe
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with h1 h2
                    subst h1 h2
                    obtain ⟨ρ1, c1, e1, b1⟩ := symQuot_sound (ctx := ctx) (s0 := s0) (m := 256) H wf hx3 (by decide) (by rw [← hx2]; omega)
                    have ey : ev ρ1 y = ev ρ y := (ev_agree hy3 c1.agree).symm
                    obtain ⟨ρ2, c2, e2, b2⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256) (x := y) c1.holds c1.wf
                      (bounded_mono c1.mono hy3) (by decide) (by rw [ey, ← hy2]; omega)
                    have eq : ev ρ2 (symQuot s x 256).1 = ev ρ1 (symQuot s x 256).1 := (ev_agree b1 c2.agree).symm
                    refine ⟨ρ2, c1.then c2, xa % M64 / 256 * 256 + xb % 256, by simp [prim], ?_, ?_,
                      bounded_add (bounded_scale _ (bounded_mono c2.mono b1)) b2⟩
                    · unfold M64; omega
                    · rw [ev_add, ev_scale, eq, e1, e2, ey, ← hx2, ← hy2]
                      unfold M64; omega
                  next => exact (refuse_ok h).elim

theorem M64_cast : (M64 : Int) = 2 ^ 64 := by decide

/-- `on16`: in a function for AArch64 the stack pointer is a multiple of 16 where it is a multiple of 16 away
from where it was at the function's entry (there the caller has seen to it that it is one). So the
processor does not fault, and the value is the stack pointer. -/
theorem symOn16_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {x : Row} {v : EV}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symOn16 ctx s x items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim "on16" [xa] = some z ∧ EV.sem ρ' s'.nvars z v := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  unfold symOn16 at h
  cases hc : Lin.isConst (Lin.sub x (Lin.var RSP)) with
  | none => simp only [hc] at h; exact (refuse_ok h).elim
  | some c =>
    simp only [hc] at h
    split at h
    next hcond =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have e := ev_isConst (ρ := ρ) hc
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at e
      have al := E.aligned hcond.1
      have hz : xa % 16 = 0 := by omega
      exact ⟨ρ, Carried.here H wf, xa, by simp [prim, hz], hx1, hx2, hx3⟩
    next => exact (refuse_ok h).elim

/-- A primitive of one number: what the verifier holds for it is what the account says of it; and it is no
reading of memory. -/
theorem symPrim1_sound {ctx : Ctx} {s0 : State} {f : String} {s s' : Sym} {x : Row} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symPrim1 f s x items = .ok ((v, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (xa : Nat) (hx : EV.sem ρ s.nvars xa (.lin x)) :
    memSize f = none ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∃ z, prim f [xa] = some z ∧ EV.sem ρ' s'.nvars z v := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hx1' : xa < M64 := hx1
  unfold symPrim1 at h
  split at h
  next hc =>
    have fe : f = "low32" := by simpa using hc
    subst fe
    have := V.pure_ok h
    injection this with hp _
    injection hp with h1 h2
    subst h1 h2
    obtain ⟨ρ', c, hr, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 2 ^ 32) H wf hx3 (by decide) (by rw [← hx2]; omega)
    refine ⟨by decide, ρ', c, xa % 2 ^ 32, by simp [prim], Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx1', ?_, br⟩
    rw [hr, ← hx2]; omega
  next =>
    split at h
    next hc =>
      have fe : f = "low8" := by simpa using hc
      subst fe
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      obtain ⟨ρ', c, hr, br⟩ := symLow_sound (ctx := ctx) (s0 := s0) (m := 256) H wf hx3 (by decide) (by rw [← hx2]; omega)
      refine ⟨by decide, ρ', c, xa % 256, by simp [prim], Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx1', ?_, br⟩
      rw [hr, ← hx2]; omega
    next => exact (refuse_ok h).elim

theorem flagVal_none_regOf {bind : Bind} {n : String} {r : Nat} {s : State} (h : regOf bind n = some r) :
    flagVal s n = none := by
  have no : ∀ s, isRegisterLetter s = false → regIndex s = none → regOf bind s ≠ some r := by
    intro s h1 h2 he; unfold regOf at he; rw [h1] at he; simp [h2] at he
  unfold flagVal
  by_cases h1 : n = "zf"
  · subst h1; exact absurd h (no "zf" (by decide) (by decide))
  by_cases h2 : n = "nzf"
  · subst h2; exact absurd h (no "nzf" (by decide) (by decide))
  by_cases h3 : n = "cf"
  · subst h3; exact absurd h (no "cf" (by decide) (by decide))
  by_cases h4 : n = "ncf"
  · subst h4; exact absurd h (no "ncf" (by decide) (by decide))
  by_cases h5 : n = "hi"
  · subst h5; exact absurd h (no "hi" (by decide) (by decide))
  by_cases h6 : n = "nhi"
  · subst h6; exact absurd h (no "nhi" (by decide) (by decide))
  simp [h1, h2, h3, h4, h5, h6]

theorem symValue_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (hlw : LoadWordOk E) (bind : Bind) :
    ∀ (e : Expr) {s s' : Sym} {v : EV} {items rest : Items} {ρ : Nat → Int} {st : State},
    symValue ctx bind s e items = .ok ((v, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    ∃ ρ' x, Carried ctx s0 ρ s ρ' s' st ∧ value (ctx.contract.perm ctx.pieces s0) bind st e = some x ∧ EV.sem ρ' s'.nvars x v
  | .number n, s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    split at h
    next hn =>
      have := V.pure_ok h
      injection this with hp _
      injection hp with h1 h2
      subst h1 h2
      exact ⟨ρ, n, Carried.here H wf, by simp [value], by unfold M64; exact hn, by simp, bounded_const _ _⟩
    next => exact (refuse_ok h).elim
  | .lane _ _, s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    exact (refuse_ok h).elim
  | .name n, s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    split at h
    next hletter =>
      cases hb : (bind.lookup n).bind readInt with
      | none => simp only [hb] at h; exact (refuse_ok h).elim
      | some i =>
        simp only [hb] at h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        refine ⟨ρ, (i % (M64 : Int)).toNat, Carried.here H wf, by simp [value, hletter, hb], ?_, ?_, bounded_const _ _⟩
        · rw [M64_cast]; unfold M64; omega
        · rw [ev_const, M64_cast]; omega
    next hletter =>
      cases hr : ctx.regOf bind n with
      | none => simp only [hr] at h; exact (refuse_ok h).elim
      | some r =>
        simp only [hr] at h
        have := V.pure_ok h
        injection this with hp _
        injection hp with h1 h2
        subst h1 h2
        obtain ⟨hr', lt⟩ := Ctx.regOf_some hr
        exact ⟨ρ, st.reg r, Carried.here H wf, by simp [value, hletter, hr', flagVal_none_regOf hr'], H.small r, H.reg r lt, wf.reg r lt⟩
  | .call f [a, b], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ1, xa, c1, va, sa⟩ := symValue_sound E hlw bind a e1 H wf
    obtain ⟨ρ2, xb, c2, vb, sb⟩ := symValue_sound E hlw bind b e2 c1.holds c1.wf
    have sa2 := EV.sem_agree sa c2.agree c2.mono
    cases x with
    | equal _ _ => exact (refuse_ok h).elim
    | below _ _ => exact (refuse_ok h).elim
    | lin x =>
      cases y with
      | equal _ _ => exact (refuse_ok h).elim
      | below _ _ => exact (refuse_ok h).elim
      | lin y =>
        simp only at h
        cases hm : memSize f with
        | some size =>
          simp only [hm] at h
          have sx := signed_ev ρ2 x
          have sy := signed_ev ρ2 y
          have hx1 := sa2.1
          have hy1 := sb.1
          unfold M64 at hx1 hy1
          have hmod : (((xa + (xb + 0)) % M64 : Nat) : Int) % 2 ^ 64 = ev ρ2 (Lin.add (signed x) (signed y)) % 2 ^ 64 := by
            rw [ev_add]; unfold M64; have := sa2.2.1; have := sb.2.1; omega
          obtain ⟨ρ3, c3, al, sv⟩ := symLoad_sound E hlw h c2.holds c2.wf (bounded_add (bounded_signed sa2.2.2) (bounded_signed sb.2.2))
            ((xa + (xb + 0)) % M64) (Nat.mod_lt _ (by decide)) hmod
          exact ⟨ρ3, _, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, sumList, al, if_true], sv⟩
        | none =>
          simp only [hm] at h
          split at h
          next hor =>
            have fe : f = "or64" := by simpa using hor
            obtain ⟨ρ3, c3, lt, sem⟩ := symOr_sound h c2.holds c2.wf xa xb sa2 sb
            have hz : prim f [xa, xb] = some ((xa ||| xb) % M64) := by rw [fe]; simp [prim]
            have hnd : (f == "data") = false := by rw [fe]; decide
            refine ⟨ρ3, (xa ||| xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz, hnd, Bool.false_eq_true, if_false], ?_⟩
            rw [Nat.mod_eq_of_lt lt]; exact sem
          next =>
            split at h
            next hand =>
              have fe : f = "and64" := by simpa using hand
              obtain ⟨ρ3, c3, sem⟩ := symAnd_sound
                (fun c hc x0 a0 hm0 ha0 r hr => by injection hc with hc; subst hc; rw [c2.holds.entry r (argRegs_lt (regOfIn_mem x0 ctx.contract.args ctx.contract.argRegs r hr))]; exact_mod_cast E.align hm0 ha0 hr)
                (fun c hc => by injection hc with hc; subst hc; rw [c2.holds.entry RSP ctx.rsp_lt]; exact_mod_cast E.alignedSp)
                h c2.holds c2.wf xa xb sa2 sb
              have hz : prim f [xa, xb] = some ((xa &&& xb) % M64) := by rw [fe]; simp [prim]
              have hnd : (f == "data") = false := by rw [fe]; decide
              exact ⟨ρ3, (xa &&& xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz, hnd, Bool.false_eq_true, if_false], sem⟩
            next =>
              split at h
              next hxor =>
                have fe : f = "xor64" := by simpa using hxor
                obtain ⟨ρ3, c3, lt, sem⟩ := symXor_sound h c2.holds c2.wf xa xb sa2 sb
                have hz : prim f [xa, xb] = some ((xa ^^^ xb) % M64) := by rw [fe]; simp [prim]
                have hnd : (f == "data") = false := by rw [fe]; decide
                refine ⟨ρ3, (xa ^^^ xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz, hnd, Bool.false_eq_true, if_false], ?_⟩
                rw [Nat.mod_eq_of_lt lt]; exact sem
              next =>
                split at h
                next hmul =>
                  have fe : f = "mul64" := by simpa using hmul
                  obtain ⟨ρ3, c3, sem⟩ := symMul64_sound h c2.holds c2.wf xa xb sa2 sb
                  have hz : prim f [xa, xb] = some ((xa * xb) % M64) := by rw [fe]; simp [prim]
                  have hnd : (f == "data") = false := by rw [fe]; decide
                  exact ⟨ρ3, (xa * xb) % M64, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz, hnd, Bool.false_eq_true, if_false], sem⟩
                next =>
                  obtain ⟨ρ3, c3, z, hz, sz⟩ := symPrim_sound h c2.holds c2.wf xa xb sa2 sb
                  have hnd : (f == "data") = false := by
                    cases hd : (f == "data") with
                    | false => rfl
                    | true => have fe : f = "data" := by simpa using hd
                              rw [fe] at hz; simp [prim] at hz
                  exact ⟨ρ3, z, (c1.then c2).then c3, by simp only [value, values, va, vb, hm, hz, hnd, Bool.false_eq_true, if_false], sz⟩
  | .call f [], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    exact (refuse_ok h).elim
  | .call f [a], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, xa, c1, va, sa⟩ := symValue_sound E hlw bind a e1 H wf
    cases x with
    | equal _ _ => exact (refuse_ok h).elim
    | below _ _ => exact (refuse_ok h).elim
    | lin x =>
      simp only at h
      split at h
      next hdta =>
        -- `data(I)`: the address of a place in the file's data
        have fe : f = "data" := by simpa using hdta
        obtain ⟨hx1, hx2, hx3⟩ := sa
        unfold symData at h
        split at h
        next hpiece =>
          -- (the instruction takes the address in the data of the function's own file)
          cases hc : Lin.isConst x with
          | none => simp only [hc] at h; exact (refuse_ok h).elim
          | some c =>
            simp only [hc] at h
            by_cases hin : 0 ≤ c ∧ c < (ctx.data.length : Int)
            · rw [if_pos hin] at h
              have := V.pure_ok h
              injection this with hp _
              injection hp with hv hs
              subst hv hs
              have hd : ctx.data ≠ [] := by
                intro e
                rw [e] at hin
                simp only [List.length_nil] at hin
                omega
              obtain ⟨k, _, hk, _, _⟩ := Ctx.data_piece hd
              have hpb : pieceOf bind = some k := hpiece.trans hk
              have ec := ev_isConst (ρ := ρ1) hc
              have fit := E.data_fits hd
              have pin := c1.holds.data
              have pin1 : ρ1 (dataVar ctx) = ctx.own s0 := pin.1
              rw [Ctx.own_eq hk] at fit pin1
              refine ⟨ρ1, (st.data k + sumList [xa]) % M64, c1, by simp [value, values, va, memSize, fe, hpb], Nat.mod_lt _ (by decide), ?_,
                bounded_add (bounded_var (x := dataVar ctx) c1.wf.base) (bounded_const _ _)⟩
              rw [ev_add, ev_var, ev_const, pin1, pin.2]
              simp only [sumList]
              unfold M64 at *
              omega
            · rw [if_neg hin] at h; exact (refuse_ok h).elim
        next => exact (refuse_ok h).elim
      next hnd0 =>
        have hnd : (f == "data") = false := by simpa using hnd0
        split at h
        next hon =>
          -- `on16(sp)`: the stack pointer as the base of a load or store
          have fe : f = "on16" := by simpa using hon
          obtain ⟨ρ2, c2, z, hz, sz⟩ := symOn16_sound E h c1.holds c1.wf xa sa
          subst fe
          have hm : memSize "on16" = none := by decide
          exact ⟨ρ2, z, c1.then c2, by simp only [value, values, va, hm, hz, hnd, Bool.false_eq_true, if_false], sz⟩
        next =>
          obtain ⟨hm, ρ2, c2, z, hz, sz⟩ := symPrim1_sound h c1.holds c1.wf xa sa
          exact ⟨ρ2, z, c1.then c2, by simp only [value, values, va, hm, hz, hnd, Bool.false_eq_true, if_false], sz⟩
  | .call f [a, b, c], s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h1⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h2⟩ := V.bind_ok h1
    obtain ⟨⟨z, s3⟩, r3, e3, h3⟩ := V.bind_ok h2
    obtain ⟨ρ1, xa, c1, va, sa⟩ := symValue_sound E hlw bind a e1 H wf
    obtain ⟨ρ2, xb, c2, vb, sb⟩ := symValue_sound E hlw bind b e2 c1.holds c1.wf
    obtain ⟨ρ3, xc, c3, vc, sc⟩ := symValue_sound E hlw bind c e3 c2.holds c2.wf
    cases x with
    | equal _ _ | below _ _ => exact (refuse_ok h3).elim
    | lin rx =>
      cases y with
      | equal _ _ | below _ _ => exact (refuse_ok h3).elim
      | lin ry =>
        cases z with
        | equal _ _ | below _ _ => exact (refuse_ok h3).elim
        | lin rz =>
          simp only at h3
          split at h3
          · next hf =>
            have fe : f = "set16" := by simpa using hf
            subst fe
            cases hcx : Lin.isConst rx with
            | none => simp only [hcx] at h3; exact (refuse_ok h3).elim
            | some cx =>
              cases hcy : Lin.isConst ry with
              | none => simp only [hcx, hcy] at h3; exact (refuse_ok h3).elim
              | some cy =>
                cases hcz : Lin.isConst rz with
                | none => simp only [hcx, hcy, hcz] at h3; exact (refuse_ok h3).elim
                | some cz =>
                  simp only [hcx, hcy, hcz] at h3
                  split at h3
                  · next hcond =>
                    have := V.pure_ok h3
                    injection this with hp _
                    injection hp with hv hs
                    subst hv hs
                    have hxa : (xa : Int) = cx := sa.2.1.trans (ev_isConst hcx)
                    have hxb : (xb : Int) = cy := sb.2.1.trans (ev_isConst hcy)
                    have hxc : (xc : Int) = cz := sc.2.1.trans (ev_isConst hcz)
                    have exa : cx.toNat = xa := by omega
                    have exb : cy.toNat = xb := by omega
                    have exc : cz.toNat = xc := by omega
                    let v0 := (xa % M64 - ((xa % M64 / 2 ^ xc) % 65536) * 2 ^ xc + (xb % 65536) * 2 ^ xc) % M64
                    have hm : memSize "set16" = none := by decide
                    have hnd : ("set16" == "data") = false := by decide
                    have hp' : prim "set16" [xa, xb, xc] = some v0 := by simp [prim, v0]
                    refine ⟨ρ3, v0, c1.then (c2.then c3), ?_, Nat.mod_lt _ (by decide), by simp [ev_const, v0, exa, exb, exc], bounded_const _ _⟩
                    simp only [value, values, va, vb, vc, hm, hp', hnd, Bool.false_eq_true, ite_false]
                  · exact (refuse_ok h3).elim
          · exact (refuse_ok h3).elim
  | .call f (_ :: _ :: _ :: _ :: _), s, s', v, items, rest, ρ, st, h, H, wf => by
    simp only [symValue] at h
    exact (refuse_ok h).elim

/-! ## A statement of an effect -/

theorem Holds.setZf {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (f : Flag) (b : Bool) (hf : f.holds ρ b) : Holds ctx s0 ρ { s with zf := f } { st with zf := b } :=
  ⟨H.entry, H.data, H.reg, H.small, hf, H.cf, H.frame, H.frameW, H.frameB, H.frameRuns, H.facts, H.bytes, H.spec, H.mem, H.wrote, H.words, H.known, H.range, H.vecIntact, H.muts, H.mutBytes⟩

theorem Holds.setCf {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (f : Flag) (b : Bool) (hf : f.holds ρ b) : Holds ctx s0 ρ { s with cf := f } { st with cf := b } :=
  ⟨H.entry, H.data, H.reg, H.small, H.zf, hf, H.frame, H.frameW, H.frameB, H.frameRuns, H.facts, H.bytes, H.spec, H.mem, H.wrote, H.words, H.known, H.range, H.vecIntact, H.muts, H.mutBytes⟩

theorem WF.setZf {s : Sym} (wf : WF ctx s) (f : Flag) (hb : f.bounded s.nvars) : WF ctx { s with zf := f } :=
  ⟨wf.base, wf.reg, hb, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote, wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known, wf.range, wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩

theorem WF.setCf {s : Sym} (wf : WF ctx s) (f : Flag) (hb : f.bounded s.nvars) : WF ctx { s with cf := f } :=
  ⟨wf.base, wf.reg, wf.zf, hb, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec, wf.wrote, wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known, wf.range, wf.muts, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩

theorem Holds.put {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (r x : Nat) (xr : Row) (hx : x < M64) (hxr : (x : Int) = ev ρ xr) : Holds ctx s0 ρ (s.put r xr) (setReg st r x) where
  range := H.range
  vecIntact := H.vecIntact
  muts := H.muts
  mutBytes := H.mutBytes
  entry := H.entry
  data := H.data
  reg r' hr' := by
    simp only [Sym.put, setReg]
    split
    · rw [Nat.mod_eq_of_lt hx]; exact hxr
    · exact H.reg r' hr'
  small r' := by
    simp only [setReg]
    split
    · exact Nat.mod_lt _ (by decide)
    · exact H.small r'
  zf := H.zf
  cf := H.cf
  frame := H.frame
  frameW := H.frameW
  frameB := H.frameB
  frameRuns := H.frameRuns
  facts := H.facts
  bytes := H.bytes
  spec := H.spec
  mem := H.mem
  wrote := H.wrote
  words := H.words
  known := H.known

theorem WF.put {s : Sym} (wf : WF ctx s) (r : Nat) (xr : Row) (hb : bounded s.nvars xr) : WF ctx (s.put r xr) where
  range := wf.range
  muts := wf.muts
  mutBytes := wf.mutBytes
  noMutWrote := wf.noMutWrote
  noMutWroteW := wf.noMutWroteW
  noMutRange := wf.noMutRange
  base := wf.base
  reg r' hr' := by
    simp only [Sym.put]
    split
    · exact hb
    · exact wf.reg r' hr'
  zf := wf.zf
  cf := wf.cf
  frame := wf.frame
  frameW := wf.frameW
  frameB := wf.frameB
  frameRuns := wf.frameRuns
  facts := wf.facts
  bytes := wf.bytes
  spec := wf.spec
  wrote := wf.wrote
  words := wf.words.mono rfl rfl rfl (Nat.le_refl _)
  known := wf.known

theorem Flag.equal_holds {ρ : Nat → Int} {a b : Row} {x : Nat} (h : x = if ev ρ a = ev ρ b then 1 else 0) :
    (Flag.equal a b).holds ρ (x != 0) := by
  simp only [Flag.holds]
  by_cases e : ev ρ a = ev ρ b <;> simp [h, e]

theorem Flag.below_holds {ρ : Nat → Int} {a b : Row} {x : Nat} (h : x = if ev ρ a < ev ρ b then 1 else 0) :
    (Flag.below a b).holds ρ (x != 0) := by
  simp only [Flag.holds]
  by_cases e : ev ρ a < ev ρ b <;> simp [h, e]

/-- Eight bytes of the frame written. -/
theorem Holds.write {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (c : Int) (h1 : -(ctx.contract.stack : Int) ≤ c) (h2 : c + 8 ≤ 0)
    (a : Nat) (ha : (a : Int) = (s0.reg RSP : Int) + c) (x : Nat) (xr : Row) (hx : x < M64) (hxr : (x : Int) = ev ρ xr) :
    Holds ctx s0 ρ { s with spill := [],
                            frame := (c, xr) :: s.frame.filter fun (o, _) => decide (o + 8 ≤ c) || decide (c + 8 ≤ o),
                            frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ c) || decide (c + 8 ≤ o),
                            frameB := s.frameB.filter fun (o, _) => decide (o + 1 ≤ c) || decide (c + 8 ≤ o),
                            frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ c) || decide (c + 8 ≤ fr.off),
                            muts := dropFrameMutsOverlap s.muts c 8 }
      { st with mem := store st.mem a x 8 } where
  frameRuns fr m := by
    obtain ⟨m, apart⟩ := List.mem_filter.mp m
    obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H.frameRuns fr m
    have hst := E.stackAt
    simp only [Bool.or_eq_true, decide_eq_true_eq] at apart
    refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
    · have hbound : k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := by
        have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk)
        simp only [FrameRun.byteLen]; rw [Nat.succ_mul] at this; exact this
      show CallValue ctx s0 ρ _ (.int (load (store st.mem a x 8) _ fr.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact hfrv k hk
    · rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact hfrb o bd hbm hole
  range rg hrg := by
    obtain ⟨name, r, n, params, bx, bb, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := H.range rg hrg
    refine ⟨name, r, n, params, bx, bb, hi, g1, g2, heb, g3, g4, gv, (fun j hj1 hj2 => ?_), (fun o bd hbm hon hfs hle => ?_)⟩
    · have hs := E.stack
      have ho := (E.out (List.mem_of_getElem? g1)).2
      have hbound : j * rg.elemBytes + rg.elemBytes ≤ hi * rg.elemBytes := by
        have := Nat.mul_le_mul_right rg.elemBytes (Nat.succ_le_of_lt hj2); rw [Nat.succ_mul] at this; exact this
      show Value ctx.defs _ bb (.int (load (store st.mem a x 8) (s0.reg r + j * rg.elemBytes) rg.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact g5 j hj1 hj2
    · have hs := E.stack
      have ho := (E.out (List.mem_of_getElem? g1)).2
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact g6 o bd hbm hon hfs hle
  vecIntact := H.vecIntact
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  bytes := H.bytes
  spec := H.spec
  frame o v m := by
    have hs := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    simp only [List.mem_cons] at m
    rcases m with heq | m
    · injection heq with e1 e2
      subst e1 e2
      refine ⟨by omega, h2, ?_⟩
      have : ((s0.reg RSP : Int) + o).toNat = a := by omega
      rw [this, load_store_same _ _ _ _ (by rw [pow8]; exact hx)]
      exact hxr
    · obtain ⟨m, hk⟩ := List.mem_filter.mp m
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
      obtain ⟨g1, g2, g3⟩ := H.frame o v m
      refine ⟨g1, g2, ?_⟩
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact g3
  frameW o i m := by
    have hs := E.stackAt
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨g1, g2, g3⟩ := H.frameW o i m
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  frameB o v m := by
    have hs := E.stackAt
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨g1, g2, g3⟩ := H.frameB o v m
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  mem x' hx' ho := by
    have hs := E.stack
    have hle := Contract.stack_le_stackAt ctx.contract s0
    simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx'
    show store st.mem a x 8 x' = s0.mem x'
    rw [store_other _ _ _ _ _ (by omega)]
    apply H.mem _ _ ho
    simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact hx'
  wrote w o v m := by
    obtain ⟨name, r, n, g1, g2, g3, g4⟩ := H.wrote w o v m
    refine ⟨name, r, n, g1, g2, g3, ?_⟩
    have hs := E.stack
    have ho := (E.out (List.mem_of_getElem? g1)).2
    show (store st.mem a x 8 (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ v
    rw [store_other _ _ _ _ _ (by omega)]
    exact g4
  words := by
    have hs := E.stack
    refine ⟨H.words.vec, ?_, ?_, (fun _ _ h => nomatch h)⟩
    · intro w m x' r n g1 k hk
      have ho := (E.out (List.mem_of_getElem? g1)).2
      show store st.mem a x 8 (s0.reg r + k) = s0.mem (s0.reg r + k)
      rw [store_other _ _ _ _ _ (by omega)]
      exact H.words.intact w m x' r n g1 k hk
    · intro w j i m x' r n g1
      obtain ⟨g2, g3⟩ := H.words.wrote w j i m x' r n g1
      have ho := (E.out (List.mem_of_getElem? g1)).2
      refine ⟨g2, fun b hb => ?_⟩
      show (store st.mem a x 8 (s0.reg r + 4 * j + b)).val = _
      rw [store_other _ _ _ _ _ (by omega)]
      exact g3 b hb
  known := H.known
  mutBytes := H.mutBytes
  muts k mv bc m := by
    obtain ⟨m1, hap⟩ := dropFrameMutsOverlap_mem m
    obtain ⟨base, n, bs, hloc, hml, hval, hsem, hblen, hmem⟩ := H.muts k mv bc m1
    have hst := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    have hdisj : a + 8 ≤ base ∨ base + n ≤ a := by
      cases k with
      | out w =>
        obtain ⟨_, nm, r, ho, rfl⟩ := hloc
        have hout := (E.outAt (List.mem_of_getElem? ho)).2; omega
      | frame cw n' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc
        simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
        omega
    refine ⟨base, n, bs, hloc, hml, hval, hsem, hblen, fun j hj => ?_⟩
    show (store st.mem a x 8 (base + j)).val = bs[j]
    rw [store_other _ _ _ _ _ (by omega)]
    exact hmem j hj

theorem WF.write {s : Sym} (wf : WF ctx s) (c : Int) (xr : Row) (hb : bounded s.nvars xr) :
    WF ctx { s with spill := [],
                    frame := (c, xr) :: s.frame.filter fun (o, _) => decide (o + 8 ≤ c) || decide (c + 8 ≤ o),
                    frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ c) || decide (c + 8 ≤ o),
                    frameB := s.frameB.filter fun (o, _) => decide (o + 1 ≤ c) || decide (c + 8 ≤ o),
                    frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ c) || decide (c + 8 ≤ fr.off),
                    muts := dropFrameMutsOverlap s.muts c 8 } where
  frameRuns fr m := wf.frameRuns fr (List.mem_filter.mp m).1
  range := wf.range
  muts k mv bc m := wf.muts k mv bc (dropFrameMutsOverlap_mem m).1
  mutBytes := wf.mutBytes
  noMutWrote := wf.noMutWrote
  noMutWroteW := wf.noMutWroteW
  noMutRange := wf.noMutRange
  base := wf.base
  reg := wf.reg
  zf := wf.zf
  cf := wf.cf
  facts := wf.facts
  bytes := wf.bytes
  spec := wf.spec
  wrote := wf.wrote
  frame o v m := by
    simp only [List.mem_cons] at m
    rcases m with heq | m
    · injection heq with e1 e2; subst e2; exact hb
    · exact wf.frame o v (List.mem_filter.mp m).1
  frameW o i m := wf.frameW o i (List.mem_filter.mp m).1
  frameB o v m := wf.frameB o v (List.mem_filter.mp m).1
  words := wf.words.mono rfl rfl rfl (Nat.le_refl _)
  known := wf.known

theorem Holds.writeB {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (c : Int) (h1 : -(ctx.contract.stack : Int) ≤ c) (h2 : c + 1 ≤ 0)
    (a : Nat) (ha : (a : Int) = (s0.reg RSP : Int) + c) (x : Nat) (xr : Row) (hx : x < 256) (hxr : (x : Int) = ev ρ xr) :
    Holds ctx s0 ρ { s with spill := [],
                            frame := s.frame.filter fun (o, _) => decide (o + 8 ≤ c) || decide (c + 1 ≤ o),
                            frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ c) || decide (c + 1 ≤ o),
                            frameB := (c, xr) :: s.frameB.filter fun (o, _) => o != c,
                            frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ c) || decide (c + 1 ≤ fr.off),
                            muts := dropFrameMutsOverlap s.muts c 1 }
      { st with mem := store st.mem a x 1 } where
  frameRuns fr m := by
    obtain ⟨m, apart⟩ := List.mem_filter.mp m
    obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H.frameRuns fr m
    have hst := E.stackAt
    simp only [Bool.or_eq_true, decide_eq_true_eq] at apart
    refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
    · have hbound : k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := by
        have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk)
        simp only [FrameRun.byteLen]; rw [Nat.succ_mul] at this; exact this
      show CallValue ctx s0 ρ _ (.int (load (store st.mem a x 1) _ fr.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact hfrv k hk
    · rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact hfrb o bd hbm hole
  range rg hrg := by
    obtain ⟨name, r, n, params, bx, bb, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := H.range rg hrg
    refine ⟨name, r, n, params, bx, bb, hi, g1, g2, heb, g3, g4, gv, (fun j hj1 hj2 => ?_), (fun o bd hbm hon hfs hle => ?_)⟩
    · have hs := E.stack
      have ho := (E.out (List.mem_of_getElem? g1)).2
      have hbound : j * rg.elemBytes + rg.elemBytes ≤ hi * rg.elemBytes := by
        have := Nat.mul_le_mul_right rg.elemBytes (Nat.succ_le_of_lt hj2); rw [Nat.succ_mul] at this; exact this
      show Value ctx.defs _ bb (.int (load (store st.mem a x 1) (s0.reg r + j * rg.elemBytes) rg.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact g5 j hj1 hj2
    · have hs := E.stack
      have ho := (E.out (List.mem_of_getElem? g1)).2
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact g6 o bd hbm hon hfs hle
  vecIntact := H.vecIntact
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  bytes := H.bytes
  spec := H.spec
  frame o v m := by
    have hs := E.stackAt
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨g1, g2, g3⟩ := H.frame o v m
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  frameW o i m := by
    have hs := E.stackAt
    obtain ⟨m, hk⟩ := List.mem_filter.mp m
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨g1, g2, g3⟩ := H.frameW o i m
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  frameB o v m := by
    have hs := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    simp only [List.mem_cons] at m
    rcases m with heq | m
    · injection heq with e1 e2
      subst e1 e2
      refine ⟨by omega, h2, ?_⟩
      have : ((s0.reg RSP : Int) + o).toNat = a := by omega
      rw [this, load_store_same _ _ _ _ (by omega)]
      exact hxr
    · obtain ⟨m, hk⟩ := List.mem_filter.mp m
      simp only [bne_iff_ne] at hk
      obtain ⟨g1, g2, g3⟩ := H.frameB o v m
      refine ⟨g1, g2, ?_⟩
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact g3
  mem x' hx' ho := by
    have hs := E.stack
    have hle := Contract.stack_le_stackAt ctx.contract s0
    simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx'
    show store st.mem a x 1 x' = s0.mem x'
    rw [store_other _ _ _ _ _ (by omega)]
    apply H.mem _ _ ho
    simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact hx'
  wrote w o v m := by
    obtain ⟨name, r, n, g1, g2, g3, g4⟩ := H.wrote w o v m
    refine ⟨name, r, n, g1, g2, g3, ?_⟩
    have hs := E.stack
    have ho := (E.out (List.mem_of_getElem? g1)).2
    show (store st.mem a x 1 (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ v
    rw [store_other _ _ _ _ _ (by omega)]
    exact g4
  words := by
    have hs := E.stack
    refine ⟨H.words.vec, ?_, ?_, (fun _ _ h => nomatch h)⟩
    · intro w m x' r n g1 k hk
      have ho := (E.out (List.mem_of_getElem? g1)).2
      show store st.mem a x 1 (s0.reg r + k) = s0.mem (s0.reg r + k)
      rw [store_other _ _ _ _ _ (by omega)]
      exact H.words.intact w m x' r n g1 k hk
    · intro w j i m x' r n g1
      obtain ⟨g2, g3⟩ := H.words.wrote w j i m x' r n g1
      have ho := (E.out (List.mem_of_getElem? g1)).2
      refine ⟨g2, fun b hb => ?_⟩
      show (store st.mem a x 1 (s0.reg r + 4 * j + b)).val = _
      rw [store_other _ _ _ _ _ (by omega)]
      exact g3 b hb
  known := H.known
  mutBytes := H.mutBytes
  muts k mv bc m := by
    obtain ⟨m1, hap⟩ := dropFrameMutsOverlap_mem m
    obtain ⟨base, n, bs, hloc, hml, hval, hsem, hblen, hmem⟩ := H.muts k mv bc m1
    have hst := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    have hdisj : a + 1 ≤ base ∨ base + n ≤ a := by
      cases k with
      | out w =>
        obtain ⟨_, nm, r, ho, rfl⟩ := hloc
        have hout := (E.outAt (List.mem_of_getElem? ho)).2; omega
      | frame cw n' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc
        simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
        omega
    refine ⟨base, n, bs, hloc, hml, hval, hsem, hblen, fun j hj => ?_⟩
    show (store st.mem a x 1 (base + j)).val = bs[j]
    rw [store_other _ _ _ _ _ (by omega)]
    exact hmem j hj

theorem WF.writeB {s : Sym} (wf : WF ctx s) (c : Int) (xr : Row) (hb : bounded s.nvars xr) :
    WF ctx { s with spill := [],
                    frame := s.frame.filter fun (o, _) => decide (o + 8 ≤ c) || decide (c + 1 ≤ o),
                    frameW := s.frameW.filter fun (o, _) => decide (o + 4 ≤ c) || decide (c + 1 ≤ o),
                    frameB := (c, xr) :: s.frameB.filter fun (o, _) => o != c,
                    frameRuns := s.frameRuns.filter fun fr => decide (fr.off + (fr.byteLen : Int) ≤ c) || decide (c + 1 ≤ fr.off),
                    muts := dropFrameMutsOverlap s.muts c 1 } where
  frameRuns fr m := wf.frameRuns fr (List.mem_filter.mp m).1
  range := wf.range
  muts k mv bc m := wf.muts k mv bc (dropFrameMutsOverlap_mem m).1
  mutBytes := wf.mutBytes
  noMutWrote := wf.noMutWrote
  noMutWroteW := wf.noMutWroteW
  noMutRange := wf.noMutRange
  base := wf.base
  reg := wf.reg
  zf := wf.zf
  cf := wf.cf
  facts := wf.facts
  bytes := wf.bytes
  spec := wf.spec
  wrote := wf.wrote
  frame o v m := wf.frame o v (List.mem_filter.mp m).1
  frameW o i m := wf.frameW o i (List.mem_filter.mp m).1
  frameB o v m := by
    simp only [List.mem_cons] at m
    rcases m with heq | m
    · injection heq with e1 e2; subst e2; exact hb
    · exact wf.frameB o v (List.mem_filter.mp m).1
  words := wf.words.mono rfl rfl rfl (Nat.le_refl _)
  known := wf.known

/-- One byte written into a run given to write lies outside the tracked range. -/
theorem belowRange_sound {s : Sym} {w : Nat} {o : Row} {items : Items} {r : Unit × Items} {ρ : Nat → Int}
    (h : belowRange s w o items = .ok r) (hf : ∀ f ∈ s.facts, f.holds ρ) :
    ∀ rg, s.range = some rg → rg.w = w →
      if rg.fromStart then (rg.elemBytes : Int) * ev ρ rg.lo ≤ ev ρ o else ev ρ o + 1 ≤ (rg.elemBytes : Int) * ev ρ rg.lo := by
  intro rg hr hw
  simp only [belowRange, belowRangeK, hr, hw, beq_self_eq_true, if_true] at h
  have hbLo : ev ρ (if rg.elemBytes == 1 then rg.lo else Lin.scale (rg.elemBytes : Int) rg.lo) =
      (rg.elemBytes : Int) * ev ρ rg.lo := by
    split
    · next h1 => have := beq_iff_eq.mp h1; rw [this]; simp
    · rw [ev_scale]
  cases hfs : rg.fromStart <;> simp only [hfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have := entail_sound h ρ hf
    simp only [ev_sub, ev_const, hbLo] at this
    omega
  · have := entail_sound h ρ hf
    simp only [ev_sub, hbLo] at this
    omega

theorem Holds.writeOut {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {w : Nat} {name : String} {r n : Nat} (hw : ctx.contract.outs[w]? = some (name, r, n))
    (o xr : Row) (h1 : 0 ≤ ev ρ o) (h2 : ev ρ o < n) (x : Nat) (hx : x < 256) (hxr : (x : Int) = ev ρ xr)
    {rest : List (Nat × Row × Row)} (hk : keepWrote w o s.wrote = some rest)
    (hnw : (s.wroteW.any fun e => e.1 == w) = false)
    (a : Nat) (ha : a = s0.reg r + (ev ρ o).toNat)
    (below : ∀ rg, s.range = some rg → rg.w = w →
      if rg.fromStart then (rg.elemBytes : Int) * ev ρ rg.lo ≤ ev ρ o else ev ρ o + 1 ≤ (rg.elemBytes : Int) * ev ρ rg.lo)
    (hnm : mutRun ctx w = false) :
    Holds ctx s0 ρ { s with wrote := (w, o, xr) :: rest, intact := s.intact.filter (· != w), spill := [] }
      { st with mem := store st.mem a x 1 } where
  frameRuns fr m := by
    obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H.frameRuns fr m
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    have hst := E.stackAt
    have hbound : ∀ k, k < fr.len → k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := fun k hk => by
      have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk)
      simp only [FrameRun.byteLen]; rw [Nat.succ_mul] at this; exact this
    refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
    · have := hbound k hk
      show CallValue ctx s0 ρ _ (.int (load (store st.mem a x 1) _ fr.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact hfrv k hk
    · rw [load_store_other _ _ _ _ _ _ (by omega)]
      exact hfrb o bd hbm hole
  vecIntact := H.vecIntact
  range rg hr := by
    obtain ⟨name', r', n', params, y, b, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := H.range rg hr
    refine ⟨name', r', n', params, y, b, hi, g1, g2, heb, g3, g4, gv, (fun j lo hj => ?_), (fun o' bd hbm hon hfs hle => ?_)⟩
    · show Value ctx.defs _ b (.int (load (store st.mem a x 1) (s0.reg r' + j * rg.elemBytes) rg.elemBytes))
      have hbound : j * rg.elemBytes + rg.elemBytes ≤ hi * rg.elemBytes := by
        have := Nat.mul_le_mul_right rg.elemBytes (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; exact this
      have hne : s0.reg r' + j * rg.elemBytes + rg.elemBytes ≤ a ∨ a + 1 ≤ s0.reg r' + j * rg.elemBytes := by
        by_cases e : rg.w = w
        · have hb := below rg hr e
          rw [e, hw] at g1
          injection g1 with g1; injection g1 with _ g1; injection g1 with g1 gn
          subst g1 gn
          cases hfs : rg.fromStart <;> simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hb lo
          · rcases heb with h1 | h1 | h1 | h1 <;> rw [h1] at hb ⊢ <;> omega
          · rcases heb with h1 | h1 | h1 | h1 <;> rw [h1] at hb ⊢ <;> omega
        · have := E.outOut hw g1 (Ne.symm e)
          omega
      rw [load_store_other _ _ _ _ _ _ hne]
      exact g5 j lo hj
    · have hne : s0.reg r' + o' + rg.elemBytes ≤ a ∨ a + 1 ≤ s0.reg r' + o' := by
        by_cases e : rg.w = w
        · have hb := below rg hr e
          rw [e, hw] at g1
          injection g1 with g1; injection g1 with _ g1; injection g1 with g1 gn
          subst g1 gn
          simp only [hfs, ↓reduceIte] at hb
          rcases heb with h1 | h1 | h1 | h1 <;> rw [h1] at hb hle ⊢ <;> omega
        · have := E.outOut hw g1 (Ne.symm e)
          omega
      rw [load_store_other _ _ _ _ _ _ hne]
      exact g6 o' bd hbm hon hfs hle
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  spec := H.spec
  bytes := H.bytes
  frame o' v m := by
    obtain ⟨g1, g2, g3⟩ := H.frame o' v m
    refine ⟨g1, g2, ?_⟩
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  mem x' hx' ho' := by
    show store st.mem a x 1 x' = s0.mem x'
    have hne : x' ≠ a := by
      intro e
      have : ctx.contract.inOut s0 x' = true := by
        unfold Contract.inOut
        exact List.any_eq_true.mpr ⟨(name, r, n), List.mem_of_getElem? hw, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      rw [this] at ho'; cases ho'
    rw [store_other _ _ _ _ _ (by omega)]
    exact H.mem x' hx' ho'
  wrote w' o' v m := by
    rcases List.mem_cons.mp m with e | m
    · injection e with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
      refine ⟨name, r, n, hw, h1, h2, ?_⟩
      show (store st.mem a x 1 (s0.reg r + (ev ρ o').toNat) : Int) = ev ρ v
      rw [← ha, ← hxr]
      simp only [store, if_pos]
      omega
    · obtain ⟨m', apart⟩ := keepWrote_spec hk w' o' v m
      obtain ⟨name', r', n', g1, g2, g3, g4⟩ := H.wrote w' o' v m'
      refine ⟨name', r', n', g1, g2, g3, ?_⟩
      show (store st.mem a x 1 (s0.reg r' + (ev ρ o').toNat) : Int) = ev ρ v
      have hne : s0.reg r' + (ev ρ o').toNat < a ∨ a + 1 ≤ s0.reg r' + (ev ρ o').toNat := by
        rcases apart with ne | ⟨eq, k, hk', kne⟩
        · have := E.outOut hw g1 (Ne.symm ne)
          omega
        · subst eq
          rw [hw] at g1
          injection g1 with g1; injection g1 with _ g1; injection g1 with g1 gn
          subst g1 gn
          have e := ev_isConst (ρ := ρ) hk'
          simp only [ev_sub] at e
          omega
      rw [store_other _ _ _ _ _ hne]
      exact g4
  words := by
    refine ⟨H.words.vec, ?_, ?_, (fun _ _ h => nomatch h)⟩
    · intro w' m x' r' n' g1 k hk'
      obtain ⟨m', ne⟩ := List.mem_filter.mp m
      have ne' : w' ≠ w := by simpa using ne
      have := E.outOut hw g1 (Ne.symm ne')
      show store st.mem a x 1 (s0.reg r' + k) = s0.mem (s0.reg r' + k)
      rw [store_other _ _ _ _ _ (by omega)]
      exact H.words.intact w' m' x' r' n' g1 k hk'
    · intro w' j i m x' r' n' g1
      obtain ⟨g2, g3⟩ := H.words.wrote w' j i m x' r' n' g1
      have ne' : w' ≠ w := by
        intro e
        rw [e] at m
        exact (List.any_eq_false.mp hnw) _ m (by simp)
      have := E.outOut hw g1 (Ne.symm ne')
      refine ⟨g2, fun b hb => ?_⟩
      show (store st.mem a x 1 (s0.reg r' + 4 * j + b)).val = _
      rw [store_other _ _ _ _ _ (by omega)]
      exact g3 b hb
  frameW o i m := by
    obtain ⟨g1, g2, g3⟩ := H.frameW o i m
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  frameB o v m := by
    obtain ⟨g1, g2, g3⟩ := H.frameB o v m
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]
    exact g3
  known := H.known
  mutBytes := H.mutBytes
  muts k' mv' bc' m := by
    obtain ⟨base', n', bs', hloc', hml', hval', hsem', hblen', hmem'⟩ := H.muts k' mv' bc' m
    have hdisj : a + 1 ≤ base' ∨ base' + n' ≤ a := by
      cases k' with
      | out w' =>
        obtain ⟨hmr', nm', r', ho', rfl⟩ := hloc'
        have hne : w' ≠ w := by intro he; subst he; rw [hnm] at hmr'; cases hmr'
        have := E.outOut ho' hw hne; omega
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
        have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
        have ho := (E.outAt (List.mem_of_getElem? hw)).2; omega
    refine ⟨base', n', bs', hloc', hml', hval', hsem', hblen', fun j hj => ?_⟩
    show (store st.mem a x 1 (base' + j)).val = bs'[j]
    rw [store_other _ _ _ _ _ (by omega)]
    exact hmem' j hj

theorem WF.writeOut {s : Sym} (wf : WF ctx s) {w : Nat} {o xr : Row} (ho : bounded s.nvars o) (hx : bounded s.nvars xr)
    {rest : List (Nat × Row × Row)} (hk : keepWrote w o s.wrote = some rest) (hnm : mutRun ctx w = false) :
    WF ctx { s with wrote := (w, o, xr) :: rest, intact := s.intact.filter (· != w), spill := [] } where
  range := wf.range
  muts := wf.muts
  mutBytes := wf.mutBytes
  noMutWrote w' o' v m := by
    rcases List.mem_cons.mp m with e | m
    · injection e with e1 _; subst e1; exact hnm
    · exact wf.noMutWrote w' o' v (keepWrote_spec hk w' o' v m).1
  noMutWroteW := wf.noMutWroteW
  noMutRange := wf.noMutRange
  base := wf.base
  reg := wf.reg
  zf := wf.zf
  cf := wf.cf
  frame := wf.frame
  frameW := wf.frameW
  frameB := wf.frameB
  frameRuns := wf.frameRuns
  facts := wf.facts
  bytes := wf.bytes
  spec := wf.spec
  wrote w' o' v m := by
    rcases List.mem_cons.mp m with e | m
    · injection e with e1 e2; injection e2 with e2 e3; subst e2 e3; exact ⟨ho, hx⟩
    · exact wf.wrote w' o' v (keepWrote_spec hk w' o' v m).1
  words := wf.words.mono rfl rfl rfl (Nat.le_refl _)
  known := wf.known

theorem store_succ_byte (mem : Nat → Byte) (a v k : Nat) :
    store mem a v (k + 1) = store (store mem a (v % 256) 1) (a + 1) (v / 256) k := by
  simp only [store, Nat.mod_mod]

theorem symDivByte_meta (s : Sym) (x : Row) :
    (symDivByte s x).2.2.wrote = s.wrote ∧ (symDivByte s x).2.2.wroteW = s.wroteW ∧ (symDivByte s x).2.2.range = s.range := by
  unfold symDivByte
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · cases symSplit s.facts s.known x 256 with
      | some _ => exact ⟨rfl, rfl, rfl⟩
      | none =>
        unfold symDivide
        cases divided s x 256 <;> exact ⟨rfl, rfl, rfl⟩

theorem symDivByte_sound {ctx : Ctx} {s0 : State} {s : Sym} {x : Row} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hx : bounded s.nvars x) (x0 : 0 ≤ ev ρ x) :
    ∃ ρ', Carried ctx s0 ρ s ρ' (symDivByte s x).2.2 st ∧
      ev ρ' (symDivByte s x).1 = ev ρ x / 256 ∧ ev ρ' (symDivByte s x).2.1 = ev ρ x % 256 ∧
      bounded (symDivByte s x).2.2.nvars (symDivByte s x).1 ∧ bounded (symDivByte s x).2.2.nvars (symDivByte s x).2.1 := by
  cases hk : (x.coeff.all fun c => c % 256 == 0) with
  | true =>
    simp only [symDivByte, hk, ↓reduceIte]
    refine ⟨ρ, Carried.here H wf, ev_quot_exact (by decide) hk, ?_, ?_, bounded_const _ _⟩
    · rw [ev_const, ev_low_exact hk]
    · exact Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
  | false =>
    cases hp : plain s.facts (Lin.sub (Lin.const 255) x) with
    | true =>
      simp only [symDivByte, hk, hp, Bool.false_eq_true, ↓reduceIte]
      have hle := plain_sound hp ρ H.facts
      simp only [ev_sub, ev_const] at hle
      refine ⟨ρ, Carried.here H wf, ?_, ?_, bounded_const _ _, hx⟩
      · rw [ev_const]; omega
      · omega
    | false =>
      cases hs : symSplit s.facts s.known x 256 with
      | some qr =>
        obtain ⟨q, r⟩ := qr
        simp only [symDivByte, hk, hp, hs, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hq, hr, bq, br⟩ := symSplit_sound H.facts H.known hx (by decide) hs
        exact ⟨ρ, Carried.here H wf, hq, hr, bq, br⟩
      | none =>
        simp only [symDivByte, hk, hp, hs, Bool.false_eq_true, ↓reduceIte]
        exact symDivide_sound (ctx := ctx) (s0 := s0) H wf hx (by decide) x0

theorem pushStoreBytes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {w base n : Nat} {name : String} (hw : ctx.contract.outs[w]? = some (name, base, n))
    (hnm : mutRun ctx w = false) :
    ∀ {k : Nat} {s s' : Sym} {o x : Row} {items rest : Items} {ρ : Nat → Int} {st : State} (a xv : Nat),
      pushStoreBytes s w o x k items = .ok (s', rest) →
      Holds ctx s0 ρ s st → WF ctx s →
      bounded s.nvars o → bounded s.nvars x →
      0 ≤ ev ρ o → ev ρ o + (k : Int) ≤ (n : Int) →
      (xv : Int) = ev ρ x →
      (s.wroteW.any fun e => e.1 == w) = false →
      a = s0.reg base + (ev ρ o).toNat →
      (∀ rg, s.range = some rg → rg.w = w →
        if rg.fromStart then (rg.elemBytes : Int) * ev ρ rg.lo ≤ ev ρ o else ev ρ o + (k : Int) ≤ (rg.elemBytes : Int) * ev ρ rg.lo) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' { st with mem := store st.mem a xv k }
  | 0, s, s', _, _, _, _, ρ, st, _, _, h, H, wf, _, _, _, _, _, _, _, _ => by
    have := V.pure_ok h; injection this with h1 _; subst h1
    exact ⟨ρ, Carried.here H wf⟩
  | k + 1, s, s', o, x, items, rest, ρ, st, a, xv, h, H, wf, hbo, hbx, ho0, hok, hxv, hnw, ha, hrg => by
    unfold pushStoreBytes at h
    have hx0 : 0 ≤ ev ρ x := by omega
    obtain ⟨ρ1, c1, hq, hr, bq, br⟩ := symDivByte_sound H wf hbx hx0
    have hmeta := symDivByte_meta s x
    have eo1 : ev ρ1 o = ev ρ o := (ev_agree hbo c1.agree).symm
    have hbo1 : bounded (symDivByte s x).2.2.nvars o := bounded_mono c1.mono hbo
    have hnw1 : ((symDivByte s x).2.2.wroteW.any fun e => e.1 == w) = false := by rw [hmeta.2.1]; exact hnw
    cases hkw : keepWrote w o (symDivByte s x).2.2.wrote with
    | none => simp only [hkw] at h; exact (refuse_ok (items := items) h).elim
    | some restW =>
      simp only [hkw] at h
      have hbelow : ∀ rg, (symDivByte s x).2.2.range = some rg → rg.w = w →
          if rg.fromStart then (rg.elemBytes : Int) * ev ρ1 rg.lo ≤ ev ρ1 o else ev ρ1 o + 1 ≤ (rg.elemBytes : Int) * ev ρ1 rg.lo := by
        intro rg hrm hrgw
        rw [hmeta.2.2] at hrm
        have hlo : ev ρ1 rg.lo = ev ρ rg.lo := (ev_agree (wf.range rg hrm).1 c1.agree).symm
        have h1 := hrg rg hrm hrgw
        rw [hlo, eo1]
        cases hfs : rg.fromStart <;> simp only [hfs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega
      have hmod : ((xv % 256 : Nat) : Int) = ev ρ1 (symDivByte s x).2.1 := by rw [hr, ← hxv]; omega
      let st1 : State := { st with mem := store st.mem a (xv % 256) 1 }
      let s2 : Sym := { (symDivByte s x).2.2 with
        wrote := (w, o, (symDivByte s x).2.1) :: restW,
        intact := (symDivByte s x).2.2.intact.filter (· != w),
        spill := [] }
      have H2 : Holds ctx s0 ρ1 s2 st1 :=
        c1.holds.writeOut E hw o (symDivByte s x).2.1 (by omega) (by omega)
          (xv % 256) (Nat.mod_lt xv (by decide)) hmod hkw hnw1 a (by rw [eo1]; exact ha) hbelow hnm
      have wf2 : WF ctx s2 := c1.wf.writeOut hbo1 br hkw hnm
      have c2 : Carried ctx s0 ρ s ρ1 s2 st1 := ⟨c1.agree, c1.mono, H2, wf2⟩
      split at h
      · next hk0 =>
        subst hk0
        have := V.pure_ok h; injection this with h1 _; subst h1
        have hm1 : store st.mem a xv 1 = store st.mem a (xv % 256) 1 := by
          simp only [store, Nat.mod_mod]
        rw [hm1]
        exact ⟨ρ1, c2⟩
      · next hk0 =>
        have hbo2 : bounded s2.nvars (Lin.add o (Lin.const 1)) := bounded_add hbo1 (bounded_const _ _)
        have hq' : ((xv / 256 : Nat) : Int) = ev ρ1 (symDivByte s x).1 := by rw [hq, ← hxv]; omega
        have ha1 : a + 1 = s0.reg base + (ev ρ1 (Lin.add o (Lin.const 1))).toNat := by
          rw [ev_add, ev_const, eo1]; omega
        have hrg2 : ∀ rg, s2.range = some rg → rg.w = w →
            if rg.fromStart then (rg.elemBytes : Int) * ev ρ1 rg.lo ≤ ev ρ1 (Lin.add o (Lin.const 1))
            else ev ρ1 (Lin.add o (Lin.const 1)) + (k : Int) ≤ (rg.elemBytes : Int) * ev ρ1 rg.lo := by
          intro rg hrm hrgw
          change (symDivByte s x).2.2.range = some rg at hrm
          rw [hmeta.2.2] at hrm
          have hlo : ev ρ1 rg.lo = ev ρ rg.lo := (ev_agree (wf.range rg hrm).1 c1.agree).symm
          have h1 := hrg rg hrm hrgw
          rw [hlo, ev_add, ev_const, eo1]
          cases hfs : rg.fromStart <;> simp only [hfs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega
        obtain ⟨ρ2, c3⟩ := pushStoreBytes_sound E hw hnm (a + 1) (xv / 256) h H2 wf2 hbo2 bq
          (by rw [ev_add, ev_const, eo1]; omega) (by rw [ev_add, ev_const, eo1]; omega)
          hq' hnw1 ha1 hrg2
        rw [store_succ_byte]
        exact ⟨ρ2, c2.then c3⟩

theorem symDivByte_muts (s : Sym) (x : Row) :
    (symDivByte s x).2.2.muts = s.muts := by
  unfold symDivByte
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · unfold symDivide; cases divided s x 256 <;> rfl

private theorem pushStoreBytes_muts {w : Nat} :
    ∀ {k : Nat} {s s' : Sym} {o x : Row} {items rest : Items},
    pushStoreBytes s w o x k items = .ok (s', rest) → s'.muts = s.muts
  | 0, _, _, _, _, _, _, h => by
    simp only [pushStoreBytes] at h; have := V.pure_ok h; injection this with hs _; subst hs; rfl
  | k + 1, s, s', o, x, items, rest, h => by
    unfold pushStoreBytes at h; dsimp only at h
    cases hkw : keepWrote w o (symDivByte s x).2.2.wrote with
    | none => simp only [hkw] at h; exact (refuse_ok h).elim
    | some restW =>
      simp only [hkw] at h
      cases k with
      | zero =>
        simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hs _; subst hs
        exact symDivByte_muts s x
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at h
        exact (pushStoreBytes_muts h).trans (symDivByte_muts s x)

theorem symStoreBytes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {s s' : Sym} {w base n k : Nat} {name : String} {o xr : Row} {items rest : Items}
    {ρ : Nat → Int} {st : State} (a x : Nat)
    (h : symStoreBytes s w n o xr k items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hw : ctx.contract.outs[w]? = some (name, base, n))
    (hnm : mutRun ctx w = false)
    (hbo : bounded s.nvars o)
    (ha : ∀ c : Int, ev ρ o = c → 0 ≤ c → c + (k : Int) ≤ (n : Int) → a = s0.reg base + c.toNat)
    (sx : EV.sem ρ s.nvars x (.lin xr)) :
    allowed (ctx.contract.perm ctx.pieces s0).write a k = true ∧
      s'.muts = s.muts ∧
      (∀ k' mv' bc' base' n', (k', (mv', bc')) ∈ s.muts → k'.loc ctx s0 base' n' → a + k ≤ base' ∨ base' + n' ≤ a) ∧
      ∃ ρ', Carried ctx s0 ρ s ρ' s' { st with mem := store st.mem a x k } := by
  unfold symStoreBytes at h
  obtain ⟨_, _, g1, h⟩ := V.bind_ok h
  obtain ⟨_, _, g2, h⟩ := V.bind_ok h
  obtain ⟨_, _, g34, h⟩ := V.bind_ok h
  unfold inRange at g34
  obtain ⟨_, _, g3, g4⟩ := V.bind_ok g34
  have h1 := entail_sound g1 ρ H.facts
  have h2 := entail_sound g2 ρ H.facts
  have h3 := entail_sound g3 ρ H.facts
  have h4 := entail_sound g4 ρ H.facts
  simp only [ev_sub, ev_const] at h2 h4
  split at h
  · exact (refuse_ok h).elim
  · next hnw_ne =>
    have hnw : (s.wroteW.any fun e => e.1 == w) = false := Bool.eq_false_iff.mpr hnw_ne
    obtain ⟨_, _, gr, h⟩ := V.bind_ok h
    have hrg : ∀ rg, s.range = some rg → rg.w = w →
        if rg.fromStart then (rg.elemBytes : Int) * ev ρ rg.lo ≤ ev ρ o else ev ρ o + (k : Int) ≤ (rg.elemBytes : Int) * ev ρ rg.lo := by
      intro rg hrm hrgw
      unfold belowRangeK at gr
      simp only [hrm, hrgw, beq_self_eq_true, ↓reduceIte] at gr
      have hbLo : ev ρ (if rg.elemBytes == 1 then rg.lo else Lin.scale (rg.elemBytes : Int) rg.lo) =
          (rg.elemBytes : Int) * ev ρ rg.lo := by
        split
        · next h1 => have := beq_iff_eq.mp h1; rw [this]; simp
        · rw [ev_scale]
      cases hfs : rg.fromStart with
      | true =>
        simp only [hfs, ↓reduceIte] at gr ⊢
        have g := entail_sound gr ρ H.facts
        simp only [ev_sub, hbLo] at g; omega
      | false =>
        simp only [hfs, Bool.false_eq_true, ↓reduceIte] at gr ⊢
        have g := entail_sound gr ρ H.facts
        simp only [ev_sub, ev_const, hbLo] at g; omega
    have hadr := ha (ev ρ o) rfl h1 (by omega)
    have hxm : (x : Int) = ev ρ xr := by
      have hlt := sx.1; have hmod := sx.2.1; unfold M64 at hlt; unfold top at h4; omega
    have hm := List.mem_of_getElem? hw
    have hperm : allowed (ctx.contract.perm ctx.pieces s0).write a k = true := by
      apply allowed_of
      intro y hy1 hy2
      simp only [Contract.perm, Bool.or_eq_true]
      right; unfold Contract.inOut
      exact List.any_eq_true.mpr ⟨(name, base, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
    have hdisj : ∀ k' mv' bc' base' n', (k', (mv', bc')) ∈ s.muts → k'.loc ctx s0 base' n' →
        a + k ≤ base' ∨ base' + n' ≤ a := by
      intro k' mv' bc' base' n' _ hloc'
      cases k' with
      | out w' =>
        obtain ⟨hmr', nm', r', ho', rfl⟩ := hloc'
        have hne : w' ≠ w := by intro he; subst he; rw [hnm] at hmr'; cases hmr'
        have hd := E.outOut ho' hw hne; omega
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
        have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
        have ho := (E.outAt (List.mem_of_getElem? hw)).2; omega
    exact ⟨hperm, pushStoreBytes_muts h, hdisj, pushStoreBytes_sound E hw hnm a x h H wf hbo sx.2.2 h1 (by omega) hxm hnw hadr hrg⟩

/-- One byte written into a byte-mode mutable `&mut [u8; N]` run `w`: updates `s.muts[.out w]` via `.put`
and leaves all other runs, frame slots, `wrote`, `wroteW`, and `range` intact. -/
theorem Holds.writeMut {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {w : Nat} {name : String} {r n : Nat}
    (hw : ctx.contract.outs[w]? = some (name, r, n)) (hmr : mutRun ctx w = true)
    {mv : SVal} {bc : Bool} (hlk : s.muts.lookup (.out w) = some (mv, bc)) (clean : Bool)
    (o xr : Row) (h1 : 0 ≤ ev ρ o) (h2 : ev ρ o < n) (x : Nat) (hx : x < 256) (hxr : (x : Int) = ev ρ xr)
    (a : Nat) (ha : a = s0.reg r + (ev ρ o).toNat) :
    Holds ctx s0 ρ { s with muts := setMut s.muts (.out w) (.put mv o xr clean) bc, intact := s.intact.filter (· != w), spill := [] }
      { st with mem := store st.mem a x 1 } where
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  bytes := H.bytes
  spec := H.spec
  known := H.known
  vecIntact := H.vecIntact
  mutBytes := H.mutBytes
  frame fo fv m := by
    obtain ⟨g1, g2, g3⟩ := H.frame fo fv m
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    refine ⟨g1, g2, ?_⟩
    show (load (store st.mem a x 1) ((s0.reg RSP : Int) + fo).toNat 8 : Int) = ev ρ fv
    rw [load_store_other _ _ _ _ _ _ (by omega)]; exact g3
  frameW fo fi m := by
    obtain ⟨g1, g2, g3⟩ := H.frameW fo fi m
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    refine ⟨g1, g2, ?_⟩
    rw [load_store_other _ _ _ _ _ _ (by omega)]; exact g3
  frameB fo fv m := by
    obtain ⟨g1, g2, g3⟩ := H.frameB fo fv m
    have hs := E.stackAt
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    refine ⟨g1, g2, ?_⟩
    show (load (store st.mem a x 1) ((s0.reg RSP : Int) + fo).toNat 1 : Int) = ev ρ fv
    rw [load_store_other _ _ _ _ _ _ (by omega)]; exact g3
  frameRuns fr m := by
    obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H.frameRuns fr m
    have ho := (E.outAt (List.mem_of_getElem? hw)).2
    have hst := E.stackAt
    have hbound : ∀ k, k < fr.len → k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := fun k hk => by
      have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk)
      simp only [FrameRun.byteLen]; rw [Nat.succ_mul] at this; exact this
    refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk => ?_), (fun o' bd hbm hole => ?_)⟩
    · have := hbound k hk
      show CallValue ctx s0 ρ _ (.int (load (store st.mem a x 1) _ fr.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]; exact hfrv k hk
    · rw [load_store_other _ _ _ _ _ _ (by omega)]; exact hfrb o' bd hbm hole
  mem y outside hout := by
    have hm := List.mem_of_getElem? hw
    have hna : y ≠ a := by
      intro hy; subst hy
      have : ctx.contract.inOut s0 (s0.reg r + (ev ρ o).toNat) = true := by
        unfold Contract.inOut
        exact List.any_eq_true.mpr ⟨(name, r, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      rw [← ha, hout] at this; cases this
    show store st.mem a x 1 y = s0.mem y
    rw [store_other _ _ _ _ _ (by omega)]
    exact H.mem y outside hout
  wrote w' o' v' m := by
    obtain ⟨nm', r', n', ho', g1, g2, g3⟩ := H.wrote w' o' v' m
    have hne : w' ≠ w := by intro he; subst he; have := wf.noMutWrote w' o' v' m; rw [hmr] at this; cases this
    have hdisj := E.outOut ho' hw hne
    refine ⟨nm', r', n', ho', g1, g2, ?_⟩
    show ((store st.mem a x 1 (s0.reg r' + (ev ρ o').toNat)).val : Int) = ev ρ v'
    rw [store_other _ _ _ _ _ (by omega)]; exact g3
  words := by
    refine ⟨H.words.vec, ?_, ?_, fun _ _ hm => nomatch hm⟩
    · intro w' m' nm' r' n' ho' k hk
      have hne : w' ≠ w := by
        have hf := (List.mem_filter.mp m').2; simp only [bne_iff_ne] at hf; exact hf
      have hdisj := E.outOut ho' hw hne
      show store st.mem a x 1 (s0.reg r' + k) = s0.mem (s0.reg r' + k)
      rw [store_other _ _ _ _ _ (by omega)]
      exact H.words.intact w' (List.mem_filter.mp m').1 nm' r' n' ho' k hk
    · intro w' j' i' m' nm' r' n' ho'
      have hne : w' ≠ w := by intro he; subst he; have := wf.noMutWroteW w' j' i' m'; rw [hmr] at this; cases this
      have hdisj := E.outOut ho' hw hne
      obtain ⟨g1, g2⟩ := H.words.wrote w' j' i' m' nm' r' n' ho'
      refine ⟨g1, fun b hb => ?_⟩
      show (store st.mem a x 1 (s0.reg r' + 4 * j' + b)).val = _
      rw [store_other _ _ _ _ _ (by omega)]; exact g2 b hb
  range rg hr := by
    have hne : rg.w ≠ w := by intro he; have := wf.noMutRange rg hr; rw [he, hmr] at this; cases this
    obtain ⟨nm', r', n', params, y, b, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := H.range rg hr
    have hdisj := E.outOut g1 hw hne
    refine ⟨nm', r', n', params, y, b, hi, g1, g2, heb, g3, g4, gv, (fun j lo hj => ?_), (fun o' bd hbm hon hfs hle => ?_)⟩
    · have hbound : j * rg.elemBytes + rg.elemBytes ≤ hi * rg.elemBytes := by
        have := Nat.mul_le_mul_right rg.elemBytes (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; exact this
      show Value ctx.defs _ b (.int (load (store st.mem a x 1) (s0.reg r' + j * rg.elemBytes) rg.elemBytes))
      rw [load_store_other _ _ _ _ _ _ (by omega)]; exact g5 j lo hj
    · rw [load_store_other _ _ _ _ _ _ (by omega)]; exact g6 o' bd hbm hon hfs hle
  muts k' mv' bc' m := by
    simp only [setMut, List.mem_cons] at m
    rcases m with heq | m'
    · injection heq with hk' hp'; injection hp' with hmv' hbc'; subst k' mv' bc'
      have hmem0 : (.out w, (mv, bc)) ∈ s.muts := lookup_mem hlk
      obtain ⟨base0, n0, bs0, hloc0, hmvlen, hv0, hsem0, hblen0, hmem_bs0⟩ := H.muts (.out w) mv bc hmem0
      obtain ⟨_, nm0, r0, ho0, rfl⟩ := hloc0
      rw [hw] at ho0; injection ho0 with ho0; injection ho0 with _ ho0; injection ho0 with hr0 hn0; subst hr0 hn0
      have hvalid' : (SVal.put mv o xr clean).valid ctx s0 ρ := by
        simp only [SVal.valid, hmvlen]; exact ⟨hv0, h1, h2, by omega, by omega⟩
      have hsem' : semv ctx s0 ρ (.put mv o xr clean) = .bytes (bs0.set (ev ρ o).toNat x) := by
        simp only [semv, hsem0, Val.bytes]; congr 1; rw [List.map_set, ← hxr]
      refine ⟨s0.reg r, n, bs0.set (ev ρ o).toNat x, ⟨hmr, name, r, hw, rfl⟩, by simp [mutValLen, hmvlen], hvalid', hsem', by simp [hblen0], fun k hk => ?_⟩
      by_cases hkeq : k = (ev ρ o).toNat
      · subst hkeq
        simp only [List.getElem_set_self]
        rw [← ha]
        show (store st.mem a x 1 a).val = x
        simp only [store, ite_true, Nat.mod_eq_of_lt hx]
      · have hk0 : k < bs0.length := by simpa only [List.length_set] using hk
        rw [List.getElem_set_ne (Ne.symm hkeq)]
        show (store st.mem a x 1 (s0.reg r + k)).val = bs0[k]'hk0
        rw [store_other _ _ _ _ _ (by omega)]
        exact hmem_bs0 k hk0
    · obtain ⟨hm_orig, hne_b⟩ := List.mem_filter.mp m'
      simp only [bne_iff_ne] at hne_b
      obtain ⟨base', n', bs', hloc', hml', hval', hsem', hblen', hmem'⟩ := H.muts k' mv' bc' hm_orig
      have hdisj : a + 1 ≤ base' ∨ base' + n' ≤ a := by
        cases k' with
        | out w' =>
          obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
          have hne : w' ≠ w := fun he => hne_b (congrArg MutKey.out he)
          have := E.outOut ho' hw hne; omega
        | frame cw' n'' =>
          obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
          have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
          have ho := (E.outAt (List.mem_of_getElem? hw)).2; omega
      refine ⟨base', n', bs', hloc', hml', hval', hsem', hblen', fun k hk => ?_⟩
      show (store st.mem a x 1 (base' + k)).val = bs'[k]
      rw [store_other _ _ _ _ _ (by omega)]
      exact hmem' k hk

theorem WF.writeMut {s : Sym} (wf : WF ctx s) {w : Nat} {mv : SVal} {bc : Bool} (hlk : s.muts.lookup (.out w) = some (mv, bc))
    (clean : Bool) {o xr : Row} (ho : bounded s.nvars o) (hx : bounded s.nvars xr) :
    WF ctx { s with muts := setMut s.muts (.out w) (.put mv o xr clean) bc, intact := s.intact.filter (· != w), spill := [] } where
  base := wf.base
  reg := wf.reg
  zf := wf.zf
  cf := wf.cf
  frame := wf.frame
  frameW := wf.frameW
  frameB := wf.frameB
  frameRuns := wf.frameRuns
  facts := wf.facts
  bytes := wf.bytes
  spec := wf.spec
  wrote := wf.wrote
  words := wf.words.mono rfl rfl rfl (Nat.le_refl _)
  known := wf.known
  range := wf.range
  mutBytes := wf.mutBytes
  noMutWrote := wf.noMutWrote
  noMutWroteW := wf.noMutWroteW
  noMutRange := wf.noMutRange
  muts k' mv' bc' m := by
    simp only [setMut, List.mem_cons] at m
    rcases m with heq | m'
    · injection heq with _ hp'; injection hp' with hmv' _; subst hmv'
      exact ⟨wf.muts (.out w) mv bc (lookup_mem hlk), ho, hx⟩
    · exact wf.muts k' mv' bc' (List.mem_filter.mp m').1

theorem pushMutBytes_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {w base n : Nat} {name : String} (hw : ctx.contract.outs[w]? = some (name, base, n))
    (hmr : mutRun ctx w = true) (clean : Bool) :
    ∀ {k : Nat} {s : Sym} {mv : SVal} {bc : Bool} {o x : Row} {ρ : Nat → Int} {st : State} (a xv : Nat),
      Holds ctx s0 ρ s st → WF ctx s →
      s.muts.lookup (.out w) = some (mv, bc) →
      bounded s.nvars o → bounded s.nvars x →
      0 ≤ ev ρ o → ev ρ o + (k : Int) ≤ (n : Int) →
      (xv : Int) = ev ρ x →
      a = s0.reg base + (ev ρ o).toNat →
      ∃ ρ', Carried ctx s0 ρ s ρ' (pushMutBytes s w mv bc o x clean k)
        { st with mem := store st.mem a xv k }
  | 0, s, _, _, _, _, ρ, st, _, _, H, wf, _, _, _, _, _, _, _ => by
    simp only [pushMutBytes, store]
    exact ⟨ρ, Carried.here H wf⟩
  | k + 1, s, mv, bc, o, x, ρ, st, a, xv, H, wf, hlk, hbo, hbx, ho0, hon, hxv, ha => by
    simp only [pushMutBytes]
    obtain ⟨ρ1, c1, hq, hr, bq, br⟩ := symDivByte_sound H wf hbx (by omega : 0 ≤ ev ρ x)
    have hmuts1 : (symDivByte s x).2.2.muts = s.muts := symDivByte_muts s x
    have hlk1 : (symDivByte s x).2.2.muts.lookup (.out w) = some (mv, bc) := by rw [hmuts1]; exact hlk
    have hbo1 : bounded (symDivByte s x).2.2.nvars o := bounded_mono c1.mono hbo
    have eo1 : ev ρ1 o = ev ρ o := (ev_agree hbo c1.agree).symm
    have hr' : ((xv % 256 : Nat) : Int) = ev ρ1 (symDivByte s x).2.1 := by rw [hr, ← hxv]; omega
    have hq' : ((xv / 256 : Nat) : Int) = ev ρ1 (symDivByte s x).1 := by rw [hq, ← hxv]; omega
    have ha' : a = s0.reg base + (ev ρ1 o).toNat := by rw [eo1]; exact ha
    let s2 : Sym := { (symDivByte s x).2.2 with
      muts := setMut (symDivByte s x).2.2.muts (.out w) (.put mv o (symDivByte s x).2.1 clean) bc,
      intact := (symDivByte s x).2.2.intact.filter (· != w), spill := [] }
    have H2 : Holds ctx s0 ρ1 s2 { st with mem := store st.mem a (xv % 256) 1 } :=
      c1.holds.writeMut E c1.wf hw hmr hlk1 clean o (symDivByte s x).2.1
        (by rw [eo1]; exact ho0) (by rw [eo1]; omega) (xv % 256) (Nat.mod_lt _ (by decide)) hr' a ha'
    have wf2 : WF ctx s2 := c1.wf.writeMut hlk1 clean hbo1 br
    have c2 : Carried ctx s0 ρ1 (symDivByte s x).2.2 ρ1 s2 { st with mem := store st.mem a (xv % 256) 1 } :=
      ⟨Agree.refl _ _, Nat.le_refl _, H2, wf2⟩
    cases k with
    | zero =>
      simp only [↓reduceIte]
      rw [store_succ_byte]; simp only [store]
      exact ⟨ρ1, c1.then c2⟩
    | succ k' =>
      have hne0 : (k' + 1 = 0) = False := eq_false (Nat.succ_ne_zero k')
      simp only [hne0, ↓reduceIte]
      have hlk2 : s2.muts.lookup (.out w) = some (.put mv o (symDivByte s x).2.1 clean, bc) := by simp [s2, setMut]
      have hbo2 : bounded s2.nvars (Lin.add o (Lin.const 1)) := bounded_add hbo1 (bounded_const _ _)
      have ha1 : a + 1 = s0.reg base + (ev ρ1 (Lin.add o (Lin.const 1))).toNat := by rw [ev_add, ev_const, eo1]; omega
      obtain ⟨ρ2, c3⟩ := pushMutBytes_sound E hw hmr clean (k := k' + 1) (a + 1) (xv / 256) H2 wf2 hlk2 hbo2 bq
        (by rw [ev_add, ev_const, eo1]; omega) (by rw [ev_add, ev_const, eo1]; omega) hq' ha1
      rw [store_succ_byte]
      exact ⟨ρ2, c1.then (c2.then c3)⟩

private theorem MutsMarksOk.writeMut1 {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {ρ : Nat → Int} {w : Nat} {nm : String} {base n : Nat}
    (hw : ctx.contract.outs[w]? = some (nm, base, n)) (hmr : mutRun ctx w = true)
    {muts : List (MutKey × (SVal × Bool))} {mv : SVal} {bc : Bool} {o x : Row} {clean b : Bool} {m : Nat → Bool}
    (hcb : clean = true → b = false) (hmv : (.out w, (mv, bc)) ∈ muts)
    (Mm : MutsMarksOk ctx s0 ρ muts m) (ho0 : 0 ≤ ev ρ o) (holt : ev ρ o < n) :
    MutsMarksOk ctx s0 ρ (setMut muts (.out w) (.put mv o x clean) bc) (markBytes m (s0.reg base + (ev ρ o).toNat) 1 b) := by
  intro k' mv' bc' hmem
  rcases List.mem_cons.mp hmem with heq | hrest
  · injection heq with ek hp'; injection hp' with emv ebc; subst ek emv ebc
    obtain ⟨base0, n0, hloc0, hmk0⟩ := Mm (.out w) mv bc' hmv
    obtain ⟨_, nm0, r0, ho0', rfl⟩ := hloc0
    rw [hw] at ho0'; injection ho0' with ho0'; injection ho0' with _ ho0'; injection ho0' with hbase0 hn0; subst hbase0 hn0
    refine ⟨s0.reg base, n, ⟨hmr, nm, base, hw, rfl⟩, fun k hk hc => ?_⟩
    simp only [mutValClean] at hc
    by_cases hko : (ev ρ o).toNat = k
    · simp only [hko, beq_self_eq_true, ite_true] at hc
      unfold markBytes
      rw [ite_eq_left (by omega)]
      exact hcb hc
    · simp only [beq_eq_false_iff_ne.mpr hko, Bool.false_eq_true, ite_false] at hc
      unfold markBytes
      rw [ite_eq_right (by omega)]
      exact hmk0 k hk hc
  · obtain ⟨hm', hne⟩ := List.mem_filter.mp hrest
    have hne' : k' ≠ .out w := by simpa using hne
    obtain ⟨base', n', hloc', hmk'⟩ := Mm k' mv' bc' hm'
    have hdisj : s0.reg base + (ev ρ o).toNat + 1 ≤ base' ∨ base' + n' ≤ s0.reg base + (ev ρ o).toNat := by
      cases k' with
      | out w' =>
        obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
        have hne_w : w' ≠ w := fun he => hne' (congrArg MutKey.out he)
        have := E.outOut ho' hw hne_w; omega
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
        have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
        have ho := (E.outAt (List.mem_of_getElem? hw)).2; omega
    refine ⟨base', n', hloc', fun k hk hc => ?_⟩
    unfold markBytes
    rw [ite_eq_right (by omega)]
    exact hmk' k hk hc

private theorem markBytes_succ (m : Nat → Bool) (a k : Nat) (b : Bool) :
    markBytes m a (k + 1) b = markBytes (markBytes m a 1 b) (a + 1) k b := by
  funext x
  unfold markBytes
  by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + k
  · rw [ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h0 : a ≤ x ∧ x < a + 1
    · rw [ite_eq_left (by omega), ite_eq_left h0]
    · rw [ite_eq_right (by omega), ite_eq_right h0]

private theorem pushMutBytes_mutsMarks {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {ρ : Nat → Int} {w : Nat} {nm : String} {base n : Nat}
    (hw : ctx.contract.outs[w]? = some (nm, base, n)) (hmr : mutRun ctx w = true) :
    ∀ (k : Nat) {s : Sym} {mv : SVal} {bc : Bool} {o x : Row} {clean b : Bool} {m : Nat → Bool},
    0 < k → (clean = true → b = false) → (.out w, (mv, bc)) ∈ s.muts →
    MutsMarksOk ctx s0 ρ s.muts m → 0 ≤ ev ρ o → ev ρ o + (k : Int) ≤ n →
    MutsMarksOk ctx s0 ρ (pushMutBytes s w mv bc o x clean k).muts (markBytes m (s0.reg base + (ev ρ o).toNat) k b)
  | 0, _, _, _, _, _, _, _, _, hk, _, _, _, _, _ => by omega
  | k + 1, s, mv, bc, o, x, clean, b, m, _, hcb, hmv, Mm, ho0, holt => by
    unfold pushMutBytes
    dsimp only
    have hmut1 : (symDivByte s x).2.2.muts = s.muts := symDivByte_muts s x
    have Mm1 : MutsMarksOk ctx s0 ρ (setMut (symDivByte s x).2.2.muts (.out w) (.put mv o (symDivByte s x).2.1 clean) bc)
        (markBytes m (s0.reg base + (ev ρ o).toNat) 1 b) := by
      rw [hmut1]
      exact MutsMarksOk.writeMut1 E hw hmr hcb hmv Mm ho0 (by omega)
    cases k with
    | zero => simpa using Mm1
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have ho1 : 0 ≤ ev ρ (Lin.add o (Lin.const 1)) := by rw [ev_add, ev_const]; omega
      have holt1 : ev ρ (Lin.add o (Lin.const 1)) + ((k' + 1 : Nat) : Int) ≤ n := by rw [ev_add, ev_const]; omega
      have had1 : s0.reg base + (ev ρ (Lin.add o (Lin.const 1))).toNat = s0.reg base + (ev ρ o).toNat + 1 := by
        rw [ev_add, ev_const]; omega
      rw [markBytes_succ, ← had1]
      exact pushMutBytes_mutsMarks E hw hmr (k' + 1) (by omega) hcb (List.mem_cons_self ..) Mm1 ho1 holt1

/-- Standalone soundness lemma for `symMemStore` on a byte-mode mutable run `mutRun ctx w = true`. -/
theorem symMemStore_mut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {s3 s' : Sym} {f : String} {addr xr o : Row} {w base0 n : Nat} {name : String}
    {storeClean : Bool} {items3 rest : Items} {ρ3 : Nat → Int} {st : State} (a_nat x : Nat)
    (hl : locate ctx addr = some (.out w o))
    (hw0 : ctx.contract.outs[w]? = some (name, base0, n))
    (ho : o = Lin.sub addr (Lin.var base0))
    (hmr : mutRun ctx w = true)
    (hmst : symMemStore ctx s3 f addr xr storeClean items3 = .ok (s', rest))
    (H3 : Holds ctx s0 ρ3 s3 st) (wf3 : WF ctx s3)
    (ha_lt : a_nat < M64)
    (hmod : (a_nat : Int) % (2 ^ 64 : Int) = Ode.ev ρ3 addr % (2 ^ 64 : Int))
    (hba : bounded s3.nvars addr)
    (sx3 : EV.sem ρ3 s3.nvars x (.lin xr)) :
    ∃ k ρ4, memSize f = some k ∧
      allowed (ctx.contract.perm ctx.pieces s0).write a_nat k = true ∧
      Carried ctx s0 ρ3 s3 ρ4 s' { st with mem := store st.mem a_nat x k } ∧
      ∀ m b, (storeClean = true → b = false) → MutsMarksOk ctx s0 ρ3 s3.muts m →
        MutsMarksOk ctx s0 ρ4 s'.muts (markBytes m a_nat k b) := by
  unfold symMemStore at hmst
  simp only [hl, hmr, ↓reduceIte, hw0] at hmst
  cases hlk : s3.muts.lookup (.out w) with
  | none => simp only [hlk] at hmst; exact (refuse_ok hmst).elim
  | some pmb =>
    rcases pmb with ⟨mv, bc⟩
    simp only [hlk] at hmst
    have hm := List.mem_of_getElem? hw0
    have hbase : ρ3 base0 = s0.reg base0 := H3.entry base0 (outs_lt hm)
    have hfit := (E.out hm).1
    have eo : Ode.ev ρ3 o = Ode.ev ρ3 addr - s0.reg base0 := by rw [ho, ev_sub, ev_var, hbase]
    have hbo : bounded s3.nvars o := by
      rw [ho]; exact bounded_sub hba (bounded_var (Nat.lt_of_lt_of_le (outs_lt hm) wf3.regs))
    unfold M64 at ha_lt hfit
    split at hmst
    · next hsize =>
      obtain ⟨_, _, g1, hmst⟩ := V.bind_ok hmst
      obtain ⟨_, _, g2, hmst⟩ := V.bind_ok hmst
      obtain ⟨_, _, g3, hmst⟩ := V.bind_ok hmst
      obtain ⟨_, _, g4, hmst⟩ := V.bind_ok hmst
      have hp := V.pure_ok hmst; injection hp with h1 _; subst h1
      have g1 := entail_sound g1 ρ3 H3.facts
      have g2 := entail_sound g2 ρ3 H3.facts
      have g3 := entail_sound g3 ρ3 H3.facts
      have g4 := entail_sound g4 ρ3 H3.facts
      simp only [ev_sub, ev_const] at g2 g4
      have hadr : a_nat = s0.reg base0 + (Ode.ev ρ3 o).toNat := by omega
      have hx8 : x < 256 := by have := sx3.2.1; omega
      have hw1 : allowed (ctx.contract.perm ctx.pieces s0).write a_nat 1 = true := by
        apply allowed_of; intro y hy1' hy2'
        simp only [Contract.perm, Bool.or_eq_true]; right; unfold Contract.inOut
        exact List.any_eq_true.mpr ⟨(name, base0, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      have hH_w := H3.writeMut E wf3 hw0 hmr hlk storeClean o xr g1 (by omega) x hx8 sx3.2.1 _ hadr
      have hW_w := wf3.writeMut hlk storeClean hbo sx3.2.2
      have hH_wf : ∀ g ∈ (o :: Lin.sub (Lin.const ((n : Int) - 1)) o :: s3.facts), g.holds ρ3 := fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact g1
        · rcases List.mem_cons.mp hg with rfl | hg
          · show 0 ≤ ev ρ3 (Lin.sub (Lin.const ((n : Int) - 1)) o); rw [ev_sub, ev_const]; omega
          · exact hH_w.facts g hg
      have hW_wf : ∀ g ∈ (o :: Lin.sub (Lin.const ((n : Int) - 1)) o :: s3.facts), bounded s3.nvars g := fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hbo
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact bounded_sub (bounded_const _ _) hbo
          · exact hW_w.facts g hg
      exact ⟨1, ρ3, hsize, hw1, ⟨Agree.refl _ _, Nat.le_refl _,
        { hH_w with facts := hH_wf },
        { hW_w with facts := hW_wf, words := hW_w.words.mono rfl rfl rfl (Nat.le_refl _) }⟩,
        fun m b hcb Mm => by rw [hadr]; exact MutsMarksOk.writeMut1 E hw0 hmr hcb (lookup_mem hlk) Mm g1 (by omega)⟩
    · next _ =>
      split at hmst
      · next hsize48 =>
        obtain ⟨_, _, g1, hmst⟩ := V.bind_ok hmst
        obtain ⟨_, _, g2, hmst⟩ := V.bind_ok hmst
        obtain ⟨_, _, g34, hmst⟩ := V.bind_ok hmst
        have hp := V.pure_ok hmst; injection hp with h1 _; subst h1
        unfold inRange at g34
        obtain ⟨_, _, g3, g4⟩ := V.bind_ok g34
        have h1 := entail_sound g1 ρ3 H3.facts
        have h2 := entail_sound g2 ρ3 H3.facts
        have h3 := entail_sound g3 ρ3 H3.facts
        have h4 := entail_sound g4 ρ3 H3.facts
        simp only [ev_sub, ev_const] at h2 h4
        have hxm : (x : Int) = Ode.ev ρ3 xr := by
          have hlt := sx3.1; have hmodx := sx3.2.1; unfold M64 at hlt; unfold top at h4; omega
        rcases hsize48 with h4s | h8s
        · have hk : (if memSize f = some 8 then (8 : Nat) else 4) = 4 := by simp [h4s]
          simp only [hk] at h2 ⊢
          have hadr : a_nat = s0.reg base0 + (Ode.ev ρ3 o).toNat := by omega
          have hperm : allowed (ctx.contract.perm ctx.pieces s0).write a_nat 4 = true := by
            apply allowed_of; intro y hy1' hy2'
            simp only [Contract.perm, Bool.or_eq_true]; right; unfold Contract.inOut
            exact List.any_eq_true.mpr ⟨(name, base0, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          let s3' : Sym := { s3 with facts := o :: Lin.sub (Lin.const ((n : Int) - (4 : Nat))) o :: s3.facts }
          have hH3f : ∀ g ∈ s3'.facts, g.holds ρ3 := fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg
            · exact h1
            · rcases List.mem_cons.mp hg with rfl | hg
              · show 0 ≤ ev ρ3 (Lin.sub (Lin.const ((n : Int) - (4 : Nat))) o); rw [ev_sub, ev_const]; omega
              · exact H3.facts g hg
          have hW3f : ∀ g ∈ s3'.facts, bounded s3'.nvars g := fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hbo
            · rcases List.mem_cons.mp hg with rfl | hg
              · exact bounded_sub (bounded_const _ _) hbo
              · exact wf3.facts g hg
          have H3' : Holds ctx s0 ρ3 s3' st := { H3 with facts := hH3f }
          have wf3' : WF ctx s3' := { wf3 with facts := hW3f, words := wf3.words.mono rfl rfl rfl (Nat.le_refl _) }
          obtain ⟨ρ4, c4⟩ := pushMutBytes_sound E hw0 hmr storeClean (k := 4) a_nat x H3' wf3' hlk hbo sx3.2.2 h1 (by omega) hxm hadr
          refine ⟨4, ρ4, h4s, hperm, ⟨c4.agree, c4.mono, c4.holds, c4.wf⟩, fun m b hcb Mm => ?_⟩
          have eo4 : Ode.ev ρ4 o = Ode.ev ρ3 o := (ev_agree hbo c4.agree).symm
          rw [hadr, ← eo4]
          exact pushMutBytes_mutsMarks E hw0 hmr 4 (by omega) hcb (lookup_mem hlk) (Mm.agree wf3.muts c4.agree) (by rw [eo4]; exact h1) (by rw [eo4]; omega)
        · have hk : (if memSize f = some 8 then (8 : Nat) else 4) = 8 := by simp [h8s]
          simp only [hk] at h2 ⊢
          have hadr : a_nat = s0.reg base0 + (Ode.ev ρ3 o).toNat := by omega
          have hperm : allowed (ctx.contract.perm ctx.pieces s0).write a_nat 8 = true := by
            apply allowed_of; intro y hy1' hy2'
            simp only [Contract.perm, Bool.or_eq_true]; right; unfold Contract.inOut
            exact List.any_eq_true.mpr ⟨(name, base0, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          let s3' : Sym := { s3 with facts := o :: Lin.sub (Lin.const ((n : Int) - (8 : Nat))) o :: s3.facts }
          have hH3f : ∀ g ∈ s3'.facts, g.holds ρ3 := fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg
            · exact h1
            · rcases List.mem_cons.mp hg with rfl | hg
              · show 0 ≤ ev ρ3 (Lin.sub (Lin.const ((n : Int) - (8 : Nat))) o); rw [ev_sub, ev_const]; omega
              · exact H3.facts g hg
          have hW3f : ∀ g ∈ s3'.facts, bounded s3'.nvars g := fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hbo
            · rcases List.mem_cons.mp hg with rfl | hg
              · exact bounded_sub (bounded_const _ _) hbo
              · exact wf3.facts g hg
          have H3' : Holds ctx s0 ρ3 s3' st := { H3 with facts := hH3f }
          have wf3' : WF ctx s3' := { wf3 with facts := hW3f, words := wf3.words.mono rfl rfl rfl (Nat.le_refl _) }
          obtain ⟨ρ4, c4⟩ := pushMutBytes_sound E hw0 hmr storeClean (k := 8) a_nat x H3' wf3' hlk hbo sx3.2.2 h1 (by omega) hxm hadr
          refine ⟨8, ρ4, h8s, hperm, ⟨c4.agree, c4.mono, c4.holds, c4.wf⟩, fun m b hcb Mm => ?_⟩
          have eo4 : Ode.ev ρ4 o = Ode.ev ρ3 o := (ev_agree hbo c4.agree).symm
          rw [hadr, ← eo4]
          exact pushMutBytes_mutsMarks E hw0 hmr 8 (by omega) hcb (lookup_mem hlk) (Mm.agree wf3.muts c4.agree) (by rw [eo4]; exact h1) (by rw [eo4]; omega)
      · exact (refuse_ok hmst).elim

theorem values_two {perm : Perm} {bind : Bind} {st : State} {a b : Expr} {xa xb : Nat}
    (h1 : value perm bind st a = some xa) (h2 : value perm bind st b = some xb) : values perm bind st [a, b] = some [xa, xb] := by
  simp [values, h1, h2]

theorem frameOffset_eval {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} (H : Holds ctx s0 ρ s st) (addr : Row) :
    ev ρ (frameOffset addr) = ev ρ addr - s0.reg RSP := by
  simp only [frameOffset, ev_sub, ev_var, H.entry RSP ctx.rsp_lt]

theorem frameSpan_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {addr : Row} {n : Nat}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (ok : ∀ g ∈ frameSpanGoals ctx s addr n, g.holds ρ) :
    ∃ a : Nat, (a : Int) = ev ρ addr ∧ a < M64 ∧ s0.reg RSP - ctx.contract.stack ≤ a ∧ a + n ≤ s0.reg RSP := by
  let o := frameOffset addr
  have lo := ok (Lin.add o (Lin.const ctx.contract.stack)) (by simp [frameSpanGoals, o])
  have hi := ok (Lin.sub (Lin.const (-(n : Int))) o) (by simp [frameSpanGoals, o])
  simp only [holds_iff, ev_add, ev_sub, ev_const, o, frameOffset_eval H] at lo hi
  have hs := E.stack
  have hl := E.small RSP
  exact ⟨(ev ρ addr).toNat, by omega, by omega, by omega, by omega⟩

theorem frameSpan_perm {ctx : Ctx} {s0 : State} {a n : Nat}
    (lo : s0.reg RSP - ctx.contract.stack ≤ a) (hi : a + n ≤ s0.reg RSP) :
    allowed (ctx.contract.perm ctx.pieces s0).read a n = true ∧ allowed (ctx.contract.perm ctx.pieces s0).write a n = true := by
  have hle := Contract.stack_le_stackAt ctx.contract s0
  have inside (x : Nat) (hx : a ≤ x) (hy : x < a + n) : ctx.contract.inFrame s0 x = true := by
    simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]
    omega
  exact ⟨allowed_of _ _ _ (fun x h1 h2 => by simp [Contract.perm, inside x h1 h2]),
    allowed_of _ _ _ (fun x h1 h2 => by simp [Contract.perm, inside x h1 h2])⟩

/-- A store wholly inside the frame and below the saved scalar words does not affect other regions. -/
theorem Holds.frameSpanWrite {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) {mem' : Nat → Byte} {a n : Nat} {spill : List (Row × List Nat)}
    (lo : s0.reg RSP - ctx.contract.stack ≤ a) (hi : a + n ≤ s0.reg RSP)
    (apart : ∀ o v, (o, v) ∈ s.frame → a + n ≤ ((s0.reg RSP : Int) + o).toNat)
    (same : ∀ y, y < a ∨ a + n ≤ y → mem' y = st.mem y)
    (saved : ∀ o ids, (o, ids) ∈ spill → 0 ≤ (s0.reg RSP : Int) + ev ρ o ∧ ∀ k, k < ids.length →
      load mem' (((s0.reg RSP : Int) + ev ρ o).toNat + 4 * k) 4 = den (inpOf ctx s0) ρ s.terms (ids.getD k 0)) :
    Holds ctx s0 ρ { s with spill := spill, frameW := [], frameB := [], frameRuns := [], muts := keepOutMuts s.muts, range := none } { st with mem := mem' } where
  frameRuns := fun _ h => nomatch h
  range := fun _ h => nomatch h
  vecIntact := H.vecIntact
  entry := H.entry
  data := H.data
  reg := H.reg
  small := H.small
  zf := H.zf
  cf := H.cf
  facts := H.facts
  bytes := H.bytes
  spec := H.spec
  frameW := fun _ _ h => nomatch h
  frameB := fun _ _ h => nomatch h
  frame o v m := by
    obtain ⟨h1, h2, h3⟩ := H.frame o v m
    have space := apart o v m
    have e := load_congr mem' st.mem ((s0.reg RSP : Int) + o).toNat 8 (fun y hy _ => same y (Or.inr (by omega)))
    exact ⟨h1, h2, by rw [e]; exact h3⟩
  mem y outside hout := by
    have out := outside
    have hle := Contract.stack_le_stackAt ctx.contract s0
    simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at out
    show mem' y = s0.mem y
    rw [same y (by omega)]
    exact H.mem y outside hout
  wrote w o x m := by
    obtain ⟨nm, r, count, hr, h1, h2, val⟩ := H.wrote w o x m
    have disjoint := (E.out (List.mem_of_getElem? hr)).2
    refine ⟨nm, r, count, hr, h1, h2, ?_⟩
    show (mem' (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ x
    rw [same _ (by omega)]
    exact val
  words := by
    refine ⟨H.words.vec, ?_, ?_, saved⟩
    · intro w m x r count hr k hk
      have disjoint := (E.out (List.mem_of_getElem? hr)).2
      show mem' (s0.reg r + k) = s0.mem (s0.reg r + k)
      rw [same _ (by omega)]
      exact H.words.intact w m x r count hr k hk
    · intro w j i m x r count hr
      obtain ⟨within, hh⟩ := H.words.wrote w j i m x r count hr
      have disjoint := (E.out (List.mem_of_getElem? hr)).2
      refine ⟨within, fun b hb => ?_⟩
      show (mem' (s0.reg r + 4 * j + b)).val = _
      rw [same _ (by omega)]
      exact hh b hb
  known := H.known
  mutBytes := H.mutBytes
  muts k mv bc m := by
    obtain ⟨m1, w, rfl⟩ := keepOutMuts_mem m
    obtain ⟨base, count, bs, hloc, hml, hval, hsem, hblen, hmem⟩ := H.muts (.out w) mv bc m1
    obtain ⟨hmr, nm, r, hr, rfl⟩ := hloc
    have disjoint := (E.out (List.mem_of_getElem? hr)).2
    refine ⟨s0.reg r, count, bs, ⟨hmr, nm, r, hr, rfl⟩, hml, hval, hsem, hblen, fun j hj => ?_⟩
    show (mem' (s0.reg r + j)).val = bs[j]
    rw [same _ (by omega)]
    exact hmem j hj

theorem savedWordSpan_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {addr : Row} {a n : Nat}
    (H : Holds ctx s0 ρ s st) (ea : (a : Int) = ev ρ addr) (ok : ∀ g ∈ savedWordGoals s addr n, g.holds ρ) :
    ∀ o v, (o, v) ∈ s.frame → a + n ≤ ((s0.reg RSP : Int) + o).toNat := by
  intro o v m
  have hh := ok (Lin.sub (Lin.const (o - n)) (frameOffset addr)) (List.mem_map.mpr ⟨(o, v), m, rfl⟩)
  simp only [holds_iff, ev_sub, ev_const, frameOffset_eval H, ← ea] at hh
  omega

theorem symTouchFrame_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s s' : Sym} {addr : Row}
    {items rest : Items} (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (h : symTouchFrame ctx s addr items = .ok (s', rest)) (a x : Nat)
    (matchAddr : ∀ A : Nat, (A : Int) = ev ρ addr → A < M64 → a = A) :
    allowed (ctx.contract.perm ctx.pieces s0).write a 1 = true ∧
      (∀ k mv bc, (k, (mv, bc)) ∈ s'.muts → (k, (mv, bc)) ∈ s.muts) ∧
      (∀ k mv bc base n, (k, (mv, bc)) ∈ s'.muts → k.loc ctx s0 base n → a + 1 ≤ base ∨ base + n ≤ a) ∧
      Carried ctx s0 ρ s ρ s' { st with mem := store st.mem a x 1 } := by
  unfold symTouchFrame at h
  obtain ⟨_, _, hc, h1⟩ := V.bind_ok h
  obtain ⟨_, _, hd, he⟩ := V.bind_ok h1
  have hs := V.pure_ok he
  injection hs with eq _; subst s'
  obtain ⟨A, ea, lt, lo, hi⟩ := frameSpan_sound E H (entails_sound H.facts hc)
  have e := matchAddr A ea lt
  subst a
  have hle := Contract.stack_le_stackAt ctx.contract s0
  refine ⟨(frameSpan_perm (ctx := ctx) lo hi).2, fun k mv bc m => (keepOutMuts_mem m).1, ?_, ⟨Agree.refl _ _, Nat.le_refl _, ?_, ?_⟩⟩
  · intro k mv bc base n hm hloc
    obtain ⟨_, w, rfl⟩ := keepOutMuts_mem hm
    obtain ⟨_, nm, r, ho, rfl⟩ := hloc
    have hout := (E.outAt (List.mem_of_getElem? ho)).2
    omega
  · exact H.frameSpanWrite E lo hi (savedWordSpan_sound H ea (entails_sound H.facts hd))
      (fun y hy => store_other _ _ _ _ _ hy) (fun _ _ h => nomatch h)
  · exact ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h), wf.facts, wf.bytes, wf.spec, wf.wrote,
      wf.words.mono rfl rfl rfl (Nat.le_refl _), wf.known, (fun _ h => nomatch h), fun k mv bc m => wf.muts k mv bc (keepOutMuts_mem m).1, wf.mutBytes, wf.noMutWrote, wf.noMutWroteW, fun _ h => nomatch h⟩

theorem readByte_muts {ctx : Ctx} {s s' : Sym} {r : Nat} {o v : Row} {items rest : Items}
    (h : readByte ctx s r o items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold readByte at h
  cases ho : ctx.contract.regions[r]? with
  | none => simp [ho] at h; exact (refuse_ok h).elim
  | some _ =>
    simp only [ho] at h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    cases hl : lookupByte r o s.bytes with
    | some _ => simp only [hl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    | none =>
      simp only [hl] at h
      obtain ⟨mv, _, _, h⟩ := V.bind_ok h
      cases mv with
      | none => have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      | some v0 =>
        cases hl2 : lookupByteVar v0 r s.bytes with
        | none => simp only [hl2] at h; exact (refuse_ok h).elim
        | some _ =>
          simp only [hl2] at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
          have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

private theorem readBytes_muts {ctx : Ctx} {r : Nat} :
    ∀ (n : Nat) {s s' : Sym} {o v : Row} {items rest : Items},
    readBytes ctx s r o n items = .ok ((v, s'), rest) → s'.muts = s.muts
  | 0, _, _, _, _, _, _, h => by simp only [readBytes] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | k + 1, _, _, _, _, _, _, h => by
    simp only [readBytes] at h
    obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
    exact (readBytes_muts k e2).trans (readByte_muts e1)

theorem readBaseMutByte_muts {s s' : Sym} {mv : SVal} {n : Nat} {o v : Row} {items rest : Items}
    (h : readBaseMutByte s mv n o items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold readBaseMutByte at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
  cases hl : lookupMutByte s.facts mv o s.mutBytes with
  | some _ => simp only [hl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | none => simp only [hl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

theorem readInRunByte_muts {ctx : Ctx} {s s' : Sym} {w : Nat} {o v : Row} {items rest : Items}
    (h : readInRunByte ctx s w o items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold readInRunByte at h
  cases ho : ctx.contract.outs[w]? with
  | none => simp [ho] at h; exact (refuse_ok h).elim
  | some _ => simp only [ho] at h; exact readBaseMutByte_muts h

theorem readMutByte_muts {ctx : Ctx} :
    ∀ {mv : SVal} {s s' : Sym} {o v : Row} {items rest : Items},
    readMutByte ctx s mv o items = .ok ((v, s'), rest) → s'.muts = s.muts
  | .inRun _, _, _, _, _, _, _, h => readInRunByte_muts h
  | .mutCall _ _ _, _, _, _, _, _, _, h => readBaseMutByte_muts h
  | .put _ _ _ _, _, _, _, _, _, _, h => by
    simp only [readMutByte] at h
    split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · split at h
      · exact readMutByte_muts h
      · obtain ⟨cmp, _, _, h⟩ := V.bind_ok h
        cases cmp <;> simp only at h
        · have h1 := readMutByte_muts h; exact h1
        · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · have h1 := readMutByte_muts h; exact h1
  | .lin _, _, _, _, _, _, _, h | .region _, _, _, _, _, _, _, h | .slice _ _ _, _, _, _, _, _, _, h
  | .bool _, _, _, _, _, _, _, h | .seq _ _ _ _, _, _, _, _, _, _, h => by
    simp only [readMutByte] at h; exact (refuse_ok h).elim

private theorem readMutBytes_muts {ctx : Ctx} {mv : SVal} :
    ∀ (n : Nat) {s s' : Sym} {o v : Row} {items rest : Items},
    readMutBytes ctx s mv o n items = .ok ((v, s'), rest) → s'.muts = s.muts
  | 0, _, _, _, _, _, _, h => by simp only [readMutBytes] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | k + 1, _, _, _, _, _, _, h => by
    simp only [readMutBytes] at h
    obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
    exact (readMutBytes_muts k e2).trans (readMutByte_muts e1)

theorem withTab_muts {s s' : Sym} {ids : List Nat} {p : Tab → List Nat × Tab} {items rest : Items}
    (h : withTab s p items = .ok ((ids, s'), rest)) : s'.muts = s.muts := by
  unfold withTab at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

theorem symLoadWords_muts {ctx : Ctx} {s s' : Sym} {addr : Row} {width : Nat} {ids : List Nat} {items rest : Items}
    (h : symLoadWords ctx s addr width items = .ok ((ids, s'), rest)) : s'.muts = s.muts := by
  let bytes := if width = 4 then "sixteen" else if width = 1 then "four" else if width = 2 then "eight" else "sixty-four"
  let badSize := if width = 4 then "sixteen bytes that are not four words of the run"
                 else if width = 1 then "four bytes that are not a word of the run"
                 else if width = 2 then "eight bytes that are not two words of the run"
                 else "sixty-four bytes that are not sixteen words of the run"
  have hval : ∀ {items' : Items},
      (match findValArray addr ctx.contract.valArrays 0 with
      | some (k, _, _, l, ch, el, c) =>
        let i := c.toNat / el
        if 0 < ch ∧ 0 < el ∧ el % 4 = 0 ∧ c.toNat + 4 * width ≤ el * (i + 1) then do
          entail s.facts (Lin.sub (Lin.var l) (Lin.const ((i + 1) * ch)))
          let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + ctx.contract.regions.length + k
          withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
        else refuse badSize
      | none =>
        match findRegion addr ctx.contract.regions 0 with
        | some (.region k off) =>
          match Lin.isConst off, ctx.contract.regions[k]? with
          | some c, some (_, l) =>
            if 0 ≤ c ∧ c % 4 = 0 then do
              entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
              let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + k
              withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
            else refuse badSize
          | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
        | _ => refuse s!"{bytes} bytes that are of no run of words given to read") items' = .ok ((ids, s'), rest) →
      s'.muts = s.muts := by
    intro items' h1
    cases hva : findValArray addr ctx.contract.valArrays 0 with
    | some va =>
      simp only [hva] at h1
      split at h1
      · obtain ⟨_, _, _, h1⟩ := V.bind_ok h1; exact withTab_muts h1
      · exact (refuse_ok h1).elim
    | none =>
      simp only [hva] at h1
      cases hr : findRegion addr ctx.contract.regions 0 with
      | none => simp only [hr] at h1; exact (refuse_ok h1).elim
      | some rg =>
        cases rg with
        | region k off =>
          simp only [hr] at h1
          cases hco : Lin.isConst off <;> cases hrg : ctx.contract.regions[k]? <;> simp only [hco, hrg] at h1
          all_goals try exact (refuse_ok h1).elim
          split at h1
          · obtain ⟨_, _, _, h1⟩ := V.bind_ok h1; exact withTab_muts h1
          · exact (refuse_ok h1).elim
        | _ => simp only [hr] at h1; exact (refuse_ok h1).elim
  have hout : ∀ {items' : Items},
      (match findOut addr ctx.contract.outs 0 with
      | some (.out w off) =>
        match Lin.isConst off, ctx.contract.outs[w]? with
        | some c, some (_, r, n) =>
          match runAt r (ctx.contract.fixeds ++ ctx.contract.inouts) 0 with
          | some j =>
            match (ctx.contract.fixeds ++ ctx.contract.inouts)[j]? with
            | some (_, _, n') =>
              if 0 ≤ c ∧ c % 4 = 0 ∧ c + 4 * width ≤ n ∧ c + 4 * width ≤ n' then
                if s.intact.contains w then
                  withTab s (termsOf intern ((List.range width).map fun i => Node.input j (c.toNat / 4 + i)))
                else
                  match wroteWIds s.wroteW w (c.toNat / 4) width 0 with
                  | some ids => pure (ids, s)
                  | none => refuse "a read of a run given to read and write after it was written to: not here yet"
              else refuse badSize
            | none => refuse s!"{bytes} bytes of a run given only to write"
          | none => refuse s!"{bytes} bytes of a run given only to write"
        | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
      | _ =>
        match Lin.isConst (Lin.sub addr (Lin.var RSP)), s.sp with
        | some o, some sp =>
          if sp ≤ o ∧ o + 4 * (width : Int) ≤ 0 then
            match (if width % 2 = 0 then framePairRows s o (width / 2) else none) with
            | some rows => withTab s (termsOf (wAtomK s.known) rows)
            | none =>
              match (if width % 2 = 0 then framePairNodes s o (width / 2) else none) with
              | some nodes => withTab s (termsOf intern nodes)
              | none =>
                match frameWIds s.frameW o width 0 with
                | some ids => pure (ids, s)
                | none => refuse s!"{bytes} bytes of the frame that are not known words"
          else refuse s!"{bytes} bytes that are of no run of words given to read"
        | _, _ =>
          match findValArray addr ctx.contract.valArrays 0 with
          | some (k, _, _, l, ch, el, c) =>
            let i := c.toNat / el
            if 0 < ch ∧ 0 < el ∧ el % 4 = 0 ∧ c.toNat + 4 * width ≤ el * (i + 1) then do
              entail s.facts (Lin.sub (Lin.var l) (Lin.const ((i + 1) * ch)))
              let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + ctx.contract.regions.length + k
              withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
            else refuse badSize
          | none =>
            match findRegion addr ctx.contract.regions 0 with
            | some (.region k off) =>
              match Lin.isConst off, ctx.contract.regions[k]? with
              | some c, some (_, l) =>
                if 0 ≤ c ∧ c % 4 = 0 then do
                  entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
                  let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + k
                  withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
                else refuse badSize
              | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
            | _ => refuse s!"{bytes} bytes that are of no run of words given to read") items' = .ok ((ids, s'), rest) →
      s'.muts = s.muts := by
    intro items' h1
    have hframe : ∀ {items'' : Items},
        (match Lin.isConst (Lin.sub addr (Lin.var RSP)), s.sp with
        | some o, some sp =>
          if sp ≤ o ∧ o + 4 * (width : Int) ≤ 0 then
            match (if width % 2 = 0 then framePairRows s o (width / 2) else none) with
            | some rows => withTab s (termsOf (wAtomK s.known) rows)
            | none =>
              match (if width % 2 = 0 then framePairNodes s o (width / 2) else none) with
              | some nodes => withTab s (termsOf intern nodes)
              | none =>
                match frameWIds s.frameW o width 0 with
                | some ids => pure (ids, s)
                | none => refuse s!"{bytes} bytes of the frame that are not known words"
          else refuse s!"{bytes} bytes that are of no run of words given to read"
        | _, _ =>
          match findValArray addr ctx.contract.valArrays 0 with
          | some (k, _, _, l, ch, el, c) =>
            let i := c.toNat / el
            if 0 < ch ∧ 0 < el ∧ el % 4 = 0 ∧ c.toNat + 4 * width ≤ el * (i + 1) then do
              entail s.facts (Lin.sub (Lin.var l) (Lin.const ((i + 1) * ch)))
              let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + ctx.contract.regions.length + k
              withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
            else refuse badSize
          | none =>
            match findRegion addr ctx.contract.regions 0 with
            | some (.region k off) =>
              match Lin.isConst off, ctx.contract.regions[k]? with
              | some c, some (_, l) =>
                if 0 ≤ c ∧ c % 4 = 0 then do
                  entail s.facts (Lin.sub l.row (Lin.const (c + 4 * width)))
                  let j := ctx.contract.fixeds.length + ctx.contract.inouts.length + k
                  withTab s (termsOf intern ((List.range width).map fun m => Node.input j (c.toNat / 4 + m)))
                else refuse badSize
              | _, _ => refuse s!"{bytes} bytes at a place of a run that is no number"
            | _ => refuse s!"{bytes} bytes that are of no run of words given to read") items'' = .ok ((ids, s'), rest) →
        s'.muts = s.muts := by
      intro items'' h2
      cases hc : Lin.isConst (Lin.sub addr (Lin.var RSP)) with
      | none => simp only [hc] at h2; exact hval h2
      | some o =>
        cases hsp : s.sp with
        | none => simp only [hc, hsp] at h2; exact hval h2
        | some sp =>
          simp only [hc, hsp] at h2
          split at h2
          · cases h1 : (if width % 2 = 0 then framePairRows s o (width / 2) else none) with
            | some rows => simp only [h1] at h2; exact withTab_muts h2
            | none =>
              simp only [h1] at h2
              cases h3 : (if width % 2 = 0 then framePairNodes s o (width / 2) else none) with
              | some nodes => simp only [h3] at h2; exact withTab_muts h2
              | none =>
                simp only [h3] at h2
                cases h4 : frameWIds s.frameW o width 0 with
                | some ids0 => simp only [h4] at h2; have := V.pure_ok h2; injection this with hp _; injection hp with _ hs; subst hs; rfl
                | none => simp only [h4] at h2; exact (refuse_ok h2).elim
          · exact (refuse_ok h2).elim
    cases ho : findOut addr ctx.contract.outs 0 with
    | some w0 =>
      cases w0 with
      | out w off =>
        simp only [ho] at h1
        cases hco : Lin.isConst off <;> cases how : ctx.contract.outs[w]? <;> simp only [hco, how] at h1
        all_goals try exact (refuse_ok h1).elim
        rename_i c rn
        rcases rn with ⟨_, r, n⟩
        cases hrun : runAt r (ctx.contract.fixeds ++ ctx.contract.inouts) 0 with
        | none => simp only [hrun] at h1; exact (refuse_ok h1).elim
        | some j =>
          simp only [hrun] at h1
          cases hwr : (ctx.contract.fixeds ++ ctx.contract.inouts)[j]? with
          | none => simp only [hwr] at h1; exact (refuse_ok h1).elim
          | some wr =>
            simp only [hwr] at h1
            split at h1
            · split at h1
              · exact withTab_muts h1
              · cases hww : wroteWIds s.wroteW w (c.toNat / 4) width 0 with
                | none => simp only [hww] at h1; exact (refuse_ok h1).elim
                | some ids0 => simp only [hww] at h1; have := V.pure_ok h1; injection this with hp _; injection hp with _ hs; subst hs; rfl
            · exact (refuse_ok h1).elim
      | frame _ | region _ _ | data _ => simp only [ho] at h1; exact hframe h1
    | none => simp only [ho] at h1; exact hframe h1
  unfold symLoadWords at h; dsimp only at h
  cases hf : findOut addr ctx.contract.fixeds 0 with
  | some w0 =>
    cases w0 with
    | out j off =>
      simp only [hf] at h
      cases hco : Lin.isConst off <;> cases hfx : ctx.contract.fixeds[j]? <;> simp only [hco, hfx] at h
      all_goals try exact (refuse_ok h).elim
      split at h
      · exact withTab_muts h
      · exact (refuse_ok h).elim
    | frame _ | region _ _ | data _ => simp only [hf] at h; exact hout h
  | none => simp only [hf] at h; exact hout h

private theorem valOfTerm_muts (s : Sym) (id : Nat) : (valOfTerm s id).2.muts = s.muts := by
  unfold valOfTerm
  cases s.tab.arr[id]? with
  | none => cases knownTermVal id s.known <;> rfl
  | some nd =>
    cases nd with
    | atom r =>
      dsimp only
      by_cases hw : isWord32Row s r = true
      · simp [hw]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]; cases knownTermVal id s.known <;> rfl
    | _ => dsimp only; cases knownTermVal id s.known <;> rfl

private theorem symLoadWordScalar_muts {ctx : Ctx} {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items}
    (h : symLoadWordScalar ctx s addr size items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symLoadWordScalar at h
  split at h
  · obtain ⟨⟨ids, s1⟩, _, e1, h⟩ := V.bind_ok h
    cases ids with
    | cons id0 rest0 =>
      cases rest0 with
      | nil =>
        simp only at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        exact (valOfTerm_muts s1 id0).trans (symLoadWords_muts e1)
      | cons _ _ => exact (refuse_ok h).elim
    | nil => exact (refuse_ok h).elim
  · split at h
    · obtain ⟨⟨ids, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases ids with
      | cons id0 rest0 =>
        cases rest0 with
        | cons id1 rest1 =>
          cases rest1 with
          | nil =>
            simp only at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
            exact ((valOfTerm_muts _ id1).trans (valOfTerm_muts s1 id0)).trans (symLoadWords_muts e1)
          | cons _ _ => exact (refuse_ok h).elim
        | nil => exact (refuse_ok h).elim
      | nil => exact (refuse_ok h).elim
    · exact (refuse_ok h).elim

theorem holdCallRow_muts (s : Sym) (c : SCall) (hi : Option Nat) : (holdCallRow s c hi).2.muts = s.muts := by
  unfold holdCallRow; cases knownValue s.spec c <;> rfl

private theorem holdFrameRunBytes_muts (fr : FrameRun) :
    ∀ (sz : Nat) (rel : Row) (s : Sym), (holdFrameRunBytes fr rel s sz).2.muts = s.muts
  | 0, _, _ => rfl
  | 1, rel, s => holdCallRow_muts s _ _
  | k + 2, rel, s => by
    simp only [holdFrameRunBytes]
    exact (holdFrameRunBytes_muts fr (k + 1) _ _).trans (holdCallRow_muts s _ _)

private theorem symLoadFrameRun_muts {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items}
    (h : symLoadFrameRun s addr size items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symLoadFrameRun at h
  split at h
  · exact (refuse_ok h).elim
  · dsimp only at h
    cases hp : pickFrameRun s.facts (Lin.sub addr (Lin.var RSP)) size s.frameRuns with
    | none => simp only [hp] at h; exact (refuse_ok h).elim
    | some fr =>
      simp only [hp] at h
      obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
      by_cases h1 : (fr.elemBytes == 1) = true
      · simp only [h1, ↓reduceIte] at h
        have := V.pure_ok h; injection this with hp' _; injection hp' with _ hs; subst hs
        exact holdFrameRunBytes_muts fr size _ s
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h2 : (fr.elemBytes == size) = true
        · simp only [h2, ↓reduceIte] at h
          by_cases h3 : (Lin.isConst (Lin.splitMod (Lin.sub (Lin.sub addr (Lin.var RSP)) (Lin.const fr.off)) (fr.elemBytes : Int)).2 == some 0) = true
          · simp only [h3, ↓reduceIte] at h
            have := V.pure_ok h; injection this with hp' _; injection hp' with _ hs; subst hs
            exact holdCallRow_muts s _ _
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim

private theorem symLoadFixed_muts {ctx : Ctx} {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items}
    (h : symLoadFixed ctx s addr size items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symLoadFixed at h
  cases hf : findOut addr ctx.contract.fixeds 0 with
  | some w0 =>
    cases w0 with
    | out j off =>
      simp only [hf] at h
      split at h
      · exact symLoadWordScalar_muts h
      · cases hco : Lin.isConst off with
        | none => simp only [hco] at h; exact (refuse_ok h).elim
        | some c =>
          cases hfx : ctx.contract.fixeds[j]? with
          | none => simp only [hco, hfx] at h; exact (refuse_ok h).elim
          | some fx =>
            simp only [hco, hfx] at h
            split at h
            · cases hkl : knownLoad j c.toNat s.known with
              | some _ => simp only [hkl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
              | none => simp only [hkl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
            · exact (refuse_ok h).elim
    | frame _ | region _ _ | data _ =>
      simp only [hf] at h
      split at h
      · exact symLoadWordScalar_muts h
      · split at h
        · exact symLoadFrameRun_muts h
        · exact (refuse_ok h).elim
  | none =>
    simp only [hf] at h
    split at h
    · exact symLoadWordScalar_muts h
    · split at h
      · exact symLoadFrameRun_muts h
      · exact (refuse_ok h).elim

private theorem symLoadFrameMut_muts {ctx : Ctx} {s s' : Sym} {c : Int} {size : Nat} {v : EV} {act : V (EV × Sym)}
    {items rest : Items} (hopt : symLoadFrameMut ctx s c size = some act) (hact : act items = .ok ((v, s'), rest)) :
    s'.muts = s.muts := by
  unfold symLoadFrameMut at hopt
  split at hopt
  · split at hopt
    · injection hopt with hopt; subst hopt
      obtain ⟨⟨_, s1⟩, _, e1, hp⟩ := V.bind_ok hact
      have := V.pure_ok hp; injection this with hp _; injection hp with _ hs; subst hs
      exact readMutBytes_muts size e1
    · cases hopt
  · cases hopt

private theorem symLoad_muts {ctx : Ctx} {s s' : Sym} {addr : Row} {size : Nat} {v : EV} {items rest : Items}
    (h : symLoad ctx s addr size items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symLoad at h
  cases hl : locate ctx addr with
  | some loc =>
    rw [hl] at h; dsimp only at h
    cases loc with
    | frame c =>
      dsimp only at h
      split at h
      · split at h
        · exact symLoadFrameRun_muts h
        · cases hfl : s.frame.lookup c with
          | some _ => simp only [hfl] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
          | none =>
            simp only [hfl] at h
            split at h
            · exact symLoadWordScalar_muts h
            · cases hfm : symLoadFrameMut ctx s c 8 with
              | some act => simp only [hfm] at h; exact symLoadFrameMut_muts hfm h
              | none => simp only [hfm] at h; exact (refuse_ok h).elim
      · split at h
        · split at h
          · exact symLoadWordScalar_muts h
          · split at h
            · exact symLoadFrameRun_muts h
            · cases hfm : symLoadFrameMut ctx s c 4 with
              | some act => simp only [hfm] at h; exact symLoadFrameMut_muts hfm h
              | none => simp only [hfm] at h; exact symLoadWordScalar_muts h
        · split at h
          · cases hfb : s.frameB.lookup c with
            | some _ => simp only [hfb] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
            | none =>
              simp only [hfb] at h
              split at h
              · exact symLoadFrameRun_muts h
              · cases hfm : symLoadFrameMut ctx s c 1 with
                | some act => simp only [hfm] at h; exact symLoadFrameMut_muts hfm h
                | none => simp only [hfm] at h; exact (refuse_ok h).elim
          · split at h
            · exact symLoadFrameRun_muts h
            · cases hfm : symLoadFrameMut ctx s c size with
              | some act => simp only [hfm] at h; exact symLoadFrameMut_muts hfm h
              | none => simp only [hfm] at h; exact (refuse_ok h).elim
    | region r o =>
      dsimp only at h
      split at h
      · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        show s1.muts = s.muts; exact readByte_muts e1
      · split at h
        · obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
          have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
          show s1.muts = s.muts; exact readBytes_muts size e1
        · exact (refuse_ok h).elim
    | data c =>
      dsimp only at h
      split at h
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · exact (refuse_ok h).elim
    | out w o =>
      dsimp only at h
      split at h
      · cases hlk : s.muts.lookup (.out w) with
        | none => simp only [hlk] at h; exact (refuse_ok h).elim
        | some mv =>
          cases ho : ctx.contract.outs[w]? with
          | none => simp only [hlk, ho] at h; exact (refuse_ok h).elim
          | some rn =>
            simp only [hlk, ho] at h
            split at h
            · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
              obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
              have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
              simpa using readMutBytes_muts size e1
            · exact (refuse_ok h).elim
      · split at h
        · exact symLoadWordScalar_muts h
        · exact (refuse_ok h).elim
  | none => rw [hl] at h; dsimp only at h; exact symLoadFixed_muts h

theorem symDivide_muts (s : Sym) (x : Row) (m : Int) : (symDivide s x m).2.2.muts = s.muts := by
  unfold symDivide; cases divided s x m <;> rfl

private theorem symLow_muts (s : Sym) (x : Row) (m : Int) : (symLow s x m).2.muts = s.muts := by
  unfold symLow; split; · rfl
  · split; · rfl
    · split; · rfl
      · split
        · rfl
        · exact symDivide_muts s x m

private theorem symQuot_muts (s : Sym) (x : Row) (m : Int) : (symQuot s x m).2.muts = s.muts := by
  unfold symQuot; split; · rfl
  · split
    · rfl
    · exact symDivide_muts s x m

private theorem extractField_muts {oc : Option Contract} {s s' : Sym} {x r : Row} {m : Int} {items rest : Items}
    (h : extractField oc s x m items = .ok ((r, s'), rest)) : s'.muts = s.muts := by
  unfold extractField at h
  by_cases h0 : (m == 0) = true
  · simp only [h0, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : maskSpan m with
    | none => simp only [hm] at h; exact (refuse_ok h).elim
    | some kw =>
      rcases kw with ⟨k, w⟩
      simp only [hm] at h
      cases k with
      | zero =>
        by_cases ha : oc.any (fun c => isAligned c x (2 ^ w)) = true
        · simp only [ha, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s x _
      | succ k' =>
        by_cases h64 : (k' + 1 + w == 64) = true
        · simp only [h64, ↓reduceIte] at h
          by_cases ha : oc.any (fun c => isAligned c x (2 ^ (k' + 1))) = true
          · simp only [ha, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symQuot_muts s x _
        · simp only [h64, Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
          exact (symLow_muts _ _ _).trans (symQuot_muts s x _)

private theorem symAndField_muts {oc : Option Contract} {s s' : Sym} {x r : Row} {m : Int} {items rest : Items}
    (h : symAndField oc s x m items = .ok ((r, s'), rest)) : s'.muts = s.muts := by
  unfold symAndField at h
  obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
  show s1.muts = s.muts; exact extractField_muts e1

private theorem symAndFields_muts {oc : Option Contract} {s s' : Sym} {x r : Row} {m : Nat} {items rest : Items}
    (h : symAndFields oc s x m items = .ok ((r, s'), rest)) : s'.muts = s.muts := by
  unfold symAndFields at h; dsimp only at h
  by_cases hcond : 0 < m % 2 ^ maskEnd m ∧ m % 2 ^ maskEnd m < m
  · rw [if_pos hcond] at h
    cases hs : symSplit s.facts s.known x ((2 ^ maskEnd m : Nat) : Int) with
    | some qr =>
      rw [hs] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs2; subst hs2
      exact (symAndFields_muts e2).trans (symAndField_muts e1)
    | none =>
      rw [hs] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h; obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with _ hs2; subst hs2
      exact (symAndFields_muts e2).trans (symAndField_muts e1)
  · rw [if_neg hcond] at h; exact symAndField_muts h
termination_by m
decreasing_by
  all_goals first | omega | exact Nat.div_lt_self (by omega) (Nat.lt_of_le_of_lt hcond.1 (Nat.mod_lt _ (Nat.two_pow_pos _)))

private theorem withOverlap_muts {w : Int} {before : Nat} {x y : Row} {v v' : EV} {t s' : Sym} {items rest : Items}
    (h : withOverlap w before x y v t items = .ok ((v', s'), rest)) : s'.muts = t.muts := by
  unfold withOverlap at h
  split at h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · cases v with
    | equal _ _ | below _ _ => have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    | lin r =>
      cases hy : Lin.isConst y with
      | some m =>
        simp only [hy] at h; unfold maskOverlap at h; obtain ⟨⟨_, t1⟩, _, e1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
        show t1.muts = t.muts; exact symAndFields_muts e1
      | none =>
        cases hx : Lin.isConst x with
        | some m =>
          simp only [hy, hx] at h; unfold maskOverlap at h; obtain ⟨⟨_, t1⟩, _, e1, h⟩ := V.bind_ok h
          have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
          show t1.muts = t.muts; exact symAndFields_muts e1
        | none =>
          simp only [hy, hx] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl

theorem symOrKnown_muts {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symOrKnown s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symOrKnown at h; cases hko : knownOr x y s.known <;> simp only [hko] at h <;>
    (have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl)

private theorem symOrSmall_muts {s s' : Sym} {x : Row} {k : Int} {j : Nat} {v : EV} {items rest : Items}
    (h : symOrSmall s x k j items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symOrSmall at h
  split at h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · obtain ⟨⟨u, s1⟩, _, e1, h⟩ := V.bind_ok h
    cases u <;> try exact (refuse_ok h).elim
    have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symOrKnown_muts e1

theorem symOr_muts {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symOr s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symOr at h
  obtain ⟨⟨v1, t⟩, _, e1, h2⟩ := V.bind_ok h
  have ht : t.muts = s.muts := by
    unfold orValue at e1
    by_cases h1 : Lin.isConst y = some 0
    · simp only [h1, ↓reduceIte] at e1; have := V.pure_ok e1; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · simp only [h1, ↓reduceIte] at e1
      by_cases h2 : Lin.isConst x = some 0
      · simp only [h2, ↓reduceIte] at e1; have := V.pure_ok e1; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · simp only [h2, ↓reduceIte] at e1
        by_cases h3 : ((disjointOr s.facts s.known x y).isSome || (disjointOr s.facts s.known y x).isSome) = true
        · simp only [h3, ↓reduceIte] at e1; have := V.pure_ok e1; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at e1
          cases hp1 : orParts s.facts x y with
          | some kj => simp only [hp1] at e1; exact symOrSmall_muts e1
          | none =>
            simp only [hp1] at e1
            cases hp2 : orParts s.facts y x with
            | some kj => simp only [hp2] at e1; exact symOrSmall_muts e1
            | none => simp only [hp2] at e1; exact symOrKnown_muts e1
  exact (withOverlap_muts h2).trans ht

theorem symOrBitKnown_muts (s : Sym) (x y : Row) : (symOrBitKnown s x y).2.muts = s.muts := by
  unfold symOrBitKnown; repeat (first | rfl | split)

theorem symXorBitKnown_muts (s : Sym) (x y : Row) : (symXorBitKnown s x y).2.muts = s.muts := by
  unfold symXorBitKnown; repeat (first | rfl | split)

theorem symXorKnown_muts (s : Sym) (x y : Row) : (symXorKnown s x y).2.muts = s.muts := by
  unfold symXorKnown; repeat (first | rfl | exact symXorBitKnown_muts s x y | split)

theorem xorValue_muts {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : xorValue s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold xorValue at h
  exact (withOverlap_muts h).trans (symXorKnown_muts s x y)

theorem symXor_muts {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symXor s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symXor xorValue at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
  have hk : (symXorKnown s x y).2.muts = s.muts := by
    unfold symXorKnown
    repeat (first | rfl | exact symXorBitKnown_muts s x y | split)
  exact (withOverlap_muts h).trans hk

theorem symMul64Known_muts (s : Sym) (x y : Row) : (symMul64Known s x y).2.muts = s.muts := by
  unfold symMul64Known
  cases constOf s.facts x <;> cases constOf s.facts y
  · cases knownMul64Eq s.facts x y s.known <;> rfl
  · exact symLow_muts s _ _
  · exact symLow_muts s _ _
  · rfl

theorem symMul64_muts {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symMul64 s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symMul64 at h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
  have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
  exact symMul64Known_muts s x y

theorem symAndBitKnown_muts (s : Sym) (x y : Row) : (symAndBitKnown s x y).2.muts = s.muts := by
  unfold symAndBitKnown; repeat (first | rfl | split)

theorem symAnd_muts {oc : Option Contract} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symAnd oc s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  have hconst : ∀ {s s' : Sym} {x : Row} {m : Int} {v : EV} {items rest : Items},
      symAndConst oc s x m items = .ok ((v, s'), rest) → s'.muts = s.muts := by
    intro s s' x m v items rest h1
    unfold symAndConst at h1; split at h1
    · exact (refuse_ok h1).elim
    · obtain ⟨⟨_, s1⟩, _, e1, h1⟩ := V.bind_ok h1
      have := V.pure_ok h1; injection this with hp _; injection hp with _ hs; subst hs; exact symAndFields_muts e1
  unfold symAnd at h
  cases hcx : constOf s.facts x <;> cases hcy : constOf s.facts y <;> simp only [hcx, hcy] at h
  · unfold symAndVar at h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
      exact symAndBitKnown_muts s x y
    · split at h
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · cases hka : knownAnd x y s.known <;> simp only [hka] at h <;>
          (have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl)
  · exact hconst h
  · exact hconst h
  · split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · exact hconst h

private theorem symPrim_muts {f : String} {s s' : Sym} {x y : Row} {v : EV} {items rest : Items}
    (h : symPrim f s x y items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symPrim at h
  by_cases h1 : (f == "add64" || f == "at") = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : inRangeFast s (Lin.add x y) = true
    · simp only [h2, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨w, _, _, h⟩ := V.bind_ok h
      cases w with
      | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s _ _
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (f == "sub64") = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : inRangeFast s (Lin.sub x y) = true
      · simp only [h3, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨w, _, _, h⟩ := V.bind_ok h
        cases w with
        | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s _ _
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (f == "equal") = true
      · simp only [h3, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : (f == "below") = true
        · simp only [h4, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h5 : (f == "shl64") = true
          · simp only [h5, ↓reduceIte] at h
            cases hc : constOf s.facts y with
            | none => simp only [hc] at h; exact (refuse_ok h).elim
            | some k =>
              simp only [hc] at h; split at h
              · split at h
                · obtain ⟨kept, _, _, h⟩ := V.bind_ok h
                  cases kept with
                  | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s _ _
                · obtain ⟨kept, _, _, h⟩ := V.bind_ok h
                  cases kept with
                  | true => simp only [↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s _ _
              · exact (refuse_ok h).elim
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h6 : (f == "shr64") = true
            · simp only [h6, ↓reduceIte] at h
              cases hc : constOf s.facts y with
              | none => simp only [hc] at h; exact (refuse_ok h).elim
              | some k =>
                simp only [hc] at h; split at h
                · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symQuot_muts s _ _
                · exact (refuse_ok h).elim
            · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h7 : (f == "and64") = true
              · simp only [h7, ↓reduceIte] at h; exact symAnd_muts h
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h8 : (f == "sub8") = true
                · simp only [h8, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
                  exact (symLow_muts _ _ _).trans (symLow_muts s _ _)
                · simp only [h8, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h9 : (f == "setlow8") = true
                  · simp only [h9, ↓reduceIte] at h; have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs
                    exact (symLow_muts _ _ _).trans (symQuot_muts s _ _)
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim

private theorem symPrim1_muts {f : String} {s s' : Sym} {x : Row} {v : EV} {items rest : Items}
    (h : symPrim1 f s x items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symPrim1 at h
  split at h
  · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s x _
  · split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact symLow_muts s x _
    · exact (refuse_ok h).elim

private theorem symData_muts {ctx : Ctx} {bind : Bind} {s s' : Sym} {x : Row} {v : EV} {items rest : Items}
    (h : symData ctx bind s x items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symData at h; split at h
  · cases hc : Lin.isConst x with
    | none => simp only [hc] at h; exact (refuse_ok h).elim
    | some c =>
      simp only [hc] at h; split at h
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
      · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

private theorem symOn16_muts {ctx : Ctx} {s s' : Sym} {x : Row} {v : EV} {items rest : Items}
    (h : symOn16 ctx s x items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold symOn16 at h
  cases hc : Lin.isConst (Lin.sub x (Lin.var RSP)) with
  | none => simp only [hc] at h; exact (refuse_ok h).elim
  | some c =>
    simp only [hc] at h; split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · exact (refuse_ok h).elim

theorem symValue_muts {ctx : Ctx} {bind : Bind} :
    ∀ (e : Expr) {s s' : Sym} {ev : EV} {items rest : Items},
    symValue ctx bind s e items = .ok ((ev, s'), rest) → s'.muts = s.muts
  | .number _, _, _, _, _, _, h => by
    simp only [symValue] at h
    split at h
    · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · exact (refuse_ok h).elim
  | .lane _ _, _, _, _, _, _, h => by simp only [symValue] at h; exact (refuse_ok h).elim
  | .name n, _, _, _, _, _, h => by
    simp only [symValue] at h
    split at h
    · cases hb : (bind.lookup n).bind readInt <;> simp only [hb] at h
      · exact (refuse_ok h).elim
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
    · cases hr : ctx.regOf bind n <;> simp only [hr] at h
      · exact (refuse_ok h).elim
      · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; rfl
  | .call f [a, b], _, _, _, _, _, h => by
    simp only [symValue] at h
    obtain ⟨⟨e1, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨e2, s2⟩, _, h2, h⟩ := V.bind_ok h
    have hm12 := (symValue_muts b h2).trans (symValue_muts a h1)
    cases e1 <;> cases e2 <;> try exact (refuse_ok h).elim
    simp only at h
    cases hm : memSize f with
    | some sz => simp only [hm] at h; exact (symLoad_muts h).trans hm12
    | none =>
      simp only [hm] at h
      split at h
      · exact (symOr_muts h).trans hm12
      · split at h
        · exact (symAnd_muts h).trans hm12
        · split at h
          · exact (symXor_muts h).trans hm12
          · split at h
            · exact (symMul64_muts h).trans hm12
            · exact (symPrim_muts h).trans hm12
  | .call f [], _, _, _, _, _, h => by simp only [symValue] at h; exact (refuse_ok h).elim
  | .call f [a], _, _, _, _, _, h => by
    simp only [symValue] at h
    obtain ⟨⟨e1, s1⟩, _, h1, h⟩ := V.bind_ok h
    have hm1 := symValue_muts a h1
    cases e1 <;> try exact (refuse_ok h).elim
    simp only at h
    split at h
    · exact (symData_muts h).trans hm1
    · split at h
      · exact (symOn16_muts h).trans hm1
      · exact (symPrim1_muts h).trans hm1
  | .call f [a, b, c], _, _, _, _, _, h => by
    simp only [symValue] at h
    obtain ⟨⟨e1, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨e2, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨⟨e3, s3⟩, _, h3, h⟩ := V.bind_ok h
    have hm123 := ((symValue_muts c h3).trans (symValue_muts b h2)).trans (symValue_muts a h1)
    cases e1 with
    | equal _ _ | below _ _ => exact (refuse_ok h).elim
    | lin rx =>
      cases e2 with
      | equal _ _ | below _ _ => exact (refuse_ok h).elim
      | lin ry =>
        cases e3 with
        | equal _ _ | below _ _ => exact (refuse_ok h).elim
        | lin rz =>
          simp only at h
          split at h
          · cases h1' : Lin.isConst rx <;> cases h2' : Lin.isConst ry <;> cases h3' : Lin.isConst rz <;> simp only [h1', h2', h3'] at h
            all_goals try exact (refuse_ok h).elim
            split at h
            · have := V.pure_ok h; injection this with hp _; injection hp with _ hs; subst hs; exact hm123
            · exact (refuse_ok h).elim
          · exact (refuse_ok h).elim
  | .call f (_ :: _ :: _ :: _ :: _), _, _, _, _, _, h => by simp only [symValue] at h; exact (refuse_ok h).elim

theorem symStmt_scalar {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (hlw : LoadWordOk E) (h4 : Store4Ok E)
    (bind : Bind) {s s' : Sym} {stmt : Stmt} {storeClean : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symStmtC ctx bind s stmt storeClean items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (base u : Nat)
    (hv : ∀ place v, stmt ≠ .vset place v) (hw : ∀ place v, stmt ≠ .vset512 place v)
    -- (a store of eight bytes as two words of a run: its rule is shown where the words of runs are, SoundCallW.lean)
    (h8 : ∀ {s s' : Sym} {w n base : Nat} {name : String} {o xr : Row} {items rest : Items} {ρ : Nat → Int} {st : State} (a x : Nat),
      symStore8 ctx s w n o xr items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
      ctx.contract.outs[w]? = some (name, base, n) →
      (∀ c : Int, ev ρ o = c → 0 ≤ c → c + 8 ≤ n → a = s0.reg base + c.toNat) →
      EV.sem ρ s.nvars x (.lin xr) →
      allowed (ctx.contract.perm ctx.pieces s0).write a 8 = true ∧
        s'.muts = s.muts ∧
        (∀ k' mv' bc' base' n', (k', (mv', bc')) ∈ s.muts → k'.loc ctx s0 base' n' → a + 8 ≤ base' ∨ base' + n' ≤ a) ∧
        ∃ ρ', Carried ctx s0 ρ s ρ' s' { st with mem := store st.mem a x 8 }) :
    ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧ execStmt (ctx.contract.perm ctx.pieces s0) bind base u st stmt = some st' ∧ st'.rip = st.rip ∧
      MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind stmt storeClean ρ s st ρ' s' := by
  have noMem : ∀ {stmt : Stmt} {ρ' : Nat → Int} {s' : Sym},
      s'.muts = s.muts → (∀ f args v, stmtParts stmt ≠ some (.call f args, v)) →
      MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind stmt storeClean ρ s st ρ' s' :=
    fun hm hp => Or.inl ⟨fun k mv bc m => hm ▸ m, fun f args v _ _ h => (hp f args v h).elim⟩
  cases stmt with
  | nothing =>
    simp only [symStmtC] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, st, Carried.here H wf, rfl, rfl, noMem rfl (fun _ _ _ h => by cases h)⟩
  | touch _ =>
    simp only [symStmtC] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, st, Carried.here H wf, rfl, rfl, noMem rfl (fun _ _ _ h => by cases h)⟩
  | ret => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | call t => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | retLink r => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | callLink t r => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | syscall => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | jump t c => simp only [symStmtC] at h; exact (refuse_ok h).elim
  | vset place v => exact (hv place v rfl).elim
  | vset512 place v => exact (hw place v rfl).elim
  | set place v =>
    simp only [symStmtC] at h
    split at h
    next hu =>
      cases place with
      | number _ => exact (refuse_ok h).elim
      | lane _ _ => exact (refuse_ok h).elim
      | call _ _ => exact (refuse_ok h).elim
      | name n =>
        simp only at h
        split at h
        next hz =>
          have := V.pure_ok h
          injection this with h1 _
          subst h1
          exact ⟨ρ, { st with zf := u != 0 }, ⟨Agree.refl _ _, Nat.le_refl _, H.setZf .unknown _ trivial, wf.setZf .unknown trivial⟩,
            by simp [execStmt, hu, hz], rfl, noMem rfl (fun _ _ _ h => by cases h)⟩
        next hz =>
          split at h
          next hc =>
            have := V.pure_ok h
            injection this with h1 _
            subst h1
            exact ⟨ρ, { st with cf := u != 0 }, ⟨Agree.refl _ _, Nat.le_refl _, H.setCf .unknown _ trivial, wf.setCf .unknown trivial⟩,
              by simp [execStmt, hu, hz, hc], rfl, noMem rfl (fun _ _ _ h => by cases h)⟩
          next => exact (refuse_ok h).elim
    next hu =>
      obtain ⟨⟨ev, s1⟩, r1, e1, h⟩ := V.bind_ok h
      have hmut1 : s1.muts = s.muts := symValue_muts v e1
      obtain ⟨ρ1, x, c1, vx, sx⟩ := symValue_sound E hlw bind v e1 H wf
      cases place with
      | number _ => exact (refuse_ok h).elim
      | lane _ _ => exact (refuse_ok h).elim
      | name n =>
        simp only at h
        split at h
        next hz =>
          cases ev with
          | lin _ => exact (refuse_ok h).elim
          | equal a b =>
            have := V.pure_ok h
            injection this with h1 _
            subst h1
            exact ⟨ρ1, { st with zf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setZf _ _ (Flag.equal_holds sx.1), c1.wf.setZf _ sx.2⟩,
              by simp [execStmt, hu, hz, vx], rfl, noMem hmut1 (fun _ _ _ h => by cases h)⟩
          | below a b =>
            have := V.pure_ok h
            injection this with h1 _
            subst h1
            exact ⟨ρ1, { st with zf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setZf _ _ (Flag.below_holds sx.1), c1.wf.setZf _ sx.2⟩,
              by simp [execStmt, hu, hz, vx], rfl, noMem hmut1 (fun _ _ _ h => by cases h)⟩
        next hz =>
          split at h
          next hc =>
            cases ev with
            | lin _ => exact (refuse_ok h).elim
            | equal a b =>
              have := V.pure_ok h
              injection this with h1 _
              subst h1
              exact ⟨ρ1, { st with cf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setCf _ _ (Flag.equal_holds sx.1), c1.wf.setCf _ sx.2⟩,
                by simp [execStmt, hu, hz, hc, vx], rfl, noMem hmut1 (fun _ _ _ h => by cases h)⟩
            | below a b =>
              have := V.pure_ok h
              injection this with h1 _
              subst h1
              exact ⟨ρ1, { st with cf := x != 0 }, ⟨c1.agree, c1.mono, c1.holds.setCf _ _ (Flag.below_holds sx.1), c1.wf.setCf _ sx.2⟩,
                by simp [execStmt, hu, hz, hc, vx], rfl, noMem hmut1 (fun _ _ _ h => by cases h)⟩
          next hc =>
            cases hr : regOf bind n with
            | none => simp only [hr] at h; exact (refuse_ok h).elim
            | some r =>
              cases ev with
              | equal _ _ => simp only [hr] at h; exact (refuse_ok h).elim
              | below _ _ => simp only [hr] at h; exact (refuse_ok h).elim
              | lin xr =>
                simp only [hr] at h
                have := V.pure_ok h
                injection this with h1 _
                subst h1
                exact ⟨ρ1, setReg st r x, ⟨c1.agree, c1.mono, c1.holds.put r x xr sx.1 sx.2.1, c1.wf.put r xr sx.2.2⟩,
                  by simp [execStmt, hu, hz, hc, vx, hr], rfl, noMem hmut1 (fun _ _ _ h => by cases h)⟩
      | call f args =>
        have hmem_store : ∀ {args : List Expr} {s3 : Sym} {ρ3 : Nat → Int} {addr xr : Row} {a_nat : Nat} {vs : List Nat} {items3 : Items},
            Carried ctx s0 ρ s ρ3 s3 st →
            s3.muts = s.muts →
            values (ctx.contract.perm ctx.pieces s0) bind st args = some vs →
            sumList vs % M64 = a_nat →
            (a_nat : Int) % (2 ^ 64 : Int) = Ode.ev ρ3 addr % (2 ^ 64 : Int) →
            bounded s3.nvars addr →
            EV.sem ρ3 s3.nvars x (.lin xr) →
            symMemStore ctx s3 f addr xr storeClean items3 = .ok (s', rest) →
            ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧
              execStmt (ctx.contract.perm ctx.pieces s0) bind base u st (.set (.call f args) v) = some st' ∧ st'.rip = st.rip ∧
              MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind (.set (.call f args) v) storeClean ρ s st ρ' s' := by
          intro args s3 ρ3 addr xr a_nat vs items3 c13 hmut3 hvs hsum hmod hba sx3 hmst
          have mkDisj : ∀ {sz : Nat} {ρ' : Nat → Int},
              memSize f = some sz →
              (∀ k mv bc, (k, (mv, bc)) ∈ s'.muts → (k, (mv, bc)) ∈ s.muts) →
              (∀ k mv bc base n, (k, (mv, bc)) ∈ s'.muts → k.loc ctx s0 base n → a_nat + sz ≤ base ∨ base + n ≤ a_nat) →
              MutMarkEffect ctx s0 (ctx.contract.perm ctx.pieces s0) bind (.set (.call f args) v) storeClean ρ s st ρ' s' := by
            intro sz ρ' hsz hsub hd
            refine Or.inl ⟨hsub, fun f' args' v' vs' sz' hp hpw hvs' k mv bc base n hm hloc => ?_⟩
            simp only [stmtParts, Option.some.injEq, Prod.mk.injEq, Expr.call.injEq] at hp
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
            simp only [placeWidth, hsz, Option.some.injEq] at hpw; subst hpw
            rw [hvs] at hvs'; injection hvs' with hvs'; subst hvs'
            rw [hsum]; exact hd k mv bc base n hm hloc
          have ha_lt : a_nat < M64 := hsum ▸ Nat.mod_lt _ (by decide)
          cases hl : locate ctx addr with
          | none =>
            unfold symMemStore at hmst
            simp only [hl] at hmst
            split at hmst
            next hs =>
              obtain ⟨perm, hsub4, hdisj4, c4⟩ := symTouchFrame_sound E c13.holds c13.wf hmst a_nat x (by
                intro A ea lt
                unfold M64 at ha_lt lt
                omega)
              refine ⟨ρ3, _, c13.then c4, ?_, rfl, mkDisj hs.1 (fun k mv bc m => hmut3 ▸ hsub4 k mv bc m) hdisj4⟩
              simp [execStmt, hu, vx, hs.1, hvs, hsum, perm]
            next => exact (refuse_ok hmst).elim
          | some w =>
            cases w with
            | region _ _ => unfold symMemStore at hmst; simp only [hl] at hmst; exact (refuse_ok hmst).elim
            | data _ => unfold symMemStore at hmst; simp only [hl] at hmst; exact (refuse_ok hmst).elim
            | out w o =>
              obtain ⟨name, base0, n, hw0, ho⟩ := locate_out hl
              by_cases hmr : mutRun ctx w = true
              · obtain ⟨k, ρ4, hsize, hperm, c4, hmk4⟩ :=
                  symMemStore_mut_sound E a_nat x hl hw0 ho hmr hmst c13.holds c13.wf ha_lt hmod hba sx3
                refine ⟨ρ4, _, c13.then c4, ?_, rfl, Or.inr ⟨f, args, v, vs, k, rfl, hsize, hvs, fun m b hcb Mm => ?_⟩⟩
                · simp [execStmt, hu, vx, hsize, hvs, hsum, hperm]
                · rw [hsum]
                  exact hmk4 m b hcb (by rw [hmut3]; exact Mm.agree wf.muts c13.agree)
              · have hnm : mutRun ctx w = false := Bool.eq_false_iff.mpr hmr
                unfold symMemStore at hmst
                simp only [hl, hnm, Bool.false_eq_true, ↓reduceIte, hw0] at hmst
                split at hmst
                next hsize =>
                  obtain ⟨_, r4, g1, hmst⟩ := V.bind_ok hmst
                  obtain ⟨_, r5, g2, hmst⟩ := V.bind_ok hmst
                  obtain ⟨_, r6, g3, hmst⟩ := V.bind_ok hmst
                  obtain ⟨_, r7, g4, hmst⟩ := V.bind_ok hmst
                  have hnw : (s3.wroteW.any fun e => e.1 == w) = false := by
                    cases hnw : (s3.wroteW.any fun e => e.1 == w) with
                    | false => rfl
                    | true => simp only [hnw, ↓reduceIte] at hmst; exact (refuse_ok hmst).elim
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hmst
                  cases hkw : keepWrote w o s3.wrote with
                  | none => simp only [hkw] at hmst; exact (refuse_ok hmst).elim
                  | some restW =>
                    simp only [hkw] at hmst
                    obtain ⟨_, r8, gb, hmst⟩ := V.bind_ok hmst
                    have below := belowRange_sound gb c13.holds.facts
                    have := V.pure_ok hmst
                    injection this with h1 _
                    subst h1
                    have g1 := entail_sound g1 ρ3 c13.holds.facts
                    have g2 := entail_sound g2 ρ3 c13.holds.facts
                    have g3 := entail_sound g3 ρ3 c13.holds.facts
                    have g4 := entail_sound g4 ρ3 c13.holds.facts
                    simp only [ev_sub, ev_const] at g2 g4
                    have hm := List.mem_of_getElem? hw0
                    have hbase : ρ3 base0 = s0.reg base0 := c13.holds.entry base0 (outs_lt hm)
                    have hfit := (E.out hm).1
                    have eo : Ode.ev ρ3 o = Ode.ev ρ3 addr - s0.reg base0 := by
                      rw [ho, ev_sub, ev_var, hbase]
                    unfold M64 at ha_lt hfit
                    have hadr : a_nat = s0.reg base0 + (Ode.ev ρ3 o).toNat := by omega
                    have hx8 : x < 256 := by have := sx3.2.1; omega
                    have hw1 : allowed (ctx.contract.perm ctx.pieces s0).write a_nat 1 = true := by
                      apply allowed_of
                      intro y hy1' hy2'
                      simp only [Contract.perm, Bool.or_eq_true]
                      right
                      unfold Contract.inOut
                      exact List.any_eq_true.mpr ⟨(name, base0, n), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
                    have hbo : bounded s3.nvars o := by
                      rw [ho]
                      exact bounded_sub hba (bounded_var (Nat.lt_of_lt_of_le (outs_lt hm) c13.wf.regs))
                    refine ⟨ρ3, { st with mem := store st.mem a_nat x 1 },
                      ⟨c13.agree, c13.mono,
                       c13.holds.writeOut E hw0 o xr g1 (by omega) x hx8 sx3.2.1 hkw hnw _ hadr below hnm,
                       c13.wf.writeOut hbo sx3.2.2 hkw hnm⟩, ?_, rfl, mkDisj hsize (fun k mv bc m => hmut3 ▸ m) (fun k' mv' bc' base' n' _ hloc' => by
                        cases k' with
                        | out w' =>
                          obtain ⟨hmr', nm', r', ho', rfl⟩ := hloc'
                          have hne : w' ≠ w := by intro he; subst he; rw [hnm] at hmr'; cases hmr'
                          have hd := E.outOut ho' hw0 hne; omega
                        | frame cw' n'' =>
                          obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
                          have hs := E.stackAt; have hle := Contract.stack_le_stackAt ctx.contract s0
                          have ho := (E.outAt (List.mem_of_getElem? hw0)).2; omega)⟩
                    simp [execStmt, hu, vx, hsize, hvs, hsum, hw1]
                next =>
                  split at hmst
                  next hsize8 =>
                    have hm := List.mem_of_getElem? hw0
                    have hbase : ρ3 base0 = s0.reg base0 := c13.holds.entry base0 (outs_lt hm)
                    have hfit := (E.out hm).1
                    have eo : Ode.ev ρ3 o = Ode.ev ρ3 addr - s0.reg base0 := by
                      rw [ho, ev_sub, ev_var, hbase]
                    unfold M64 at ha_lt hfit
                    split at hmst
                    · have hbo : bounded s3.nvars o := by
                        rw [ho]
                        exact bounded_sub hba (bounded_var (Nat.lt_of_lt_of_le (outs_lt hm) c13.wf.regs))
                      obtain ⟨perm, hmut4, hdisj4, ρ4, c4⟩ := symStoreBytes_sound E a_nat x hmst c13.holds c13.wf hw0 hnm hbo
                        (fun c ec c0 cn => by omega) sx3
                      refine ⟨ρ4, _, c13.then c4, ?_, rfl, mkDisj hsize8 (fun k mv bc m => (hmut4.trans hmut3) ▸ m) (fun k mv bc base n m hloc => hdisj4 k mv bc base n (hmut4 ▸ m) hloc)⟩
                      simp [execStmt, hu, vx, hsize8, hvs, hsum, perm]
                    · obtain ⟨perm, hmut4, hdisj4, ρ4, c4⟩ := h8 a_nat x hmst c13.holds c13.wf hw0
                        (fun c ec c0 cn => by omega) sx3
                      refine ⟨ρ4, _, c13.then c4, ?_, rfl, mkDisj hsize8 (fun k mv bc m => (hmut4.trans hmut3) ▸ m) (fun k mv bc base n m hloc => hdisj4 k mv bc base n (hmut4 ▸ m) hloc)⟩
                      simp [execStmt, hu, vx, hsize8, hvs, hsum, perm]
                  next =>
                    split at hmst
                    next hsize4 =>
                      split at hmst
                      · have hm := List.mem_of_getElem? hw0
                        have hbase : ρ3 base0 = s0.reg base0 := c13.holds.entry base0 (outs_lt hm)
                        have hfit := (E.out hm).1
                        have eo : Ode.ev ρ3 o = Ode.ev ρ3 addr - s0.reg base0 := by
                          rw [ho, ev_sub, ev_var, hbase]
                        unfold M64 at ha_lt hfit
                        have hbo : bounded s3.nvars o := by
                          rw [ho]
                          exact bounded_sub hba (bounded_var (Nat.lt_of_lt_of_le (outs_lt hm) c13.wf.regs))
                        obtain ⟨perm, hmut4, hdisj4, ρ4, c4⟩ := symStoreBytes_sound E a_nat x hmst c13.holds c13.wf hw0 hnm hbo
                          (fun c ec c0 cn => by omega) sx3
                        refine ⟨ρ4, _, c13.then c4, ?_, rfl, mkDisj hsize4 (fun k mv bc m => (hmut4.trans hmut3) ▸ m) (fun k mv bc base n m hloc => hdisj4 k mv bc base n (hmut4 ▸ m) hloc)⟩
                        simp [execStmt, hu, vx, hsize4, hvs, hsum, perm]
                      · obtain ⟨perm, hsub4, hdisj4, ρ4, c4⟩ := h4 a_nat x hmst c13.holds c13.wf ha_lt hmod sx3
                        refine ⟨ρ4, _, c13.then c4, ?_, rfl, mkDisj hsize4 (fun k mv bc m => hmut3 ▸ hsub4 k mv bc m) hdisj4⟩
                        simp [execStmt, hu, vx, hsize4, hvs, hsum, perm]
                    next => exact (refuse_ok hmst).elim
            | frame c =>
              unfold symMemStore at hmst
              simp only [hl] at hmst
              split at hmst
              next hc =>
                obtain ⟨hsize, hin⟩ := hc
                have := V.pure_ok hmst
                injection this with h1 _
                subst h1
                obtain ⟨sp, _, _, h8', hst⟩ := inFrame_spec hin
                have hstack := E.stack
                have hle := Contract.stack_le_stackAt ctx.contract s0
                have habove := E.above
                have hrsp : ρ3 RSP = s0.reg RSP := c13.holds.entry RSP ctx.rsp_lt
                have e := ev_isConst (ρ := ρ3) (locate_frame hl)
                simp only [ev_sub, ev_var, hrsp] at e
                unfold M64 at ha_lt habove
                have hadr : (a_nat : Int) = (s0.reg RSP : Int) + c := by omega
                obtain ⟨_, hw', _⟩ := frame_address E hst h8' _ hadr
                refine ⟨ρ3, { st with mem := store st.mem a_nat x 8 },
                  ⟨c13.agree, c13.mono,
                   c13.holds.write E c hst h8' _ hadr x xr sx3.1 sx3.2.1, c13.wf.write c xr sx3.2.2⟩, ?_, rfl,
                  mkDisj hsize (fun k mv bc m => hmut3 ▸ (dropFrameMutsOverlap_mem m).1) (fun k' mv' bc' base' n' hm' hloc' => by
                    obtain ⟨_, hap⟩ := dropFrameMutsOverlap_mem hm'
                    cases k' with
                    | out w' =>
                      obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
                      have hout := (E.outAt (List.mem_of_getElem? ho')).2; omega
                    | frame cw' n'' =>
                      obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
                      simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
                      omega)⟩
                simp [execStmt, hu, vx, hsize, hvs, hsum, hw']
              next =>
                split at hmst
                next hsize4 =>
                  obtain ⟨perm, hsub4, hdisj4, ρ4, c4⟩ := h4 a_nat x hmst c13.holds c13.wf ha_lt hmod sx3
                  refine ⟨ρ4, _, c13.then c4, ?_, rfl, mkDisj hsize4 (fun k mv bc m => hmut3 ▸ hsub4 k mv bc m) hdisj4⟩
                  simp [execStmt, hu, vx, hsize4, hvs, hsum, perm]
                next =>
                  split at hmst
                  next hb1 =>
                    obtain ⟨hsize1, hin1⟩ := hb1
                    obtain ⟨_, r4, g1, hmst⟩ := V.bind_ok hmst
                    obtain ⟨_, r5, g2, hmst⟩ := V.bind_ok hmst
                    have := V.pure_ok hmst
                    injection this with h1 _
                    subst h1
                    have g1 := entail_sound g1 ρ3 c13.holds.facts
                    have g2 := entail_sound g2 ρ3 c13.holds.facts
                    simp only [ev_sub, ev_const] at g2
                    obtain ⟨sp, _, _, h1', hst⟩ := inFrameB_spec hin1
                    have hstack := E.stack
                    have hle := Contract.stack_le_stackAt ctx.contract s0
                    have habove := E.above
                    have hrsp : ρ3 RSP = s0.reg RSP := c13.holds.entry RSP ctx.rsp_lt
                    have e := ev_isConst (ρ := ρ3) (locate_frame hl)
                    simp only [ev_sub, ev_var, hrsp] at e
                    unfold M64 at ha_lt habove
                    have hadr : (a_nat : Int) = (s0.reg RSP : Int) + c := by omega
                    have hx8 : x < 256 := by have := sx3.2.1; omega
                    obtain ⟨_, hw', _⟩ := frameB_address E hst h1' _ hadr
                    refine ⟨ρ3, { st with mem := store st.mem a_nat x 1 },
                      ⟨c13.agree, c13.mono,
                       c13.holds.writeB E c hst h1' _ hadr x xr hx8 sx3.2.1, c13.wf.writeB c xr sx3.2.2⟩, ?_, rfl,
                      mkDisj hsize1 (fun k mv bc m => hmut3 ▸ (dropFrameMutsOverlap_mem m).1) (fun k' mv' bc' base' n' hm' hloc' => by
                        obtain ⟨_, hap⟩ := dropFrameMutsOverlap_mem hm'
                        cases k' with
                        | out w' =>
                          obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
                          have hout := (E.outAt (List.mem_of_getElem? ho')).2; omega
                        | frame cw' n'' =>
                          obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
                          simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
                          omega)⟩
                    simp [execStmt, hu, vx, hsize1, hvs, hsum, hw']
                  next => exact (refuse_ok hmst).elim
        cases args with
        | nil => exact (refuse_ok h).elim
        | cons a more =>
          cases more with
          | nil => exact (refuse_ok h).elim
          | cons b more2 =>
            cases more2 with
            | nil =>
              simp only at h
              obtain ⟨⟨ea, s2⟩, r2, e2, h⟩ := V.bind_ok h
              obtain ⟨⟨eb, s3⟩, r3, e3, h⟩ := V.bind_ok h
              have hmut3 : s3.muts = s.muts := ((symValue_muts b e3).trans (symValue_muts a e2)).trans hmut1
              obtain ⟨ρ2, xa, c2, va, sa⟩ := symValue_sound E hlw bind a e2 c1.holds c1.wf
              obtain ⟨ρ3, xb, c3, vb, sb⟩ := symValue_sound E hlw bind b e3 c2.holds c2.wf
              have sx3 := EV.sem_agree (EV.sem_agree sx c2.agree c2.mono) c3.agree c3.mono
              have sa3 := EV.sem_agree sa c3.agree c3.mono
              cases ev with
              | equal _ _ | below _ _ => exact (refuse_ok h).elim
              | lin xr =>
                cases ea with
                | equal _ _ | below _ _ => exact (refuse_ok h).elim
                | lin ar =>
                  cases eb with
                  | equal _ _ | below _ _ => exact (refuse_ok h).elim
                  | lin br =>
                    simp only at h
                    have sgx := signed_ev ρ3 ar; have sgy := signed_ev ρ3 br
                    have hx1 := sa3.1; have hy1 := sb.1; have hx2 := sa3.2.1; have hy2 := sb.2.1
                    unfold M64 at hx1 hy1
                    exact hmem_store (c1.then (c2.then c3)) hmut3 (values_two va vb) rfl
                      (by rw [ev_add]; simp only [sumList, Nat.add_zero]; unfold M64; omega)
                      (bounded_add (bounded_signed sa3.2.2) (bounded_signed sb.2.2)) sx3 h
            | cons c_e more3 =>
              cases more3 with
              | cons _ _ => simp only at h; exact (refuse_ok h).elim
              | nil =>
                cases c_e with
                | name _ | lane _ _ | call _ _ => simp only at h; exact (refuse_ok h).elim
                | number d =>
                  simp only at h
                  obtain ⟨⟨ea, s2⟩, r2, e2, h⟩ := V.bind_ok h
                  obtain ⟨⟨eb, s3⟩, r3, e3, h⟩ := V.bind_ok h
                  have hmut3 : s3.muts = s.muts := ((symValue_muts b e3).trans (symValue_muts a e2)).trans hmut1
                  obtain ⟨ρ2, xa, c2, va, sa⟩ := symValue_sound E hlw bind a e2 c1.holds c1.wf
                  obtain ⟨ρ3, xb, c3, vb, sb⟩ := symValue_sound E hlw bind b e3 c2.holds c2.wf
                  have sx3 := EV.sem_agree (EV.sem_agree sx c2.agree c2.mono) c3.agree c3.mono
                  have sa3 := EV.sem_agree sa c3.agree c3.mono
                  cases ev with
                  | equal _ _ | below _ _ => exact (refuse_ok h).elim
                  | lin xr =>
                    cases ea with
                    | equal _ _ | below _ _ => exact (refuse_ok h).elim
                    | lin ar =>
                      cases eb with
                      | equal _ _ | below _ _ => exact (refuse_ok h).elim
                      | lin br =>
                        simp only at h
                        have sgx := signed_ev ρ3 ar; have sgy := signed_ev ρ3 br
                        have hx1 := sa3.1; have hy1 := sb.1; have hx2 := sa3.2.1; have hy2 := sb.2.1
                        unfold M64 at hx1 hy1
                        have hvs3 : values (ctx.contract.perm ctx.pieces s0) bind st [a, b, .number d] = some [xa, xb, d] := by
                          simp [values, va, vb, value]
                        exact hmem_store (c1.then (c2.then c3)) hmut3 hvs3 rfl
                          (by rw [ev_add, ev_add, ev_const]; simp only [sumList, Nat.add_zero]; unfold M64; omega)
                          (bounded_add (bounded_add (bounded_signed sa3.2.2) (bounded_signed sb.2.2)) (bounded_const _ _)) sx3 h

end Ode
