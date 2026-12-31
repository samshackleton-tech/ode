import SoundCallW
import SoundTrace
/-!
# Why the verifier's yes is right, 13: tail calls (`jmp` / `b` to a named function)

At a tail call the caller has restored its stack pointer to entry (`sp = 0`), restored every
callee-saved register and vector register it promises to keep (which the callee also preserves),
and restored its link register on AArch64. Control jumps straight to
the callee (`afterTail q st`), whose own `ret` returns directly to the caller's caller.
-/
namespace Ode
open Arithmetic

/-- Expanded structural requirements checked by `tailFits`. -/
structure TailOk (ctx : Ctx) (s : Sym) (name : String) (c : Contract) : Prop where
  notSelf : ctx.selfName ≠ some name
  machine : c.arm64 = ctx.contract.arm64
  sp0 : s.sp = some 0
  rspClean : RSP ∈ s.q.regq
  linkOk : ctx.contract.arm64 = true → s.reg LINK = Lin.var LINK ∧ LINK ∈ s.q.regq
  keeps : ∀ r ∈ ctx.contract.keeps, s.reg r = Lin.var r ∧ r ∈ c.keeps
  keepsVec : ∀ v ∈ ctx.contract.keepsVec, v ∈ s.vecIntact ∧ v ∈ c.keepsVec

theorem TailOk.regs {ctx : Ctx} {s : Sym} {name : String} {c : Contract} (T : TailOk ctx s name c) :
    c.regs = ctx.nreg := by
  unfold Ctx.nreg Contract.regs; rw [T.machine]

theorem TailOk.slot {ctx : Ctx} {s : Sym} {name : String} {c : Contract} (T : TailOk ctx s name c) :
    c.slot = ctx.contract.slot := by
  unfold Contract.slot; rw [T.machine]

theorem TailOk.arg_lt {ctx : Ctx} {s : Sym} {name : String} {c : Contract} (T : TailOk ctx s name c)
    {r : Nat} (hr : r ∈ c.argRegs) : r < ctx.nreg :=
  T.regs ▸ (argRegs_spec hr).1

theorem tailFits_spec {ctx : Ctx} {s : Sym} {name : String} {c : Contract}
    (h : tailFits ctx s name c = true) : TailOk ctx s name c := by
  unfold tailFits at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7⟩
  intro ha
  rcases h5 with h5 | h5
  · rw [ha] at h5; cases h5
  · exact h5

theorem TailOk.withFacts {ctx : Ctx} {s : Sym} {name : String} {c : Contract}
    (T : TailOk ctx s name c) (fs : Facts) : TailOk ctx { s with facts := fs } name c :=
  ⟨T.notSelf, T.machine, T.sp0, T.rspClean, T.linkOk, T.keeps, T.keepsVec⟩

theorem symKnow_tailOk {ctx : Ctx} {s s' : Sym} {name : String} {c : Contract} {advice : Sym → List Row}
    {items rest : Items} (T : TailOk ctx s name c) :
    ∀ k, symKnow advice k s items = .ok (s', rest) → TailOk ctx s' name c
  | 0, h => by simp only [symKnow] at h; cases V.pure_ok h; exact T
  | k + 1, h => by
    simp only [symKnow] at h
    obtain ⟨o, _, _, h⟩ := V.bind_ok h
    cases o with
    | none => cases V.pure_ok h; exact T
    | some g =>
      by_cases hlen : g.coeff.length ≤ s.nvars
      · simp only [hlen, ite_true] at h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact symKnow_tailOk (T.withFacts _) k h
      · simp only [hlen, ite_false] at h
        exact (refuse_ok h).elim

theorem symKnow_sp {s s' : Sym} {advice : Sym → List Row} {items rest : Items} :
    ∀ k, symKnow advice k s items = .ok (s', rest) → s'.sp = s.sp ∧ s'.q = s.q ∧ s'.reg = s.reg
  | 0, h => by simp only [symKnow] at h; cases V.pure_ok h; exact ⟨rfl, rfl, rfl⟩
  | k + 1, h => by
    simp only [symKnow] at h
    obtain ⟨o, _, _, h⟩ := V.bind_ok h
    cases o with
    | none => cases V.pure_ok h; exact ⟨rfl, rfl, rfl⟩
    | some g =>
      by_cases hlen : g.coeff.length ≤ s.nvars
      · simp only [hlen, ite_true] at h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact symKnow_sp (s := { s with facts := [g] ++ s.facts }) k h
      · simp only [hlen, ite_false] at h
        exact (refuse_ok h).elim

theorem symKnow_mem {s s' : Sym} {advice : Sym → List Row} {items rest : Items} :
    ∀ k, symKnow advice k s items = .ok (s', rest) → s'.mem = s.mem
  | 0, h => by simp only [symKnow] at h; cases V.pure_ok h; rfl
  | k + 1, h => by
    simp only [symKnow] at h
    obtain ⟨o, _, _, h⟩ := V.bind_ok h
    cases o with
    | none => cases V.pure_ok h; rfl
    | some g =>
      by_cases hlen : g.coeff.length ≤ s.nvars
      · simp only [hlen, ite_true] at h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact symKnow_mem (s := { s with facts := [g] ++ s.facts }) k h
      · simp only [hlen, ite_false] at h
        exact (refuse_ok h).elim

theorem TailOk.rsp_eq {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract}
    (T : TailOk ctx s name c) (H : Holds ctx s0 ρ s st) : st.reg RSP = s0.reg RSP := by
  have esp := ev_isConst (ρ := ρ) T.sp0
  simp only [ev_sub, ev_var] at esp
  have h1 := H.reg RSP ctx.rsp_lt
  have h2 := H.entry RSP ctx.rsp_lt
  omega

theorem TailOk.backTo_eq {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract}
    (E : Setting ctx p s0) (T : TailOk ctx s name c) (H : Holds ctx s0 ρ s st) (q : Program) :
    c.backTo (afterTail q st) = ctx.contract.backTo s0 := by
  unfold Contract.backTo
  rw [T.machine]
  cases ha : ctx.contract.arm64 with
  | true =>
    simp only [afterTail, ite_true]
    have hlt : LINK < ctx.nreg := by unfold Ctx.nreg Contract.regs; rw [ha]; decide
    have hreg := H.reg LINK hlt
    rw [(T.linkOk ha).1, ev_var, H.entry LINK hlt] at hreg
    omega
  | false =>
    simp only [afterTail, Bool.false_eq_true, ite_false]
    rw [T.rsp_eq H]
    apply load_congr
    intro a ha1 ha2
    have hslot : ctx.contract.slot = 8 := by unfold Contract.slot; rw [ha]; rfl
    have hnf : ctx.contract.inFrame s0 a = false := by
      simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hno : ctx.contract.inOut s0 a = false := by
      unfold Contract.inOut
      rw [List.any_eq_false]
      intro ⟨x, r, n⟩ hm
      have hdis := (E.outAt hm).2
      rw [hslot] at hdis
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    exact H.mem a hnf hno

/-- A tail call takes nothing of the stack, and is made with the stack pointer where it was when this function started. -/
theorem Enter.tail {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract} (E : Setting ctx p s0) (T : TailOk ctx s name c)
    (H : Holds ctx s0 ρ s st) (q : Program) : Enter ctx q s0 st c 0 (afterTail q st) where
  machine := T.machine
  rip := rfl
  rsp := (Nat.sub_zero _).symm
  takes := Or.inr ⟨rfl, T.rsp_eq H⟩
  aligned := by show st.reg RSP % _ = 0; rw [T.rsp_eq H, T.machine]; exact E.alignedSp
  small := H.small
  vec := rfl
  arg _ hr := ⟨T.arg_lt hr, rfl⟩
  reg _ _ := rfl
  mem _ _ _ := rfl

theorem tailPreOk_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract} (E : Setting ctx p s0) (T : TailOk ctx s name c)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {items rest items_dj rest_dj : Items} (h : tailPreOk ctx s c items = .ok ((), rest))
    (hdj : callDisjointOk ctx s c items_dj = .ok ((), rest_dj)) (q : Program) : CallExtra ctx s0 st c 0 (afterTail q st) := by
  unfold tailPreOk at h
  obtain ⟨_, _, e0, h⟩ := V.bind_ok h
  obtain ⟨_, _, e1, e2⟩ := V.bind_ok h
  exact (Enter.tail E T H q).extra E H wf T.sp0 e0 e1 e2 hdj

theorem clear_tail {world : List Program} {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    {name : String} {c : Contract} (Kc : ctx.contract.clear world s0)
    (T : TailOk ctx s name c) (H : Holds ctx s0 ρ s st) (q : Program)
    (hwrite : ∀ a, (c.perm (afterTail q st)).write a = true → (ctx.contract.perm s0).write a = true) :
    c.clear world (afterTail q st) := by
  intro a hfix
  obtain ⟨hf0, ho0, hs0⟩ := Kc a hfix
  have hnw : (c.perm (afterTail q st)).write a = false := by
    cases hw : (c.perm (afterTail q st)).write a
    · rfl
    · have := hwrite a hw
      simp [Contract.perm, hf0, ho0] at this
  simp only [Contract.perm, Bool.or_eq_false_iff] at hnw
  refine ⟨hnw.1, hnw.2, ?_⟩
  show ¬(st.reg RSP ≤ a ∧ a < st.reg RSP + c.slot)
  rw [T.rsp_eq H, T.slot]
  exact hs0

/-- **A tail call.** What the rules for a call show, for the state in which the called function starts here: that contract's caller has seen to it,
what the called function may touch this function may touch, and what the verifier holds after the call is so of every state in which it returns, looked
at with the stack pointer where this function has it. -/
theorem tailCall'_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {name : String} {c : Contract} {quiet : Bool} {given : List (String × SVal)} {items rest : Items} {ρ : Nat → Int} {st : State}
    (T : TailOk ctx s name c) {q : Program} (X : CallExtra ctx s0 st c 0 (afterTail q st)) (h : symCall' ctx s c quiet items = .ok ((given, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hq : q.fits) :
    c.pre q (afterTail q st) ∧
    (∀ a, (c.perm (afterTail q st)).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm (afterTail q st)).write a = true → (ctx.contract.perm s0).write a = true) ∧
    ∀ s2, c.post ctx.defs (afterTail q st) s2 → ∃ ρ', Carried ctx s0 ρ s ρ' s' (setReg s2 RSP (s0.reg RSP)) ∧
      CallMarkEffect ctx s0 c quiet (afterTail q st) ρ s ρ' s' ∧ GivenAt ctx s0 c (afterTail q st) ρ' s'.nvars given := by
  obtain ⟨_, _, pre, read, write, after⟩ := symCall'_sound E h H wf hq (.tail E T H q) X
  exact ⟨pre, read, write, fun s2 post => by have := after _ (Contract.leaves_at post (H.small RSP)); rwa [T.rsp_eq H] at this⟩

/-- What the marks are when the function that a tail call goes to starts: those that they were. -/
theorem Begins.tail {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract} (E : Setting ctx p s0) (T : TailOk ctx s name c)
    (H : Holds ctx s0 ρ s st) (M : MarksOk ctx s0 s.q st) (q : Program) : Begins ctx s0 st c (afterTail q st) where
  arg _ hr := ⟨T.arg_lt hr, rfl⟩
  regq _ h := h
  memq _ h := h
  back := by
    unfold Contract.backQuiet
    rw [T.machine]
    cases ha : ctx.contract.arm64 with
    | true => simp only [ite_true]; exact M.reg LINK (T.linkOk ha).2
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      intro k hk
      show st.marks.mem (st.reg RSP + k) = false
      have hslot : ctx.contract.slot = 8 := by unfold Contract.slot; rw [ha]; rfl
      have q0 := E.quiet.2.1
      unfold Contract.backQuiet at q0
      simp only [ha, Bool.false_eq_true, ite_false] at q0
      rw [T.rsp_eq H, M.stable _ (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega) ?_]
      · exact q0 k hk
      · unfold Contract.inOut
        rw [List.any_eq_false]
        intro ⟨x, r, n⟩ hm
        have := (E.outAt hm).2
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
  run r l hm k hk := by
    obtain ⟨_, apart⟩ := E.regionAt hm
    exact H.mem _ (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega) (E.region_notOut hm (by omega) (by omega))

end Ode
