import SoundTop

/-! Record the calls made directly by one routine, not the calls inside
its callees. This is a question about derivations of `EndsP`. No part of
the record goes into the machine trace. -/
namespace CallDiary
open Ode Ode.Arithmetic

/-- Registers to read on entry, indexed by local name. -/
abbrev Args := String → List Nat

/-- Name, incoming arguments and register zero on return. -/
abbrev Turn (α : Type) := String × List α × α

def note (args : Args) (name : String) (entry out : State) : Turn Nat :=
  (name, (args name).map entry.reg, out.reg 0)

/-- Index the four forms of a complete run by a list of observations.
Each observation comes from an actual callee entry and return. -/
inductive Records (world : List Program) (p : Program) (args : Args) :
    State → State → List (Turn Nat) → Prop where
  | ret {s i u t} :
      p.fetch s.rip = some i → execP Perm.all p i u s = some (.returned t) →
      Records world p args s t []
  | step {s i u r t log} :
      p.fetch s.rip = some i → execP Perm.all p i u s = some (.next r) →
      Records world p args r t log → Records world p args s t log
  | call {s i n q r t log} :
      p.fetch s.rip = some i → callTarget i = some n → findProgram world n = some q →
      EndsP world q (afterCallP p q i s) r → Records world p args r t log →
      Records world p args s t (note args n (afterCallP p q i s) r :: log)
  | tail {s i n q t} :
      p.fetch s.rip = some i → tailTarget i = some n → findProgram world n = some q →
      EndsP world q (afterTail q s) t →
      Records world p args s t [note args n (afterTail q s) t]

variable {w : List Program} {p : Program} {args : Args} {s0 st t : State} {log : List (Turn Nat)}

theorem complete : EndsP w p st t ↔ ∃ log, Records w p args st t log := by
  constructor
  · intro h
    induction h with
    | ret _ _ _ _ _ a b => exact ⟨_, .ret a b⟩
    | step _ _ _ _ _ _ a b _ ih =>
      obtain ⟨_, rest⟩ := ih
      exact ⟨_, .step a b rest⟩
    | call _ _ _ _ _ _ _ a b c d _ _ ih =>
      obtain ⟨_, rest⟩ := ih
      exact ⟨_, .call a b c d rest⟩
    | tail _ _ _ _ _ _ a b c d _ => exact ⟨_, .tail a b c d⟩
  · rintro ⟨_, h⟩
    induction h with
    | ret a b => exact .ret _ _ _ _ _ a b
    | step a b _ ih => exact .step _ _ _ _ _ _ a b ih
    | call a b c d _ ih => exact .call _ _ _ _ _ _ _ a b c d ih
    | tail a b c d => exact .tail _ _ _ _ _ _ a b c d

theorem visit (h : Records w p args st t log) :
    ∀ v ∈ log, ∃ q a b, findProgram w v.1 = some q ∧ EndsP w q a b ∧ note args v.1 a b = v := by
  induction h with
  | ret => simp
  | step _ _ _ ih => exact ih
  | call _ _ c d _ ih =>
    intro v m
    rcases List.mem_cons.mp m with rfl | later
    · exact ⟨_,_,_,c,d,rfl⟩
    · exact ih v later
  | tail _ _ c d =>
    intro v m; cases List.mem_singleton.mp m; exact ⟨_,_,_,c,d,rfl⟩

/-! Extract register expressions along a straight line. This projection
answers no contract or trace question. It uses two of the verifier's
proved operations on symbolic states. The last row represents the value
in register zero at return. -/
private def terminal (i : Instr) : Bool :=
  match i.effect with
  | [.ret] | [.retLink _] => true
  | _ => false

def rows (ctx : Ctx) (args : Args) : Nat → Sym → Nat → Option (List (Turn Row) × Row)
  | 0, _, _ => none
  | k+1, s, pc =>
    match ctx.code.lookup pc with
    | none => none
    | some i =>
      if terminal i then some ([],s.reg 0)
      else if (tailTarget i).isSome then none
      else match callTarget i with
        | none =>
          match fold (symStmt ctx i.bind) s i.effect (Items.ofList []) with
          | .ok (u,_) => rows ctx args k u i.next
          | .error _ => none
        | some n =>
          match ctx.callees.lookup n with
          | none => none
          | some c =>
            if callFits ctx s i c then
              match symCall ctx s n c (Items.ofList []) with
              | .error _ => none
              | .ok (u,_) => (rows ctx args k u i.next).map fun (later,r) =>
                ((n, (args n).map s.reg, u.reg 0) :: later, r)
            else none

variable {ctx : Ctx} {s s' : Sym} {ρ : Nat → Int} {i : Instr} {it rest : Items}

/-- A list of ordinary assignments preserves the same valuation of
the old variables. Trace and address permissions for the complete
function follow separately from its ordinary verdict. -/
private theorem effects (E : Setting ctx p s0) (bind : Bind) (u : Nat → Nat)
    (body : List Stmt) (k : Nat)
    (step : fold (symStmt ctx bind) s body it = .ok (s',rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∃ ρ' st', Carried ctx s0 ρ s ρ' s' st' ∧ st'.rip = st.rip ∧
      execAll (ctx.contract.perm ctx.pieces s0) bind p.base u k st body = some (.next st') := by
  induction body generalizing s st it ρ k with
  | nil =>
    cases V.pure_ok (show V.pure s it = .ok (s',rest) from step)
    exact ⟨ρ, st, Carried.here H wf, rfl, rfl⟩
  | cons stmt more ih =>
    simp only [fold] at step
    obtain ⟨s1,r,h,tail⟩ := V.bind_ok step
    obtain ⟨ρ1,a,c,did,rip⟩ := symStmt_sound E bind h H wf p.base (u k)
    have next : Carried ctx s0 ρ s ρ1 s1 (noted bind st stmt a) :=
      c.fields rfl rfl rfl rfl rfl rfl
    obtain ⟨ρ2,b,carried,pc,endAt⟩ := ih (k+1) tail next.holds next.wf
    refine ⟨ρ2, b, next.then carried, pc.trans rip, ?_⟩
    cases stmt <;> first | (simp only [execAll, did]; exact endAt) | simp [symStmt, refuse] at h

private theorem instruction (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hit : p.fetch st.rip = some i) (nc : callTarget i = none) (nt : tailTarget i = none)
    (pass : fold (symStmt ctx i.bind) s i.effect it = .ok (s',rest))
    (observed : Records w p args st.plain t log) :
    ∃ ρ' a, Carried ctx s0 ρ s ρ' s' a ∧ a.rip = p.base + i.next ∧
      Records w p args a.plain t log := by
  have can (u : Nat → Nat) : ∃ ρ' a, Carried ctx s0 ρ s ρ' s' a ∧ a.rip = p.base + i.next ∧
      execP Perm.all p i u st.plain = some (.next a.plain) := by
    let begun := {st with rip := p.base + i.next, trace := st.trace ++ [(st.rip, 0)]}
    have hold : Holds ctx s0 ρ s begun := H.fields rfl rfl rfl rfl rfl rfl
    obtain ⟨δ,u',c,pc,go⟩ := effects E i.bind u _ 0 pass hold wf
    have runs : exec (ctx.contract.perm ctx.pieces s0) p i u st = some (.next u') := go
    exact ⟨δ,u',c,pc,by rw [exec_plain, exec_all runs]; rfl⟩
  have same {j} (atPC : p.fetch st.plain.rip = some j) := Option.some.inj (atPC.symm.trans hit)
  cases observed with
  | @ret _ _ u _ start run =>
    obtain ⟨_, _, _, _, advance⟩ := can u
    rw [same start, advance] at run; cases run
  | @step _ _ u _ _ _ start run tail =>
    obtain ⟨δ, u', c, pc, advance⟩ := can u
    rw [same start, advance] at run
    cases run; exact ⟨δ,u',c,pc,tail⟩
  | call start name => rw [same start, nc] at name; contradiction
  | tail start name => rw [same start, nt] at name; contradiction

private theorem returned (hit : p.fetch st.rip = some i) (last : terminal i)
    (observed : Records w p args st.plain t log) : log = [] ∧ t.reg 0 = st.reg 0 := by
  have same {j} (atPC : p.fetch st.plain.rip = some j) := Option.some.inj (atPC.symm.trans hit)
  have forms : i.effect = [.ret] ∨ ∃ r, i.effect = [.retLink r] := by
    unfold terminal at last
    split at last
    · exact .inl (by assumption)
    · exact .inr ⟨_,by assumption⟩
    · contradiction
  cases observed with
  | ret a r =>
    refine ⟨rfl, ?_⟩
    rw [same a] at r
    rcases forms with x | ⟨k,x⟩
    · simp only [execP, x, execAllP] at r
      split at r
      · cases r; rfl
      · cases r
    · simp only [execP, x, execAllP] at r
      cases h : regIndex k <;> rw [h] at r <;> cases r; rfl
  | step a r =>
    rw [same a] at r
    rcases forms with x | ⟨k,x⟩
    · simp only [execP, x, execAllP] at r; split at r <;> cases r
    · simp only [execP, x, execAllP] at r
      cases h : regIndex k <;> rw [h] at r <;> cases r
  | call a b => rw [same a] at b; rcases forms with x | ⟨_,x⟩ <;> simp [callTarget,x] at b
  | tail a b => rw [same a] at b; rcases forms with x | ⟨_,x⟩ <;> simp [tailTarget,x] at b

def Readable (ctx : Ctx) (args : Args) :=
  ∀ n r, r ∈ args n → r < ctx.nreg ∧ CallKeeps r

/-- For this turn we also have an actual contract precondition,
execution and postcondition at the selected program. -/
def Served (w : List Program) (ctx : Ctx) (args : Args) (v : Turn Nat) : Prop :=
  ∃ q c a b, findProgram w v.1 = some q ∧ ctx.callees.lookup v.1 = some c ∧
    Loaded ctx.pieces a ∧ c.clear w ctx.pieces a ∧ c.pre q a ∧ EndsP w q a.plain b.plain ∧
    c.post ctx.defs a b ∧ note args v.1 a b = v

/-- Replay one direct call. Carry the actual reply into the caller's
continuation. A register may have a new value at each call. -/
private theorem invoke {n : String} {c : Contract}
    (E : Setting ctx p s0) (W : CalleesMeet w ctx) (clear : ctx.contract.clear w ctx.pieces s0)
    (A : Readable ctx args) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hit : p.fetch st.rip = some i) (atPC : p.base + i.next < M64)
    (call : callTarget i = some n) (lookup : ctx.callees.lookup n = some c)
    (fits : callFits ctx s i c) (pass : symCall ctx s n c it = .ok (s',rest))
    (observed : Records w p args st.plain t log) :
    ∃ ρ' a later, Carried ctx s0 ρ s ρ' s' a ∧ a.rip = p.base + i.next ∧
      log = (n, (args n).map st.reg, a.reg 0) :: later ∧
      Served w ctx args (n, (args n).map st.reg, a.reg 0) ∧ Records w p args a.plain t later := by
  have same {j} (atI : p.fetch st.plain.rip = some j) := Option.some.inj (atI.symm.trans hit)
  cases observed with
  | ret a r => rw [same a, exec_plain, exec_call call] at r; cases r
  | step a r => rw [same a, exec_plain, exec_call call] at r; cases r
  | tail a b => rw [same a] at b; rw [tailTarget_not_call b] at call; cases call
  | @call _ j name q r _ later atI label found inside after =>
    have eq := same atI
    subst j
    cases Option.some.inj (label.symm.trans call)
    obtain ⟨q',atQ,fit,service⟩ := W _ _ lookup
    cases Option.some.inj (found.symm.trans atQ)
    have F := callFits_sound E H fits
    obtain ⟨room,write,pre,_,_,wr,post⟩ := symCall_sound E pass H wf q fit i F atPC
    have loaded := loaded_call E H q i F.link room write
    have space := clear_call clear H p q i F.link write wr
    have run := runsPlain_data (service _ loaded space pre)
    rw [afterCallP_plain] at inside
    obtain ⟨out, ⟨ok,data⟩, rfl⟩ := runsPlain_endsP run inside
    obtain ⟨pc,ρ',carry⟩ := post out ok (data.trans (afterCall_data p q i st))
    have preserved : (args n).map (afterCall p q i st).reg = (args n).map st.reg :=
      List.map_congr_left (fun k hk => afterCall_reg F.link (A _ _ hk).2)
    refine ⟨ρ',out,later,carry,pc,?_,⟨q,c,_,_,found,lookup,loaded,space,pre,inside,ok,?_⟩,after⟩
    · rw [afterCallP_plain]
      change note args n (afterCall p q i st) out :: later = _
      simp only [note, preserved]
    · change note args n (afterCall p q i st) out = _
      simp only [note, preserved]

def eval (δ : Nat → Int) (v : Row) := (ev δ v).toNat

def values (k : α → β) (turn : Turn α) : Turn β :=
  (turn.1, turn.2.1.map k, k turn.2.2)

private theorem reg {δ : Nat → Int} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (same : Agree s.nvars ρ δ) {r : Nat} (valid : r < ctx.nreg) :
    eval δ (s.reg r) = st.reg r := by
  unfold eval
  rw [← ev_agree (wf.reg r valid) same, ← H.reg r valid, Int.toNat_natCast]

private theorem project (E : Setting ctx p s0) (W : CalleesMeet w ctx)
    (clear : ctx.contract.clear w ctx.pieces s0) (A : Readable ctx args)
    (k : Nat) {pc : Nat} {pattern : List (Turn Row)} {out : Row}
    (cut : rows ctx args k s pc = some (pattern,out))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (rip : st.rip = p.base + pc)
    (observed : Records w p args st.plain t log) :
    (∀ v ∈ log, Served w ctx args v) ∧
      ∃ δ, Agree s.nvars ρ δ ∧ log = pattern.map (values (eval δ)) ∧ t.reg 0 = eval δ out := by
  have rz : 0 < ctx.nreg := Nat.lt_of_le_of_lt (Nat.zero_le RSP) ctx.rsp_lt
  induction k generalizing s st pc ρ pattern log with
  | zero => simp [rows] at cut
  | succ k ih =>
    cases atI : ctx.code.lookup pc with
    | none => simp [rows, atI] at cut
    | some i =>
      have hit : p.fetch st.rip = some i := by
        rw [Program.fetch, rip, ite_eq_right (by omega), Nat.add_sub_cancel_left, E.code, atI]
      simp only [rows, atI] at cut
      split at cut
      · cases cut
        obtain ⟨record, back⟩ := returned hit (by assumption) observed
        exact ⟨by simp [record], ρ, Agree.refl _ _, record, back.trans (reg H wf (Agree.refl _ _) rz).symm⟩
      split at cut
      · contradiction
      rename_i noTail
      have tail : tailTarget i = none := by simpa using noTail
      cases call : callTarget i with
      | none =>
        simp only [call] at cut
        split at cut
        · rename_i u _ pass
          obtain ⟨δ,b,c,pc',more⟩ := instruction E H wf hit call tail pass observed
          obtain ⟨valid,τ,same,notes,done⟩ := ih cut c.holds c.wf pc' more
          exact ⟨valid, τ, Agree.trans c.mono c.agree same, notes, done⟩
        · contradiction
      | some n =>
        simp only [call] at cut
        split at cut
        · contradiction
        rename_i callee lookup
        split at cut
        case isFalse => contradiction
        rename_i fits
        split at cut
        · contradiction
        rename_i u _ pass
        have bound := E.fits (show (pc,i) ∈ p.code by rw [E.code]; exact lookup_mem atI)
        obtain ⟨δ,b,later,c,pc',rfl,turn,more⟩ :=
          invoke E W clear A H wf hit bound call lookup fits pass observed
        obtain ⟨⟨ps,r⟩,tailEq,eq⟩ := Option.map_eq_some_iff.mp cut
        cases eq
        obtain ⟨valid,τ,same,notes,done⟩ := ih tailEq c.holds c.wf pc' more
        have prev := Agree.trans c.mono c.agree same
        have ins : ((args n).map s.reg).map (eval τ) = (args n).map st.reg := by
          rw [List.map_map]
          exact List.map_congr_left fun j m => reg H wf prev (A n j m).1
        have all : ∀ v ∈ (n, (args n).map st.reg, b.reg 0) :: later, Served w ctx args v := by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | rest
          · exact turn
          · exact valid v rest
        refine ⟨all,τ,prev,?_,done⟩
        rw [List.map_cons, notes, values, ins, reg c.holds c.wf same rz]

/-- One assignment of numbers interprets every call and the result,
including uses of a register value saved before another call. -/
theorem actual {pattern : List (Turn Row)} {out : Row} (code : p.code = ctx.code)
    (service : CalleesMeet w ctx) (readable : Readable ctx args)
    (patternOf : rows ctx args ctx.code.length (entrySym ctx) 0 = some (pattern,out))
    (loaded : Loaded ctx.pieces s0) (clear : ctx.contract.clear w ctx.pieces s0)
    (legal : ctx.contract.pre p s0) (observed : Records w p args s0.plain t log) :
    (∀ v ∈ log, Served w ctx args v) ∧
      ∃ δ : Nat → Int, (∀ j, j < ctx.nreg → δ j = s0.reg j) ∧
        log = pattern.map (values (eval δ)) ∧ t.reg 0 = eval δ out := by
  have quiet : ctx.contract.quietAt s0.plain := by
    refine ⟨fun _ _ => rfl, ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    unfold Contract.backQuiet; split
    · rfl
    · intro _ _; rfl
  have E : Setting ctx p s0.plain :=
    ⟨code,legal,quiet,loaded,fun _ _ _ _ _ => rfl,
      fun a h => ⟨(clear a (.inl h)).1, (clear a (.inl h)).2.1⟩⟩
  obtain ⟨ρ,H,wf⟩ := entry_holds E
  obtain ⟨valid,δ,same,r,did⟩ := project E service clear readable _ patternOf H wf E.rip observed
  exact ⟨valid,δ,fun j h => (same j (Nat.lt_of_lt_of_le h wf.regs)).symm.trans (H.entry j h),r,did⟩

end CallDiary

#print axioms CallDiary.complete
#print axioms CallDiary.visit
#print axioms CallDiary.actual
