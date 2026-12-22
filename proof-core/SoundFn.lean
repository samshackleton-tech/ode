import SoundTop
import SoundExec
import FnReader
/-!
# What `odeverify --function` says when it accepts

The contract is the one that `FnRead.readFunction` reads from the bytes that were chosen, and it means what its own
definitions say: definitions of private helpers have no part in it.
-/
namespace Ode

namespace SoundFn

open FnRead ExecVerify

theorem value_extra {defs extra : List Def} (hd : defs.all (fun d => closedSExpr (defs.map Def.name) d.body) = true)
    {e : SExpr} (he : closedSExpr (defs.map Def.name) e = true) (env : List (String × Val)) (v : Val) :
    Value (defs ++ extra) env e v ↔ Value defs env e v := by
  unfold Value
  constructor <;> rintro ⟨f, hf⟩ <;> refine ⟨f, ?_⟩
  · rwa [SoundExec.evalSpec_append_extra defs extra hd f env e he] at hf
  · rwa [SoundExec.evalSpec_append_extra defs extra hd f env e he]

theorem asserts_extra {defs extra : List Def} (hd : defs.all (fun d => closedSExpr (defs.map Def.name) d.body) = true)
    (env : List (String × Val)) : ∀ e : SExpr, closedSExpr (defs.map Def.name) e = true →
      (Asserts (defs ++ extra) env e ↔ Asserts defs env e)
  | .bin op a b, h => by
    simp only [closedSExpr, Bool.and_eq_true] at h
    simp only [Asserts, value_extra hd h.1, value_extra hd h.2, asserts_extra hd env a h.1, asserts_extra hd env b h.2]
  | .num _, _ | .name _, _ | .nil, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _ | .list _, _ | .cons _ _, _
  | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ | .record _ _, _ | .field _ _, _
  | .theNumber _ _ _ _ _, _ | .thePower _ _ _, _ => by simp only [Asserts]

/-- What a contract promises does not change with definitions that it does not use. -/
theorem post_extra {defs extra : List Def} {c : Contract} (h : closed defs c = true) (s s' : State)
    (hp : c.post (defs ++ extra) s s') : c.post defs s s' := by
  simp only [closed, expressions, Bool.and_eq_true, List.all_append, List.all_eq_true (p := closedSExpr _)] at h
  obtain ⟨⟨⟨⟨⟨hr, _⟩, hf⟩, he⟩, hw⟩, hd⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, ⟨p7, p8⟩, p9, p10, p11, p12⟩ := hp
  refine ⟨p1, p2, p3, p4, ?_, p6, ⟨?_, ?_⟩, p9, p10, p11, ?_⟩
  · intro e eq
    exact (value_extra hd (hr e (by simp [eq])) _ _).mp (p5 e eq)
  · intro e m
    have h1 := he e.lo (List.mem_flatMap.mpr ⟨e, m, by simp⟩)
    have h2 := he e.hi (List.mem_flatMap.mpr ⟨e, m, by simp⟩)
    have h3 := he e.value (List.mem_flatMap.mpr ⟨e, m, by simp⟩)
    simpa only [Ensure.holds, value_extra hd h1, value_extra hd h2, value_extra hd h3] using p7 e m
  · intro e m
    have h1 := hw e.value (List.mem_map.mpr ⟨e, m, rfl⟩)
    simpa only [EnsureW.holds, value_extra hd h1] using p8 e m
  · intro e m
    exact (asserts_extra hd _ e (hf e m)).mp (p12 e m)

theorem traceAgree_extra {defs : List Def} (extra : List Def) {c : Contract} (h : closed defs c = true) {a b : State}
    (ha : c.traceAgree defs a b) : c.traceAgree (defs ++ extra) a b := by
  simp only [closed, expressions, Bool.and_eq_true, List.all_append, List.all_eq_true (p := closedSExpr _)] at h
  obtain ⟨⟨⟨⟨⟨_, ht⟩, _⟩, _⟩, _⟩, hd⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := ha
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, fun e m v => ?_⟩
  rw [value_extra hd (ht e m), value_extra hd (ht e m)]
  exact p10 e m v

theorem traceOk_extra {world : List Program} {pieces : List Piece} {defs : List Def} (extra : List Def) {c : Contract}
    (h : closed defs c = true) {p : Program} (T : TraceOk world pieces c (defs ++ extra) p) : TraceOk world pieces c defs p :=
  fun a b la ka pa lb kb pb ta => T a b la ka pa lb kb pb (traceAgree_extra extra h ta)

theorem RunsPlain.weaken {world : List Program} {perm : Perm} {p : Program} {Q Q' : State → Prop} {s : State}
    (h : RunsPlain world perm p Q s) (hw : ∀ s', Q s' → Q' s') : RunsPlain world perm p Q' s := by
  induction h with
  | step perm p Q s i hf hn _ hr ih => exact .step perm p Q' s i hf hn (fun u s' e => ih u s' e hw) (fun u s' e => hw _ (hr u s' e))
  | call perm p Q s i name q inner R kept hf hc hq hsp hir hiw hr hk _ _ ih =>
    exact .call perm p Q' s i name q inner R kept hf hc hq hsp hir hiw hr hk (fun s' e => ih s' e hw)
  | tail perm p Q s i name q inner hf hc hq hir hiw _ ih => exact .tail perm p Q' s i name q inner hf hc hq hir hiw (ih hw)

/-- What was verified: the last function has the name asked about and the contract that was read, and every function of
the statement meets its contract. -/
theorem conclude_ok {name : String} {defs : List Def} {c : Contract} {job : Job} {pieces : List Piece} {fns : List Fn}
    (h : FnReader.conclude name defs c job = .ok (pieces, fns)) :
    ∃ extra f, f ∈ fns ∧ f.name = name ∧ f.contract = c ∧ verdictAll pieces (defs ++ extra) fns = none := by
  unfold FnReader.conclude at h
  split at h
  next v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨_, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, v⟩
  next => simp at h

theorem verifyFunctionBytes_ok {table : MachineTable} {chosen statement proof : ByteArray} {name : String}
    {pieces : List Piece} {fns : List Fn}
    (accepted : FnReader.verifyFunctionBytes table chosen name statement proof = .ok (pieces, fns)) :
    ∃ defs c extra f, readFunction (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, c) ∧
      f ∈ fns ∧ f.name = name ∧ f.contract = c ∧ verdictAll pieces (defs ++ extra) fns = none := by
  unfold FnReader.verifyFunctionBytes at accepted
  cases read : readFunction (table.rows.any fun r => r.name == "svc0") chosen with
  | error e => simp [read, bind, Except.bind] at accepted
  | ok dc =>
    obtain ⟨defs, c⟩ := dc
    simp only [read, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
    repeat' split at accepted
    all_goals first
      | (simp at accepted; done)
      | exact let ⟨extra, f, h⟩ := conclude_ok accepted; ⟨defs, c, extra, f, rfl, h⟩

/-- **What an acceptance means.** If `verifyFunctionBytes` accepts, the bytes that were chosen say a contract, and in
every program in which the functions of the statement are where they are named, the function asked about meets it. Two
runs of it that agree on what the contract says the trace may depend on have the same trace, and also the same result if
they agree on what the contract says the result may depend on (`TraceOk`). The contract is taken with its own
definitions only. -/
theorem verifyFunctionBytes_sound {table : MachineTable} {chosen statement proof : ByteArray} {name : String}
    {pieces : List Piece} {fns : List Fn}
    (accepted : FnReader.verifyFunctionBytes table chosen name statement proof = .ok (pieces, fns)) :
    ∃ defs c f, readFunction (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, c) ∧ f ∈ fns ∧ f.name = name ∧
      ∀ world : List Program, Linked world fns → ∃ p, findProgram world name = some p ∧ p.code = f.code ∧
        Meets world pieces c defs p ∧ TraceOk world pieces c defs p ∧
        ∀ others, c.resultHidden = some others → TraceOk world pieces (c.forResult others) defs p := by
  obtain ⟨defs, c, extra, f, read, mem, rfl, rfl, verdict⟩ := verifyFunctionBytes_ok accepted
  have clo : closed defs f.contract = true := by
    unfold readFunction at read
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at read
    repeat' split at read
    all_goals first
      | (simp at read; done)
      | skip
    all_goals
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj read)
      rw [← h1, ← h2]
      simp_all
  refine ⟨defs, f.contract, f, read, mem, rfl, fun world place => ?_⟩
  obtain ⟨p, at_, code, _⟩ := place f mem
  obtain ⟨q, at', meets, trace, result⟩ :=
    verdictFrom_trace_sound world pieces (defs ++ extra) fns [] (fun name c hl => by simp [List.lookup] at hl) place verdict f mem
  rw [at_] at at'
  cases at'
  refine ⟨p, at_, code, ?_, traceOk_extra extra clo trace, fun others h => traceOk_extra extra (c := f.contract.forResult others) clo (result others h).2⟩
  intro s loaded clear pre
  exact RunsPlain.weaken (meets s loaded clear pre) fun _ h => post_extra clo _ _ h

end SoundFn

end Ode
