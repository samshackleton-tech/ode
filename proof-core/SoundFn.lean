import SoundTop
import SoundExec
import SoundAssumed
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
  | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ | .record _ _, _ | .field _ _, _ => by simp only [Asserts]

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

/-- A contract that is read uses only its own definitions. -/
theorem closed_of_read {arm64 : Bool} {text : ByteArray} {defs : List Def} {c : Contract}
    (read : readFunction arm64 text = .ok (defs, c)) : closed defs c = true := by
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

/-! ## The contracts that are assumed -/

/-- Each of these functions is there, under its name, and keeps the contract that its text says: in what it does, and in
what its trace and its result may depend on. -/
def Kept (world : List Program) (pieces : List Piece) (arm64 : Bool) (assumed : List (String × ByteArray)) : Prop :=
  ∀ name text, (name, text) ∈ assumed → ∀ defs c, readFunction arm64 text = .ok (defs, c) →
    ∃ q, findProgram world name = some q ∧ q.fits ∧ Meets world pieces c defs q ∧ TraceOk world pieces c defs q ∧
      ∀ others, c.resultHidden = some others → TraceOk world pieces (c.forResult others) defs q

theorem contract_ok {table : MachineTable} {here : List Def} {ours : List String} {text : ByteArray} {c : Contract}
    (h : Assumed.contract table here ours text = .ok c) :
    ∃ r there c0, readFunction (table.rows.any fun r => r.name == "svc0") text = .ok (there, c0) ∧
      Assumed.same r here there = true ∧ c = c0.rename r ∧ c0.stackBitsOk = true ∧ (c0.resultHidden.isSome → c0.result.isSome) := by
  unfold Assumed.contract at h
  cases read : readFunction (table.rows.any fun r => r.name == "svc0") text with
  | error e => simp [read, bind, Except.bind] at h
  | ok dc =>
    obtain ⟨there, c0⟩ := dc
    simp only [read, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | exact ⟨_, there, c0, rfl, by simp_all, (Except.ok.inj h).symm, by simp_all, by simp_all [Option.isSome_iff_ne_none]⟩

theorem contracts_ok {table : MachineTable} {here : List Def} : ∀ {l : List (String × List String)}
    {texts : List ByteArray} {known : List (String × Contract)}, Assumed.contracts table here l texts = .ok known →
    ∀ name c, (name, c) ∈ known → ∃ ours text, (name, text) ∈ (l.map Prod.fst).zip texts ∧
      Assumed.contract table here ours text = .ok c
  | [], [], known, h, name, c, m => by
    simp only [Assumed.contracts, Except.ok.injEq] at h
    subst h
    simp at m
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => by simp [Assumed.contracts] at h
  | (n, ours) :: more, text :: texts, known, h, name, c, m => by
    simp only [Assumed.contracts, bind, Except.bind, pure, Except.pure] at h
    cases h1 : Assumed.contract table here ours text with
    | error e => simp [h1] at h
    | ok c1 =>
      cases h2 : Assumed.contracts table here more texts with
      | error e => simp [h1, h2] at h
      | ok rest =>
        simp only [h1, h2, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp m with e | m
        · cases e
          exact ⟨ours, text, by simp, h1⟩
        · obtain ⟨ours', text', mem, at_⟩ := contracts_ok h2 name c m
          exact ⟨ours', text', by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ mem, at_⟩

/-- What is known of the functions that are not there, as the theorem about the functions that are asks for it. -/
theorem known_of_kept {table : MachineTable} {here : List Def} {l : List (String × List String)}
    {texts : List ByteArray} {known : List (String × Contract)} (h : Assumed.contracts table here l texts = .ok known)
    {world : List Program} {pieces : List Piece}
    (kept : Kept world pieces (table.rows.any fun r => r.name == "svc0") ((l.map Prod.fst).zip texts)) :
    ∀ name c, (name, c) ∈ known → ∃ q, findProgram world name = some q ∧ q.fits ∧ c.stackBitsOk = true ∧
      Meets world pieces c here q ∧ TraceOk world pieces c here q ∧
      ∀ rh, c.resultHidden = some rh → c.result.isSome = true ∧ TraceOk world pieces (c.forResult rh) here q := by
  intro name c m
  obtain ⟨ours, text, mem, at_⟩ := contracts_ok h name c m
  obtain ⟨r, there, c0, read, same, rfl, bits, some_⟩ := contract_ok at_
  obtain ⟨q, find, fits, meets, trace, result⟩ := kept name text mem there c0 read
  have k := SoundAssumed.closed_of (closed_of_read read)
  refine ⟨q, find, fits, (SoundAssumed.stackBitsOk_rename c0).trans bits, SoundAssumed.meets_rename same k meets, SoundAssumed.traceOk_rename same k trace, fun rh hr => ?_⟩
  exact ⟨some_ (by rw [show c0.resultHidden = some rh from hr]; rfl),
    SoundAssumed.traceOk_rename (c := c0.forResult rh) same ⟨k.defs, k.exprs⟩ (result rh hr)⟩

/-! ## The answer -/

/-- What was verified: the last function has the name asked about and the contract that was read, and every function of
the statement meets its contract, if those that are assumed do. -/
theorem conclude_ok {table : MachineTable} {name : String} {defs : List Def} {c : Contract} {texts : List ByteArray} {job : Job}
    {a : FnReader.Accepted} (h : FnReader.conclude table name defs c texts job = .ok a) :
    ∃ extra l known f, a.assumed = (l.map Prod.fst).zip texts ∧ Assumed.contracts table (defs ++ extra) l texts = .ok known ∧
      f ∈ a.fns ∧ f.name = name ∧ f.contract = c ∧ verdictFrom a.pieces (defs ++ extra) known a.fns = none := by
  unfold FnReader.conclude at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  next => simp at h
  next known hk =>
    split at h
    next v =>
      cases Except.ok.inj h
      exact ⟨_, _, known, _, rfl, hk, List.mem_map_of_mem (List.mem_append_right _ (List.mem_singleton_self _)), by simp [FnReader.privateOf], rfl, v⟩
    next => simp at h

theorem verifyAssuming_ok {table : MachineTable} {chosen statement proof : ByteArray} {name : String} {texts : List ByteArray}
    {a : FnReader.Accepted} (accepted : FnReader.verifyAssuming table chosen name statement proof texts = .ok a) :
    ∃ defs c extra l known f, readFunction (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, c) ∧
      a.assumed = (l.map Prod.fst).zip texts ∧ Assumed.contracts table (defs ++ extra) l texts = .ok known ∧
      f ∈ a.fns ∧ f.name = name ∧ f.contract = c ∧ verdictFrom a.pieces (defs ++ extra) known a.fns = none := by
  unfold FnReader.verifyAssuming at accepted
  cases read : readFunction (table.rows.any fun r => r.name == "svc0") chosen with
  | error e => simp [read, bind, Except.bind] at accepted
  | ok dc =>
    obtain ⟨defs, c⟩ := dc
    simp only [read, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
    repeat' split at accepted
    all_goals first
      | (simp at accepted; done)
      | exact let ⟨extra, l, known, f, h⟩ := conclude_ok accepted; ⟨defs, c, extra, l, known, f, rfl, h⟩

/-- **What `requires NAME …` means.** If `verifyAssuming` accepts, the bytes that were chosen say a contract. In every
program in which the functions of the statement are where they are named, and each function that is assumed to keep a
contract is where it is named and keeps the one that its text says, the function asked about meets the contract that was
chosen. Two runs of it that agree on what this contract says the trace may depend on have the same trace, and also the
same result if they agree on what it says the result may depend on. Each contract is taken with its own definitions. -/
theorem verifyAssuming_sound {table : MachineTable} {chosen statement proof : ByteArray} {name : String} {texts : List ByteArray}
    {a : FnReader.Accepted} (accepted : FnReader.verifyAssuming table chosen name statement proof texts = .ok a) :
    ∃ defs c f, readFunction (table.rows.any fun r => r.name == "svc0") chosen = .ok (defs, c) ∧ f ∈ a.fns ∧ f.name = name ∧
      ∀ world : List Program, Linked world a.fns →
        Kept world a.pieces (table.rows.any fun r => r.name == "svc0") a.assumed →
        ∃ p, findProgram world name = some p ∧ p.code = f.code ∧
          Meets world a.pieces c defs p ∧ TraceOk world a.pieces c defs p ∧
          ∀ others, c.resultHidden = some others → TraceOk world a.pieces (c.forResult others) defs p := by
  obtain ⟨defs, c, extra, l, known, f, read, names, assumed, mem, rfl, rfl, verdict⟩ := verifyAssuming_ok accepted
  have clo := closed_of_read read
  refine ⟨defs, f.contract, f, read, mem, rfl, fun world place kept => ?_⟩
  obtain ⟨p, at_, code, _⟩ := place f mem
  obtain ⟨q, at', meets, trace, result⟩ :=
    verdictFrom_trace_sound world a.pieces (defs ++ extra) a.fns known (fun name c l => known_of_kept assumed (names ▸ kept) name c (lookup_mem l)) place verdict f mem
  rw [at_] at at'
  cases at'
  refine ⟨p, at_, code, ?_, traceOk_extra extra clo trace, fun others h => traceOk_extra extra (c := f.contract.forResult others) clo (result others h).2⟩
  intro s loaded clear pre
  exact RunsPlain.weaken (meets s loaded clear pre) fun _ h => post_extra clo _ _ h

theorem nothing_assumed {table : MachineTable} {chosen statement proof : ByteArray} {name : String} {a : FnReader.Accepted}
    (accepted : FnReader.verifyAssuming table chosen name statement proof [] = .ok a) : a.assumed = [] := by
  obtain ⟨_, _, _, _, _, _, _, names, _⟩ := verifyAssuming_ok accepted
  rw [names, List.zip_nil_right]

/-- **What `shown` means.** If `verifyFunctionBytes` accepts, the bytes that were chosen say a contract, and in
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
  unfold FnReader.verifyFunctionBytes at accepted
  split at accepted
  next a h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj accepted)
    obtain ⟨defs, c, f, read, mem, at_, all⟩ := verifyAssuming_sound h
    refine ⟨defs, c, f, read, mem, at_, fun world place => all world place ?_⟩
    rw [nothing_assumed h]
    intro _ _ m
    simp at m
  next => simp at accepted

/-! ## Deliveries add up -/

/-- Functions that were delivered and verified one by one, the last one first: each keeps its contract if some of those
before it keep theirs. (Read-only data is numbered in each statement by itself, so here nobody has any; no function that is
written in Ode does.) `fns`: what the statements say the functions are. -/
inductive AddUp (table : MachineTable) : (shown : List (String × ByteArray)) → (fns : List Fn) → Prop
  | nothing : AddUp table [] []
  | also {shown fns name chosen statement proof texts a} (before : AddUp table shown fns)
      (accepted : FnReader.verifyAssuming table chosen name statement proof texts = .ok a) (pieces : a.pieces = [])
      (required : ∀ x ∈ a.assumed, x ∈ shown) : AddUp table ((name, chosen) :: shown) (a.fns ++ fns)

/-- **Deliveries add up.** In every program in which the functions of all the statements are where they are named, each
function that was delivered keeps its contract, on no condition. No two of them were verified together. -/
theorem add_up {table : MachineTable} {shown : List (String × ByteArray)} {fns : List Fn} (h : AddUp table shown fns)
    {world : List Program} (place : Linked world fns) :
    Kept world [] (table.rows.any fun r => r.name == "svc0") shown := by
  induction h with
  | nothing => intro _ _ m; simp at m
  | @also shown fns name chosen statement proof texts a _ accepted pieces required ih =>
    have before := ih fun f m => place f (List.mem_append_right _ m)
    intro name' text mem defs c read
    rcases List.mem_cons.mp mem with e | mem
    · cases e
      obtain ⟨defs', c', f, read', inside, rfl, all⟩ := verifyAssuming_sound accepted
      cases read.symm.trans read'
      have mine : Linked world a.fns := fun f m => place f (List.mem_append_left _ m)
      obtain ⟨p, at_, _, meets, trace, result⟩ := all world mine (pieces ▸ fun n t m => before n t (required _ m))
      obtain ⟨q, at', _, fits⟩ := mine f inside
      cases at_.symm.trans at'
      rw [pieces] at meets trace result
      exact ⟨p, at_, fits, meets, trace, result⟩
    · exact before name' text mem defs c read

/-- There is such a program whenever no two functions have one name: with each function where `base` puts it. -/
theorem linked {fns : List Fn} (distinct : (fns.map Fn.name).Nodup) (base : Fn → Nat)
    (fits : ∀ f ∈ fns, (Program.mk f.name (base f) f.code).fits) :
    Linked (fns.map fun f => ⟨f.name, base f, f.code⟩) fns := by
  induction fns with
  | nil => intro _ m; simp at m
  | cons g more ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    intro f m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, by simp [findProgram], rfl, fits _ List.mem_cons_self⟩
    · obtain ⟨p, at_, code, fit⟩ := ih distinct.2 (fun f m => fits f (List.mem_cons_of_mem _ m)) f m
      have other : g.name ≠ f.name := fun e => distinct.1 (e ▸ List.mem_map_of_mem m)
      exact ⟨p, by simpa [findProgram, List.find?_cons, other] using at_, code, fit⟩

/-- Two objects may each have a private function `h0`. -/
example : let own := fun name => FnReader.within (FnReader.privateOf name [{ name := "h0" }, { name }]) [{ name := "h0" }, { name }]
    ((own "a" ++ own "b").map Fn.name) = ["a.h0", "a", "b.h0", "b"] := by decide

end SoundFn

end Ode
