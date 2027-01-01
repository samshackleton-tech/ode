import SoundTop
import SoundExec
import Assumed
/-!
# A contract means the same under other names for its definitions

`Assumed.contract` reads the contract that a function is assumed to keep, and gives its definitions the names that they
have in the statement. It compares the definitions, and here is why that is enough: an expression then has the same
values there and here, so a function keeps the one contract exactly if it keeps the other.
-/
namespace Ode

namespace SoundAssumed

open FnRead ExecVerify

/-! ## Values -/

variable {r : String → String} {here there : List Def}

theorem same_def (h : Assumed.same r here there = true) {f : String} {d : Def} (hd : findDef there f = some d) :
    native (r f) = false ∧ ∃ e, findDef here (r f) = some e ∧ e.params.length = d.params.length ∧
      Assumed.alike r (d.params.zip e.params) d.body e.body = true := by
  have name : d.name = f := by
    have := List.find?_some hd
    simpa using this
  have := List.all_eq_true.mp h d (List.mem_of_find?_eq_some hd)
  rw [name] at this
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  refine ⟨this.1, ?_⟩
  revert this
  cases e : findDef here (r f) with
  | none => simp
  | some d' =>
    rintro ⟨_, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨d', rfl, h.1, h.2⟩

/-- The same values, under the names that are bound there and here. -/
inductive Both : List (String × String) → List (String × Val) → List (String × Val) → Prop where
  | nil : Both [] [] []
  | cons {xs env env'} (x y : String) (v : Val) : Both xs env env' → Both ((x, y) :: xs) ((x, v) :: env) ((y, v) :: env')

theorem both_zip : ∀ (xs ys : List String) (vs : List Val), xs.length = vs.length → ys.length = xs.length →
    Both (xs.zip ys) (xs.zip vs) (ys.zip vs)
  | [], [], [], _, _ => .nil
  | x :: xs, y :: ys, v :: vs, h, h' =>
    .cons x y v (both_zip xs ys vs (by simpa using h) (by simpa using h'))
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _, [], h, _ | [], _, _ :: _, h, _ => by simp at h

theorem both_lookup {xs env env'} (b : Both xs env env') {x y : String}
    (h : (xs.find? fun p => p.1 == x || p.2 == y) = some (x, y)) : env.lookup x = env'.lookup y := by
  induction b with
  | nil => simp at h
  | cons a c v _ ih =>
    simp only [List.find?_cons] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [List.lookup]
    · next n =>
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at n
      have h1 : (x == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm n.1)
      have h2 : (y == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm n.2)
      simp only [List.lookup, h1, h2]
      exact ih h

theorem evalEach_congr (ev1 ev2 : Int → Option Val) (he : ∀ k, ev1 k = ev2 k) : ∀ (count : Nat) (i : Int),
    evalEach ev1 count i = evalEach ev2 count i
  | 0, _ => rfl
  | count + 1, i => by simp only [evalEach, he i, evalEach_congr ev1 ev2 he count (i + 1)]

/-- What a use of a definition gives is the same there and here, if its body is. -/
theorem call_same (h : Assumed.same r here there = true)
    (closed : there.all (fun d => closedSExpr (there.map Def.name) d.body) = true) {fuel : Nat}
    (ih : ∀ (xs : List (String × String)) (env env' : List (String × Val)) (e e' : SExpr), Both xs env env' →
      closedSExpr (there.map Def.name) e = true → Assumed.alike r xs e e' = true →
      evalSpec here fuel env' e' = evalSpec there fuel env e)
    {f : String} (hc : (native f || (there.map Def.name).contains f) = true) (vs : List Val) :
    (if (if native f then f else r f) == "len" then match vs with | [.list l] => some (.int l.length) | _ => none
      else if own.contains (if native f then f else r f) then builtin (if native f then f else r f) vs
      else match findDef here (if native f then f else r f) with
        | some d => if d.params.length == vs.length then evalSpec here fuel (d.params.zip vs) d.body else none
        | none => none) =
    (if f == "len" then match vs with | [.list l] => some (.int l.length) | _ => none
      else if own.contains f then builtin f vs
      else match findDef there f with
        | some d => if d.params.length == vs.length then evalSpec there fuel (d.params.zip vs) d.body else none
        | none => none) := by
  cases hn : native f with
  | true =>
    simp only [ite_true]
    simp only [native, Bool.or_eq_true] at hn
    by_cases hlen : (f == "len") = true
    · simp only [hlen, ↓reduceIte]
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, hn.resolve_left hlen]
  | false =>
    rw [hn, Bool.false_or] at hc
    simp only [Bool.false_eq_true, ite_false]
    simp only [native, Bool.or_eq_false_iff] at hn
    simp only [hn.1, hn.2, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d0, md0, nd0⟩ := List.mem_map.mp (by simpa using hc : f ∈ there.map Def.name)
    cases hfd : findDef there f with
    | none =>
      have := List.find?_eq_none.mp hfd d0 md0
      simp [nd0] at this
    | some d =>
      obtain ⟨nat, e, at_, len, alike⟩ := same_def h hfd
      simp only [native, Bool.or_eq_false_iff] at nat
      simp only [nat.1, nat.2, Bool.false_eq_true, ↓reduceIte, at_, len]
      split
      · next hl =>
        exact ih _ _ _ _ _ (both_zip _ _ _ (by simpa using hl) len)
          (List.all_eq_true.mp closed d (List.mem_of_find?_eq_some hfd)) alike
      · rfl

/-- An expression that is the same but for names has the same value. -/
theorem evalSpec_alike (h : Assumed.same r here there = true)
    (closed : there.all (fun d => closedSExpr (there.map Def.name) d.body) = true) :
    ∀ (fuel : Nat) (xs : List (String × String)) (env env' : List (String × Val)) (e e' : SExpr), Both xs env env' →
      closedSExpr (there.map Def.name) e = true → Assumed.alike r xs e e' = true →
      evalSpec here fuel env' e' = evalSpec there fuel env e := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro xs env env' e e' b hc hs
    have ihList : ∀ args args', closedSExpr (there.map Def.name) args = true → Assumed.alike r xs args args' = true →
        evalList (evalSpec here fuel env') args' = evalList (evalSpec there fuel env) args := by
      intro args
      induction args with
      | cons a rest _ iha =>
        intro args' hc hs
        cases args' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
        simp only [closedSExpr, Bool.and_eq_true] at hc
        simp only [evalList]; rw [ih _ _ _ a _ b hc.1 hs.1, iha _ hc.2 hs.2]
      | _ => intro args' _ hs; cases args' <;> first | rfl | (simp [Assumed.alike] at hs)
    cases e with
    | num _ | nil => cases e' <;> simp_all [Assumed.alike, evalSpec]
    | cons _ _ => cases e' <;> first | rfl | (simp [Assumed.alike] at hs)
    | name x =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, beq_iff_eq] at hs
      exact (both_lookup b hs).symm
    | bin op u v =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      obtain ⟨⟨rfl, h1⟩, h2⟩ := hs
      simp only [evalSpec, ih _ _ _ u _ b hc.1 h1, ih _ _ _ v _ b hc.2 h2]
    | ifx c u v =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih _ _ _ c _ b hc.1.1 hs.1.1, ih _ _ _ u _ b hc.1.2 hs.1.2, ih _ _ _ v _ b hc.2 hs.2]
    | index u i =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih _ _ _ u _ b hc.1 hs.1, ih _ _ _ i _ b hc.2 hs.2]
    | call f args =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨rfl, hs⟩ := hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ihList args _ hc.2 hs]
      cases evalList (evalSpec there fuel env) args with
      | none => rfl
      | some vs => exact call_same h closed ih hc.1 vs
    | list items =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true] at hs
      simp only [closedSExpr] at hc
      simp only [evalSpec, ihList items _ hc hs]
    | letx x u v =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih _ _ _ u _ b hc.1 hs.1]
      cases evalSpec there fuel env u with
      | none => rfl
      | some w => exact ih _ _ _ v _ (.cons _ _ w b) hc.2 hs.2
    | each body x u v =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih _ _ _ u _ b hc.1.2 hs.1.2, ih _ _ _ v _ b hc.2 hs.2]
      cases evalSpec there fuel env u with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec there fuel env v with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi =>
              simp only
              rw [evalEach_congr _ _ fun k => ih _ _ _ body _ (.cons _ _ (.int k) b) hc.1.1 hs.1.1]
            | _ => rfl
        | _ => rfl
    | slice u lo hi =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih _ _ _ u _ b hc.1.1 hs.1.1, ih _ _ _ lo _ b hc.1.2 hs.1.2, ih _ _ _ hi _ b hc.2 hs.2]
    | withx u puts =>
      cases e' <;> simp only [Assumed.alike, Bool.false_eq_true, Bool.and_eq_true] at hs
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih _ _ _ u _ b hc.1 hs.1, ihList puts _ hc.2 hs.2]

/-- An expression of the contract has the same value with the names that the definitions have here. -/
theorem evalSpec_rename (h : Assumed.same r here there = true)
    (closed : there.all (fun d => closedSExpr (there.map Def.name) d.body) = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (e : SExpr), closedSExpr (there.map Def.name) e = true →
      evalSpec here fuel env (e.rename r) = evalSpec there fuel env e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    have ihList : ∀ env args, closedSExpr (there.map Def.name) args = true →
        evalList (evalSpec here fuel env) (args.rename r) = evalList (evalSpec there fuel env) args := by
      intro env args
      induction args with
      | cons a rest _ iha =>
        intro hc; simp only [closedSExpr, Bool.and_eq_true] at hc
        simp only [SExpr.rename, evalList]; rw [ih env a hc.1, iha hc.2]
      | _ => intro _; rfl
    intro env e hc
    cases e with
    | num _ | name _ | nil | cons _ _ => rfl
    | bin op a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env a hc.1, ih env b hc.2]
    | ifx c a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env c hc.1.1, ih env a hc.1.2, ih env b hc.2]
    | index a i =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env a hc.1, ih env i hc.2]
    | call f args =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ihList env args hc.2]
      cases evalList (evalSpec there fuel env) args with
      | none => rfl
      | some vs => exact call_same h closed (evalSpec_alike h closed fuel) hc.1 vs
    | list items =>
      simp only [closedSExpr] at hc; simp only [SExpr.rename, evalSpec, ihList env items hc]
    | letx x a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env a hc.1]
      cases evalSpec there fuel env a with
      | none => rfl
      | some v => exact ih ((x, v) :: env) b hc.2
    | each body x a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env a hc.1.2, ih env b hc.2]
      cases evalSpec there fuel env a with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec there fuel env b with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi => simp only; rw [evalEach_congr _ _ (fun k => ih ((x, .int k) :: env) body hc.1.1)]
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env a hc.1.1, ih env lo hc.1.2, ih env hi hc.2]
    | withx a puts =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [SExpr.rename, evalSpec, ih env a hc.1, ihList env puts hc.2]

theorem value_rename (h : Assumed.same r here there = true)
    (closed : there.all (fun d => closedSExpr (there.map Def.name) d.body) = true) {e : SExpr}
    (he : closedSExpr (there.map Def.name) e = true) (env : List (String × Val)) (v : Val) :
    Value here env (e.rename r) v ↔ Value there env e v := by
  unfold Value
  exact exists_congr fun f => by rw [evalSpec_rename h closed f env e he]

theorem asserts_rename (h : Assumed.same r here there = true)
    (closed : there.all (fun d => closedSExpr (there.map Def.name) d.body) = true) (env : List (String × Val)) :
    ∀ e : SExpr, closedSExpr (there.map Def.name) e = true → (Asserts here env (e.rename r) ↔ Asserts there env e)
  | .bin op a b, c => by
    simp only [closedSExpr, Bool.and_eq_true] at c
    simp only [SExpr.rename, Asserts, value_rename h closed c.1, value_rename h closed c.2, asserts_rename h closed env a c.1,
      asserts_rename h closed env b c.2]
  | .num _, _ | .name _, _ | .nil, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _ | .list _, _ | .cons _ _, _
  | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ => by
    simp only [SExpr.rename, Asserts]

/-! ## What a contract says beside expressions -/

theorem lenOf_rename (c : Contract) (e : Extent) : (c.rename r here).lenOf e = c.lenOf e := by cases e <;> rfl

theorem runsIn_rename (c : Contract) : ∀ args regs, runsIn (c.rename r here) args regs = runsIn c args regs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | (_, .number) :: args, _ :: regs => runsIn_rename c args regs
  | (_, .array _ _) :: args, _ :: regs => by simp only [runsIn, lenOf_rename, runsIn_rename c args regs]

theorem runs_rename (c : Contract) : (c.rename r here).runs = c.runs := runsIn_rename c _ _
theorem regions_rename (c : Contract) : (c.rename r here).regions = c.regions := congrArg regionsOf (runs_rename c)
theorem outs_rename (c : Contract) : (c.rename r here).outs = c.outs := congrArg outsOf (runs_rename c)
theorem inouts_rename (c : Contract) : (c.rename r here).inouts = c.inouts := congrArg inoutsOf (runs_rename c)

theorem envIn_rename (c : Contract) (s : State) : ∀ args regs, envIn (c.rename r here) s args regs = envIn c s args regs
  | [], _ => rfl
  | (_, .number) :: _, [] => rfl
  | (_, .array m _) :: _, [] => by cases m <;> rfl
  | (_, .number) :: args, _ :: regs => by simp only [envIn, envIn_rename c s args regs]
  | (_, .array m _) :: args, _ :: regs => by cases m <;> simp only [envIn, lenOf_rename, envIn_rename c s args regs]

theorem env_rename (c : Contract) (s : State) : (c.rename r here).env s = c.env s := envIn_rename c s _ _

theorem bufSpan_rename (c : Contract) (s : State) (x : String) : (c.rename r here).bufSpan s x = c.bufSpan s x := by
  unfold Contract.bufSpan; rw [runs_rename]

theorem cleanIn_rename (c : Contract) : ∀ args regs, cleanIn (c.rename r here) args regs = cleanIn c args regs
  | [], _ => rfl
  | (_, _) :: _, [] => rfl
  | (n, k) :: args, q :: regs => by
    have ih := cleanIn_rename c args regs
    simp only [cleanIn, ih]
    cases k <;> rfl

theorem cleanAtEntry_rename (c : Contract) : (c.rename r here).cleanAtEntry = c.cleanAtEntry := by
  unfold Contract.cleanAtEntry
  exact congrArg _ (cleanIn_rename c _ _)

theorem gives_rename (c : Contract) : (c.rename r here).givesNumber = c.givesNumber := by
  simp only [Contract.givesNumber, Contract.rename, Option.isSome_map]

theorem keeps_rename (c : Contract) : (c.rename r here).keeps = c.keeps := by
  unfold Contract.keeps
  rw [gives_rename]
  rfl

theorem postEnv_rename (c : Contract) (s s' : State) : (c.rename r here).postEnv s s' = c.postEnv s s' := by
  unfold Contract.postEnv Contract.withResult Contract.atPlaces Contract.runAt
  rw [gives_rename, env_rename, outs_rename]
  rfl

theorem envAfter_rename (c : Contract) (s s' : State) : (c.rename r here).envAfter s s' = c.envAfter s s' := by
  unfold Contract.envAfter
  rw [env_rename]
  rfl

theorem perm_rename (c : Contract) (s : State) : (c.rename r here).perm s = c.perm s := by
  unfold Contract.perm Contract.inOut Contract.inInout
  rw [regions_rename, outs_rename, inouts_rename]
  rfl

theorem stackBitsOk_rename (c : Contract) : (c.rename r here).stackBitsOk = c.stackBitsOk := by
  unfold Contract.stackBitsOk
  rw [cleanAtEntry_rename]
  rfl

theorem clear_rename (c : Contract) (world : List Program) (s : State) :
    (c.rename r here).clear world s ↔ c.clear world s := by
  unfold Contract.clear Contract.inOut; rw [outs_rename]; exact Iff.rfl

theorem rename_asksOk (c : Contract) : (c.rename r here).asksOk here = true := by
  unfold Contract.asksOk Contract.rename
  dsimp only
  by_cases hcl : (c.asks.map (·.rename r)).all (closedSExpr []) = true <;> simp [hcl]

/-! ## What it asks and promises -/

/-- The definitions and the contract use only those definitions and the language's own. -/
structure Closed (there : List Def) (c : Contract) : Prop where
  defs : there.all (fun d => closedSExpr (there.map Def.name) d.body) = true
  exprs : ∀ e ∈ expressions c, closedSExpr (there.map Def.name) e = true
  asks : c.asksOk there = true

theorem closed_of {c : Contract} (h : closed there c = true) (ha : c.asksOk there = true) : Closed there c := by
  simp only [closed, Bool.and_eq_true] at h
  exact ⟨h.2, List.all_eq_true.mp h.1, ha⟩

theorem pre_rename (h : Assumed.same r here there = true) {c : Contract} (k : Closed there c) (p : Program) (s : State) :
    (c.rename r here).pre p s ↔ c.pre p s := by
  unfold Contract.pre
  simp only [regions_rename, outs_rename, bufSpan_rename, env_rename]
  have e_asks : (∀ e ∈ (c.rename r here).asks, Asserts (c.rename r here).defs (c.env s) e) ↔
      ∀ e ∈ c.asks, Asserts c.defs (c.env s) e := by
    have ha_here := rename_asksOk (r := r) (here := here) c
    show (∀ e ∈ c.asks.map (·.rename r), Asserts (c.rename r here).defs (c.env s) e) ↔ _
    constructor
    · intro hl e m
      have h1 : Asserts here (c.env s) (e.rename r) :=
        (asksOk_asserts_iff ha_here (List.mem_map_of_mem m)).mp (hl _ (List.mem_map_of_mem m))
      have h2 : Asserts there (c.env s) e :=
        (asserts_rename h k.defs (c.env s) e (k.exprs e (by simp [expressions, m]))).mp h1
      exact (asksOk_asserts_iff k.asks m).mpr h2
    · intro hr e' m'
      obtain ⟨e, m, rfl⟩ := List.mem_map.mp m'
      have h2 : Asserts there (c.env s) e := (asksOk_asserts_iff k.asks m).mp (hr e m)
      have h1 : Asserts here (c.env s) (e.rename r) :=
        (asserts_rename h k.defs (c.env s) e (k.exprs e (by simp [expressions, m]))).mpr h2
      exact (asksOk_asserts_iff ha_here m').mpr h1
  rw [e_asks]
  exact Iff.rfl

theorem post_rename (h : Assumed.same r here there = true) {c : Contract} (k : Closed there c) (s s' : State) :
    (c.rename r here).post here s s' ↔ c.post there s s' := by
  unfold Contract.post Contract.inOut
  rw [keeps_rename, outs_rename]
  have e1 : (∀ e, (c.rename r here).returns = some e → Value here ((c.rename r here).env s) e (.int (s'.reg (c.rename r here).retReg))) ↔
      ∀ e, c.returns = some e → Value there (c.env s) e (.int (s'.reg c.retReg)) := by
    rw [env_rename]
    show (∀ e, c.returns.map (·.rename r) = some e → Value here (c.env s) e (.int (s'.reg c.retReg))) ↔ _
    cases eq : c.returns with
    | none => simp
    | some e =>
      simp only [Option.map_some, Option.some.injEq, forall_eq']
      exact value_rename h k.defs (k.exprs e (by simp [expressions, eq])) _ _
  have e2 : (∀ e ∈ (c.rename r here).ensures, e.holds (c.rename r here) here s s') ↔ ∀ e ∈ c.ensures, e.holds c there s s' := by
    show (∀ e ∈ c.ensures.map _, Ensure.holds e (c.rename r here) here s s') ↔ _
    simp only [List.forall_mem_map]
    refine forall₂_congr fun e m => ?_
    have h1 := value_rename h k.defs (k.exprs e.lo (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, m, by simp⟩)))
    have h2 := value_rename h k.defs (k.exprs e.hi (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, m, by simp⟩)))
    have h3 := value_rename h k.defs (k.exprs e.value (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, m, by simp⟩)))
    simp only [Ensure.holds, outs_rename, envAfter_rename, h1, h2, h3]
  have e4 : (∀ e ∈ (c.rename r here).postFacts, Asserts here ((c.rename r here).postEnv s s') e) ↔
      ∀ e ∈ c.postFacts, Asserts there (c.postEnv s s') e := by
    rw [postEnv_rename]
    show (∀ e ∈ c.postFacts.map _, _) ↔ _
    simp only [List.forall_mem_map]
    exact forall₂_congr fun e m => asserts_rename h k.defs _ e (k.exprs e (by simp [expressions, m]))
  rw [e1, e2, e4]
  exact Iff.rfl

theorem traceAgree_rename (h : Assumed.same r here there = true) {c : Contract} (k : Closed there c) (a b : State) :
    (c.rename r here).traceAgree here a b ↔ c.traceAgree there a b := by
  unfold Contract.traceAgree
  rw [cleanAtEntry_rename, regions_rename, inouts_rename, env_rename, env_rename]
  have e1 : (∀ e ∈ (c.rename r here).traceExprs, ∀ v, Value here (c.env a) e v ↔ Value here (c.env b) e v) ↔
      ∀ e ∈ c.traceExprs, ∀ v, Value there (c.env a) e v ↔ Value there (c.env b) e v := by
    show (∀ e ∈ c.traceExprs.map _, _) ↔ _
    simp only [List.forall_mem_map]
    refine forall₂_congr fun e m => forall_congr' fun v => ?_
    have := value_rename h k.defs (k.exprs e (by simp [expressions, m]))
    rw [this, this]
  rw [e1]
  exact Iff.rfl

/-! ## Who keeps it -/

variable {world : List Program} {p : Program}

theorem meets_rename (h : Assumed.same r here there = true) {c : Contract} (k : Closed there c)
    (m : Meets world c there p) : Meets world (c.rename r here) here p := by
  intro s clear pre
  have := m s ((clear_rename c world s).mp clear) ((pre_rename h k p s).mp pre)
  rw [perm_rename]
  have eq : (c.rename r here).post here s = c.post there s := funext fun s' => propext (post_rename h k s s')
  rw [eq]
  exact this

theorem traceOk_rename (h : Assumed.same r here there = true) {c : Contract} (k : Closed there c)
    (t : TraceOk world c there p) : TraceOk world (c.rename r here) here p :=
  fun a b ka pa kb pb ta =>
    t a b ((clear_rename c world a).mp ka) ((pre_rename h k p a).mp pa) ((clear_rename c world b).mp kb)
      ((pre_rename h k p b).mp pb) ((traceAgree_rename h k a b).mp ta)

end SoundAssumed

end Ode
