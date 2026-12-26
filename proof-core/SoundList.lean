import SoundLoad
/-!
# Why the verifier's yes is right, 5b: a list of the specification, and what an `ensures` says
-/
namespace Ode
open Arithmetic

/-- A list of numbers, none below zero, as the numbers they are. -/
def asList : List Val → Option (List Nat)
  | [] => some []
  | .int k :: rest => if 0 ≤ k then (asList rest).map (k.toNat :: ·) else none
  | _ => none

theorem asList_bytes : ∀ {vals : List Val} {l : List Nat}, asList vals = some l → vals = l.map fun (b : Nat) => Val.int b
  | [], l, h => by simp only [asList] at h; injection h with h; subst h; rfl
  | .int k :: rest, l, h => by
    simp only [asList] at h
    split at h
    next hk =>
      cases hr : asList rest with
      | none => simp [hr] at h
      | some l' =>
        simp only [hr, Option.map_some] at h
        injection h with h
        subst h
        rw [asList_bytes hr]
        simp [Int.toNat_of_nonneg hk]
    next => contradiction
  | .bool _ :: _, _, h => by simp [asList] at h
  | .word _ :: _, _, h => by simp [asList] at h
  | .counter _ :: _, _, h => by simp [asList] at h
  | .list _ :: _, _, h => by simp [asList] at h

theorem Value.list {defs : List Def} {env : List (String × Val)} {items : SExpr} {vals : List Val} {l : List Nat}
    (h : Values defs env items vals) (ha : asList vals = some l) : Value defs env (.list items) (.bytes l) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f + 1, by simp [evalSpec, hf, Val.bytes, asList_bytes ha]⟩

/-- The numbers rows stand for, as the things of a list. -/
def listOf (ρ : Nat → Int) (rows : List Row) : List Nat := rows.map fun r => (ev ρ r).toNat

theorem listOf_agree {n : Nat} {ρ ρ' : Nat → Int} {rows : List Row} (hb : ∀ r ∈ rows, bounded n r) (a : Agree n ρ ρ') :
    listOf ρ rows = listOf ρ' rows := by
  unfold listOf
  exact List.map_congr_left fun r m => by rw [ev_agree (hb r m) a]

/-- The things of a list written out are numbers no less than zero. -/
theorem numbers_sound {ctx : Ctx} {s0 : State} {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) {n : Nat} :
    ∀ {vs : List SVal} {rows : List Row} {items rest : Items}, numbers facts vs items = .ok (rows, rest) → (∀ v ∈ vs, v.bounded n) →
      asList (vs.map (semv ctx s0 ρ)) = some (listOf ρ rows) ∧ (∀ r ∈ rows, 0 ≤ ev ρ r) ∧ (∀ r ∈ rows, bounded n r)
  | [], rows, items, rest, h, _ => by
    simp only [numbers] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨rfl, (fun _ m => nomatch m), (fun _ m => nomatch m)⟩
  | .lin v :: more, rows, items, rest, h, hb => by
    simp only [numbers] at h
    obtain ⟨_, r1, g1, h⟩ := V.bind_ok h
    obtain ⟨rest', r2, g2, h⟩ := V.bind_ok h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    have g1 := entail_sound g1 ρ hf
    obtain ⟨a1, a2, a3⟩ := numbers_sound (ctx := ctx) (s0 := s0) hf g2 (fun v m => hb v (List.mem_cons_of_mem _ m))
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, semv, asList, a1, listOf, if_pos g1, Option.map_some]
    · intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact g1
      · exact a2 r m
    · intro r m
      rcases List.mem_cons.mp m with rfl | m
      · exact hb (.lin r) (List.mem_cons_self ..)
      · exact a3 r m
  | .region _ :: _, _, _, _, h, _ => by simp only [numbers] at h; exact (refuse_ok h).elim
  | .bool _ :: _, _, _, _, h, _ => by simp only [numbers] at h; exact (refuse_ok h).elim

theorem slistEach_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    (env : List (String × SVal)) (x : String) (b : SExpr) :
    ∀ (k n : Nat) {s s' : Sym} {rows : List Row} {items rest : Items} {ρ : Nat → Int} {st : State},
    slistEach ctx env x b k n s items = .ok ((rows, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ rows.length = n ∧
      (∀ r ∈ rows, bounded s'.nvars r) ∧ (∀ r ∈ rows, 0 ≤ ev ρ' r) ∧
      (∀ j, j < n →
        Value ctx.defs ((x, .int ((k + j : Nat) : Int)) :: semEnv ctx s0 ρ' env) b
          (.int (ev ρ' (rows[j]?.getD (Lin.const 0)))))
  | _, 0, _, _, _, _, _, ρ, _, h, H, wf, _, _ => by
    simp only [slistEach] at h
    have := V.pure_ok h
    injection this with h1 _
    injection h1 with h1 h2
    subst h1 h2
    exact ⟨ρ, Carried.here H wf, rfl, fun _ m => (List.not_mem_nil m).elim,
      fun _ m => (List.not_mem_nil m).elim, fun _ hj => by omega⟩
  | k, n + 1, s, s', rows, items, rest, ρ, st, h, H, wf, hb, hv => by
    simp only [slistEach] at h
    obtain ⟨⟨v, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨row, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨_, r3, e3, h⟩ := V.bind_ok h
    obtain ⟨⟨more, s3⟩, r4, e4, h⟩ := V.bind_ok h
    have hp := V.pure_ok h
    injection hp with h1 _
    injection h1 with h1 h2
    subst h1 h2
    have hb_k : EnvB s.nvars ((x, .lin (Lin.const (k : Int))) :: env) := fun nv m => by
      cases m with
      | head => exact bounded_const s.nvars (k : Int)
      | tail _ m => exact hb nv m
    have hv_k : EnvV ctx s0 ρ ((x, .lin (Lin.const (k : Int))) :: env) := fun nv m => by
      cases m with
      | head => trivial
      | tail _ m => exact hv nv m
    obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E ((x, .lin (Lin.const (k : Int))) :: env) b e1 H wf hb_k hv_k
    obtain ⟨ρ2, c2, hvb, bdr⟩ := numberV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
    have hnn_r : 0 ≤ ev ρ2 row := entail_sound e3 ρ2 c2.holds.facts
    have c12 := c1.then c2
    have hb2 : EnvB s2.nvars env := hb.mono c12.mono
    have hv2 : EnvV ctx s0 ρ2 env := hv.agree hb c12.agree
    obtain ⟨ρ3, c3, hlen, bdm, nnm, hvm⟩ := slistEach_sound E env x b (k + 1) n e4 c2.holds c2.wf hb2 hv2
    have hrow_eq : ev ρ3 row = ev ρ2 row := (ev_agree bdr c3.agree).symm
    have hvb3 : Value ctx.defs ((x, .int (k : Int)) :: semEnv ctx s0 ρ3 env) b (.int (ev ρ3 row)) := by
      simp only [semEnv, List.map_cons, semv, ev_const] at hvb
      change Value ctx.defs ((x, .int (k : Int)) :: semEnv ctx s0 ρ1 env) b (.int (ev ρ2 row)) at hvb
      rw [semEnv_agree (hb.mono c1.mono) c2.agree] at hvb
      rw [semEnv_agree hb2 c3.agree] at hvb
      rw [hrow_eq]; exact hvb
    refine ⟨ρ3, c12.then c3, by simp [hlen], ?_, ?_, ?_⟩
    · intro r m; cases m with
      | head => exact bounded_mono c3.mono bdr
      | tail _ m => exact bdm r m
    · intro r m; cases m with
      | head => rw [hrow_eq]; exact hnn_r
      | tail _ m => exact nnm r m
    · intro j hj
      cases j with
      | zero => simpa using hvb3
      | succ j =>
        have hstep := hvm j (by omega)
        have hidx : k + (j + 1) = k + 1 + j := by omega
        simpa [hidx] using hstep

/-- **A list of the specification, on symbols.** The rows that come out are the things of the list the
expression is, each no less than zero. -/
theorem slist_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) :
    ∀ (fuel : Nat) (env : List (String × SVal)) (e : SExpr) {s s' : Sym} {rows : List Row} {items rest : Items} {ρ : Nat → Int} {st : State},
    slist ctx fuel env s e items = .ok ((rows, s'), rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ r ∈ rows, bounded s'.nvars r) ∧ (∀ r ∈ rows, 0 ≤ ev ρ' r) ∧
      Value ctx.defs (semEnv ctx s0 ρ' env) e (.bytes (listOf ρ' rows))
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp only [slist] at h; exact (refuse_ok h).elim
  | fuel + 1, env, e, s, s', rows, items, rest, ρ, st, h, H, wf, hb, hv => by
    cases e with
    | num _ => simp only [slist] at h; exact (refuse_ok h).elim
    | name _ => simp only [slist] at h; exact (refuse_ok h).elim
    | index _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | nil => simp only [slist] at h; exact (refuse_ok h).elim
    | cons _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | letx x e restE =>
      simp only [slist] at h
      obtain ⟨⟨v, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E env e e1 H wf hb hv
      have hb1 : EnvB s1.nvars env := hb.mono c1.mono
      have hv1 : EnvV ctx s0 ρ1 env := hv.agree hb c1.agree
      cases v with
      | val w =>
        cases w with
        | bool _ => simp only at h; exact (refuse_ok h).elim
        | lin _ | region _ | slice _ _ _ | seq _ _ _ | inRun _ | put _ _ _ | mutCall _ _ _ =>
          simp only at h
          obtain ⟨⟨av, s2⟩, r2, e2, h⟩ := V.bind_ok h
          obtain ⟨ρ2, c2, hve2, bav, vav⟩ := argumentV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
          have hb2 : EnvB s2.nvars env := hb1.mono c2.mono
          have hv2 : EnvV ctx s0 ρ2 env := hv1.agree hb1 c2.agree
          have hb2' : EnvB s2.nvars ((x, av) :: env) := fun nv m => by
            cases m with | head => exact bav | tail _ m => exact hb2 nv m
          have hv2' : EnvV ctx s0 ρ2 ((x, av) :: env) := fun nv m => by
            cases m with | head => exact vav | tail _ m => exact hv2 nv m
          obtain ⟨ρ3, c3, b3, z3, v3⟩ := slist_sound E fuel ((x, av) :: env) restE h c2.holds c2.wf hb2' hv2'
          have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) e (semv ctx s0 ρ3 av) := by
            rw [← semEnv_agree hb1 (c2.then c3).agree, ← semv_agree bav c3.agree]
            exact hve2
          exact ⟨ρ3, (c1.then c2).then c3, b3, z3, (Value.letx_iff hve3 _).mpr v3⟩
      | tail _ _ | list _ | bit _ =>
        simp only at h
        obtain ⟨⟨av, s2⟩, r2, e2, h⟩ := V.bind_ok h
        obtain ⟨ρ2, c2, hve2, bav, vav⟩ := argumentV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
        have hb2 : EnvB s2.nvars env := hb1.mono c2.mono
        have hv2 : EnvV ctx s0 ρ2 env := hv1.agree hb1 c2.agree
        have hb2' : EnvB s2.nvars ((x, av) :: env) := fun nv m => by
          cases m with | head => exact bav | tail _ m => exact hb2 nv m
        have hv2' : EnvV ctx s0 ρ2 ((x, av) :: env) := fun nv m => by
          cases m with | head => exact vav | tail _ m => exact hv2 nv m
        obtain ⟨ρ3, c3, b3, z3, v3⟩ := slist_sound E fuel ((x, av) :: env) restE h c2.holds c2.wf hb2' hv2'
        have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) e (semv ctx s0 ρ3 av) := by
          rw [← semEnv_agree hb1 (c2.then c3).agree, ← semv_agree bav c3.agree]
          exact hve2
        exact ⟨ρ3, (c1.then c2).then c3, b3, z3, (Value.letx_iff hve3 _).mpr v3⟩
    | each b x lo hi =>
      cases lo with
      | num l =>
        cases hi with
        | num hhi =>
          cases l with
          | ofNat k =>
            cases k with
            | zero =>
              change (if decide (0 ≤ hhi) then slistEach ctx env x b 0 hhi.toNat s else refuse "a list is expected") items = .ok ((rows, s'), rest) at h
              split at h
              next hge =>
                have hge' : 0 ≤ hhi := of_decide_eq_true hge
                obtain ⟨ρ', c', hlen, bd', nn', hvm⟩ := slistEach_sound E env x b 0 hhi.toNat h H wf hb hv
                have hlist : (List.range hhi.toNat).map (fun j => (ev ρ' (rows[j]?.getD (Lin.const 0))).toNat) = listOf ρ' rows := by
                  apply List.ext_getElem
                  · simp [listOf, hlen]
                  · intro j hj1 hj2
                    have hjr : j < rows.length := by simpa [hlen] using hj1
                    simp [listOf, List.getElem?_eq_getElem hjr]
                have hv_each := Value.each_bytes (defs := ctx.defs) (env := semEnv ctx s0 ρ' env) (x := x) (b := b)
                  (fun j => (ev ρ' (rows[j]?.getD (Lin.const 0))).toNat) hhi.toNat fun j hj => by
                    have hjr : j < rows.length := by omega
                    have hnnj : 0 ≤ ev ρ' (rows[j]'hjr) := nn' (rows[j]'hjr) (List.getElem_mem hjr)
                    have hcast : ((ev ρ' (rows[j]'hjr)).toNat : Int) = ev ρ' (rows[j]'hjr) := Int.toNat_of_nonneg hnnj
                    have hvj := hvm j hj
                    simp only [Nat.zero_add] at hvj
                    rw [List.getElem?_eq_getElem hjr, Option.getD_some] at hvj ⊢
                    rw [hcast]
                    exact hvj
                rw [hlist, Int.toNat_of_nonneg hge'] at hv_each
                exact ⟨ρ', c', bd', nn', hv_each⟩
              next => exact (refuse_ok h).elim
            | succ _ => simp only [slist] at h; exact (refuse_ok h).elim
          | negSucc _ => simp only [slist] at h; exact (refuse_ok h).elim
        | _ => simp only [slist] at h; exact (refuse_ok h).elim
      | _ => simp only [slist] at h; exact (refuse_ok h).elim
    | slice _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | withx _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | bin _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | list l =>
      simp only [slist] at h
      obtain ⟨⟨vs, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sem, bd⟩ := seval_sound E env l e1 H wf hb hv
      cases vs with
      | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
      | list vs =>
        simp only at h
        obtain ⟨rows', r2, e2, h⟩ := V.bind_ok h
        have := V.pure_ok h
        injection this with h1 _
        injection h1 with h1 h2
        subst h1 h2
        obtain ⟨a1, a2, a3⟩ := numbers_sound (ctx := ctx) (s0 := s0) c1.holds.facts e2 bd
        exact ⟨ρ1, c1, a3, a2, Value.list sem a1⟩
    | ifx c a b =>
      simp only [slist] at h
      obtain ⟨⟨cv, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sem, bd⟩ := seval_sound E env c e1 H wf hb hv
      have hb1 : EnvB s1.nvars env := hb.mono c1.mono
      have hv1 : EnvV ctx s0 ρ1 env := hv.agree hb c1.agree
      cases cv with
      | tail _ _ | list _ | bit _ => exact (refuse_ok h).elim
      | val v =>
        cases v with
        | lin _ | region _ | slice _ _ _ | seq _ _ _ | inRun _ | put _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
        | bool t =>
          simp only [SRes.sem, semv] at sem
          cases t with
          | true =>
            simp only [if_true] at h
            obtain ⟨ρ2, c2, b2, z2, v2⟩ := slist_sound E fuel env a h c1.holds c1.wf hb1 hv1
            rw [semEnv_agree hb1 c2.agree] at sem
            exact ⟨ρ2, c1.then c2, b2, z2, (Value.ifx sem _).mpr (by simpa using v2)⟩
          | false =>
            simp only [Bool.false_eq_true, if_false] at h
            obtain ⟨ρ2, c2, b2, z2, v2⟩ := slist_sound E fuel env b h c1.holds c1.wf hb1 hv1
            rw [semEnv_agree hb1 c2.agree] at sem
            exact ⟨ρ2, c1.then c2, b2, z2, (Value.ifx sem _).mpr (by simpa using v2)⟩
    | call f args =>
      simp only [slist] at h
      obtain ⟨⟨vs, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sem, bd, rv⟩ := seval_sound_v E env args e1 H wf hb hv
      have hb1 : EnvB s1.nvars env := hb.mono c1.mono
      cases vs with
      | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
      | list vs =>
        simp only at h
        split at h
        next => exact (refuse_ok h).elim
        next hlen =>
          split at h
          next => exact (refuse_ok h).elim
          next ho =>
            cases hd : findDef ctx.defs f with
            | none => simp only [hd] at h; exact (refuse_ok h).elim
            | some d =>
              simp only [hd] at h
              split at h
              next hp =>
                have henv : EnvB s1.nvars (d.params.zip vs) := fun nv m => bd nv.2 (mem_zip_right m)
                have hvenv : EnvV ctx s0 ρ1 (d.params.zip vs) := fun nv m => rv nv.2 (mem_zip_right m)
                obtain ⟨ρ2, c2, b2, z2, v2⟩ := slist_sound E fuel (d.params.zip vs) d.body h c1.holds c1.wf henv hvenv
                rw [semEnv_zip] at v2
                simp only [SRes.sem] at sem
                rw [semEnv_agree hb1 c2.agree] at sem
                have hvs : vs.map (semv ctx s0 ρ1) = vs.map (semv ctx s0 ρ2) :=
                  List.map_congr_left fun v m => semv_agree (bd v m) c2.agree
                rw [hvs] at sem
                exact ⟨ρ2, c1.then c2, b2, z2, (Value.call (by simpa using hlen) (by simpa using ho) hd (by simpa using hp) sem _).mpr v2⟩
              next => exact (refuse_ok h).elim

/-! ## An `ensures`, at the return -/

theorem findOutNamed_spec {name : String} : ∀ {l : List (String × Nat × Nat)} {k w n : Nat}, findOutNamed name l k = some (w, n) →
    ∃ r, k ≤ w ∧ l[w - k]? = some (name, r, n)
  | [], _, _, _, h => by simp [findOutNamed] at h
  | (x, r, n') :: more, k, w, n, h => by
    simp only [findOutNamed] at h
    split at h
    next hx =>
      injection h with h
      injection h with h1 h2
      subst h1 h2
      have : x = name := by simpa using hx
      subst this
      exact ⟨r, Nat.le_refl _, by simp⟩
    next =>
      obtain ⟨r', hk, hr⟩ := findOutNamed_spec h
      refine ⟨r', by omega, ?_⟩
      have : w - k = (w - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

theorem EnvB.zip {n : Nat} : ∀ (params : List String) (vs : List SVal), (∀ v ∈ vs, v.bounded n) → EnvB n (params.zip vs)
  | [], _, _ => fun _ m => nomatch m
  | _ :: _, [], _ => fun _ m => nomatch m
  | p :: ps, v :: vs, h => by
    intro nv m
    simp only [List.zip_cons_cons, List.mem_cons] at m
    rcases m with rfl | m
    · exact h v (List.mem_cons_self ..)
    · exact EnvB.zip ps vs (fun v' m' => h v' (List.mem_cons_of_mem _ m')) nv m

/-- The places the verifier has gone through as written, each with the list's thing: of each, the list's
thing there (the definition's text with the place under its name) has the byte memory holds there as its value. -/
theorem EnvV.zip {ctx : Ctx} {s0 : State} {ρ : Nat → Int} : ∀ (params : List String) (vs : List SVal),
    (∀ v ∈ vs, v.valid ctx s0 ρ) → EnvV ctx s0 ρ (params.zip vs)
  | [], _, _ => fun _ m => nomatch m
  | _ :: _, [], _ => fun _ m => nomatch m
  | _ :: ps, v :: vs, h => fun nv m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h v (List.mem_cons_self ..)
    · exact EnvV.zip ps vs (fun v' m' => h v' (List.mem_cons_of_mem _ m')) nv m

/-- Semantic relation: `e` in `env` resolves through `0..` forwarding definition calls to `(f', vs')`
where `f'` is an `(each b x 0 hi)` (`0 ≤ hi`) definition. -/
inductive EachResolved (defs : List Def) : List (String × Val) → SExpr → String → List Val → Prop where
  | leaf {env f args d b x hi vs} :
      (f == "len") = false → own.contains f = false →
      findDef defs f = some d → d.params.length = vs.length →
      d.body = .each b x (.num 0) (.num hi) → 0 ≤ hi →
      Values defs env args vs →
      EachResolved defs env (.call f args) f vs
  | leafLE {env f args d eb b x hi vs} :
      (f == "len") = false → own.contains f = false →
      findDef defs f = some d → d.params.length = vs.length →
      d.body = .call "le_bytes" (.cons (.num eb) (.cons (.each b x (.num 0) (.num hi)) .nil)) →
      (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) → 0 ≤ hi →
      Values defs env args vs →
      EachResolved defs env (.call f args) f vs
  | step {env f args d g innerArgs vs f' vs'} :
      (f == "len") = false → own.contains f = false →
      findDef defs f = some d → d.params.length = vs.length →
      d.body = .call g innerArgs → (g != "le_bytes") = true →
      Values defs env args vs →
      EachResolved defs (d.params.zip vs) (.call g innerArgs) f' vs' →
      EachResolved defs env (.call f args) f' vs'

theorem EachResolved.unique {defs : List Def} {env : List (String × Val)} {e : SExpr}
    {f1 f2 : String} {vs1 vs2 : List Val}
    (h1 : EachResolved defs env e f1 vs1) (h2 : EachResolved defs env e f2 vs2) :
    f1 = f2 ∧ vs1 = vs2 := by
  induction h1 with
  | leaf _ _ hd _ hbody _ hvals =>
    cases h2 with
    | leaf _ _ _ _ _ _ hvals2 => exact ⟨rfl, Values.unique hvals hvals2⟩
    | leafLE _ _ hd2 _ hbody2 _ _ _ => rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; cases hbody2
    | step _ _ hd2 _ hbody2 _ _ _ => rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; cases hbody2
  | leafLE _ _ hd _ hbody _ _ hvals =>
    cases h2 with
    | leaf _ _ hd2 _ hbody2 _ _ => rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; cases hbody2
    | leafLE _ _ _ _ _ _ _ hvals2 => exact ⟨rfl, Values.unique hvals hvals2⟩
    | step _ _ hd2 _ hbody2 hne _ _ =>
      rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; injection hbody2 with hg _; subst hg; simp at hne
  | step _ _ hd _ hbody hne hvals _ ih =>
    cases h2 with
    | leaf _ _ hd2 _ hbody2 _ _ => rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; cases hbody2
    | leafLE _ _ hd2 _ hbody2 _ _ _ =>
      rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; injection hbody2 with hg _; subst hg; simp at hne
    | step _ _ hd2 _ hbody2 _ hvals2 hnext2 =>
      rw [hd] at hd2; cases hd2
      have := Values.unique hvals hvals2; subst this
      rw [hbody] at hbody2; cases hbody2
      exact ih hnext2

theorem EachResolved.value {defs : List Def} {env : List (String × Val)} {e : SExpr}
    {f' : String} {vs' : List Val} {v : Val}
    (h : EachResolved defs env e f' vs')
    (hb : ∀ d, findDef defs f' = some d → d.params.length = vs'.length → Value defs (d.params.zip vs') d.body v) :
    Value defs env e v := by
  induction h with
  | leaf hlen hown hd hplen _ _ hvals =>
    exact (Value.call hlen hown hd (by simp [hplen]) hvals _).mpr (hb _ hd hplen)
  | leafLE hlen hown hd hplen _ _ _ hvals =>
    exact (Value.call hlen hown hd (by simp [hplen]) hvals _).mpr (hb _ hd hplen)
  | step hlen hown hd hplen hbody _ hvals _ ih =>
    have hsub := ih hb
    rw [← hbody] at hsub
    exact (Value.call hlen hown hd (by simp [hplen]) hvals _).mpr hsub

theorem resolveEachCall_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {errMsg : String} :
    ∀ (fuel : Nat) {env : List (String × SVal)} {e : SExpr} {s s' : Sym}
      {f' : String} {vs' : List SVal} {items rest : Items} {ρ : Nat → Int} {st : State},
    resolveEachCall ctx errMsg fuel env s e items = .ok ((f', vs', s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
      (∀ v ∈ vs', v.bounded s'.nvars) ∧ (∀ v ∈ vs', v.valid ctx s0 ρ') ∧
      EachResolved ctx.defs (semEnv ctx s0 ρ' env) e f' (vs'.map (semv ctx s0 ρ'))
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => (refuse_ok h).elim
  | fuel + 1, env, e, s, s', f', vs', items, rest, ρ, st, h, H, wf, hb, hv => by
    unfold resolveEachCall at h
    cases e with
    | call f args =>
      simp only at h
      split at h
      next => exact (refuse_ok h).elim
      next hfo =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hfo
        cases hd : findDef ctx.defs f with
        | none => simp only [hd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hd] at h
          obtain ⟨⟨res, s1⟩, r1, e1, h⟩ := V.bind_ok h
          obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E env args e1 H wf hb hv
          cases res with
          | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
          | list vs =>
            simp only at h
            split at h
            next => exact (refuse_ok h).elim
            next hplen =>
              have hplen : d.params.length = vs.length := by simpa using hplen
              cases hbody : d.body with
              | each b x lo hi =>
                simp only [hbody] at h
                cases lo with
                | num n0 =>
                  cases n0 with
                  | ofNat k0 =>
                    cases k0 with
                    | zero =>
                      cases hi with
                      | num nhi =>
                        by_cases hge : 0 ≤ nhi
                        · have hge' : decide (0 ≤ nhi) = true := decide_eq_true hge
                          change (if decide (0 ≤ nhi) = true then V.pure (f, vs, s1) else refuse errMsg) _ = _ at h
                          rw [if_pos hge'] at h
                          have hp := V.pure_ok h
                          injection hp with hp _
                          injection hp with hf1 hp; injection hp with hvs1 hs1
                          subst hf1 hvs1 hs1
                          exact ⟨ρ1, c1, bd1, rv1, EachResolved.leaf hfo.1 hfo.2 hd (by simp [hplen]) hbody hge sem1⟩
                        · have hge' : ¬ (decide (0 ≤ nhi) = true) := by simp [hge]
                          change (if decide (0 ≤ nhi) = true then V.pure (f, vs, s1) else refuse errMsg) _ = _ at h
                          rw [if_neg hge'] at h
                          exact (refuse_ok h).elim
                      | _ => exact (refuse_ok h).elim
                    | succ _ => exact (refuse_ok h).elim
                  | negSucc _ => exact (refuse_ok h).elim
                | _ => exact (refuse_ok h).elim
              | call g innerArgs =>
                simp only [hbody] at h
                by_cases hleb : g = "le_bytes"
                · subst hleb
                  have hbad : ∀ {ia : SExpr} {it : Items}, resolveEachCall ctx errMsg fuel (d.params.zip vs) s1 (.call "le_bytes" ia) it ≠ .ok ((f', vs', s'), rest) := by
                    intro ia it hr
                    cases fuel with
                    | zero => exact (refuse_ok hr).elim
                    | succ f0 =>
                      unfold resolveEachCall at hr
                      have ho : own.contains "le_bytes" = true := by decide
                      simp only [ho, Bool.or_true, ↓reduceIte] at hr
                      exact (refuse_ok hr).elim
                  cases innerArgs with
                  | cons a1 rest1 =>
                    cases a1 with
                    | num ebi =>
                      cases rest1 with
                      | cons a2 rest2 =>
                        cases a2 with
                        | each b x lo hi =>
                          cases lo with
                          | num n0 =>
                            cases n0 with
                            | ofNat k0 =>
                              cases k0 with
                              | zero =>
                                cases hi with
                                | num nhi =>
                                  cases rest2 with
                                  | nil =>
                                    by_cases hcond : ((ebi == 1 || ebi == 2 || ebi == 4 || ebi == 8) && decide (0 ≤ nhi)) = true
                                    · change (if ((ebi == 1 || ebi == 2 || ebi == 4 || ebi == 8) && decide (0 ≤ nhi)) = true then V.pure (f, vs, s1) else refuse errMsg) _ = _ at h
                                      rw [if_pos hcond] at h
                                      have hp := V.pure_ok h
                                      injection hp with hp _; injection hp with hf1 hp; injection hp with hvs1 hs1
                                      subst hf1 hvs1 hs1
                                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                                      have heb : ebi = 1 ∨ ebi = 2 ∨ ebi = 4 ∨ ebi = 8 := by omega
                                      exact ⟨ρ1, c1, bd1, rv1, EachResolved.leafLE hfo.1 hfo.2 hd (by simp [hplen]) hbody heb hcond.2 sem1⟩
                                    · change (if ((ebi == 1 || ebi == 2 || ebi == 4 || ebi == 8) && decide (0 ≤ nhi)) = true then V.pure (f, vs, s1) else refuse errMsg) _ = _ at h
                                      rw [if_neg hcond] at h
                                      exact (refuse_ok h).elim
                                  | _ => exact (hbad h).elim
                                | _ => exact (hbad h).elim
                              | succ _ => exact (hbad h).elim
                            | negSucc _ => exact (hbad h).elim
                          | _ => exact (hbad h).elim
                        | _ => exact (hbad h).elim
                      | _ => exact (hbad h).elim
                    | _ => exact (hbad h).elim
                  | _ => exact (hbad h).elim
                · have hne : (g != "le_bytes") = true := by simp [hleb]
                  have hstep : resolveEachCall ctx errMsg fuel (d.params.zip vs) s1 (.call g innerArgs) r1 = .ok ((f', vs', s'), rest) := by
                    simpa [hleb] using h
                  have hzb := EnvB.zip d.params vs bd1
                  have hzv := EnvV.zip d.params vs rv1
                  obtain ⟨ρ2, c2, bd2, rv2, hres2⟩ :=
                    resolveEachCall_sound E fuel hstep c1.holds c1.wf hzb hzv
                  have c12 := c1.then c2
                  have same12 : vs.map (semv ctx s0 ρ1) = vs.map (semv ctx s0 ρ2) :=
                    List.map_congr_left fun v hv => semv_agree (bd1 v hv) c2.agree
                  rw [semEnv_zip] at hres2
                  rw [← same12] at hres2
                  have sem1' : Values ctx.defs (semEnv ctx s0 ρ2 env) args (vs.map (semv ctx s0 ρ1)) := by
                    rw [← semEnv_agree hb c12.agree, semEnv_agree hb c1.agree]; exact sem1
                  exact ⟨ρ2, c12, bd2, rv2, EachResolved.step hfo.1 hfo.2 hd (by simp [hplen]) hbody hne sem1' hres2⟩
              | _ => simp only [hbody] at h; exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim

theorem evalEnsureBounds_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    (env : List (String × SVal)) {s s' : Sym} {e : Ensure} {hi : Int} {lo : Row} {items rest : Items}
    {ρ : Nat → Int} {st : State}
    (h : evalEnsureBounds ctx env s e hi items = .ok ((lo, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars lo ∧ ev ρ' lo = 0 ∧
      Value ctx.defs (semEnv ctx s0 ρ' env) e.lo (.int 0) ∧
      Value ctx.defs (semEnv ctx s0 ρ' env) e.hi (.int hi) := by
  unfold evalEnsureBounds at h
  obtain ⟨⟨rlo, s2⟩, _, e2, h⟩ := V.bind_ok h
  obtain ⟨⟨lo0, s3⟩, _, e3, h⟩ := V.bind_ok h
  obtain ⟨⟨rhi, s4⟩, _, e4, h⟩ := V.bind_ok h
  obtain ⟨⟨top, s5⟩, _, e5, h⟩ := V.bind_ok h
  obtain ⟨_, _, g1, h⟩ := V.bind_ok h
  obtain ⟨_, _, g2, h⟩ := V.bind_ok h
  obtain ⟨_, _, g3, h⟩ := V.bind_ok h
  obtain ⟨_, _, g4, h⟩ := V.bind_ok h
  have hp := V.pure_ok h; injection hp with hp _; injection hp with hlo hs5; subst hlo hs5
  obtain ⟨ρ2, c2, sem2, bd2, rv2⟩ := seval_sound_v E env e.lo e2 H wf hb hv
  obtain ⟨ρ3, c3, vlo, blo⟩ := numberV_sound (opener_sound E DEEP) c2.holds c2.wf e3 sem2 bd2 rv2
  have hb3 : EnvB s3.nvars env := hb.mono (Nat.le_trans c2.mono c3.mono)
  have hv3 : EnvV ctx s0 ρ3 env := hv.agree hb (c2.then c3).agree
  obtain ⟨ρ4, c4, sem4, bd4, rv4⟩ := seval_sound_v E env e.hi e4 c3.holds c3.wf hb3 hv3
  obtain ⟨ρ5, c5, vhi, bhi⟩ := numberV_sound (opener_sound E DEEP) c4.holds c4.wf e5 sem4 bd4 rv4
  have c25 := c2.then (c3.then (c4.then c5))
  have ag35 : Agree s3.nvars ρ3 ρ5 := Agree.trans c4.mono c4.agree c5.agree
  have ag25 : Agree s2.nvars ρ2 ρ5 := Agree.trans c3.mono c3.agree ag35
  have h1 := entail_sound g1 ρ5 c5.holds.facts
  have h2 := entail_sound g2 ρ5 c5.holds.facts
  have h3 := entail_sound g3 ρ5 c5.holds.facts
  have h4 := entail_sound g4 ρ5 c5.holds.facts
  simp only [ev_sub, ev_const, ev_scale] at h2 h3 h4
  have elo : ev ρ5 lo = 0 := by omega
  have etop : ev ρ5 top = hi := by omega
  have blo5 : bounded s'.nvars lo := bounded_mono (Nat.le_trans c4.mono c5.mono) blo
  rw [ev_agree blo ag35, elo] at vlo
  rw [etop] at vhi
  rw [semEnv_agree (hb.mono c2.mono) ag25] at vlo
  rw [semEnv_agree (hb3.mono c4.mono) c5.agree] at vhi
  exact ⟨ρ5, c25, blo5, elo, vlo, vhi⟩

theorem bumpFresh {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (x : Int) (fs : List Row) (sp : List SFact)
    (hfb : ∀ r ∈ fs, bounded (s.nvars + 1) r) (hsb : ∀ f ∈ sp, f.bounded (s.nvars + 1))
    (hfh : ∀ r ∈ fs, r.holds (fun k => if k = s.nvars then x else ρ k))
    (hsh : ∀ f ∈ sp, f.holds ctx s0 (fun k => if k = s.nvars then x else ρ k)) :
    let ρ' := fun k => if k = s.nvars then x else ρ k
    let s' : Sym := { s with nvars := s.nvars + 1, facts := fs ++ s.facts, spec := sp ++ s.spec }
    Agree s.nvars ρ ρ' ∧ Holds ctx s0 ρ' s' st ∧ WF ctx s' := by
  intro ρ' s'
  have ag : Agree s.nvars ρ ρ' := fun k hk => by simp [ρ', Nat.ne_of_lt hk]
  have H' := H.agree wf ag
  have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
  refine ⟨ag, { H' with facts := fun r hr => ?_, spec := fun f hf => ?_ }, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hfh r hr
    · exact H'.facts r hr
  · rcases List.mem_append.mp hf with hf | hf
    · exact hsh f hf
    · exact H'.spec f hf
  · exact {
      regs := Nat.le_trans wf.regs le
      reg := fun r hr => bounded_mono le (wf.reg r hr)
      zf := Flag.bounded_mono le wf.zf
      cf := Flag.bounded_mono le wf.cf
      facts := fun r hr => (List.mem_append.mp hr).elim (hfb r) fun h => bounded_mono le (wf.facts r h)
      bytes := fun k o v m => ⟨Nat.lt_of_lt_of_le (wf.bytes k o v m).1 le, bounded_mono le (wf.bytes k o v m).2⟩
      spec := fun f hf => (List.mem_append.mp hf).elim (hsb f) fun h => SFact.bounded_mono le (wf.spec f h)
      words := wf.words.mono rfl rfl le
      known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m)
      pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _)
      mutBytes := fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩ }

private theorem checkRangeArgsNonneg_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) :
    ∀ {args : List SVal} {it rest : Items}, checkRangeArgsNonneg s args it = .ok ((), rest) →
      ∀ a ∈ args, match a with | .lin r => 0 ≤ ev ρ r | _ => True
  | [], _, _, _, _, hm => nomatch hm
  | a :: restArgs, it, rest, h, x, hx => by
    unfold checkRangeArgsNonneg at h
    cases a with
    | lin r =>
      simp only at h
      split at h
      next hnw =>
        obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact holds_iff.mp (entail_sound h1 ρ H.facts)
        · exact checkRangeArgsNonneg_sound H h2 x hx
      next hw32 =>
        rcases List.mem_cons.mp hx with rfl | hx
        · have h32 : isWord32 s r = true := by revert hw32; cases isWord32 s r <;> simp
          exact (isWord32_sound H h32).1
        · exact checkRangeArgsNonneg_sound H h x hx
    | region _ | slice _ _ _ | bool _ | seq _ _ _ _ | inRun _ | put _ _ _ | mutCall _ _ _ =>
      simp only at h
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact checkRangeArgsNonneg_sound H h x hx

/-! ### What is owed of a list made thing by thing, and why that is enough -/

/-- What is so of a list that an array is said to hold: the definition is taken apart, and what it is used with are values. -/
structure Listed.Ok (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (nvars : Nat) (m : Listed) : Prop where
  made : eachOfStrided ctx m.f m.args.length = some (m.params, m.x, m.b, m.hi, m.eb)
  bounded : ∀ v ∈ m.args, v.bounded nvars
  valid : ∀ v ∈ m.args, v.valid ctx s0 ρ

/-- Element `j` of the list stands at its place. -/
def Listed.right (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (st : State) (m : Listed) (j : Nat) : Prop :=
  ∃ v : Nat, ElemAt ctx s0 ρ m.params m.x m.b m.args j v ∧ load st.mem (m.a.addr ctx s0 (m.o + (m.eb * j : Nat))) m.eb = v

/-- What a thing owed speaks of is there. -/
def Owed.wf (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (nvars : Nat) (m : Listed) : Owed → Prop
  | .part lo hi => Ode.bounded nvars lo ∧ Ode.bounded nvars hi ∧ ev ρ hi ≤ m.o + (m.hi * m.eb : Nat)
  | .element j => Ode.bounded nvars j
  | .alike _ args j => Ode.bounded nvars j ∧ ∀ v ∈ args, v.bounded nvars ∧ v.valid ctx s0 ρ ∧ (semv ctx s0 ρ v).nonneg
  | .fact none goal => goal.bounded nvars ∧ goal.valid ctx s0 ρ
  | .fact (some _) _ => True

/-- What is owed, as a statement. -/
def Owed.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (st : State) (m : Listed) : Owed → Prop
  | .part lo hi => ∀ j : Nat, ev ρ lo ≤ m.o + (m.eb * j : Nat) → m.o + ((m.eb * j : Nat) : Int) < ev ρ hi → m.right ctx s0 ρ st j
  | .element j => ∀ k : Nat, ev ρ j = k → m.right ctx s0 ρ st k
  | .alike f args j => ∀ params x b n eb, eachOfStrided ctx f args.length = some (params, x, b, n, eb) → ∀ k v : Nat, ev ρ j = k → v < 256 ^ m.eb →
      ElemAt ctx s0 ρ params x b args k v → ElemAt ctx s0 ρ m.params m.x m.b m.args k v
  | .fact none goal => goal.holds ctx s0 ρ
  | .fact (some s) goal => ∀ ρ', Holds ctx s0 ρ' s st → WF ctx s → goal.bounded s.nvars → goal.valid ctx s0 ρ' → goal.holds ctx s0 ρ'

theorem Listed.Ok.agree {ρ ρ' : Nat → Int} {n n' : Nat} {ctx : Ctx} {s0 : State} {m : Listed} (a : Agree n ρ ρ') (le : n ≤ n')
    (h : m.Ok ctx s0 ρ n) : m.Ok ctx s0 ρ' n' :=
  ⟨h.made, fun v hv => SVal.bounded_mono le (h.bounded v hv), fun v hv => (SVal.valid_agree (h.bounded v hv) a).mp (h.valid v hv)⟩

theorem Listed.right_agree {ρ ρ' : Nat → Int} {n : Nat} {ctx : Ctx} {s0 st : State} {m : Listed} (hb : ∀ v ∈ m.args, v.bounded n) (a : Agree n ρ ρ') {j : Nat} :
    m.right ctx s0 ρ st j ↔ m.right ctx s0 ρ' st j := by
  unfold Listed.right; simp only [ElemAt.agree (ctx := ctx) (s0 := s0) hb a]

theorem Owed.wf_agree {ρ ρ' : Nat → Int} {n n' : Nat} {ctx : Ctx} {s0 : State} {m : Listed} {o : Owed} (a : Agree n ρ ρ') (le : n ≤ n')
    (h : o.wf ctx s0 ρ n m) : o.wf ctx s0 ρ' n' m := by
  cases o with
  | part lo hi => exact ⟨bounded_mono le h.1, bounded_mono le h.2.1, by rw [← ev_agree h.2.1 a]; exact h.2.2⟩
  | element j => exact bounded_mono le h
  | alike f args j => exact ⟨bounded_mono le h.1, fun v hv => ⟨SVal.bounded_mono le (h.2 v hv).1, (SVal.valid_agree (h.2 v hv).1 a).mp (h.2 v hv).2.1,
      by rw [← semv_agree (h.2 v hv).1 a]; exact (h.2 v hv).2.2⟩⟩
  | fact within goal =>
    cases within with
    | none => exact ⟨SFact.bounded_mono le h.1, SFact.valid_agree h.1 a h.2⟩
    | some _ => trivial

theorem Owed.holds_agree {ρ ρ' : Nat → Int} {n : Nat} {ctx : Ctx} {s0 st : State} {m : Listed} (hb : ∀ v ∈ m.args, v.bounded n) {o : Owed} (a : Agree n ρ ρ')
    (w : o.wf ctx s0 ρ n m) (h : o.holds ctx s0 ρ st m) : o.holds ctx s0 ρ' st m := by
  cases o with
  | part lo hi => exact fun j h1 h2 => (Listed.right_agree hb a).mp (h j (by rw [ev_agree w.1 a]; exact h1) (by rw [ev_agree w.2.1 a]; exact h2))
  | element j => exact fun k hk => (Listed.right_agree hb a).mp (h k (by rw [ev_agree w a]; exact hk))
  | alike f args j => exact fun params x b n eb he k v hk small e => (ElemAt.agree hb a).mp (h params x b n eb he k v (by rw [ev_agree w.1 a]; exact hk) small ((ElemAt.agree (fun v hv => (w.2 v hv).1) a).mpr e))
  | fact within goal =>
    cases within with
    | none => exact SFact.holds_agree w.1 a h
    | some _ => exact h

theorem Agree.symm {n : Nat} {ρ ρ' : Nat → Int} (a : Agree n ρ ρ') : Agree n ρ' ρ := fun k hk => (a k hk).symm

theorem Owed.wf_back {ρ ρ' : Nat → Int} {n : Nat} {ctx : Ctx} {s0 st : State} {m : Listed} (hb : ∀ v ∈ m.args, v.bounded n) {o : Owed} (a : Agree n ρ ρ')
    (w : o.wf ctx s0 ρ n m) (h : o.holds ctx s0 ρ' st m) : o.holds ctx s0 ρ st m :=
  Owed.holds_agree hb (Agree.symm a) (Owed.wf_agree a (Nat.le_refl _) w) h

/-- All that is owed by a comparison of two elements are facts, each in a state of its own. -/
theorem symEnsureRangePoint_facts {ctx : Ctx} {paramsR paramsE : List String} {xR xE : String} {bR bE : SExpr} {args vs : List SVal} {eb : Nat} {idx : Row} {s : Sym}
    {owed : List Owed} {items rest : Items} (h : symEnsureRangePoint ctx paramsR xR bR args paramsE xE bE vs eb idx s items = .ok (owed, rest)) :
    ∀ o ∈ owed, ∃ s' g, o = .fact (some s') g := by
  unfold symEnsureRangePoint at h
  obtain ⟨⟨resR, s3⟩, _, _, h⟩ := V.bind_ok h
  obtain ⟨⟨resE, s5⟩, _, _, h⟩ := V.bind_ok h
  dsimp only at h
  vsplit at h
  · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h1 _; subst h1; exact fun _ m => nomatch m
  · have := V.pure_ok h; injection this with h1 _; subst h1; exact fun o m => ⟨_, _, List.mem_singleton.mp m⟩
  · have := V.pure_ok h; injection this with h1 _; subst h1; exact fun o m => ⟨_, _, List.mem_singleton.mp m⟩
  · have := V.pure_ok h; injection this with h1 _; subst h1; exact fun o m => ⟨_, _, List.mem_singleton.mp m⟩
  · exact (refuse_ok h).elim

/-- An element of one list has the value `v`, and what the comparison leaves to be shown is so: then the element of the other list has it too. -/
theorem symEnsureRangePoint_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {paramsR paramsE : List String} {xR xE : String} {bR bE : SExpr}
    {args vs : List SVal} {eb : Nat} {idx : Row} {s : Sym} {owed : List Owed} {items rest : Items} {ρ : Nat → Int} {st : State} {j v : Nat}
    (h : symEnsureRangePoint ctx paramsR xR bR args paramsE xE bE vs eb idx s items = .ok (owed, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : bounded s.nvars idx) (hj : ev ρ idx = j) (hbR : ∀ a ∈ args, a.bounded s.nvars) (hvR : ∀ a ∈ args, a.valid ctx s0 ρ) (hnR : ∀ a ∈ args, (semv ctx s0 ρ a).nonneg)
    (hbE : ∀ a ∈ vs, a.bounded s.nvars) (hvE : ∀ a ∈ vs, a.valid ctx s0 ρ) (small : v < 256 ^ eb) (elem : ElemAt ctx s0 ρ paramsR xR bR args j v)
    {ρ0 : Nat → Int} {m : Listed} (all : ∀ o ∈ owed, o.holds ctx s0 ρ0 st m) : ElemAt ctx s0 ρ paramsE xE bE vs j v := by
  unfold symEnsureRangePoint at h
  obtain ⟨⟨resR, s3⟩, _, erR, h⟩ := V.bind_ok h
  obtain ⟨⟨resE, s5⟩, _, erE, h⟩ := V.bind_ok h
  have env : ∀ {params : List String} {x : String} {l : List SVal} {ρ' : Nat → Int} {n : Nat}, Agree s.nvars ρ ρ' → s.nvars ≤ n → (∀ a ∈ l, a.bounded s.nvars) → (∀ a ∈ l, a.valid ctx s0 ρ) →
      EnvB n ((x, .lin idx) :: params.zip l) ∧ EnvV ctx s0 ρ' ((x, .lin idx) :: params.zip l) ∧
      semEnv ctx s0 ρ' ((x, .lin idx) :: params.zip l) = (x, .int j) :: params.zip (l.map (semv ctx s0 ρ)) := fun {params x l ρ' n} a le h1 h2 => by
    refine ⟨fun kv hkv => ?_, fun kv hkv => ?_, ?_⟩
    · rcases List.mem_cons.mp hkv with rfl | hkv
      · exact bounded_mono le hb
      · exact SVal.bounded_mono le (h1 kv.2 (mem_zip_right hkv))
    · rcases List.mem_cons.mp hkv with rfl | hkv
      · trivial
      · exact (SVal.valid_agree (h1 kv.2 (mem_zip_right hkv)) a).mp (h2 kv.2 (mem_zip_right hkv))
    · simp only [semEnv, List.map, semv]
      rw [← ev_agree hb a, hj, ← semEnv, semEnv_zip]
      congr 2
      exact List.map_congr_left fun a' ha => (semv_agree (h1 a' ha) a).symm
  obtain ⟨b1, v1, e1⟩ := env (params := paramsR) (x := xR) (Agree.refl _ _) (Nat.le_refl _) hbR hvR
  have nn : EnvNonneg (semEnv ctx s0 ρ ((xR, .lin idx) :: paramsR.zip args)) := by
    rw [e1]
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · simp [Val.nonneg]
    · obtain ⟨a, ha, heq⟩ := List.mem_map.mp (mem_zip_right hkv)
      rw [← heq]; exact hnR a ha
  obtain ⟨ρ4, c4, semR, bdR, rvR⟩ := sevalAssume_sound_v E _ bR erR H wf b1 v1 nn ⟨.int v, by rw [e1]; exact elem, trivial⟩
  rw [(env (params := paramsR) (x := xR) c4.agree c4.mono hbR hvR).2.2] at semR
  obtain ⟨b2, v2, _⟩ := env (params := paramsE) (x := xE) c4.agree c4.mono hbE hvE
  obtain ⟨ρ6, c6, semE, bdE, rvE⟩ := seval_sound_v E _ bE erE c4.holds c4.wf b2 v2
  have c46 := c4.then c6
  rw [(env (params := paramsE) (x := xE) c46.agree c46.mono hbE hvE).2.2] at semE
  dsimp only at h
  cases resR with
  | val sv =>
    cases sv with
    | lin a =>
      cases resE with
      | val sv' =>
        cases sv' with
        | lin b =>
          dsimp only at h
          obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, _⟩ := V.bind_ok h
          have p1 := entail_sound g1 ρ6 c6.holds.facts; have p2 := entail_sound g2 ρ6 c6.holds.facts
          rw [ev_sub] at p1 p2
          have ea : ev ρ4 a = v := by have := Value.unique semR elem; injection this
          rw [ev_agree bdR c6.agree] at ea
          simp only [SRes.sem, semv] at semE
          rw [show ev ρ6 b = v by omega] at semE; exact semE
        | _ => exact (refuse_ok h).elim
      | tail c hi =>
        dsimp only at h
        have := V.pure_ok h; injection this with h1 _; subst h1
        have g := all _ (List.mem_singleton.mpr rfl) ρ6 c6.holds c6.wf ⟨bdE, bounded_mono c6.mono bdR⟩ rvE
        have ea : ev ρ6 a = v := by have := Value.unique semR elem; injection this with this; rw [← ev_agree bdR c6.agree]; exact this
        have g2 := g.2; rw [ea] at g2
        exact (semE.1 _).mpr g2
      | _ => exact (refuse_ok h).elim
    | _ => cases resE <;> exact (refuse_ok h).elim
  | tail c hi =>
    cases resE with
    | val sv' =>
      cases sv' with
      | lin a =>
        dsimp only at h
        have := V.pure_ok h; injection this with h1 _; subst h1
        have g := all _ (List.mem_singleton.mpr rfl) ρ6 c6.holds c6.wf ⟨SCall.bounded_mono c6.mono bdR, bdE⟩ ((SCall.valid_agree bdR c6.agree).mp rvR)
        have ea : ev ρ6 a = v := by
          have := CallValue.unique g.2 ((CallValue_agree bdR c6.agree _).mp ((semR.1 _).mp elem)); injection this
        simp only [SRes.sem, semv, ea] at semE; exact semE
      | _ => exact (refuse_ok h).elim
    | tail d hi' =>
      dsimp only at h
      have := V.pure_ok h; injection this with h1 _; subst h1
      have new : ev (fun k => if k = s5.nvars then (v : Int) else ρ6 k) (Lin.var s5.nvars) = v := by rw [ev_var]; simp
      have bv : bounded (s5.nvars + 1) (Lin.var s5.nvars) := bounded_var (Nat.lt_succ_self _)
      have bc := SCall.bounded_mono c6.mono bdR
      have ag' : Agree s5.nvars ρ6 (fun k => if k = s5.nvars then (v : Int) else ρ6 k) := fun k hk => by simp [Nat.ne_of_lt hk]
      have vc := (SCall.valid_agree bc ag').mp ((SCall.valid_agree bdR c6.agree).mp rvR)
      have cv := (CallValue_agree bc ag' _).mp ((CallValue_agree bdR c6.agree _).mp ((semR.1 _).mp elem))
      obtain ⟨ag, H7, wf7⟩ := bumpFresh c6.holds c6.wf (v : Int)
        [Lin.var s5.nvars, Lin.sub (Lin.const (((256 ^ eb : Nat) : Int) - 1)) (Lin.var s5.nvars)] [.value c (Lin.var s5.nvars), .definedNat c (some (256 ^ eb))]
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact bv
          · rw [List.mem_singleton.mp hm]; exact bounded_sub (bounded_const _ _) bv)
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨SCall.bounded_mono (Nat.le_succ _) bc, bv⟩
          · rw [List.mem_singleton.mp hm]; exact SCall.bounded_mono (Nat.le_succ _) bc)
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · rw [holds_iff, new]; exact Int.natCast_nonneg _
          · rw [List.mem_singleton.mp hm, holds_iff, ev_sub, ev_const, new]; omega)
        (fun _ hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨vc, by rw [new]; exact cv⟩
          · rw [List.mem_singleton.mp hm]; exact ⟨vc, v, fun b hb => by injection hb with hb; subst hb; exact small, cv⟩)
      have g := all _ (List.mem_singleton.mpr rfl) _ H7 wf7 ⟨SCall.bounded_mono (Nat.le_succ _) bdE, bv⟩ ((SCall.valid_agree bdE ag).mp rvE)
      have g2 := g.2; rw [new] at g2
      exact (semE.1 _).mpr ((CallValue_agree bdE ag _).mpr g2)
    | _ => exact (refuse_ok h).elim
  | _ => cases resE <;> exact (refuse_ok h).elim

/-- What a definition is used with is no less than zero where the numbers among it are. -/
theorem semv_nonneg {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {a : SVal} (hv : a.valid ctx s0 ρ) (h : ∀ r, a = .lin r → 0 ≤ ev ρ r) :
    (semv ctx s0 ρ a).nonneg := by
  cases a with
  | lin r => exact h r rfl
  | region _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
  | slice _ _ _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
  | bool _ => trivial
  | seq _ _ _ _ => exact Val.nonneg_bytes _
  | inRun _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
  | mutCall _ _ _ => simp only [semv]; exact Val.nonneg_bytes _
  | put base pv vv =>
    cases hml : mutValLen ctx base with
    | none => simp [SVal.valid, hml] at hv
    | some n =>
      obtain ⟨bs, _, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.put base pv vv) = some n from hml) hv
      rw [hsem]; exact Val.nonneg_bytes bs

/-- What `f` gives of each of a list. -/
theorem mapV_ok {α β : Type} {f : α → V β} : ∀ {l : List α} {items rest : Items} {bs : List β}, mapV f l items = .ok (bs, rest) →
    ∀ a ∈ l, ∃ b ∈ bs, ∃ i r, f a i = .ok (b, r)
  | [], _, _, _, _, _, m => nomatch m
  | a :: l, items, rest, bs, h, x, m => by
    simp only [mapV] at h
    obtain ⟨b, _, h1, h⟩ := V.bind_ok h
    obtain ⟨bs', _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h3 _; subst h3
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, List.mem_cons_self .., _, _, h1⟩
    · obtain ⟨b', mb, g⟩ := mapV_ok h2 x m
      exact ⟨b', List.mem_cons_of_mem _ mb, g⟩

theorem mapV_from {α β : Type} {f : α → V β} : ∀ {l : List α} {items rest : Items} {bs : List β}, mapV f l items = .ok (bs, rest) →
    ∀ b ∈ bs, ∃ a ∈ l, ∃ i r, f a i = .ok (b, r)
  | [], _, _, _, h, b, m => by simp only [mapV] at h; have := V.pure_ok h; injection this with h1 _; subst h1; cases m
  | a :: l, items, rest, bs, h, x, m => by
    simp only [mapV] at h
    obtain ⟨b, _, h1, h⟩ := V.bind_ok h
    obtain ⟨bs', _, h2, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h3 _; subst h3
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a, List.mem_cons_self .., _, _, h1⟩
    · obtain ⟨a', ma, g⟩ := mapV_from h2 x m
      exact ⟨a', List.mem_cons_of_mem _ ma, g⟩

/-- The bytes of an element of which each is the element's own: together they are the element. -/
theorem Listed.right_of {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {st : State} {m : Listed} {j v : Nat} (pos : 0 < m.eb) (small : v < 256 ^ m.eb)
    (elem : ElemAt ctx s0 ρ m.params m.x m.b m.args j v) (ins : m.a.inside ctx s0 (m.o + (m.eb * j : Nat)))
    (bytes : ∀ r : Nat, r < m.eb → (st.mem (m.a.addr ctx s0 (m.o + (m.eb * j : Nat) + r))).val = v / 256 ^ r % 256) : m.right ctx s0 ρ st j := by
  refine ⟨v, elem, ?_⟩
  rw [load_bytes st.mem m.eb _ v fun k hk => ?_, Nat.mod_eq_of_lt small]
  rw [← E.addr_add ins]; exact bytes k hk

theorem inElements_spec {facts : List Row} {mem : List Piece} {b n : Nat} {o : Row} (ρ : Nat → Int) (F : ∀ f ∈ facts, f.holds ρ) (bo : bounded n o)
    (bm : ∀ p ∈ mem, bounded n p.lo ∧ bounded n p.hi) : ev ρ (inElements facts mem b o) = ev ρ o ∧ bounded n (inElements facts mem b o) := by
  unfold inElements
  dsimp only
  split
  · exact ⟨rfl, bo⟩
  · cases h : (mem.flatMap fun p => [p.lo, p.hi]).find? _ with
    | none => exact ⟨rfl, bo⟩
    | some e =>
      have same := List.find?_some h
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      have z := constOf_sound same.2 ρ F
      rw [ev_sub] at z
      obtain ⟨p, mp, me⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
      refine ⟨show ev ρ e = ev ρ o by omega, show bounded n e from ?_⟩
      rcases List.mem_cons.mp me with rfl | me
      · exact (bm p mp).1
      · rw [List.mem_singleton.mp me]; exact (bm p mp).2

/-- One stretch: what is left owed speaks of what is there, and where it is so, the elements that begin in the stretch stand at their places. -/
theorem Listed.stretch_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Listed} {s : Sym} {t : Stretch} {owed : List Owed}
    {items rest : Items} {ρ : Nat → Int} {st : State} (h : m.stretch ctx s t items = .ok (owed, rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ok : m.Ok ctx s0 ρ s.nvars)
    (blo : bounded s.nvars t.lo) (bhi : bounded s.nvars t.hi) (fit : ev ρ t.hi ≤ m.o + (m.hi * m.eb : Nat)) (from_ : ∀ q, t.piece = some q → q ∈ s.mem ∧ q.area = m.a)
    (new : ∀ q, t.piece = some q → ∀ x, ev ρ t.lo ≤ x → x < ev ρ t.hi → newest ρ m.a x s.mem = some q) :
    (∀ o ∈ owed, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ owed, o.holds ctx s0 ρ st m) →
      ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.eb * j : Nat) → m.o + ((m.eb * j : Nat) : Int) < ev ρ t.hi → m.right ctx s0 ρ st j) := by
  have pos := eachOfStrided_pos ok.made
  have ipos : (0 : Int) < (m.eb : Int) := by omega
  have bq := fun {x : Row} (hx : bounded s.nvars x) => show bounded s.nvars (Lin.splitMod x (m.eb : Int)).1 from Nat.le_trans (strip_length _) (by rw [List.length_map]; exact hx)
  have ends : ∀ q ∈ ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }), bounded s.nvars q.lo ∧ bounded s.nvars q.hi := fun q mq => by
    obtain ⟨q', mq', rfl⟩ := List.mem_map.mp mq
    have g := wf.pieces q' (List.mem_filter.mp mq').1
    exact ⟨bounded_sub g.lo (bounded_const _ _), bounded_add (bounded_sub g.lo (bounded_const _ _)) g.len⟩
  obtain ⟨elo, blo'⟩ := inElements_spec (b := m.eb) ρ H.facts (bounded_sub blo (bounded_const _ m.o)) ends
  obtain ⟨ehi, bhi'⟩ := inElements_spec (b := m.eb) ρ H.facts (bounded_sub bhi (bounded_const _ m.o)) ends
  have slo := ev_splitMod ρ (inElements s.facts ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }) m.eb (Lin.sub t.lo (Lin.const m.o))) (m.eb : Int)
  have shi := ev_splitMod ρ (inElements s.facts ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }) m.eb (Lin.sub t.hi (Lin.const m.o))) (m.eb : Int)
  rw [elo, ev_sub, ev_const] at slo
  rw [ehi, ev_sub, ev_const] at shi
  have blq := bq blo'
  have bz := bq bhi'
  have cr := fun {k : Int} (h : Lin.isConst (Lin.splitMod (inElements s.facts ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }) m.eb (Lin.sub t.lo (Lin.const m.o))) (m.eb : Int)).2 = some k) => And.intro (splitMod_const ipos h) (ev_isConst (ρ := ρ) h)
  have co := fun {k : Int} (h : Lin.isConst (Lin.splitMod (inElements s.facts ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }) m.eb (Lin.sub t.hi (Lin.const m.o))) (m.eb : Int)).2 = some k) => And.intro (splitMod_const ipos h) (ev_isConst (ρ := ρ) h)
  unfold Listed.stretch at h
  dsimp only at h
  generalize Lin.splitMod (inElements s.facts ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }) m.eb (Lin.sub t.lo (Lin.const m.o))) (m.eb : Int) = dl at h slo blq cr
  generalize Lin.splitMod (inElements s.facts ((s.mem.filter (·.area == m.a)).map fun p => { p with lo := Lin.sub p.lo (Lin.const m.o) }) m.eb (Lin.sub t.hi (Lin.const m.o))) (m.eb : Int) = dh at h shi bz co
  obtain ⟨q, r⟩ := dl
  obtain ⟨z, over⟩ := dh
  dsimp only at h slo shi blq bz cr co
  cases hp : t.piece with
  | none =>
    rw [hp] at h; dsimp only at h
    split at h
    · exact (refuse_ok h).elim
    obtain ⟨_, _, g, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h1 _; subst h1
    have e := (tightenRow_holds_iff _ ρ).mp (entail_sound g ρ H.facts)
    rw [holds_iff, ev_sub] at e
    exact ⟨fun _ m => (nomatch m), fun _ j h1 h2 => by omega⟩
  | some pc =>
    have from_ := from_ pc hp; have new := new pc hp
    rw [hp] at h
    cases hr : Lin.isConst r with
    | none => rw [hr] at h; dsimp only at h; exact (refuse_ok h).elim
    | some rk =>
    cases ho : Lin.isConst over with
    | none => rw [hr, ho] at h; dsimp only at h; exact (refuse_ok h).elim
    | some ok' =>
    rw [hr, ho] at h; dsimp only at h
    obtain ⟨⟨r1, r2⟩, r3⟩ := cr hr; obtain ⟨⟨o1, o2⟩, o3⟩ := co ho
    rw [r3] at slo; rw [o3] at shi
    replace slo : ev ρ t.lo = m.o + (m.eb * ev ρ q + rk) := by omega
    replace shi : ev ρ t.hi = m.o + (m.eb * ev ρ z + ok') := by omega
    -- the first element that begins in the stretch
    have bf : bounded s.nvars (if rk = 0 then q else Lin.add q (Lin.const 1)) := by split; · exact blq
                                                                                    · exact bounded_add blq (bounded_const _ _)
    have ef : ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.eb * j : Nat) → ev ρ (if rk = 0 then q else Lin.add q (Lin.const 1)) ≤ j := fun j hj => by
      rw [slo, Int.natCast_mul] at hj
      split
      · next h0 => subst h0; exact Int.le_of_mul_le_mul_left (by omega) ipos
      · next h0 =>
        rw [ev_add, ev_const]
        have : ev ρ q < j := Int.lt_of_mul_lt_mul_left (a := (m.eb : Int)) (by omega) (by omega)
        omega
    generalize (if rk = 0 then q else Lin.add q (Lin.const 1)) = first at h bf ef
    have ez : ∀ j : Nat, m.o + ((m.eb * j : Nat) : Int) < ev ρ t.hi → (j : Int) < ev ρ z ∨ ((j : Int) = ev ρ z ∧ ok' ≠ 0) := fun j hj => by
      rw [shi, Int.natCast_mul] at hj
      by_cases g : (j : Int) < ev ρ z
      · exact Or.inl g
      · right
        have : (j : Int) < ev ρ z + 1 := Int.lt_of_mul_lt_mul_left (a := (m.eb : Int)) (by rw [Int.mul_add]; omega) (by omega)
        have e : (j : Int) = ev ρ z := by omega
        exact ⟨e, by rintro rfl; rw [e] at hj; omega⟩
    -- the one that reaches beyond is shown by itself
    have last : ∀ {l : List Owed}, l = (if (decide (ok' = 0) || (constOf s.facts (Lin.sub z first)).any fun x => decide (x < 0)) = true then [] else [Owed.element z]) →
        (∀ o ∈ l, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ l, o.holds ctx s0 ρ st m) → ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.eb * j : Nat) → (j : Int) = ev ρ z → ok' ≠ 0 → m.right ctx s0 ρ st j) := by
      rintro l rfl
      split
      · next hc =>
        refine ⟨fun _ m => (nomatch m), fun _ j h1 h2 h3 => ?_⟩
        rcases Bool.or_eq_true .. ▸ hc with hc | hc
        · exact absurd (of_decide_eq_true hc) h3
        · cases hco : constOf s.facts (Lin.sub z first) with
          | none => rw [hco] at hc; cases hc
          | some d =>
            rw [hco] at hc
            have := constOf_sound hco ρ H.facts; rw [ev_sub] at this
            have := of_decide_eq_true hc; have := ef j h1; omega
      · refine ⟨fun o hm => by rw [List.mem_singleton.mp hm]; exact bz, fun all j _ h2 _ => ?_⟩
        exact all _ (List.mem_singleton.mpr rfl) j (by omega)
    generalize hl : (if (decide (ok' = 0) || (constOf s.facts (Lin.sub z first)).any fun x => decide (x < 0)) = true then [] else [Owed.element z]) = l at h
    obtain ⟨lw, lh⟩ := last hl.symm
    -- so it is enough to show those that end in the stretch too
    have rest_ : ∀ {l' : List Owed}, (∀ o ∈ l', o.wf ctx s0 ρ s.nvars m) → ((∀ o ∈ l', o.holds ctx s0 ρ st m) → ∀ j : Nat, ev ρ first ≤ j → (j : Int) < ev ρ z →
          j < m.hi → (∀ r : Nat, r < m.eb → ev ρ t.lo ≤ m.o + (m.eb * j : Nat) + r ∧ m.o + ((m.eb * j : Nat) : Int) + r < ev ρ t.hi) → m.right ctx s0 ρ st j) →
        (∀ o ∈ l' ++ l, o.wf ctx s0 ρ s.nvars m) ∧ ((∀ o ∈ l' ++ l, o.holds ctx s0 ρ st m) →
          ∀ j : Nat, ev ρ t.lo ≤ m.o + (m.eb * j : Nat) → m.o + ((m.eb * j : Nat) : Int) < ev ρ t.hi → m.right ctx s0 ρ st j) := fun {l'} w g => by
      refine ⟨fun o ho => (List.mem_append.mp ho).elim (w o) (lw o), fun all j h1 h2 => ?_⟩
      have lt : j < m.hi := by
        have : m.eb * j < m.eb * m.hi := by rw [Nat.mul_comm m.eb m.hi]; omega
        exact Nat.lt_of_mul_lt_mul_left this
      rcases ez j h2 with g1 | ⟨g1, g2⟩
      · refine g (fun o ho => all o (List.mem_append_left _ ho)) j (ef j h1) g1 lt fun r hr => ⟨by omega, ?_⟩
        have : (m.eb : Int) * (j + 1) ≤ m.eb * ev ρ z := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_add, Int.mul_one] at this
        rw [shi, Int.natCast_mul]; omega
      · exact lh (fun o ho => all o (List.mem_append_right _ ho)) j h1 g1 g2
    have good := H.pieces.good pc from_.1
    -- what a list says of an element that lies in the stretch
    have said : ∀ {len f args st'}, (len, f, args, st') ∈ pc.lists → st' = Lin.const m.o → ∀ {params x b n}, eachOfStrided ctx f args.length = some (params, x, b, n, m.eb) → ∀ j : Nat, j < n →
        (∀ r : Nat, r < m.eb → ev ρ t.lo ≤ m.o + (m.eb * j : Nat) + r ∧ m.o + ((m.eb * j : Nat) : Int) + r < ev ρ t.hi) →
        ∃ v, v < 256 ^ m.eb ∧ ElemAt ctx s0 ρ params x b args j v ∧ m.a.inside ctx s0 (m.o + (m.eb * j : Nat)) ∧
          ∀ r : Nat, r < m.eb → (st.mem (m.a.addr ctx s0 (m.o + (m.eb * j : Nat) + r))).val = v / 256 ^ r % 256 := fun {len f args st'} hm h0 {params x b n} he j hj hin => by
      subst h0
      obtain ⟨ne, _, _, elems⟩ := Piece.lists_sound hm good
      have b0 := hin 0 pos
      have n0 := new _ b0.1 b0.2
      have hh := (newest_mem n0).2.2
      obtain ⟨v, small, ev', bytes⟩ := elems he j hj ⟨0, pos, by rw [ev_const]; omega, by rw [ev_const]; omega⟩
      have so := fun r hr => H.pieces.so m.a (m.o + (m.eb * j : Nat) + (r : Nat)) pc (new _ (hin r hr).1 (hin r hr).2)
      refine ⟨v, small, ev', ?_, fun r hr => ?_⟩
      · have := (so 0 pos).inside (Or.inl ne); rwa [from_.2, Int.ofNat_zero, Int.add_zero] at this
      · have := bytes (T := s.terms) (lo := ev ρ pc.lo) (c := (st.mem (pc.area.addr ctx s0 (m.o + (m.eb * j : Nat) + (r : Nat)))).val) hr (by rw [ev_const]; omega) (so r hr).says
        rwa [from_.2] at this
    vsplit at h
    · next hc =>
      have := V.pure_ok h; injection this with h1 _; subst h1
      refine rest_ (l' := []) (fun _ m => (nomatch m)) fun _ j _ _ lt hin => ?_
      obtain ⟨v, small, el, ins, bytes⟩ := said (List.contains_iff_mem.mp hc) rfl ok.made j lt hin
      exact Listed.right_of E pos small el ins bytes
    · vsplit at h
      · vsplit at h
        · next n hn =>
          have := V.pure_ok h; injection this with h1 _; subst h1
          have en := constOf_sound hn ρ H.facts; rw [ev_sub] at en
          refine rest_ (fun o ho => ?_) fun all j h1 h2 _ _ => ?_
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho; exact bounded_add bf (bounded_const _ _)
          · -- element `first + k`
            by_cases f0 : 0 ≤ ev ρ first
            · obtain ⟨k, hk⟩ : ∃ k : Nat, (j : Int) = ev ρ first + k := ⟨(j - ev ρ first).toNat, by omega⟩
              exact all _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩) j (by rw [ev_add, ev_const]; omega)
            · obtain ⟨k, hk⟩ : ∃ k : Nat, (j : Int) = ev ρ first + k := ⟨(j - ev ρ first).toNat, by omega⟩
              exact all _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩) j (by rw [ev_add, ev_const]; omega)
        · exact (refuse_ok h).elim
      · next len f args st' hh =>
        have hm := List.mem_of_head? hh
        vsplit at h
        · exact (refuse_ok h).elim
        · next params x b n eb he =>
          vsplit at h
          · exact (refuse_ok h).elim
          next hc =>
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Decidable.not_not] at hc
          obtain ⟨⟨rfl, hn⟩, h0⟩ := hc
          obtain ⟨_, va, wb, _⟩ := Piece.lists_sound hm good
          have ba := (wb (wf.pieces pc from_.1)).1
          obtain ⟨_, _, hck, h⟩ := V.bind_ok h
          have nn : ∀ a ∈ args, ∀ r, a = .lin r → 0 ≤ ev ρ r := fun a ha r e => by have := checkRangeArgsNonneg_sound H hck a ha; subst e; exact this
          obtain ⟨each, _, _, h⟩ := V.bind_ok h
          have done : ∀ {j v : Nat}, v < 256 ^ m.eb → ElemAt ctx s0 ρ m.params m.x m.b m.args j v → m.a.inside ctx s0 (m.o + (m.eb * j : Nat)) →
              (∀ r : Nat, r < m.eb → (st.mem (m.a.addr ctx s0 (m.o + (m.eb * j : Nat) + r))).val = v / 256 ^ r % 256) → m.right ctx s0 ρ st j := fun small el ins bytes => Listed.right_of E pos small el ins bytes
          vsplit at h
          · vsplit at h
            · next i j hi hj =>
              vsplit at h
              · have := V.pure_ok h; injection this with h1 _; subst h1
                have ei := ev_isConst (ρ := ρ) hi; have ej := ev_isConst (ρ := ρ) hj
                refine rest_ (fun o ho => ?_) fun all k h1 h2 lt hin => ?_
                · obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
                  exact ⟨bounded_const _ _, fun v hv => ⟨ba v hv, va v hv, semv_nonneg (va v hv) (nn v hv)⟩⟩
                · obtain ⟨v, small, el, ins, bytes⟩ := said hm h0 he k (by omega) hin
                  obtain ⟨d, hd⟩ : ∃ d : Nat, (k : Int) = i + d := ⟨(k - i).toNat, by omega⟩
                  have g := all _ (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩)
                  exact done small (g params x b n m.eb he k v (by rw [ev_const]; omega) small el) ins bytes
              · exact (refuse_ok h).elim
            · exact (refuse_ok h).elim
          · obtain ⟨one, _, h1, h⟩ := V.bind_ok h
            have := V.pure_ok h; injection this with h2 _; subst h2
            have facts := symEnsureRangePoint_facts h1
            refine rest_ (fun o ho => by obtain ⟨_, _, rfl⟩ := facts o ho; trivial) fun all k g1 g2 lt hin => ?_
            obtain ⟨v, small, el, ins, bytes⟩ := said hm h0 he k (by omega) hin
            have bv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
            have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
            have new' : ev (fun i => if i = s.nvars then (k : Int) else ρ i) (Lin.var s.nvars) = k := by rw [ev_var]; simp
            have ag' : Agree s.nvars ρ (fun i => if i = s.nvars then (k : Int) else ρ i) := fun i hi => by simp [Nat.ne_of_lt hi]
            obtain ⟨ag, H1, wf1⟩ := bumpFresh H wf (k : Int)
              [Lin.var s.nvars, Lin.sub (Lin.const ((m.hi : Int) - 1)) (Lin.var s.nvars), Lin.sub (Lin.var s.nvars) first, Lin.sub (Lin.sub z (Lin.var s.nvars)) (Lin.const 1)] []
              (fun f hf => by
                rcases List.mem_cons.mp hf with rfl | hf
                · exact bv
                · rcases List.mem_cons.mp hf with rfl | hf
                  · exact bounded_sub (bounded_const _ _) bv
                  · rcases List.mem_cons.mp hf with rfl | hf
                    · exact bounded_sub bv (bounded_mono le bf)
                    · rw [List.mem_singleton.mp hf]; exact bounded_sub (bounded_sub (bounded_mono le bz) bv) (bounded_const _ _))
              (fun _ hf => nomatch hf)
              (fun f hf => by
                rcases List.mem_cons.mp hf with rfl | hf
                · rw [holds_iff, new']; exact Int.natCast_nonneg _
                · rcases List.mem_cons.mp hf with rfl | hf
                  · rw [holds_iff, ev_sub, ev_const, new']; omega
                  · rcases List.mem_cons.mp hf with rfl | hf
                    · rw [holds_iff, ev_sub, new', ← ev_agree bf ag']; omega
                    · rw [List.mem_singleton.mp hf, holds_iff, ev_sub, ev_sub, ev_const, new', ← ev_agree bz ag']; omega)
              (fun _ hf => nomatch hf)
            have := symEnsureRangePoint_sound E h1 H1 wf1 bv new' (fun a ha => SVal.bounded_mono le (ba a ha)) (fun a ha => (SVal.valid_agree (ba a ha) ag).mp (va a ha))
              (fun a ha => by rw [← semv_agree (ba a ha) ag]; exact semv_nonneg (va a ha) (nn a ha)) (fun a ha => SVal.bounded_mono le (ok.bounded a ha))
              (fun a ha => (SVal.valid_agree (ok.bounded a ha) ag).mp (ok.valid a ha)) small ((ElemAt.agree ba ag).mp el) all
            exact done small ((ElemAt.agree ok.bounded ag).mpr this) ins bytes

private theorem peelPuts_mutValLen (ctx : Ctx) : ∀ (mv : SVal), mutValLen ctx (peelPuts mv).1 = mutValLen ctx mv
  | .put base _ _ => by simp only [peelPuts]; exact peelPuts_mutValLen ctx base
  | .lin _ | .region _ | .slice _ _ _ | .bool _ | .seq _ _ _ _ | .inRun _ | .mutCall _ _ _ => rfl

private theorem peelPuts_props {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv n : Nat} :
    ∀ {mv : SVal} {bs : List Nat},
    mv.bounded nv → mv.valid ctx s0 ρ → mutValLen ctx mv = some n →
    semv ctx s0 ρ mv = .bytes bs → (hblen : bs.length = n) →
    ∃ bs0 : List Nat, ∃ (hlen0 : bs0.length = n), semv ctx s0 ρ (peelPuts mv).1 = .bytes bs0 ∧
      (∀ p ∈ (peelPuts mv).2, bounded nv p.1 ∧ bounded nv p.2 ∧ 0 ≤ ev ρ p.1 ∧ ev ρ p.1 < n) ∧
      (∀ (k : Nat) (hk : k < n), (∀ p ∈ (peelPuts mv).2, (ev ρ p.1).toNat ≠ k) →
        bs[k]'(by rw [hblen]; exact hk) = bs0[k]'(by rw [hlen0]; exact hk))
  | .put baseRow pv vv, bs, hbmv, hval, hml, hsem, hblen => by
    simp only [mutValLen] at hml
    simp only [SVal.valid, hml] at hval
    obtain ⟨hvbase, hp0, hplt, hvv0, hvvlt⟩ := hval
    obtain ⟨bs1, hlen1, _, hsem1⟩ := SVal.mut_bytes hml hvbase
    have hsem_eq : semv ctx s0 ρ (.put baseRow pv vv) = .bytes (bs1.set (ev ρ pv).toNat (ev ρ vv).toNat) := by
      simp only [semv, hsem1, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg hvv0]
    rw [hsem_eq] at hsem
    have hbs : bs1.set (ev ρ pv).toNat (ev ρ vv).toNat = bs := Val.bytes_inj hsem
    obtain ⟨bs0, hlen0, hsem0, hmem0, hunt0⟩ := peelPuts_props hbmv.1 hvbase hml hsem1 hlen1
    refine ⟨bs0, hlen0, by simp only [peelPuts]; exact hsem0, ?_, ?_⟩
    · intro p mp
      simp only [peelPuts, List.mem_cons] at mp
      rcases mp with rfl | mp
      · exact ⟨hbmv.2.1, hbmv.2.2, hp0, hplt⟩
      · exact hmem0 p mp
    · intro k hk hmiss
      have hne : (ev ρ pv).toNat ≠ k := hmiss (pv, vv) (by simp [peelPuts])
      have hmiss' : ∀ p ∈ (peelPuts baseRow).2, (ev ρ p.1).toNat ≠ k :=
        fun p mp => hmiss p (by simp [peelPuts, mp])
      subst hbs
      rw [List.getElem_set_ne hne]
      exact hunt0 k hk hmiss'
  | .inRun w, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩
  | .mutCall _ _ _, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩
  | .lin _, _, _, _, hml, _, _ => by cases hml
  | .region _, _, _, _, hml, _, _ => by cases hml
  | .slice _ _ _, _, _, _, hml, _, _ => by cases hml
  | .bool _, _, _, _, hml, _, _ => by cases hml
  | .seq _ _ _ _, bs, _, _, _, hsem, hblen =>
    ⟨bs, hblen, hsem, fun _ hm => by simp [peelPuts] at hm, fun _ _ _ => rfl⟩

private theorem peelPuts_linear_eq (ctx : Ctx) (s0 : State) {ρ : Nat → Int} {facts : List Row}
    (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {mv1 mv2 : SVal} {items rest : Items},
    (peelPuts mv1).1 = (peelPuts mv2).1 →
    mutLinearMatch facts (peelPuts mv1).2 (peelPuts mv2).2 = true →
    entailPutPairs facts (peelPuts mv1).2 (peelPuts mv2).2 items = .ok ((), rest) →
    semv ctx s0 ρ mv1 = semv ctx s0 ρ mv2
  | .put b1 o1 v1, .put b2 o2 v2, items, rest, hbase, hlm, hep => by
    simp only [peelPuts] at hbase hlm hep
    simp only [mutLinearMatch, Bool.and_eq_true] at hlm
    obtain ⟨⟨h1, h2⟩, hlm'⟩ := hlm
    simp only [entailPutPairs] at hep
    obtain ⟨_, _, g1, hep⟩ := V.bind_ok hep
    obtain ⟨_, _, g2, hep⟩ := V.bind_ok hep
    have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf
    have e1 := entail_sound g1 ρ hf; have e2 := entail_sound g2 ρ hf
    simp only [ev_sub] at p1 p2 e1 e2
    have ho : ev ρ o1 = ev ρ o2 := by omega
    have hv : ev ρ v1 = ev ρ v2 := by omega
    have ih := peelPuts_linear_eq ctx s0 hf hbase hlm' hep
    simp only [semv, ih, ho, hv]
  | .put _ _ _, .lin _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _, .region _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _, .slice _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _, .bool _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _, .seq _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _, .inRun _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _, .mutCall _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .lin _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .region _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .slice _ _ _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .bool _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .seq _ _ _ _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .inRun _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .mutCall _ _ _, .put _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .lin _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; rw [hbase]
  | .lin _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .lin _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .lin _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .lin _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .lin _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .lin _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .region _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .region _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; rw [hbase]
  | .region _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .region _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .region _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .region _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .region _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .slice _ _ _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .slice _ _ _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .slice _ _ _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; obtain ⟨rfl, rfl, rfl⟩ := hbase; rfl
  | .slice _ _ _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .slice _ _ _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .slice _ _ _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .slice _ _ _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .bool _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .bool _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .bool _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .bool _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; rw [hbase]
  | .bool _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .bool _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .bool _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .seq _ _ _ _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .seq _ _ _ _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .seq _ _ _ _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .seq _ _ _ _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .seq _ _ _ _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; obtain ⟨rfl, rfl, rfl, rfl⟩ := hbase; rfl
  | .seq _ _ _ _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .seq _ _ _ _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .inRun _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .inRun _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .inRun _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .inRun _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .inRun _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .inRun _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; rw [hbase]
  | .inRun _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .lin _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .region _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .slice _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .bool _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .seq _ _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .inRun _, _, _, hbase, _, _ => by simp [peelPuts] at hbase
  | .mutCall _ _ _, .mutCall _ _ _, _, _, hbase, _, _ => by simp [peelPuts] at hbase; obtain ⟨rfl, rfl, rfl⟩ := hbase; rfl

private theorem mutEq_fold_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {mv1 mv2 : SVal} {n : Nat} {bs1 bs2 : List Nat}
    (hml1 : mutValLen ctx mv1 = some n) (hml2 : mutValLen ctx mv2 = some n)
    (hlen1 : bs1.length = n) (hlen2 : bs2.length = n) :
    ∀ (ps : List Row) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (fun sCur idx => do
      let (v1, s1) ← readMutByte ctx sCur mv1 idx
      let (v2, s2) ← readMutByte ctx s1 mv2 idx
      entail s2.facts (Lin.sub v1 v2)
      entail s2.facts (Lin.sub v2 v1)
      pure s2) s ps items = .ok (s', rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    mv1.bounded s.nvars → mv2.bounded s.nvars →
    mv1.valid ctx s0 ρ → mv2.valid ctx s0 ρ →
    semv ctx s0 ρ mv1 = .bytes bs1 → semv ctx s0 ρ mv2 = .bytes bs2 →
    (∀ idx ∈ ps, bounded s.nvars idx ∧ 0 ≤ ev ρ idx ∧ ev ρ idx < n) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
      ∀ idx ∈ ps, bs1[(ev ρ idx).toNat]? = bs2[(ev ρ idx).toNat]?
  | [], s, s', items, rest, ρ, st, h, H, wf, _, _, _, _, _, _, _ => by
    simp only [fold] at h
    have hp := V.pure_ok h; injection hp with hs _; subst hs
    exact ⟨ρ, Carried.here H wf, fun _ m => nomatch m⟩
  | idx :: ps, s, s', items, rest, ρ, st, h, H, wf, hb1, hb2, hv1, hv2, hsem1, hsem2, hps => by
    simp only [fold] at h
    obtain ⟨s2, r2, estep, hrest⟩ := V.bind_ok h
    obtain ⟨⟨v1, s1⟩, r1, e1, estep⟩ := V.bind_ok estep
    obtain ⟨⟨v2, s2'⟩, r2', e2, estep⟩ := V.bind_ok estep
    obtain ⟨_, _, g1, estep⟩ := V.bind_ok estep
    obtain ⟨_, _, g2, estep⟩ := V.bind_ok estep
    have hp := V.pure_ok estep; injection hp with hs2 _; subst hs2
    obtain ⟨hbidx, hi0, hilt⟩ := hps idx (List.mem_cons_self ..)
    obtain ⟨bs1', hs1, _, ρ1, c1, hbv1, x1, hx1, hv1_ev⟩ := readMutByte_sound E e1 H wf hb1 hbidx hv1
    have := Val.bytes_inj (hsem1.symm.trans hs1); subst this
    have hb2_1 := SVal.bounded_mono c1.mono hb2
    have hv2_1 := (SVal.valid_agree hb2 c1.agree).mp hv2
    have hsem2_1 : semv ctx s0 ρ1 mv2 = .bytes bs2 := by rw [← semv_agree hb2 c1.agree, hsem2]
    have eidx1 : ev ρ1 idx = ev ρ idx := (ev_agree hbidx c1.agree).symm
    obtain ⟨bs2', hs2, _, ρ2, c2, hbv2, x2, hx2, hv2_ev⟩ := readMutByte_sound E e2 c1.holds c1.wf hb2_1 (bounded_mono c1.mono hbidx) hv2_1
    have := Val.bytes_inj (hsem2_1.symm.trans hs2); subst this
    have p1 := entail_sound g1 ρ2 c2.holds.facts
    have p2 := entail_sound g2 ρ2 c2.holds.facts
    simp only [ev_sub] at p1 p2
    have ev1_2 : ev ρ2 v1 = ev ρ1 v1 := (ev_agree hbv1 c2.agree).symm
    rw [eidx1] at hx2
    have hbit : bs1[(ev ρ idx).toNat]? = bs2[(ev ρ idx).toNat]? := by rw [hx1, hx2]; congr 1; omega
    have c12 := c1.then c2
    have hps' : ∀ q ∈ ps, bounded s2.nvars q ∧ 0 ≤ ev ρ2 q ∧ ev ρ2 q < n := by
      intro q mq
      obtain ⟨hbq, hq0, hqlt⟩ := hps q (List.mem_cons_of_mem _ mq)
      have eq2 : ev ρ2 q = ev ρ q := (ev_agree hbq c12.agree).symm
      exact ⟨bounded_mono c12.mono hbq, by rw [eq2]; exact hq0, by rw [eq2]; exact hqlt⟩
    obtain ⟨ρ3, c3, hrest_eq⟩ := mutEq_fold_sound E hml1 hml2 hlen1 hlen2 ps hrest c2.holds c2.wf
      (SVal.bounded_mono c12.mono hb1) (SVal.bounded_mono c12.mono hb2)
      ((SVal.valid_agree hb1 c12.agree).mp hv1) ((SVal.valid_agree hb2 c12.agree).mp hv2)
      (by rw [← semv_agree hb1 c12.agree, hsem1]) (by rw [← semv_agree hb2 c12.agree, hsem2]) hps'
    refine ⟨ρ3, c12.then c3, fun q mq => ?_⟩
    rcases List.mem_cons.mp mq with rfl | mq
    · exact hbit
    · have hq := hrest_eq q mq
      have eq2 : ev ρ2 q = ev ρ q := (ev_agree (hps q (List.mem_cons_of_mem _ mq)).1 c12.agree).symm
      simpa only [eq2] using hq

theorem mutEq_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {mv1 mv2 : SVal} {n : Nat} {bs1 bs2 : List Nat} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : mutEq ctx s mv1 mv2 items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb1 : mv1.bounded s.nvars) (hb2 : mv2.bounded s.nvars)
    (hv1 : mv1.valid ctx s0 ρ) (hv2 : mv2.valid ctx s0 ρ)
    (hml1 : mutValLen ctx mv1 = some n)
    (hsem1 : semv ctx s0 ρ mv1 = .bytes bs1) (hlen1 : bs1.length = n)
    (hsem2 : semv ctx s0 ρ mv2 = .bytes bs2) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bs1 = bs2 := by
  unfold mutEq at h
  dsimp only at h
  split at h
  · exact (refuse_ok h).elim
  · next hbase_ne =>
    have hbase : (peelPuts mv1).1 = (peelPuts mv2).1 := by
      simpa [bne_iff_ne] using hbase_ne
    have hml2 : mutValLen ctx mv2 = some n := by
      rw [← peelPuts_mutValLen ctx mv2, ← hbase, peelPuts_mutValLen ctx mv1, hml1]
    obtain ⟨bs2', hlen2', _, hsem2'⟩ := SVal.mut_bytes hml2 hv2
    rw [hsem2'] at hsem2
    have hlen2 : bs2.length = n := by rw [← Val.bytes_inj hsem2]; exact hlen2'
    split at h
    · next hlm =>
      obtain ⟨_, _, hep, hpure⟩ := V.bind_ok h
      have hp := V.pure_ok hpure; injection hp with hs _; subst hs
      have hseq := peelPuts_linear_eq ctx s0 H.facts hbase hlm hep
      rw [hsem1, hsem2', Val.bytes_inj hsem2] at hseq
      exact ⟨ρ, Carried.here H wf, Val.bytes_inj hseq⟩
    · next _ =>
      obtain ⟨bs0_1, hlen0_1, hsem0_1, hmem1, hunt1⟩ := peelPuts_props hb1 hv1 hml1 hsem1 hlen1
      obtain ⟨bs0_2, hlen0_2, hsem0_2, hmem2, hunt2⟩ := peelPuts_props hb2 hv2 hml2 (by rw [← Val.bytes_inj hsem2]; exact hsem2') hlen2
      rw [← hbase, hsem0_1] at hsem0_2
      have hbs0_eq : bs0_1 = bs0_2 := Val.bytes_inj hsem0_2
      subst hbs0_eq
      have hps : ∀ idx ∈ (peelPuts mv1).2.map Prod.fst ++ (peelPuts mv2).2.map Prod.fst,
          bounded s.nvars idx ∧ 0 ≤ ev ρ idx ∧ ev ρ idx < n := by
        intro idx midx
        rcases List.mem_append.mp midx with m | m
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp m
          exact ⟨(hmem1 q mq).1, (hmem1 q mq).2.2.1, (hmem1 q mq).2.2.2⟩
        · obtain ⟨q, mq, rfl⟩ := List.mem_map.mp m
          exact ⟨(hmem2 q mq).1, (hmem2 q mq).2.2.1, (hmem2 q mq).2.2.2⟩
      obtain ⟨ρ', c', heq_touched⟩ := mutEq_fold_sound E hml1 hml2 hlen1 hlen2 _ h H wf hb1 hb2 hv1 hv2 hsem1
        (by rw [← Val.bytes_inj hsem2]; exact hsem2') hps
      refine ⟨ρ', c', ?_⟩
      refine List.ext_getElem (by omega) fun k hk1 hk2 => ?_
      by_cases hhit : ∃ idx ∈ (peelPuts mv1).2.map Prod.fst ++ (peelPuts mv2).2.map Prod.fst, (ev ρ idx).toNat = k
      · obtain ⟨idx, midx, hkidx⟩ := hhit
        have hteq := heq_touched idx midx
        rw [hkidx, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hteq
        exact Option.some.inj hteq
      · have hmiss1 : ∀ q ∈ (peelPuts mv1).2, (ev ρ q.1).toNat ≠ k := fun q mq heq =>
          hhit ⟨q.1, List.mem_append_left _ (List.mem_map.mpr ⟨q, mq, rfl⟩), heq⟩
        have hmiss2 : ∀ q ∈ (peelPuts mv2).2, (ev ρ q.1).toNat ≠ k := fun q mq heq =>
          hhit ⟨q.1, List.mem_append_right _ (List.mem_map.mpr ⟨q, mq, rfl⟩), heq⟩
        have e1 := hunt1 k (by omega) hmiss1
        have e2 := hunt2 k (by omega) hmiss2
        exact e1.trans e2.symm

private theorem applyPuts_mutValLen {ctx : Ctx} {facts : List Row} {n : Nat} :
    ∀ {ps : List SVal} {cur mv' : SVal} {items rest : Items},
    applyPuts facts n cur ps items = .ok (mv', rest) →
    mutValLen ctx cur = some n → mutValLen ctx mv' = some n
  | [], cur, mv', _, _, h, hml => by
    simp only [applyPuts] at h; have := V.pure_ok h; injection this with e _; subst e; exact hml
  | .lin io :: .lin vo :: rest, cur, mv', _, _, h, hml => by
    simp only [applyPuts] at h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h
    exact applyPuts_mutValLen h (show mutValLen ctx (.put cur io vo) = some n from hml)
  | [.lin _], _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .region _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .slice _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .bool _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .seq _ _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .inRun _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .put _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .mutCall _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .region _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .slice _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .bool _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .seq _ _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .inRun _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .put _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .mutCall _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim

theorem peelPuts_base_props {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv n : Nat} :
    ∀ {mv : SVal}, mv.bounded nv → mv.valid ctx s0 ρ → mutValLen ctx mv = some n →
      (peelPuts mv).1.bounded nv ∧ (peelPuts mv).1.valid ctx s0 ρ ∧ mutValLen ctx (peelPuts mv).1 = some n
  | .put base _ _, hb, hv, hml => peelPuts_base_props (mv := base) hb.1 hv.1 hml
  | .lin _, hb, hv, hml | .region _, hb, hv, hml | .slice _ _ _, hb, hv, hml
  | .bool _, hb, hv, hml | .seq _ _ _ _, hb, hv, hml | .inRun _, hb, hv, hml
  | .mutCall _ _ _, hb, hv, hml => ⟨hb, hv, hml⟩

private theorem mutCall_semv_of_args {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {len : Nat} {f : String} {vs' vs : List SVal}
    (hv' : (SVal.mutCall len f vs').valid ctx s0 ρ)
    (heq : semvList ctx s0 ρ vs' = semvList ctx s0 ρ vs) :
    CallValue ctx s0 ρ ⟨f, vs⟩ (semv ctx s0 ρ (.mutCall len f vs')) := by
  simp only [SVal.valid] at hv'
  obtain ⟨_, hfd⟩ := hv'
  cases hd : findDef ctx.defs f with
  | none => simp [hd] at hfd
  | some d =>
    simp only [hd] at hfd
    obtain ⟨_, bs, _, _, hval⟩ := hfd
    unfold CallValue
    rw [hd, ← semvList_eq, ← heq]
    simp only [semv, mutCallBytes_eq hd hval]
    exact hval

mutual
private theorem findMutCallIn_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {act m : SVal}, findMutCallIn facts f args act = some m →
      act.bounded nvars → act.valid ctx s0 ρ →
      ∃ n' vs', m = .mutCall n' f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | .mutCall n' f' vs', m, h, hb, hv => by
    unfold findMutCallIn at h
    by_cases hm : (f' == f && mutArgsPlainEq facts vs' args) = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, ha⟩ := hm
      exact ⟨n', vs', rfl, hb, hv, ha⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have hvb : SVal.validList ctx s0 ρ vs' := by
        simp only [SVal.valid] at hv
        cases hfd : findDef ctx.defs f' with
        | none => simp [hfd] at hv
        | some d => simp only [hfd] at hv; exact hv.1
      exact findMutCallInList_sound h hb hvb
  | .put base _ _, m, h, hb, hv => by
    unfold findMutCallIn at h
    exact findMutCallIn_sound h hb.1 hv.1
  | .lin _, _, h, _, _ | .region _, _, h, _, _ | .slice _ _ _, _, h, _, _
  | .bool _, _, h, _, _ | .seq _ _ _ _, _, h, _, _ | .inRun _, _, h, _, _ => by
    simp [findMutCallIn] at h

private theorem findMutCallInList_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {vs : List SVal} {m : SVal}, findMutCallInList facts f args vs = some m →
      SVal.boundedList nvars vs → SVal.validList ctx s0 ρ vs →
      ∃ n' vs', m = .mutCall n' f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | [], _, h, _, _ => by simp [findMutCallInList] at h
  | v :: more, m, h, hb, hv => by
    unfold findMutCallInList at h
    cases hf : findMutCallIn facts f args v with
    | some m0 =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact findMutCallIn_sound hf hb.1 hv.1
    | none =>
      simp only [hf] at h
      exact findMutCallInList_sound h hb.2 hv.2
end

private theorem evalMutArg_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {actBase : SVal} {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items}
    {env : List (String × Val)} {e : SExpr} {ρ : Nat → Int} {st : State}
    (h : evalMutArg ctx actBase s res items = .ok ((v, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (habB : actBase.bounded s.nvars) (habV : actBase.valid ctx s0 ρ)
    (sem : res.sem ctx s0 ρ env e) (bd : res.bounded s.nvars) (rv : res.valid ctx s0 ρ) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs env e (semv ctx s0 ρ' v) ∧
      v.bounded s'.nvars ∧ v.valid ctx s0 ρ' := by
  unfold evalMutArg at h
  cases res with
  | list _ | bit _ => exact (refuse_ok h).elim
  | val w =>
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
    exact ⟨ρ, Carried.here H wf, sem, bd, rv⟩
  | tail c hi =>
    have hscalar : ∀ {it}, (do let (r, s1) ← heldFor ctx (opener ctx DEEP) false hi s c; pure (SVal.lin r, s1)) it = .ok ((v, s'), rest) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Value ctx.defs env e (semv ctx s0 ρ' v) ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' := by
      intro it hs
      obtain ⟨⟨x, s1⟩, _, e1, hs⟩ := V.bind_ok hs
      have hp := V.pure_ok hs; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
      obtain ⟨ρ1, c1, cv, b⟩ := heldFor_sound (opener_sound E DEEP) H wf bd rv ⟨(fun hf => by cases hf), sem.2⟩ e1
      exact ⟨ρ1, c1, (sem.1 _).mpr ((CallValue_agree bd c1.agree _).mpr cv), b, trivial⟩
    cases hfm : findMutCallIn s.facts c.f c.args actBase with
    | some m =>
      simp only [hfm] at h
      have hp := V.pure_ok h; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
      obtain ⟨_, vs', rfl, hmB, hmV, ha⟩ := findMutCallIn_sound hfm habB habV
      have hcv := mutCall_semv_of_args hmV (mutArgsPlainEq_sound H.facts ha)
      exact ⟨ρ, Carried.here H wf, (sem.1 _).mpr hcv, hmB, hmV⟩
    | none =>
      simp only [hfm] at h
      exact hscalar h

private theorem evalMutArgList_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {actBase : SVal} {env : List (String × SVal)} :
    ∀ {args : SExpr} {s s' : Sym} {vs : List SVal} {items rest : Items} {ρ : Nat → Int} {st : State},
      evalMutArgList ctx actBase env s args items = .ok ((vs, s'), rest) →
      Holds ctx s0 ρ s st → WF ctx s →
      actBase.bounded s.nvars → actBase.valid ctx s0 ρ →
      EnvB s.nvars env → EnvV ctx s0 ρ env →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
        Values ctx.defs (semEnv ctx s0 ρ' env) args (vs.map (semv ctx s0 ρ')) ∧
        (∀ v ∈ vs, v.bounded s'.nvars) ∧ (∀ v ∈ vs, v.valid ctx s0 ρ')
  | .nil, s, s', vs, items, rest, ρ, st, h, H, wf, _, _, _, _ => by
    unfold evalMutArgList at h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hv hs; subst hv hs
    exact ⟨ρ, Carried.here H wf, ⟨1, rfl⟩, (fun _ m => nomatch m), (fun _ m => nomatch m)⟩
  | .cons a restE, s, s', vs, items, rest, ρ, st, h, H, wf, habB, habV, hb, hv => by
    unfold evalMutArgList at h
    obtain ⟨⟨va, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨vs', s3⟩, _, e3, h⟩ := V.bind_ok h
    have hp := V.pure_ok h; injection hp with hp _; injection hp with hvs hs; subst hvs hs
    obtain ⟨ρ1, c1, sa1, ba1, va1⟩ := seval_sound_v E env a e1 H wf hb hv
    have habB1 := SVal.bounded_mono c1.mono habB
    have habV1 := (SVal.valid_agree habB c1.agree).mp habV
    obtain ⟨ρ2, c2, hve2, bv2, vv2⟩ := evalMutArg_sound E e2 c1.holds c1.wf habB1 habV1 sa1 ba1 va1
    have c12 := c1.then c2
    have hb2 := hb.mono c12.mono
    have hv2 := hv.agree hb c12.agree
    obtain ⟨ρ3, c3, svs3, bvs3, vvs3⟩ := evalMutArgList_sound E e3 c2.holds c2.wf
      (SVal.bounded_mono c2.mono habB1) ((SVal.valid_agree habB1 c2.agree).mp habV1) hb2 hv2
    refine ⟨ρ3, c12.then c3, ?_, ?_, ?_⟩
    · have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) a (semv ctx s0 ρ3 v) := by
        rw [← semEnv_agree (hb.mono c1.mono) (c2.then c3).agree, ← semv_agree bv2 c3.agree]; exact hve2
      obtain ⟨fa, hfa⟩ := hve3; obtain ⟨fr, hfr⟩ := svs3
      refine ⟨max fa fr, ?_⟩
      simp only [List.map_cons, evalList,
        evalSpec_mono ctx.defs fa hfa (max fa fr) (Nat.le_max_left _ _),
        Values.at_least hfr (Nat.le_max_right _ _)]
    · intro x mx; rcases List.mem_cons.mp mx with rfl | mx
      · exact SVal.bounded_mono c3.mono bv2
      · exact bvs3 x mx
    · intro x mx; rcases List.mem_cons.mp mx with rfl | mx
      · exact (SVal.valid_agree bv2 c3.agree).mp vv2
      · exact vvs3 x mx
  | .num _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .name _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .bin _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .ifx _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .index _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .call _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .list _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .letx _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .each _ _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .slice _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .withx _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    unfold evalMutArgList at h; exact (refuse_ok h).elim

/-- Mode-indexed soundness precondition for the shared lazy mutable byte-list evaluator `evalMut`. -/
def MutMode.Ok (ctx : Ctx) (s0 : State) (n : Nat) (ρ : Nat → Int) (s : Sym)
    (env : List (String × SVal)) (e : SExpr) : MutMode → Prop
  | .spec actBase => actBase.bounded s.nvars ∧ actBase.valid ctx s0 ρ ∧ mutValLen ctx actBase = some n
  | .place allowCall =>
    allowCall = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
      Value ctx.defs (semEnv ctx s0 ρ env) e (.bytes bs)

/-- Unified soundness of `evalMut`: constructs a valid, bounded byte-list `SVal` of length `n` equal to `e`. -/
theorem evalMut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {n : Nat} :
    ∀ (mode : MutMode) (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {mv : SVal}
      {items rest : Items} {ρ : Nat → Int} {st : State},
    evalMut ctx n mode fuel env s e items = .ok ((mv, s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    mode.Ok ctx s0 n ρ s env e →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ mv.bounded s'.nvars ∧ mv.valid ctx s0 ρ' ∧
      mutValLen ctx mv = some n ∧
      Value ctx.defs (semEnv ctx s0 ρ' env) e (semv ctx s0 ρ' mv)
  | _, 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp only [evalMut] at h; exact (refuse_ok h).elim
  | mode, fuel + 1, env, s, s', e, mv, items, rest, ρ, st, h, H, wf, hb, hv, hok => by
    cases e with
    | name x =>
      simp only [evalMut] at h
      cases hl : env.lookup x with
      | none => simp only [hl] at h; exact (refuse_ok h).elim
      | some v =>
        simp only [hl] at h
        by_cases hml : (mutValLen ctx v == some n) = true
        · simp only [hml, ↓reduceIte] at h
          have hp := V.pure_ok h; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
          have hmem : (x, mv) ∈ env := lookup_mem hl
          refine ⟨ρ, Carried.here H wf, hb (x, mv) hmem, hv (x, mv) hmem, by simpa using hml, Value.name ?_⟩
          rw [lookup_semEnv, hl]; rfl
        · simp only [hml, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
    | letx x rhs body =>
      simp only [evalMut] at h
      obtain ⟨⟨rv, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sr1, br1, vr1⟩ := seval_sound_v E env rhs e1 H wf hb hv
      cases mode with
      | spec actBase =>
        obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
        obtain ⟨habB, habV, habL⟩ := hok
        have habB1 := SVal.bounded_mono c1.mono habB
        have habV1 := (SVal.valid_agree habB c1.agree).mp habV
        obtain ⟨ρ2, c2, hve2, bv2, vv2⟩ := evalMutArg_sound E e2 c1.holds c1.wf habB1 habV1 sr1 br1 vr1
        have c12 := c1.then c2
        have hb2 := hb.mono c12.mono
        have hv2 := hv.agree hb c12.agree
        have hb2' : EnvB s2.nvars ((x, v) :: env) := fun nv m => by
          cases m with | head => exact bv2 | tail _ m => exact hb2 nv m
        have hv2' : EnvV ctx s0 ρ2 ((x, v) :: env) := fun nv m => by
          cases m with | head => exact vv2 | tail _ m => exact hv2 nv m
        obtain ⟨ρ3, c3, bmv, vmv, hml, hvb⟩ := evalMut_sound E (.spec actBase) fuel h c2.holds c2.wf hb2' hv2'
          ⟨SVal.bounded_mono c2.mono habB1, (SVal.valid_agree habB1 c2.agree).mp habV1, habL⟩
        have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) rhs (semv ctx s0 ρ3 v) := by
          rw [← semEnv_agree (hb.mono c1.mono) (c2.then c3).agree, ← semv_agree bv2 c3.agree]; exact hve2
        exact ⟨ρ3, c12.then c3, bmv, vmv, hml, (Value.letx_iff hve3 _).mpr hvb⟩
      | place allowCall =>
        obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
        obtain ⟨ρ2, c2, hve2, bv2, vv2⟩ := argumentV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sr1 br1 vr1
        have c12 := c1.then c2
        have hb2 := hb.mono c12.mono
        have hv2 := hv.agree hb c12.agree
        have hb2' : EnvB s2.nvars ((x, v) :: env) := fun nv m => by
          cases m with | head => exact bv2 | tail _ m => exact hb2 nv m
        have hv2' : EnvV ctx s0 ρ2 ((x, v) :: env) := fun nv m => by
          cases m with | head => exact vv2 | tail _ m => exact hv2 nv m
        have hve2' : Value ctx.defs (semEnv ctx s0 ρ2 env) rhs (semv ctx s0 ρ2 v) := by
          rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact hve2
        have hok2 : (MutMode.place allowCall).Ok ctx s0 n ρ2 s2 ((x, v) :: env) body := fun ha => by
          obtain ⟨bs, hlen, hlt, hv0⟩ := hok ha
          rw [semEnv_agree hb c12.agree] at hv0
          exact ⟨bs, hlen, hlt, (Value.letx_iff hve2' _).mp hv0⟩
        obtain ⟨ρ3, c3, bmv, vmv, hml, hvb⟩ := evalMut_sound E (.place allowCall) fuel h c2.holds c2.wf hb2' hv2' hok2
        have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) rhs (semv ctx s0 ρ3 v) := by
          rw [← semEnv_agree hb2 c3.agree, ← semv_agree bv2 c3.agree]; exact hve2'
        exact ⟨ρ3, c12.then c3, bmv, vmv, hml, (Value.letx_iff hve3 _).mpr hvb⟩
    | ifx c a b =>
      simp only [evalMut] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sc1, bc1, vc1⟩ := seval_sound_v E env c e1 H wf hb hv
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      have hokBr : ∀ (t : Bool), Value ctx.defs (semEnv ctx s0 ρ1 env) c (.bool t) →
          mode.Ok ctx s0 n ρ1 s1 env (if t = true then a else b) := fun t hct => by
        cases mode with
        | spec actBase =>
          obtain ⟨habB, habV, habL⟩ := hok
          exact ⟨SVal.bounded_mono c1.mono habB, (SVal.valid_agree habB c1.agree).mp habV, habL⟩
        | place allowCall =>
          intro ha
          obtain ⟨bs, hlen, hlt, hv0⟩ := hok ha
          rw [semEnv_agree hb c1.agree] at hv0
          exact ⟨bs, hlen, hlt, (Value.ifx hct _).mp hv0⟩
      cases cv with
      | list _ | tail _ _ => exact (refuse_ok h).elim
      | val cv =>
        cases cv with
        | bool t =>
          simp only at h
          obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalMut_sound E mode fuel h c1.holds c1.wf hb1 hv1 (hokBr t sc1)
          have sc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool t) := by
            rw [← semEnv_agree hb1 c2.agree]; exact sc1
          exact ⟨ρ2, c1.then c2, bmv, vmv, hml, (Value.ifx sc2 _).mpr hvb⟩
        | lin _ | region _ | slice _ _ _ | seq _ _ _ _ | inRun _ | put _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
      | bit r =>
        simp only at h
        obtain ⟨lt, _, e2, h⟩ := V.bind_ok h
        have hlt := isBelow_sound e2 ρ1 c1.holds.facts
        rw [ev_const] at hlt
        obtain ⟨hr0, hr1, hvc⟩ := sc1
        have hcond_eq : decide (ev ρ1 r = 1) = !lt := by
          cases lt <;> simp at hlt ⊢ <;> omega
        rw [hcond_eq] at hvc
        have hbr : (if lt = true then b else a) = (if (!lt) = true then a else b) := by cases lt <;> rfl
        have hok1 : mode.Ok ctx s0 n ρ1 s1 env (if lt = true then b else a) := hbr ▸ hokBr (!lt) hvc
        obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalMut_sound E mode fuel h c1.holds c1.wf hb1 hv1 hok1
        have hvc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool (!lt)) := by
          rw [← semEnv_agree hb1 c2.agree]; exact hvc
        refine ⟨ρ2, c1.then c2, bmv, vmv, hml, ?_⟩
        cases lt <;> exact (Value.ifx hvc2 _).mpr (by simpa using hvb)
    | withx a puts =>
      simp only [evalMut] at h
      obtain ⟨⟨base, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      have hokBase : (match mode with | .spec ab => MutMode.spec ab | .place _ => MutMode.place false).Ok ctx s0 n ρ s env a := by
        cases mode with
        | spec _ => exact hok
        | place _ => intro hc; cases hc
      obtain ⟨ρ1, c1, bb1, vb1, hml1, hva1⟩ := evalMut_sound E _ fuel e1 H wf hb hv hokBase
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      obtain ⟨ρ2, c2, sp2, bp2, vp2⟩ := seval_sound_v E env puts e2 c1.holds c1.wf hb1 hv1
      cases pv with
      | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
      | list ps =>
        simp only at h
        obtain ⟨mv', _, e3, h⟩ := V.bind_ok h
        have hp := V.pure_ok h; injection hp with hp _; injection hp with hm hs; subst hm hs
        have bb2 := SVal.bounded_mono c2.mono bb1
        have vb2 := (SVal.valid_agree bb1 c2.agree).mp vb1
        obtain ⟨bs, hblen, _, hsem⟩ := SVal.mut_bytes hml1 vb2
        obtain ⟨bs', hpa, hsem', _, hbm', hvm'⟩ :=
          applyPuts_sound c2.holds.facts ps e3 hml1 bb2 vb2 hsem hblen bp2
        refine ⟨ρ2, c1.then c2, hbm', hvm', applyPuts_mutValLen e3 hml1, ?_⟩
        have hva2 : Value ctx.defs (semEnv ctx s0 ρ2 env) a (.list (bs.map fun b : Nat => Val.int b)) := by
          rw [semEnv_agree hb1 c2.agree, semv_agree bb1 c2.agree] at hva1
          simpa only [hsem, Val.bytes] using hva1
        simp only [hsem', Val.bytes]
        exact Value.withx hva2 sp2 hpa
    | call f args =>
      simp only [evalMut] at h
      by_cases hbad : ((f == "len") || own.contains f) = true
      · simp only [hbad, ↓reduceIte] at h; exact (refuse_ok h).elim
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      have hfl : (f == "len") = false := by cases h1 : (f == "len") <;> simp_all
      have hown : own.contains f = false := by cases h2 : own.contains f <;> simp_all
      cases mode with
      | place allowCall =>
        cases allowCall with
        | false => exact (refuse_ok h).elim
        | true =>
          cases hfd : findDef ctx.defs f with
          | none => simp only [hfd] at h; exact (refuse_ok h).elim
          | some d =>
            simp only [hfd] at h
            obtain ⟨⟨av, s1⟩, _, e1, h⟩ := V.bind_ok h
            obtain ⟨ρ1, c1, sv1, bv1, vv1⟩ := seval_sound_v E env args e1 H wf hb hv
            cases av with
            | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
            | list vs =>
              simp only at h
              by_cases hne : (d.params.length != vs.length) = true
              · simp only [hne, ↓reduceIte] at h; exact (refuse_ok h).elim
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
              have hlen : d.params.length = vs.length := by simpa [bne_iff_ne] using hne
              have hp := V.pure_ok h; injection hp with hp _; injection hp with hm hs; subst hm hs
              obtain ⟨bs, hbs_len, hbs_lt, hv_call⟩ := hok rfl
              rw [semEnv_agree hb c1.agree] at hv_call
              have hv_body := (Value.call hfl hown hfd (by simp [hlen]) sv1 (.bytes bs)).mp hv_call
              have hmc_val : (SVal.mutCall n f vs).valid ctx s0 ρ1 := by
                simp only [SVal.valid, hfd]
                refine ⟨SVal.validList_iff.mpr vv1, hlen, bs, hbs_len, hbs_lt, ?_⟩
                rw [semvList_eq]; exact hv_body
              have hmc_sem : semv ctx s0 ρ1 (.mutCall n f vs) = .bytes bs := by
                simp only [semv, semvList_eq, mutCallBytes_eq hfd hv_body]
              refine ⟨ρ1, c1, SVal.boundedList_iff.mpr bv1, hmc_val, rfl, ?_⟩
              rw [hmc_sem]; exact hv_call
      | spec actBase =>
        obtain ⟨habB, habV, habL⟩ := hok
        cases hfd : findDef ctx.defs f with
        | none => simp only [hfd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hfd] at h
          obtain ⟨⟨vs, s1⟩, _, e1, h1⟩ := V.bind_ok h
          clear h
          obtain ⟨ρ1, c1, sv1, bv1, vv1⟩ := evalMutArgList_sound E e1 H wf habB habV hb hv
          have habB1 := SVal.bounded_mono c1.mono habB
          have habV1 := (SVal.valid_agree habB c1.agree).mp habV
          by_cases hne : (d.params.length != vs.length) = true
          · simp only [hne, ↓reduceIte] at h1; exact (refuse_ok h1).elim
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
          have hlen : d.params.length = vs.length := by simpa [bne_iff_ne] using hne
          have hunfold : ∀ {it}, evalMut ctx n (.spec actBase) fuel (d.params.zip vs) s1 d.body it = .ok ((mv, s'), rest) →
              ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ mv.bounded s'.nvars ∧ mv.valid ctx s0 ρ' ∧
                mutValLen ctx mv = some n ∧ Value ctx.defs (semEnv ctx s0 ρ' env) (.call f args) (semv ctx s0 ρ' mv) := by
            intro it hu
            have hb_d : EnvB s1.nvars (d.params.zip vs) := fun nv m => bv1 nv.2 (mem_zip_right m)
            have hv_d : EnvV ctx s0 ρ1 (d.params.zip vs) := fun nv m => vv1 nv.2 (mem_zip_right m)
            obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalMut_sound E (.spec actBase) fuel hu c1.holds c1.wf hb_d hv_d ⟨habB1, habV1, habL⟩
            refine ⟨ρ2, c1.then c2, bmv, vmv, hml, ?_⟩
            have sv2 : Values ctx.defs (semEnv ctx s0 ρ2 env) args (vs.map (semv ctx s0 ρ2)) := by
              have hmap : vs.map (semv ctx s0 ρ2) = vs.map (semv ctx s0 ρ1) :=
                List.map_congr_left fun a ha => (semv_agree (bv1 a ha) c2.agree).symm
              rw [hmap, ← semEnv_agree (hb.mono c1.mono) c2.agree]
              exact sv1
            rw [semEnv_zip] at hvb
            exact (Value.call hfl hown hfd (by simp [hlen]) sv2 _).mpr hvb
          cases actBase with
          | mutCall n' f' vs' =>
            dsimp only at h1
            by_cases hmatch : (n' == n && f' == f && (vs'.length == vs.length)) = true
            · simp only [hmatch, ↓reduceIte] at h1
              simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨⟨rfl, rfl⟩, _⟩ := hmatch
              by_cases hpe : mutArgsPlainEq s1.facts vs' vs = true
              · simp only [hpe, ↓reduceIte] at h1
                have hp := V.pure_ok h1; injection hp with hp _; injection hp with hm hs; subst hm hs
                have hcv := mutCall_semv_of_args habV1 (mutArgsPlainEq_sound c1.holds.facts hpe)
                unfold CallValue at hcv; rw [hfd] at hcv
                exact ⟨ρ1, c1, habB1, habV1, habL, (Value.call hfl hown hfd (by simp [hlen]) sv1 _).mpr hcv⟩
              simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h1
              by_cases hpn : mutArgsPlainNeq s1.facts vs' vs = true
              · simp only [hpn, ↓reduceIte] at h1; exact hunfold h1
              simp only [hpn, Bool.false_eq_true, ↓reduceIte] at h1
              obtain ⟨tk, _, _, h2⟩ := V.bind_ok h1
              cases tk with
              | none => cases h2
              | some tok =>
                cases tok with
                | tag tnm k =>
                  cases k with
                  | zero =>
                    change ((if (tnm == "held") = true then _ else if (tnm == "open") = true then _ else _) : V _) _ = _ at h2
                    by_cases ht1 : (tnm == "held") = true
                    · simp only [ht1, ↓reduceIte] at h2
                      obtain ⟨_, _, heq, h3⟩ := V.bind_ok h2
                      have hp := V.pure_ok h3; injection hp with hp _; injection hp with hm hs; subst hm hs
                      have hcv := mutCall_semv_of_args habV1 (mutArgsEq_sound c1.holds.facts heq)
                      unfold CallValue at hcv; rw [hfd] at hcv
                      exact ⟨ρ1, c1, habB1, habV1, habL, (Value.call hfl hown hfd (by simp [hlen]) sv1 _).mpr hcv⟩
                    simp only [ht1, Bool.false_eq_true, ↓reduceIte] at h2
                    by_cases ht2 : (tnm == "open") = true
                    · simp only [ht2, ↓reduceIte] at h2; exact hunfold h2
                    simp only [ht2, Bool.false_eq_true, ↓reduceIte] at h2; exact (refuse_ok h2).elim
                  | succ _ => exact (refuse_ok h2).elim
                | proof _ | know _ | clear => exact (refuse_ok h2).elim
            · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at h1; exact hunfold h1
          | lin _ | region _ | slice _ _ _ | bool _ | seq _ _ _ _ | inRun _ | put _ _ _ => exact hunfold h1
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ | slice _ _ _ =>
      simp only [evalMut] at h; exact (refuse_ok h).elim

/-- One thing owed is shown: what is left of it speaks of what is there, and where that is so, it is so itself. -/
theorem Listed.show1_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Listed} {s s' : Sym} {o : Owed} {owed : List Owed}
    {items rest : Items} {ρ : Nat → Int} {st : State} (h : m.show1 ctx s o items = .ok ((owed, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ok : m.Ok ctx s0 ρ s.nvars)
    (ow : o.wf ctx s0 ρ s.nvars m) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ o' ∈ owed, o'.wf ctx s0 ρ' s'.nvars m) ∧ ((∀ o' ∈ owed, o'.holds ctx s0 ρ' st m) → o.holds ctx s0 ρ' st m) := by
  have pos := eachOfStrided_pos ok.made
  cases o with
  | part lo hi =>
    simp only [Listed.show1] at h
    obtain ⟨blo, bhi, fit⟩ := ow
    vsplit at h
    · next t q hf =>
      obtain ⟨_, _, e1, h⟩ := V.bind_ok h
      obtain ⟨_, _, e2, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      obtain ⟨t', mt, hq⟩ := List.exists_of_findSome?_eq_some hf
      split at hq
      · cases hq
      obtain ⟨q', found, e⟩ := Option.map_eq_some_iff.mp hq
      injection e with e3 e4; subst e3 e4
      have wq := wf.pieces q' (List.mem_of_find?_eq_some found)
      have ⟨b1, b2, _⟩ := stretches_from (facts := s.facts) (a := m.a) (P := bounded s.nvars) s.mem blo bhi (fun p hp => ⟨(wf.pieces p hp).lo, bounded_add (wf.pieces p hp).lo (wf.pieces p hp).len⟩) t' mt
      have c := carried_addFacts (rows := [Lin.sub t'.lo q'.lo, Lin.sub q'.hi t'.hi]) (Carried.here H wf)
        (fun f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ entail_sound e1 ρ H.facts) fun hf => List.mem_singleton.mp hf ▸ entail_sound e2 ρ H.facts)
        (fun f hf => (List.mem_cons.mp hf).elim (fun e => e ▸ bounded_sub b1 wq.lo) fun hf => List.mem_singleton.mp hf ▸ bounded_sub (bounded_add wq.lo wq.len) b2)
      exact ⟨ρ, c, fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨blo, bhi, fit⟩, fun all => all _ (List.mem_singleton.mpr rfl)⟩
    obtain ⟨parts, _, h1, h⟩ := V.bind_ok h
    have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
    have from_ := stretches_from (facts := s'.facts) (a := m.a) (P := bounded s'.nvars) s'.mem blo bhi fun p hp => ⟨(wf.pieces p hp).lo, bounded_add (wf.pieces p hp).lo (wf.pieces p hp).len⟩
    obtain ⟨s1, s2⟩ := stretches_sound (a := m.a) H.facts s'.mem lo hi
    have each := fun {t : Stretch} {owed : List Owed} {i r' : Items} (mt : t ∈ stretches s'.facts m.a s'.mem lo hi) (ht : m.stretch ctx s' t i = .ok (owed, r')) =>
      Listed.stretch_sound E ht H wf ok (from_ t mt).1 (from_ t mt).2.1 (Int.le_trans (s1 t mt).2.1 fit) (from_ t mt).2.2 (s1 t mt).2.2
    refine ⟨ρ, Carried.here H wf, fun o ho => ?_, fun all j g1 g2 => ?_⟩
    · obtain ⟨l, hl, ho⟩ := List.mem_flatten.mp ho
      obtain ⟨t, mt, i, r', ht⟩ := mapV_from h1 l hl
      exact (each mt ht).1 o ho
    · obtain ⟨t, mt, k1, k2⟩ := s2 _ g1 g2
      obtain ⟨l, hl, i, r', ht⟩ := mapV_ok h1 t mt
      exact (each mt ht).2 (fun o ho => all o (List.mem_flatten.mpr ⟨l, hl, ho⟩)) j k1 k2
  | alike f args j =>
    simp only [Listed.show1] at h
    vsplit at h
    · exact (refuse_ok h).elim
    · next params x b n' eb he =>
      obtain ⟨owed', _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      have facts := symEnsureRangePoint_facts h1
      refine ⟨ρ, Carried.here H wf, fun o ho => by obtain ⟨_, _, rfl⟩ := facts o ho; trivial, fun all params' x' b' n'' eb' he' k v hk small el => ?_⟩
      rw [he] at he'; injection he' with he'; injection he' with e1 he'; injection he' with e2 he'; injection he' with e3 he'; subst e1 e2 e3
      exact symEnsureRangePoint_sound E h1 H wf ow.1 hk (fun a ha => (ow.2 a ha).1) (fun a ha => (ow.2 a ha).2.1) (fun a ha => (ow.2 a ha).2.2) ok.bounded ok.valid small el all
  | fact within goal =>
    cases within with
    | some w =>
      simp only [Listed.show1] at h
      obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      refine ⟨ρ, Carried.here H wf, (fun _ m => nomatch m), fun _ ρ' Hw Ww gb gv => ?_⟩
      obtain ⟨_, c, g⟩ := specGoal_sound E SPEC_FUEL h1 Hw Ww gb gv
      exact SFact.holds_agree gb (Agree.symm c.agree) g
    | none =>
      simp only [Listed.show1] at h
      obtain ⟨s1, _, h1, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
      obtain ⟨ρ', c, g⟩ := specGoal_sound E SPEC_FUEL h1 H wf ow.1 ow.2
      exact ⟨ρ', c, (fun _ m => nomatch m), fun _ => g⟩
  | element j =>
    simp only [Listed.show1] at h
    obtain ⟨⟨n0, s1⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨⟨res, s2⟩, _, h2, h⟩ := V.bind_ok h
    obtain ⟨ins, ρ1, c1, bn, en⟩ := loadIn_sound E _ h1 H wf (bounded_add (bounded_const _ _) (bounded_scale _ ow)) pos
    rw [ev_add, ev_const, ev_scale] at en
    have hb : EnvB s1.nvars ((m.x, .lin j) :: m.params.zip m.args) := fun kv hkv => by
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact bounded_mono c1.mono ow
      · exact SVal.bounded_mono c1.mono (ok.bounded kv.2 (mem_zip_right hkv))
    have hv : EnvV ctx s0 ρ1 ((m.x, .lin j) :: m.params.zip m.args) := fun kv hkv => by
      rcases List.mem_cons.mp hkv with rfl | hkv
      · trivial
      · exact (SVal.valid_agree (ok.bounded kv.2 (mem_zip_right hkv)) c1.agree).mp (ok.valid kv.2 (mem_zip_right hkv))
    obtain ⟨ρ2, c2, sem, bd, rv⟩ := seval_sound_v E _ m.b h2 c1.holds c1.wf hb hv
    have c12 := c1.then c2
    -- where the element's value is what was read, it stands there
    have done : ∀ {ρ3 : Nat → Int} {s3 : Sym}, Carried ctx s0 ρ2 s2 ρ3 s3 st → Value ctx.defs (semEnv ctx s0 ρ2 ((m.x, .lin j) :: m.params.zip m.args)) m.b (.int (ev ρ1 n0)) →
        ∀ k : Nat, ev ρ3 j = k → m.right ctx s0 ρ3 st k := fun {ρ3 s3} c3 val k hk => by
      have c13 := c12.then c3
      rw [← ev_agree ow c13.agree] at hk
      refine ⟨_, ?_, rfl⟩
      unfold ElemAt
      rw [en, hk, ← Int.natCast_mul] at val
      have e : semEnv ctx s0 ρ2 ((m.x, .lin j) :: m.params.zip m.args) = (m.x, .int k) :: m.params.zip (m.args.map (semv ctx s0 ρ3)) := by
        simp only [semEnv, List.map, semv]
        rw [← ev_agree ow c12.agree, hk, ← semEnv, semEnv_zip]
        congr 2
        exact List.map_congr_left fun a ha => (semv_agree (ok.bounded a ha) c12.agree).symm.trans (semv_agree (ok.bounded a ha) c13.agree)
      rw [e] at val; exact val
    have bn2 := bounded_mono c2.mono bn
    cases res with
    | tail c hi =>
      dsimp only at h
      vsplit at h
      · have := V.pure_ok h; injection this with h3 _; injection h3 with h3 h4; subst h3 h4
        refine ⟨ρ2, c12, fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨⟨bd, bn2⟩, rv⟩, fun all => ?_⟩
        have g := (all _ (List.mem_singleton.mpr rfl)).2
        rw [← ev_agree bn c2.agree] at g
        exact done (Carried.here c2.holds c2.wf) ((sem.1 _).mpr g)
      · obtain ⟨⟨v, s3⟩, _, h3, h⟩ := V.bind_ok h
        dsimp only at h
        obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h4 _; injection h4 with h4 h5; subst h4 h5
        obtain ⟨ρ3, c3, val, bv⟩ := numberV_sound (opener_sound E DEEP) c2.holds c2.wf h3 sem bd rv
        have p1 := entail_sound g1 ρ3 c3.holds.facts; have p2 := entail_sound g2 ρ3 c3.holds.facts
        rw [ev_sub] at p1 p2
        have same : ev ρ3 n0 = ev ρ3 v := by omega
        refine ⟨ρ3, c12.then c3, (fun _ m => nomatch m), fun _ => done c3 ?_⟩
        rw [ev_agree bn c2.agree, ev_agree bn2 c3.agree, same]; exact val
    | val sv =>
      cases sv with
      | lin v =>
        dsimp only at h
        obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h4 _; injection h4 with h4 h5; subst h4 h5
        have p1 := entail_sound g1 ρ2 c2.holds.facts; have p2 := entail_sound g2 ρ2 c2.holds.facts
        rw [ev_sub] at p1 p2
        refine ⟨ρ2, c12, (fun _ m => nomatch m), fun _ => done (Carried.here c2.holds c2.wf) ?_⟩
        rw [ev_agree bn c2.agree, show ev ρ2 n0 = ev ρ2 v by omega]; exact sem
      | _ => exact (refuse_ok h).elim
    | _ => exact (refuse_ok h).elim

/-- All that is owed is shown, and is so. -/
theorem showsIn_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {m : Listed} {st : State} : ∀ (fuel : Nat) {owed : List Owed} {s s' : Sym}
    {items rest : Items} {ρ : Nat → Int}, showsIn ctx m fuel owed s items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → m.Ok ctx s0 ρ s.nvars →
    (∀ o ∈ owed, o.wf ctx s0 ρ s.nvars m) → ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ o ∈ owed, o.holds ctx s0 ρ' st m
  | 0, owed, s, s', items, rest, ρ, h, H, wf, _, _ => by
    simp only [showsIn] at h
    split at h
    next e =>
      have := V.pure_ok h; injection this with h1 _; subst h1
      exact ⟨ρ, Carried.here H wf, fun _ m => by rw [List.isEmpty_iff.mp e] at m; exact nomatch m⟩
    next => exact (refuse_ok h).elim
  | fuel + 1, owed, s, s', items, rest, ρ, h, H, wf, ok, hw => by
    simp only [showsIn] at h
    induction owed generalizing s items ρ with
    | nil =>
      simp only [fold] at h
      have := V.pure_ok h; injection this with h1 _; subst h1
      exact ⟨ρ, Carried.here H wf, fun _ m => nomatch m⟩
    | cons o more ih =>
      simp only [fold] at h
      obtain ⟨s2, _, h1, h⟩ := V.bind_ok h
      obtain ⟨⟨new, s1⟩, _, h1, h2⟩ := V.bind_ok h1
      have wo := hw o (List.mem_cons_self ..)
      obtain ⟨ρ1, c1, w1, g1⟩ := Listed.show1_sound E h1 H wf ok wo
      have ok1 := ok.agree c1.agree c1.mono
      obtain ⟨ρ2, c2, g2⟩ := showsIn_sound E fuel h2 c1.holds c1.wf ok1 w1
      have c12 := c1.then c2
      have ok2 := ok.agree c12.agree c12.mono
      obtain ⟨ρ3, c3, g3⟩ := ih _ _ _ h c12.holds c12.wf ok2 fun o' ho' => Owed.wf_agree c12.agree c12.mono (hw o' (List.mem_cons_of_mem _ ho'))
      refine ⟨ρ3, c12.then c3, List.forall_mem_cons.mpr ⟨?_, g3⟩⟩
      have now := Owed.holds_agree ok1.bounded c2.agree (Owed.wf_agree c1.agree c1.mono wo) (g1 fun x hx => Owed.wf_back ok1.bounded c2.agree (w1 x hx) (g2 x hx))
      exact Owed.holds_agree ok2.bounded c3.agree (Owed.wf_agree c12.agree c12.mono wo) now

/-- Where every element stands at its place, the run holds what the definition gives. -/
theorem Listed.body {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {st : State} {m : Listed} {name : String} {w r n nv : Nat} (ok : m.Ok ctx s0 ρ nv) (ha : m.a = .out w) (ho : m.o = 0)
    (hw : ctx.contract.outs[w]? = some (name, r, n))
    (all : ∀ j, j < m.hi → m.right ctx s0 ρ st j) {d : Def} (hd : findDef ctx.defs m.f = some d) :
    Value ctx.defs (d.params.zip (m.args.map (semv ctx s0 ρ))) d.body (.bytes ((List.range (m.hi * m.eb)).map fun j => (st.mem (s0.reg r + j)).val)) := by
  obtain ⟨_, _, heb, d', hd', hp, _, hbody⟩ := eachOfStrided_spec ok.made
  rw [hd] at hd'; injection hd' with hd'; subst hd'
  rw [hp]
  refine eachOfStrided_body_value st.mem (s0.reg r) heb hbody fun j hj => ?_
  obtain ⟨v, el, hv⟩ := all j hj
  have : m.a.addr ctx s0 (m.o + (m.eb * j : Nat)) = s0.reg r + j * m.eb := by simp only [ha, ho, Area.addr, Area.base, hw]; rw [Nat.mul_comm]; omega
  rw [this] at hv; rw [hv]; exact el

/-! ### What an array holds, as one value -/

theorem Piece.num?_mem {p : Piece} {r : Row} (h : p.num? = some r) : Says.num r ∈ p.says := by
  obtain ⟨y, my, hy⟩ := List.exists_of_findSome?_eq_some h
  cases y with
  | num _ => injection hy with hy; subst hy; exact my
  | _ => cases hy

/-- The value that some bytes are said to be: each of its bytes is the one that the newest piece there says. (That is said of the pieces and not of memory,
because the value under a byte written later is no longer what memory holds.) -/
theorem valueAt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} (hf : ∀ f ∈ s.facts, f.holds ρ) {a : Area} {lo : Row} {n : Nat} {one : Bool} {T : List Node} {nv t : Nat}
    (blo : bounded nv lo) : ∀ {ps : List Piece} {v : SVal} {q : Bool}, valueAt ctx s a lo n one ps = some (v, q) → (∀ p ∈ ps, p.good ctx s0 ρ) → (∀ p ∈ ps, p.wf nv t) →
    v.valid ctx s0 ρ ∧ v.bounded nv ∧ mutValLen ctx v = some n ∧ ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ bs.length = n ∧
      ∀ k : Nat, k < n → ∃ p, newest ρ a (ev ρ lo + k) ps = some p ∧ p.says ≠ [] ∧ (q = true → p.quiet = true) ∧
        ∀ c, (∀ y ∈ p.says, y.so ctx s0 ρ T (ev ρ p.lo) (ev ρ lo + k) c) → bs[k]? = some c
  | [], _, _, h, _, _ => nomatch h
  | p :: older, v, q, h, good, wf => by
    have goodO : ∀ p ∈ older, p.good ctx s0 ρ := fun p hp => good p (List.mem_cons_of_mem _ hp)
    have wfO : ∀ p ∈ older, p.wf nv t := fun p hp => wf p (List.mem_cons_of_mem _ hp)
    have gp := good p (List.mem_cons_self ..); have wp := wf p (List.mem_cons_self ..)
    unfold valueAt at h
    dsimp only at h
    split at h
    · next hno =>
      obtain ⟨g1, g2, g3, bs, g4, g5, g6⟩ := valueAt_sound hf blo h goodO wfO
      refine ⟨g1, g2, g3, bs, g4, g5, fun k hk => ?_⟩
      obtain ⟨p', e, g⟩ := g6 k hk
      have no : ¬ p.has ρ a (ev ρ lo + k) := fun hx => by
        rcases Bool.or_eq_true .. ▸ hno with h1 | h1
        · exact absurd hx.1 (by simpa using h1)
        · exact Piece.apart_sound h1 hf (by omega) (by rw [ev_add, ev_const]; omega) hx
      exact ⟨p', by rw [newest_cons_not no]; exact e, g⟩
    · next hno =>
      have area : p.area = a := by simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at hno; exact hno.1
      split at h
      · next hc =>
        obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ hc
        have elo : p.lo = lo := Lin.same_iff.mp c1
        have elen := ev_isConst (ρ := ρ) (beq_iff_eq.mp c2)
        obtain ⟨v', hv', h⟩ := Option.map_eq_some_iff.mp h
        injection h with e1 e2; subst e1 e2
        have mv : v' ∈ (p.values s.facts).filterMap fun (v, st) => if Lin.same st lo && mutValLen ctx v == some n then some v else none := by
          have pick : ∀ {x y : Option SVal}, (x <|> y) = some v' → x = some v' ∨ y = some v' := fun {x y} h => by cases x with | none => exact Or.inr h | some _ => exact Or.inl h
          have seen : ∀ {c : Bool} {f : SVal → Bool} {l : List SVal}, (if c = true then l.find? f else none) = some v' → v' ∈ l := fun {c f l} h => by
            split at h
            · exact List.mem_of_find?_eq_some h
            · cases h
          rcases pick hv' with h | h
          · exact (seen h :)
          · rcases pick h with h | h
            · exact (List.mem_of_find?_eq_some h :)
            · exact (seen h :)
        obtain ⟨⟨v1, st⟩, m1, h1⟩ := List.mem_filterMap.mp mv
        dsimp only at h1
        split at h1
        · next hl =>
          injection h1 with h1; subst h1
          obtain ⟨l1, l2⟩ := Bool.and_eq_true .. ▸ hl
          have est : st = lo := Lin.same_iff.mp l1
          have len := beq_iff_eq.mp l2
          obtain ⟨ne, valid, w, says⟩ := Piece.values_sound m1 hf gp
          obtain ⟨bs, hbl, _, hbs⟩ := SVal.mut_bytes len valid
          refine ⟨valid, (w wp).1, len, bs, hbs, hbl, fun k hk => ⟨p, newest_cons_has ⟨area, by rw [elo]; omega, by rw [Piece.ev_hi, elo, elen]; omega⟩, ne, id, fun c hc => ?_⟩⟩
          have := says hc bs hbs k (by rw [est]; omega) _ (List.getElem?_eq_getElem (by omega))
          rw [this]; exact List.getElem?_eq_getElem (by omega)
        · cases h1
      · split at h
        · next hc =>
          obtain ⟨hc, c3⟩ := Bool.and_eq_true .. ▸ hc; obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ hc
          have elen := ev_isConst (ρ := ρ) (beq_iff_eq.mp c1)
          have o1 := atOnce_sound c2 hf; have o2 := atOnce_sound c3 hf
          rw [ev_sub] at o1 o2; rw [Piece.ev_hi, elen, ev_add, ev_const] at o2
          split at h
          · next r base q' hr hv =>
            split at h
            · next hp255 =>
              injection h with h; injection h with e1 e2; subst e1 e2
              have mr := Piece.num?_mem hr
              have r255 := plain_sound hp255 ρ hf; rw [ev_sub, ev_const] at r255
              have r0 : 0 ≤ ev ρ r := (gp _ mr).1
              obtain ⟨g1, g2, g3, bs, g4, g5, g6⟩ := valueAt_sound hf blo hv goodO wfO
              have eo : ev ρ (Lin.sub p.lo lo) = ev ρ p.lo - ev ρ lo := ev_sub ..
              refine ⟨by simp only [SVal.valid, g3]; exact ⟨g1, by omega, by omega, r0, by omega⟩, ⟨g2, bounded_sub wp.lo blo, wp.says _ mr⟩, by simp only [mutValLen]; exact g3,
                bs.set (ev ρ (Lin.sub p.lo lo)).toNat (ev ρ r).toNat, by simp only [semv, g4, Val.bytes]; congr 1; rw [List.map_set, Int.toNat_of_nonneg r0],
                by rw [List.length_set]; exact g5, fun k hk => ?_⟩
              by_cases hx : ev ρ lo + k = ev ρ p.lo
              · refine ⟨p, newest_cons_has ⟨area, by omega, by rw [Piece.ev_hi, elen]; omega⟩, List.ne_nil_of_mem mr, fun h => (Bool.and_eq_true .. ▸ h).1, fun c hc => ?_⟩
                have := hc _ mr
                simp only [Says.so] at this
                rw [this, show (ev ρ lo + (k : Int) - ev ρ p.lo).toNat = 0 by omega, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega),
                  show (ev ρ (Lin.sub p.lo lo)).toNat = k by omega, List.getElem?_set_self (by omega)]
              · obtain ⟨p', e, ne, hq, g⟩ := g6 k hk
                refine ⟨p', by rw [newest_cons_not fun h => hx (by have h1 := h.2.1; have h2 := h.2.2; rw [Piece.ev_hi, elen] at h2; omega)]; exact e, ne, fun h => hq (Bool.and_eq_true .. ▸ h).2, fun c hc => ?_⟩
                rw [List.getElem?_set_ne (by omega)]; exact g c hc
            · cases h
          · cases h
        · cases h

/-- The value that some bytes of an area are said to be is what memory holds there. -/
theorem Holds.valueAt {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {a : Area} {lo : Row}
    {n : Nat} {one : Bool} (blo : bounded s.nvars lo) {v : SVal} {q : Bool} (h : valueAt ctx s a lo n one s.mem = some (v, q)) :
    v.valid ctx s0 ρ ∧ v.bounded s.nvars ∧ mutValLen ctx v = some n ∧ ∃ bs, semv ctx s0 ρ v = .bytes bs ∧ bs.length = n ∧
      ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ lo + k) ∧ bs[k]? = some (st.mem (a.addr ctx s0 (ev ρ lo + k))).val := by
  obtain ⟨g1, g2, g3, bs, g4, g5, g6⟩ := valueAt_sound (T := s.terms) H.facts blo h H.pieces.good wf.pieces
  refine ⟨g1, g2, g3, bs, g4, g5, fun k hk => ?_⟩
  obtain ⟨p', e, ne, _, g⟩ := g6 k hk
  have so := H.pieces.so a _ p' e
  have area := (newest_mem e).2.1
  exact ⟨area ▸ so.inside (Or.inl ne), g _ (area ▸ so.says)⟩

theorem symEnsureMut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)}
    {e : Ensure} {w r n : Nat} (hw : ctx.contract.outs[w]? = some (e.run, r, n))
    {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (h : symEnsureMut ctx env s e w n items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st')
    (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureMut at h
  split at h
  · exact (refuse_ok h).elim
  · next hrange_ne =>
    have hlo : e.lo = .num 0 := by
      have : (e.lo != .num 0) = false := by
        cases h1 : (e.lo != .num 0) with | false => rfl | true => simp [h1] at hrange_ne
      simpa [bne_iff_ne] using this
    have hhi : e.hi = .num (n : Int) := by
      have : (e.hi != .num (n : Int)) = false := by
        cases h2 : (e.hi != .num (n : Int)) with | false => rfl | true => simp [h2] at hrange_ne
      simpa [bne_iff_ne] using this
    vsplit at h
    · exact (refuse_ok h).elim
    · next mvAct bcAct hlk =>
      obtain ⟨⟨mvSpec, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨hvAct, hbAct, hmlAct, bsAct, hsemAct, hlenAct, hmemAct⟩ := H.valueAt E wf (bounded_const _ _) hlk
      obtain ⟨habB, habV, habL⟩ := peelPuts_base_props hbAct hvAct hmlAct
      obtain ⟨ρ1, c1, hbSpec, hvSpec, hmlSpec, hvalSpec⟩ := evalMut_sound E (.spec _) MUT_FUEL e1 H wf hb hv ⟨habB, habV, habL⟩
      have hsemAct1 : semv ctx s0 ρ1 mvAct = .bytes bsAct := by
        rw [← semv_agree hbAct c1.agree, hsemAct]
      have hvAct1 : mvAct.valid ctx s0 ρ1 := (SVal.valid_agree hbAct c1.agree).mp hvAct
      obtain ⟨bsSpec, _, _, hsemSpec⟩ := SVal.mut_bytes hmlSpec hvSpec
      obtain ⟨ρ2, c2, hbs_eq⟩ := mutEq_sound E h c1.holds c1.wf
        (SVal.bounded_mono c1.mono hbAct) hbSpec hvAct1 hvSpec hmlAct hsemAct1 hlenAct hsemSpec
      have hbsLen : bsSpec.length = n := by rw [← hbs_eq, hlenAct]
      refine ⟨ρ2, c1.then c2, r, n, 0, (n : Int), bsSpec, List.mem_of_getElem? hw, ?_, ?_, ?_,
        by omega, by omega, by omega, ?_⟩
      · rw [hlo]; exact Value.num (by omega)
      · rw [hhi]; exact Value.num (Int.natCast_nonneg n)
      · rw [henv ρ1 c1.agree] at hvalSpec
        simpa only [hsemSpec] using hvalSpec
      · intro k hk
        rw [hmem, Int.toNat_zero, Nat.add_zero]
        have hm := (hmemAct k (by rw [← hbsLen]; exact hk)).2
        rw [hbs_eq, ev_const] at hm
        have ad : (Area.out w).addr ctx s0 (0 + (k : Int)) = s0.reg r + k := by simp only [Area.addr, Area.base, hw]; omega
        rw [ad, List.getElem?_eq_getElem hk] at hm
        injection hm with hm; exact hm.symm

/-- The things of a list are the bytes that stand there. -/
theorem written_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {w : Nat} {lo : Row} {st : State} : ∀ (rows : List Row) {k : Nat} {s s' : Sym} {items rest : Items}
    {ρ : Nat → Int}, written ctx w lo k rows s items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → bounded s.nvars lo → (∀ r ∈ rows, bounded s.nvars r) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ j (hj : j < rows.length), (Area.out w).inside ctx s0 (ev ρ lo + (k + j : Nat)) ∧
      ev ρ rows[j] = (st.mem ((Area.out w).addr ctx s0 (ev ρ lo + (k + j : Nat)))).val
  | [], k, s, s', items, rest, ρ, h, H, wf, _, _ => by
    simp only [written] at h
    have := V.pure_ok h; injection this with h1 _; subst h1
    exact ⟨ρ, Carried.here H wf, fun j hj => absurd hj (by simp)⟩
  | v :: more, k, s, s', items, rest, ρ, h, H, wf, bl, br => by
    simp only [written] at h
    obtain ⟨⟨x, s1⟩, _, h1, h⟩ := V.bind_ok h
    dsimp only at h
    obtain ⟨_, _, g1, h⟩ := V.bind_ok h; obtain ⟨_, _, g2, h⟩ := V.bind_ok h
    obtain ⟨ins, ρ1, c1, bx, ex⟩ := loadIn_sound E _ h1 H wf (bounded_add bl (bounded_const _ _)) (by decide)
    have p1 := entail_sound g1 ρ1 c1.holds.facts; have p2 := entail_sound g2 ρ1 c1.holds.facts
    dsimp only at bx ex
    rw [ev_sub] at p1 p2
    have bv := br v (List.mem_cons_self ..)
    have i0 := ins 0 (by decide)
    rw [Int.ofNat_zero, Int.add_zero, ev_add, ev_const] at i0
    rw [ev_add, ev_const] at ex
    obtain ⟨ρ2, c2, g⟩ := written_sound E more h c1.holds c1.wf (bounded_mono c1.mono bl) fun r hr => bounded_mono c1.mono (br r (List.mem_cons_of_mem _ hr))
    refine ⟨ρ2, c1.then c2, fun j hj => ?_⟩
    cases j with
    | zero =>
      rw [Nat.add_zero]
      refine ⟨i0, ?_⟩
      rw [List.getElem_cons_zero, ev_agree bv c1.agree, show ev ρ1 v = ev ρ1 x by omega, ex]
      simp only [load]; omega
    | succ j =>
      have := g j (by simpa using hj)
      rw [← ev_agree bl c1.agree, show k + 1 + j = k + (j + 1) by omega] at this
      refine ⟨this.1, ?_⟩
      rw [List.getElem_cons_succ, ev_agree (br _ (List.mem_cons_of_mem _ (List.getElem_mem _))) c1.agree]; exact this.2

theorem symEnsureList_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym}
    {e : Ensure} {w r n : Nat} {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (hw : ctx.contract.outs[w]? = some (e.run, r, n))
    (h : symEnsureList ctx env s e w n items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureList at h
  obtain ⟨⟨rows, s1⟩, r1, e1, h⟩ := V.bind_ok h
  obtain ⟨⟨rlo, s2⟩, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨⟨lo, s3⟩, r3, e3, h⟩ := V.bind_ok h
  obtain ⟨⟨rhi, s4⟩, r4, e4, h⟩ := V.bind_ok h
  obtain ⟨⟨hi, s5⟩, r5, e5, h⟩ := V.bind_ok h
  obtain ⟨_, r6, g1, h⟩ := V.bind_ok h
  obtain ⟨_, r7, g2, h⟩ := V.bind_ok h
  obtain ⟨_, r8, g3, h⟩ := V.bind_ok h
  obtain ⟨_, r9, g4, h⟩ := V.bind_ok h
  obtain ⟨ρ1, c1, b1, z1, v1⟩ := slist_sound E LIST env e.value e1 H wf hb hv
  have hb1 : EnvB s1.nvars env := hb.mono c1.mono
  have hv1 : EnvV ctx s0 ρ1 env := hv.agree hb c1.agree
  obtain ⟨ρ2, c2, sem2, bd2, rv2⟩ := seval_sound_v E env e.lo e2 c1.holds c1.wf hb1 hv1
  obtain ⟨ρ3, c3, vlo, blo⟩ := numberV_sound (opener_sound E DEEP) c2.holds c2.wf e3 sem2 bd2 rv2
  have hb3 : EnvB s3.nvars env := hb1.mono (Nat.le_trans c2.mono c3.mono)
  have hv3 : EnvV ctx s0 ρ3 env := hv1.agree hb1 (c2.then c3).agree
  obtain ⟨ρ4, c4, sem4, bd4, rv4⟩ := seval_sound_v E env e.hi e4 c3.holds c3.wf hb3 hv3
  obtain ⟨ρ5, c5, vhi, bhi⟩ := numberV_sound (opener_sound E DEEP) c4.holds c4.wf e5 sem4 bd4 rv4
  have a1 : Agree s.nvars ρ ρ1 := c1.agree
  have a2 : Agree s.nvars ρ ρ2 := Agree.trans c1.mono a1 c2.agree
  have a3 : Agree s.nvars ρ ρ3 := Agree.trans (Nat.le_trans c1.mono c2.mono) a2 c3.agree
  have a4 : Agree s.nvars ρ ρ4 := Agree.trans (Nat.le_trans (Nat.le_trans c1.mono c2.mono) c3.mono) a3 c4.agree
  rw [henv ρ1 a1] at v1
  rw [henv ρ2 a2] at vlo
  rw [henv ρ4 a4] at vhi
  have c35 := c4.then c5
  have c15 := (c2.then c3).then c35
  rw [listOf_agree b1 c15.agree] at v1
  rw [ev_agree blo c35.agree] at vlo
  have g1 := entail_sound g1 ρ5 c5.holds.facts
  have g2 := entail_sound g2 ρ5 c5.holds.facts
  have g3 := entail_sound g3 ρ5 c5.holds.facts
  have g4 := entail_sound g4 ρ5 c5.holds.facts
  simp only [ev_sub, ev_add, ev_const] at g2 g3 g4
  obtain ⟨ρ6, c6, wr⟩ := written_sound E rows h c5.holds c5.wf (bounded_mono c35.mono blo) fun r hr => bounded_mono c15.mono (b1 r hr)
  refine ⟨ρ6, (c1.then c15).then c6, ?_⟩
  unfold Ensure.holds
  refine ⟨r, n, ev ρ5 lo, ev ρ5 hi, listOf ρ5 rows, List.mem_of_getElem? hw, vlo, vhi, v1, g1, ?_, by omega, ?_⟩
  · simp only [listOf, List.length_map]; omega
  · intro k hk
    have hk' : k < rows.length := by simpa [listOf] using hk
    obtain ⟨_, ex⟩ := wr k hk'
    rw [hmem]
    simp only [listOf, List.getElem_map]
    have ad : (Area.out w).addr ctx s0 (ev ρ5 lo + (0 + k : Nat)) = s0.reg r + (ev ρ5 lo).toNat + k := by simp only [Area.addr, Area.base, hw]; omega
    rw [ad] at ex
    rw [ex]; exact (Int.toNat_natCast _).symm

/-- What is so when an `ensures` is begun: nothing is owed, and it holds; or something is owed of a list, and it holds where all of that is so. -/
def EnsureLeft (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (nvars : Nat) (st st' : State) (e : Ensure) : Option (Listed × List Owed) → Prop
  | none => e.holds ctx.contract ctx.defs s0 st'
  | some (m, owed) => m.Ok ctx s0 ρ nvars ∧ (∀ o ∈ owed, o.wf ctx s0 ρ nvars m) ∧
      ((∀ o ∈ owed, o.holds ctx s0 ρ st m) → e.holds ctx.contract ctx.defs s0 st')

/-- **An `ensures`, begun.** Either it is shown and holds of the state at the return (`st'`, whose memory is that of the state `st` the verifier is at), or it is said
what is still owed, and it holds where all of that is so. -/
theorem ensureStart_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym} {e : Ensure} {res : Option (Listed × List Owed)}
    {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (h : ensureStart ctx env s e items = .ok ((res, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnsureLeft ctx s0 ρ' s'.nvars st st' e res := by
  unfold ensureStart at h
  cases hfo : findOutNamed e.run ctx.contract.outs 0 with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some wn =>
    obtain ⟨w, n⟩ := wn
    simp only [hfo] at h
    obtain ⟨r, _, hw⟩ := findOutNamed_spec hfo
    simp only [Nat.sub_zero] at hw
    have plain : (if mutRun ctx w = true then do let s ← symEnsureMut ctx env s e w n; pure (none, s)
          else do let s ← symEnsureList ctx env s e w n; pure (none, s) : V (Option (Listed × List Owed) × Sym)) items = .ok ((res, s'), rest) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnsureLeft ctx s0 ρ' s'.nvars st st' e res := fun h => by
      vsplit at h
      · obtain ⟨s1, _, h1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
        exact symEnsureMut_sound E hw h1 H wf hb hv henv hmem
      · obtain ⟨s1, _, h1, h⟩ := V.bind_ok h
        have := V.pure_ok h; injection this with h2 _; injection h2 with h2 h3; subst h2 h3
        exact symEnsureList_sound E hw h1 H wf hb hv henv hmem
    vsplit at h
    rotate_left
    · vsplit at h
      · next hf => cases hf
      · exact plain h
    vsplit at h
    · obtain ⟨⟨f, vs, s1⟩, _, eres, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, bd1, rv1, hres⟩ := resolveEachCall_sound E DEEP eres H wf hb hv
      rw [henv ρ1 c1.agree] at hres
      dsimp only at h
      cases heach : eachOfStrided ctx f vs.length with
      | none => simp only [heach] at h; exact (refuse_ok h).elim
      | some pxbhe =>
        obtain ⟨params, x, b, hi, eb⟩ := pxbhe
        simp only [heach] at h
        obtain ⟨⟨lo, s5⟩, _, ebd, h⟩ := V.bind_ok h
        vsplit at h
        · exact (refuse_ok h).elim
        · next hn =>
          have := V.pure_ok h; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
          obtain ⟨ρ5, c5, _, _, vlo, vhi⟩ := evalEnsureBounds_sound E env ebd c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
          have c15 := c1.then c5
          rw [henv ρ5 c15.agree] at vlo vhi
          have ok : (⟨.out w, 0, f, vs, params, x, b, hi, eb, hasSeqHeld s'.spec⟩ : Listed).Ok ctx s0 ρ5 s'.nvars :=
            ⟨heach, fun v hv => SVal.bounded_mono c5.mono (bd1 v hv), fun v hv => (SVal.valid_agree (bd1 v hv) c5.agree).mp (rv1 v hv)⟩
          refine ⟨ρ5, c15, ok, fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨bounded_const _ _, bounded_const _ _, by rw [ev_const]; dsimp only; omega⟩, fun all => ?_⟩
          have pos := eachOfStrided_pos heach
          have right := all _ (List.mem_singleton.mpr rfl)
          have same : vs.map (semv ctx s0 ρ1) = vs.map (semv ctx s0 ρ5) := List.map_congr_left fun v hv => semv_agree (bd1 v hv) c5.agree
          rw [same] at hres
          have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) :=
            hres.value fun d hd _ => Listed.body ok rfl rfl hw (fun j hj => right j (by rw [ev_const]; dsimp only; omega) (by
              rw [ev_const]
              have : eb * (j + 1) ≤ eb * hi := Nat.mul_le_mul_left _ hj
              rw [Nat.mul_succ, Nat.mul_comm eb hi] at this
              show 0 + ((eb * j : Nat) : Int) < _; omega)) hd
          unfold Ensure.holds
          refine ⟨r, n, 0, ((hi * eb : Nat) : Int), (List.range (hi * eb)).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
            vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by omega, fun k hk => ?_⟩
          rw [hmem]; simp
    · exact plain h

private theorem slistEach_shape {ctx : Ctx} {env : List (String × SVal)} {x : String} {b : SExpr} :
    ∀ {k n : Nat} {s s' : Sym} {rows : List Row} {items rest : Items},
      slistEach ctx env x b k n s items = .ok ((rows, s'), rest) → s'.shape = s.shape
  | _, 0, _, _, _, _, _, h => by unfold slistEach at h; cases V.pure_ok h; rfl
  | k, n + 1, _, _, _, _, _, h => by
    unfold slistEach at h
    obtain ⟨⟨v, s1⟩, _, hv, h⟩ := V.bind_ok h
    obtain ⟨⟨r, s2⟩, _, hr, h⟩ := V.bind_ok h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h
    obtain ⟨⟨more, s3⟩, _, hm, h⟩ := V.bind_ok h
    cases V.pure_ok h
    exact (slistEach_shape hm).trans ((numberVWith_shape (opener_shape DEEP) hr).trans (seval_shape hv))

theorem slist_shape {ctx : Ctx} :
    ∀ (fuel : Nat) {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {rows : List Row} {items rest : Items},
      slist ctx fuel env s e items = .ok ((rows, s'), rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, _, _, h => by unfold slist at h; exact (refuse_ok h).elim
  | fuel + 1, env, e, s, s', rows, items, rest, h => by
    cases e with
    | list itemsE =>
      unfold slist at h
      obtain ⟨⟨vs, s1⟩, _, hv, h⟩ := V.bind_ok h
      cases vs with
      | list vs => obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; exact seval_shape hv
      | _ => exact (refuse_ok h).elim
    | ifx c a b =>
      unfold slist at h
      obtain ⟨⟨vc, s1⟩, _, hc, h⟩ := V.bind_ok h
      cases vc with
      | val vv =>
        cases vv with
        | bool t =>
          have hbr : s'.shape = s1.shape := by
            cases t <;> (simp only [↓reduceIte, Bool.false_eq_true] at h; exact slist_shape fuel h)
          exact hbr.trans (seval_shape hc)
        | _ => exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | letx x e restE =>
      unfold slist at h
      obtain ⟨⟨v, s1⟩, _, he, h⟩ := V.bind_ok h
      have hm1 := seval_shape he
      cases v with
      | val vv =>
        cases vv with
        | bool _ => exact (refuse_ok h).elim
        | _ =>
          obtain ⟨⟨v', s2⟩, _, hv, h⟩ := V.bind_ok h
          exact ((slist_shape fuel h).trans (argumentV_shape (opener_shape DEEP) hv)).trans hm1
      | _ =>
        obtain ⟨⟨v', s2⟩, _, hv, h⟩ := V.bind_ok h
        exact ((slist_shape fuel h).trans (argumentV_shape (opener_shape DEEP) hv)).trans hm1
    | each b x lo hi =>
      unfold slist at h
      cases lo with
      | num loN =>
        cases loN with
        | ofNat n0 =>
          cases n0 with
          | zero =>
            cases hi with
            | num hiN =>
              change (if decide (0 ≤ hiN) then slistEach ctx env x b 0 hiN.toNat s else refuse "a list is expected") items = .ok ((rows, s'), rest) at h
              cases hhi : decide (0 ≤ hiN)
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
              · simp only [hhi, ↓reduceIte] at h; exact slistEach_shape h
            | _ => exact (refuse_ok h).elim
          | succ _ => exact (refuse_ok h).elim
        | negSucc _ => exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | call f args =>
      unfold slist at h
      obtain ⟨⟨vs, s1⟩, _, ha, h⟩ := V.bind_ok h
      cases vs with
      | list vs =>
        by_cases hlen : (f == "len") = true
        · simp only [hlen, ↓reduceIte] at h; exact (refuse_ok h).elim
        simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hown : own.contains f = true
        · simp only [hown, ↓reduceIte] at h; exact (refuse_ok h).elim
        simp only [hown, Bool.false_eq_true, ↓reduceIte] at h
        cases hd : findDef ctx.defs f with
        | none => simp only [hd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hd] at h
          by_cases hpe : (d.params.length == vs.length) = true
          · simp only [hpe, ↓reduceIte] at h; exact (slist_shape fuel h).trans (seval_shape ha)
          · simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | num _ | name _ | bin _ _ _ | index _ _ | nil | cons _ _ | slice _ _ _ | withx _ _ =>
      unfold slist at h; exact (refuse_ok h).elim

private theorem evalMutArg_shape {ctx : Ctx} {actBase : SVal} {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items}
    (h : evalMutArg ctx actBase s res items = .ok ((v, s'), rest)) : s'.shape = s.shape := by
  unfold evalMutArg at h
  cases res with
  | list _ | bit _ => exact (refuse_ok h).elim
  | val _ => cases V.pure_ok h; rfl
  | tail c hi =>
    have hsc : ∀ {it}, (do let (r, s1) ← heldFor ctx (opener ctx DEEP) false hi s c; pure (SVal.lin r, s1)) it = .ok ((v, s'), rest) → s'.shape = s.shape := by
      intro it hs; obtain ⟨⟨_, s1⟩, _, e1, hs⟩ := V.bind_ok hs; cases V.pure_ok hs; exact heldFor_shape (opener_shape DEEP) e1
    cases hfm : findMutCallIn s.facts c.f c.args actBase with
    | some _ => simp only [hfm] at h; cases V.pure_ok h; rfl
    | none => simp only [hfm] at h; exact hsc h

private theorem evalMutArgList_shape {ctx : Ctx} {actBase : SVal} {env : List (String × SVal)} :
    ∀ {args : SExpr} {s s' : Sym} {vs : List SVal} {items rest : Items},
    evalMutArgList ctx actBase env s args items = .ok ((vs, s'), rest) → s'.shape = s.shape
  | .nil, _, _, _, _, _, h => by unfold evalMutArgList at h; cases V.pure_ok h; rfl
  | .cons a restE, _, _, _, _, _, h => by
    unfold evalMutArgList at h
    obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s3⟩, _, e3, h⟩ := V.bind_ok h
    cases V.pure_ok h
    exact ((evalMutArgList_shape e3).trans (evalMutArg_shape e2)).trans (seval_shape e1)
  | .num _, _, _, _, _, _, h | .name _, _, _, _, _, _, h | .bin _ _ _, _, _, _, _, _, h
  | .ifx _ _ _, _, _, _, _, _, h | .index _ _, _, _, _, _, _, h | .call _ _, _, _, _, _, _, h
  | .list _, _, _, _, _, _, h | .letx _ _ _, _, _, _, _, _, h | .each _ _ _ _, _, _, _, _, _, h
  | .slice _ _ _, _, _, _, _, _, h | .withx _ _, _, _, _, _, _, h => by
    unfold evalMutArgList at h; exact (refuse_ok h).elim

theorem evalMut_shape {ctx : Ctx} {n : Nat} :
    ∀ (mode : MutMode) (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {mv : SVal} {items rest : Items},
    evalMut ctx n mode fuel env s e items = .ok ((mv, s'), rest) → s'.shape = s.shape
  | _, 0, _, _, _, _, _, _, _, h => by simp only [evalMut] at h; exact (refuse_ok h).elim
  | mode, fuel + 1, env, s, s', e, mv, items, rest, h => by
    cases e with
    | name x =>
      simp only [evalMut] at h
      cases hl : env.lookup x with
      | none => simp only [hl] at h; exact (refuse_ok h).elim
      | some v =>
        simp only [hl] at h; split at h
        · cases V.pure_ok h; rfl
        · exact (refuse_ok h).elim
    | letx x rhs body =>
      simp only [evalMut] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases mode with
      | spec _ =>
        obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
        exact ((evalMut_shape (.spec _) fuel h).trans (evalMutArg_shape e2)).trans (seval_shape e1)
      | place _ =>
        obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
        exact ((evalMut_shape (.place _) fuel h).trans (argumentV_shape (opener_shape DEEP) e2)).trans (seval_shape e1)
    | ifx c a b =>
      simp only [evalMut] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases cv with
      | val vv =>
        cases vv with
        | bool _ => exact (evalMut_shape mode fuel h).trans (seval_shape e1)
        | _ => exact (refuse_ok h).elim
      | bit _ =>
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact (evalMut_shape mode fuel h).trans (seval_shape e1)
      | _ => exact (refuse_ok h).elim
    | withx a puts =>
      simp only [evalMut] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      cases pv with
      | list _ =>
        obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h
        exact (seval_shape e2).trans (evalMut_shape _ fuel e1)
      | _ => exact (refuse_ok h).elim
    | call f args =>
      simp only [evalMut] at h
      split at h
      · exact (refuse_ok h).elim
      · cases mode with
        | place allowCall =>
          cases allowCall with
          | false => exact (refuse_ok h).elim
          | true =>
            cases hfd : findDef ctx.defs f with
            | none => simp only [hfd] at h; exact (refuse_ok h).elim
            | some d =>
              simp only [hfd] at h
              obtain ⟨⟨av, s1⟩, _, e1, h⟩ := V.bind_ok h
              cases av with
              | list _ =>
                dsimp only at h
                split at h
                · exact (refuse_ok h).elim
                · cases V.pure_ok h; exact seval_shape e1
              | _ => exact (refuse_ok h).elim
        | spec actBase =>
          cases hfd : findDef ctx.defs f with
          | none => simp only [hfd] at h; exact (refuse_ok h).elim
          | some d =>
            simp only [hfd] at h
            obtain ⟨⟨vs, s1⟩, _, e1, h1⟩ := V.bind_ok h; clear h
            have hm1 := evalMutArgList_shape e1
            split at h1
            · exact (refuse_ok h1).elim
            · cases actBase with
              | mutCall _ _ _ =>
                dsimp only at h1
                split at h1
                · split at h1
                  · cases V.pure_ok h1; exact hm1
                  · split at h1
                    · exact (evalMut_shape (.spec _) fuel h1).trans hm1
                    · obtain ⟨tk, _, _, h2⟩ := V.bind_ok h1
                      cases tk with
                      | none => cases h2
                      | some tok =>
                        cases tok with
                        | tag tnm k =>
                          cases k with
                          | zero =>
                            change ((if (tnm == "held") = true then _ else if (tnm == "open") = true then _ else _) : V _) _ = _ at h2
                            split at h2
                            · obtain ⟨_, _, _, h3⟩ := V.bind_ok h2; cases V.pure_ok h3; exact hm1
                            · split at h2
                              · exact (evalMut_shape (.spec _) fuel h2).trans hm1
                              · exact (refuse_ok h2).elim
                          | succ _ => exact (refuse_ok h2).elim
                        | proof _ | know _ | clear => exact (refuse_ok h2).elim
                · exact (evalMut_shape (.spec _) fuel h1).trans hm1
              | _ => exact (evalMut_shape (.spec _) fuel h1).trans hm1
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ | slice _ _ _ =>
      simp only [evalMut] at h; exact (refuse_ok h).elim

theorem mutEq_shape {ctx : Ctx} {s s' : Sym} {mv1 mv2 : SVal} {items rest : Items}
    (h : mutEq ctx s mv1 mv2 items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold mutEq at h; dsimp only at h
  split at h
  · exact (refuse_ok h).elim
  · split at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
    · have hfold : ∀ (ps : List Row) {s0 s1 : Sym} {it0 it1 : Items},
          fold (fun sCur idx => do
            let (v1, s1) ← readMutByte ctx sCur mv1 idx
            let (v2, s2) ← readMutByte ctx s1 mv2 idx
            entail s2.facts (Lin.sub v1 v2)
            entail s2.facts (Lin.sub v2 v1)
            pure s2) s0 ps it0 = .ok (s1, it1) → s1.shape = s0.shape := by
        intro ps
        induction ps with
        | nil => intro s0 s1 it0 it1 hf; simp only [fold] at hf; cases V.pure_ok hf; rfl
        | cons idx ps ih =>
          intro s0 s1 it0 it1 hf
          simp only [fold] at hf
          obtain ⟨s2, _, estep, hrest⟩ := V.bind_ok hf
          obtain ⟨⟨_, sa⟩, _, e1, estep⟩ := V.bind_ok estep
          obtain ⟨⟨_, sb⟩, _, e2, estep⟩ := V.bind_ok estep
          obtain ⟨_, _, _, estep⟩ := V.bind_ok estep
          obtain ⟨_, _, _, estep⟩ := V.bind_ok estep
          cases V.pure_ok estep
          exact ((ih hrest).trans (readMutByte_shape e2)).trans (readMutByte_shape e1)
      exact hfold _ h

end Ode
