import SoundSpec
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
  | .record _ :: _, _, h => by simp [asList] at h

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
    | letx _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | each _ _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | slice _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | withx _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | record _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | field _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | theNumber _ _ _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
    | thePower _ _ _ => simp only [slist] at h; exact (refuse_ok h).elim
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
    | bin op a b =>
      simp only [slist] at h
      split at h
      next hop =>
        have : op = "++" := by simpa using hop
        subst this
        obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
        obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
        have := V.pure_ok h
        injection this with h1 _
        injection h1 with h1 h2
        subst h1 h2
        obtain ⟨ρ1, c1, b1, z1, v1⟩ := slist_sound E fuel env a e1 H wf hb hv
        have hb1 : EnvB s1.nvars env := hb.mono c1.mono
        have hv1 : EnvV ctx s0 ρ1 env := hv.agree hb c1.agree
        obtain ⟨ρ2, c2, b2, z2, v2⟩ := slist_sound E fuel env b e2 c1.holds c1.wf hb1 hv1
        refine ⟨ρ2, c1.then c2, ?_, ?_, ?_⟩
        · intro r m
          rcases List.mem_append.mp m with m | m
          · exact bounded_mono c2.mono (b1 r m)
          · exact b2 r m
        · intro r m
          rcases List.mem_append.mp m with m | m
          · rw [← ev_agree (b1 r m) c2.agree]; exact z1 r m
          · exact z2 r m
        · rw [semEnv_agree hb1 c2.agree, listOf_agree b1 c2.agree] at v1
          have : listOf ρ2 (x ++ y) = listOf ρ2 x ++ listOf ρ2 y := by simp [listOf]
          rw [this]
          exact Value.bin v1 v2 (by simp [binop, Val.bytes])
      next => exact (refuse_ok h).elim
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
        | lin _ | region _ | slice _ _ _ | seq _ _ _ => exact (refuse_ok h).elim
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

theorem wroteAt_spec {w : Nat} {place : Row} : ∀ {l : List (Nat × Row × Row)} {x : Row}, wroteAt w place l = some x →
    ∃ o, (w, o, x) ∈ l ∧ Lin.isConst (Lin.sub o place) = some 0
  | [], _, h => by simp [wroteAt] at h
  | (w', o, x') :: more, x, h => by
    simp only [wroteAt] at h
    split at h
    next hc =>
      injection h with h
      subst h
      obtain ⟨e1, e2⟩ := hc
      subst e1
      exact ⟨o, List.mem_cons_self .., e2⟩
    next =>
      obtain ⟨o', m, e⟩ := wroteAt_spec h
      exact ⟨o', List.mem_cons_of_mem _ m, e⟩

theorem wroteAtByFacts_spec {facts : List Row} {w : Nat} {place : Row} :
    ∀ {l : List (Nat × Row × Row)} {x : Row}, wroteAtByFacts facts w place l = some x →
      ∃ o, (w, o, x) ∈ l ∧ constOf facts (Lin.sub o place) = some 0
  | [], _, h => by simp [wroteAtByFacts] at h
  | (w', o, x') :: more, x, h => by
    simp only [wroteAtByFacts] at h
    split at h
    next hc =>
      injection h with h
      subst h
      obtain ⟨e1, e2⟩ := hc
      subst e1
      exact ⟨o, List.mem_cons_self .., e2⟩
    next =>
      obtain ⟨o', m, e⟩ := wroteAtByFacts_spec h
      exact ⟨o', List.mem_cons_of_mem _ m, e⟩

theorem wroteAtWith_spec {facts : List Row} {w : Nat} {place : Row} {ρ : Nat → Int}
    (hf : ∀ f ∈ facts, f.holds ρ) {l : List (Nat × Row × Row)} {x : Row}
    (h : wroteAtWith facts w place l = some x) :
    ∃ o, (w, o, x) ∈ l ∧ ev ρ o = ev ρ place := by
  unfold wroteAtWith at h
  cases hs : wroteAt w place l with
  | some x' =>
    simp only [hs, Option.some.injEq] at h
    subst h
    obtain ⟨o, m, e⟩ := wroteAt_spec hs
    have e := ev_isConst (ρ := ρ) e
    simp only [ev_sub] at e
    exact ⟨o, m, by omega⟩
  | none =>
    simp only [hs] at h
    obtain ⟨o, m, e⟩ := wroteAtByFacts_spec h
    have e := constOf_sound e ρ hf
    simp only [ev_sub] at e
    exact ⟨o, m, by omega⟩

/-- The things of a list, each shown to be what is known written at its place. -/
theorem written_sound {facts : List Row} {wrote : List (Nat × Row × Row)} {w : Nat} {lo : Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {k : Nat} {rows : List Row} {items : Items} {r : Unit × Items}, written facts wrote w lo k rows items = .ok r →
      ∀ j (hj : j < rows.length), ∃ o x, (w, o, x) ∈ wrote ∧ ev ρ o = ev ρ lo + ((k + j : Nat) : Int) ∧ ev ρ x = ev ρ rows[j]
  | _, [], _, _, _ => fun j hj => absurd hj (by simp)
  | k, v :: more, items, r, h => by
    simp only [written] at h
    cases hw : wroteAtWith facts w (Lin.add lo (Lin.const (k : Int))) wrote with
    | none => simp only [hw] at h; exact (refuse_ok h).elim
    | some x =>
      simp only [hw] at h
      obtain ⟨_, r1, g1, h⟩ := V.bind_ok h
      obtain ⟨_, r2, g2, h⟩ := V.bind_ok h
      have g1 := entail_sound g1 ρ hf
      have g2 := entail_sound g2 ρ hf
      simp only [ev_sub] at g1 g2
      obtain ⟨o, m, e⟩ := wroteAtWith_spec hf hw
      simp only [ev_add, ev_const] at e
      intro j hj
      cases j with
      | zero => exact ⟨o, x, m, by simp only [Nat.add_zero]; omega, by simp only [List.getElem_cons_zero]; omega⟩
      | succ j =>
        obtain ⟨o', x', m', e1, e2⟩ := written_sound hf h j (by simpa using hj)
        exact ⟨o', x', m', by omega, by simpa using e2⟩

/-! ## A list made thing by thing, and what a place says a loop has written -/

/-- Where each thing of a list made thing by thing has a value, the list has: those values in order. -/
theorem evalEach_of {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (m : Nat → Nat) :
    ∀ (n start : Nat), (∀ j, start ≤ j → j < start + n → Value defs ((x, .int (j : Int)) :: env) b (.int (m j))) →
      ∃ fuel, evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) b) n (start : Int) =
        some ((List.range' start n).map fun j => Val.int (m j))
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, start, h => by
    obtain ⟨f1, h1⟩ := h start (Nat.le_refl _) (by omega)
    obtain ⟨f2, h2⟩ := evalEach_of m n (start + 1) (fun j lo hj => h j (by omega) (by omega))
    refine ⟨max f1 f2, ?_⟩
    simp only [evalEach]
    rw [evalSpec_mono defs f1 h1 _ (Nat.le_max_left _ _)]
    have h2' := evalEach_mono (ev' := fun i => evalSpec defs (max f1 f2) ((x, .int i) :: env) b)
      (fun i v hv => evalSpec_mono defs f2 hv _ (Nat.le_max_right _ _)) n _ h2
    have e : ((start + 1 : Nat) : Int) = (start : Int) + 1 := by omega
    rw [e] at h2'
    rw [h2']
    rfl

/-- The list `[b for x in 0..hi]` has a value where each of its things has: the bytes `m 0`, `m 1`, …. -/
theorem Value.each_bytes {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (m : Nat → Nat) (hi : Nat)
    (h : ∀ j, j < hi → Value defs ((x, .int (j : Int)) :: env) b (.int (m j))) :
    Value defs env (.each b x (.num 0) (.num (hi : Int))) (.bytes ((List.range hi).map m)) := by
  obtain ⟨f, hf⟩ := evalEach_of (defs := defs) (env := env) (x := x) (b := b) m hi 0 (fun j _ hj => h j (by omega))
  have key : ∀ g, 1 ≤ g → evalSpec defs (g + 1) env (.each b x (.num 0) (.num (hi : Int))) =
      (evalEach (fun i => evalSpec defs g ((x, .int i) :: env) b) hi 0).map .list := by
    intro g hg
    have n0 : evalSpec defs g env (.num 0) = some (.int 0) := evalSpec_mono defs 1 (by simp [evalSpec]) g hg
    have nh : evalSpec defs g env (.num (hi : Int)) = some (.int (hi : Int)) := evalSpec_mono defs 1 (by simp [evalSpec]) g hg
    simp only [evalSpec, n0, nh, Int.sub_zero, Int.toNat_natCast]
  refine ⟨f + 1 + 1, ?_⟩
  have hf' := evalEach_mono (ev' := fun i => evalSpec defs (f + 1) ((x, .int i) :: env) b)
    (fun i v hv => evalSpec_mono defs f hv _ (Nat.le_succ _)) hi _ hf
  rw [key (f + 1) (by omega)]
  have z : ((0 : Nat) : Int) = 0 := rfl
  rw [z] at hf'
  rw [hf']
  simp [Val.bytes, List.range_eq_range', List.map_map]

theorem eachOf_spec {ctx : Ctx} {f : String} {n : Nat} {params : List String} {x : String} {b : SExpr} {hi : Nat}
    (h : eachOf ctx f n = some (params, x, b, hi)) :
    (f == "len") = false ∧ own.contains f = false ∧
    ∃ d, findDef ctx.defs f = some d ∧ d.params = params ∧ d.body = .each b x (.num 0) (.num (hi : Int)) ∧ d.params.length = n := by
  unfold eachOf at h
  split at h
  next => cases h
  next hc =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    refine ⟨hc.1, hc.2, ?_⟩
    cases hd : findDef ctx.defs f with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split at h
      next b' x' hi' hbody =>
        split at h
        next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          injection h with h
          injection h with h1 h
          injection h with h2 h
          injection h with h3 h4
          subst h1 h2 h3 h4
          exact ⟨d, rfl, rfl, by rw [hbody, Int.toNat_of_nonneg hcond.2], hcond.1⟩
        next => cases h
      next => cases h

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

theorem filled_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {x : String}
    {b : SExpr} {w : Nat} {lo : Row} {name : String} {r n : Nat} (hw : ctx.contract.outs[w]? = some (name, r, n)) :
    ∀ (count k : Nat) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    filled ctx env x b w lo k count s items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env → bounded s.nvars lo →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
      ∀ t, t < count → Value ctx.defs ((x, .int (ev ρ' lo + ((k + t : Nat) : Int))) :: semEnv ctx s0 ρ' env) b
        (.int (st.mem (s0.reg r + (ev ρ' lo + ((k + t : Nat) : Int)).toNat)))
  | 0, k, s, s', items, rest, ρ, st, h, H, wf, _, _, _ => by
    simp only [filled] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf, fun t ht => absurd ht (by omega)⟩
  | count + 1, k, s, s', items, rest, ρ, st, h, H, wf, hb, hv, bl => by
    simp only [filled] at h
    cases hat : wroteAtWith s.facts w (Lin.add lo (Lin.const (k : Int))) s.wrote with
    | none => simp only [hat] at h; exact (refuse_ok h).elim
    | some byte =>
      simp only [hat] at h
      obtain ⟨⟨res, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨o, mo, eo⟩ := wroteAtWith_spec H.facts hat
      have bhere : bounded s.nvars (Lin.add lo (Lin.const (k : Int))) := bounded_add bl (bounded_const _ _)
      have hb' : EnvB s.nvars ((x, SVal.lin (Lin.add lo (Lin.const (k : Int)))) :: env) := by
        intro nv m
        rcases List.mem_cons.mp m with rfl | m
        · exact bhere
        · exact hb nv m
      have hv' : EnvV ctx s0 ρ ((x, SVal.lin (Lin.add lo (Lin.const (k : Int)))) :: env) := by
        intro nv m
        rcases List.mem_cons.mp m with rfl | m
        · trivial
        · exact hv nv m
      obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E _ b e1 H wf hb' hv'
      obtain ⟨⟨v, s2⟩, r2, e2, h⟩ := V.bind_ok h
      obtain ⟨ρ2, c2, sem2, _⟩ := numberV_sound (opener_sound E DEEP) c1.holds c1.wf e2 sem1 bd1 rv1
      obtain ⟨_, r3, g1, h⟩ := V.bind_ok h
      obtain ⟨_, r4, g2, h⟩ := V.bind_ok h
      have g1 := entail_sound g1 ρ2 c2.holds.facts
      have g2 := entail_sound g2 ρ2 c2.holds.facts
      simp only [ev_sub] at g1 g2
      have c12 := c1.then c2
      obtain ⟨ρ3, c3, rest3⟩ := filled_sound E hw count (k + 1) h c2.holds c2.wf (hb.mono c12.mono) (hv.agree hb c12.agree) (bounded_mono c12.mono bl)
      refine ⟨ρ3, c12.then c3, ?_⟩
      intro t ht
      cases t with
      | succ t =>
        have := rest3 t (by omega)
        have e : k + 1 + t = k + (t + 1) := by omega
        rw [e] at this
        exact this
      | zero =>
        -- the place itself: what was written there is the thing's value
        have sem : Value ctx.defs (semEnv ctx s0 ρ1 ((x, SVal.lin (Lin.add lo (Lin.const (k : Int)))) :: env)) b (.int (ev ρ2 v)) := sem2
        have c23 := c2.then c3
        have envE : semEnv ctx s0 ρ1 ((x, SVal.lin (Lin.add lo (Lin.const (k : Int)))) :: env) =
            (x, Val.int (ev ρ3 lo + ((k + 0 : Nat) : Int))) :: semEnv ctx s0 ρ3 env := by
          show (x, semv ctx s0 ρ1 (SVal.lin (Lin.add lo (Lin.const (k : Int))))) :: semEnv ctx s0 ρ1 env = _
          rw [semEnv_agree (hb.mono c1.mono) c23.agree]
          congr 2
          show Val.int (ev ρ1 (Lin.add lo (Lin.const (k : Int)))) = _
          rw [ev_add, ev_const, ev_agree (bounded_mono c1.mono bl) c23.agree]
          rfl
        rw [envE] at sem
        obtain ⟨name', r', n', q1, q2, q3, q4⟩ := H.wrote w o byte mo
        rw [hw] at q1
        injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
        subst q1 qn
        simp only [ev_add, ev_const] at eo
        have el := ev_agree bl (c12.then c3).agree
        have eb := ev_agree (wf.wrote w o byte mo).2 c12.agree
        have hval : (st.mem (s0.reg r + (ev ρ3 lo + ((k + 0 : Nat) : Int)).toNat) : Int) = ev ρ2 v := by
          have : ev ρ3 lo + ((k + 0 : Nat) : Int) = ev ρ o := by rw [← el]; simp only [Nat.add_zero]; omega
          rw [this, q4]; omega
        rw [← hval] at sem
        exact sem

/-- Semantic relation: `e` in `env` resolves through `0..` forwarding definition calls to `(f', vs')`
where `f'` is an `(each b x 0 hi)` (`0 ≤ hi`) definition. -/
inductive EachResolved (defs : List Def) : List (String × Val) → SExpr → String → List Val → Prop where
  | leaf {env f args d b x hi vs} :
      (f == "len") = false → own.contains f = false →
      findDef defs f = some d → d.params.length = vs.length →
      d.body = .each b x (.num 0) (.num hi) → 0 ≤ hi →
      Values defs env args vs →
      EachResolved defs env (.call f args) f vs
  | step {env f args d g innerArgs vs f' vs'} :
      (f == "len") = false → own.contains f = false →
      findDef defs f = some d → d.params.length = vs.length →
      d.body = .call g innerArgs →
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
    | step _ _ hd2 _ hbody2 _ _ => rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; cases hbody2
  | step _ _ hd _ hbody hvals _ ih =>
    cases h2 with
    | leaf _ _ hd2 _ hbody2 _ _ => rw [hd] at hd2; cases hd2; rw [hbody] at hbody2; cases hbody2
    | step _ _ hd2 _ hbody2 hvals2 hnext2 =>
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
  | step hlen hown hd hplen hbody hvals _ ih =>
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
          obtain ⟨⟨res, s1⟩, _, e1, h⟩ := V.bind_ok h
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
                have hzb := EnvB.zip d.params vs bd1
                have hzv := EnvV.zip d.params vs rv1
                obtain ⟨ρ2, c2, bd2, rv2, hres2⟩ :=
                  resolveEachCall_sound E fuel h c1.holds c1.wf hzb hzv
                have c12 := c1.then c2
                have same12 : vs.map (semv ctx s0 ρ1) = vs.map (semv ctx s0 ρ2) :=
                  List.map_congr_left fun v hv => semv_agree (bd1 v hv) c2.agree
                rw [semEnv_zip] at hres2
                rw [← same12] at hres2
                have sem1' : Values ctx.defs (semEnv ctx s0 ρ2 env) args (vs.map (semv ctx s0 ρ1)) := by
                  rw [← semEnv_agree hb c12.agree, semEnv_agree hb c1.agree]; exact sem1
                exact ⟨ρ2, c12, bd2, rv2, EachResolved.step hfo.1 hfo.2 hd (by simp [hplen]) hbody sem1' hres2⟩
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

private theorem wroteTailCount_le (w : Nat) (wrote : List (Nat × Row × Row)) :
    ∀ hi fuel, wroteTailCount w wrote hi fuel ≤ hi
  | _, 0 => by simp [wroteTailCount]
  | 0, _ + 1 => by simp [wroteTailCount]
  | hi + 1, fuel + 1 => by
    unfold wroteTailCount
    cases wroteAt w (Lin.const (hi : Int)) wrote with
    | none => simp
    | some _ =>
      have ih := wroteTailCount_le w wrote hi fuel
      simp only []
      omega

private theorem wroteHeadCount_le (w : Nat) (wrote : List (Nat × Row × Row)) (hi : Nat) :
    ∀ j fuel, j ≤ hi → j + wroteHeadCount w wrote hi j fuel ≤ hi
  | j, 0, hj => by simp [wroteHeadCount]; omega
  | j, fuel + 1, hj => by
    unfold wroteHeadCount
    split
    next hlt =>
      cases wroteAt w (Lin.const (j : Int)) wrote with
      | none => simp; omega
      | some _ =>
        have ih := wroteHeadCount_le w wrote hi (j + 1) fuel (by omega)
        simp only []
        omega
    next => omega

theorem symEnsureRange_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym}
    {e : Ensure} {items rest : Items} {ρ : Nat → Int} {st st' : State} {w : Nat} {r n : Nat} {rg : RangeF} {vs : List SVal}
    (hw : ctx.contract.outs[w]? = some (e.run, r, n)) (hrange : s.range = some rg)
    (hres : EachResolved ctx.defs (ctx.contract.envAfter s0 st') e.value rg.f (vs.map (semv ctx s0 ρ)))
    (bd1 : ∀ v ∈ vs, v.bounded s.nvars) (rv1 : ∀ v ∈ vs, v.valid ctx s0 ρ)
    (h : symEnsureRange ctx env s e w rg vs items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureRange at h
  have c1 : Carried ctx s0 ρ s ρ s st := Carried.here H wf
  split at h
  next => exact (refuse_ok h).elim
  next hvs =>
    have hvs : vs = rg.args := by simpa using hvs
    cases heach : eachOf ctx rg.f vs.length with
    | none => simp only [heach] at h; exact (refuse_ok h).elim
    | some q =>
      obtain ⟨params, x, b, hi⟩ := q
      simp only [heach] at h
      obtain ⟨⟨lo, s5⟩, _, eb, h2⟩ := V.bind_ok h
      simp only at h2
      generalize htk_def :
        (if (w != rg.w) = true then 0
         else if rg.fromStart = true then wroteTailCount w s5.wrote hi 64
         else wroteHeadCount w s5.wrote hi 0 64) = tailK at h2
      obtain ⟨_, _, g5, h3⟩ := V.bind_ok h2
      split at h3
      next => exact (refuse_ok h3).elim
      next hww =>
      have hww : w = rg.w := by simpa using hww
      obtain ⟨ρ5, c25, _, _, vlo, vhi⟩ := evalEnsureBounds_sound E env eb H wf hb hv
      have c15 := c1.then c25
      have htailLe : tailK ≤ hi := by
        rw [← htk_def]
        split
        · exact Nat.zero_le _
        · split
          · exact wroteTailCount_le w s5.wrote hi 64
          · have := wroteHeadCount_le w s5.wrote hi 0 64 (Nat.zero_le _)
            omega
      have hg5 : if rg.fromStart then ((hi - tailK : Nat) : Int) ≤ ev ρ5 rg.lo else ev ρ5 rg.lo ≤ (tailK : Int) := by
        have hg := holds_iff.mp (entail_sound g5 ρ5 c25.holds.facts)
        cases hfs : rg.fromStart <;> simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hg ⊢
        · simp only [ev_sub, ev_const] at hg; omega
        · simp only [ev_sub, ev_const] at hg; omega
      obtain ⟨name', r', n', params', x', b', hi', q1, q2, q3, q4, q5⟩ :=
        RangeHolds.agree (wf.range _ hrange).1 (wf.range _ hrange).2 c15.agree (H.range _ hrange)
      rw [← hww, hw] at q1
      injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
      subst q1 qn
      rw [← hvs] at q2 q5
      rw [heach] at q2
      injection q2 with q2
      injection q2 with p1 q2; injection q2 with p2 q2; injection q2 with p3 p4
      subst p1 p2 p3 p4
      obtain ⟨_, _, d, hd, hparams, hbody, _⟩ := eachOf_spec heach
      rw [henv ρ5 c15.agree] at vlo vhi
      split at h3
      next htk0 =>
        have htk : tailK = 0 := beq_iff_eq.mp htk0
        have := V.pure_ok h3
        injection this with hs1 _
        subst hs1
        have same : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ5) :=
          List.map_congr_left fun v hv => semv_agree (bd1 v hv) c25.agree
        have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ))) d.body
            (.bytes ((List.range hi).map fun j => (st.mem (s0.reg r + j)).val)) := by
          rw [hbody, hparams, same]
          exact Value.each_bytes (fun j => (st.mem (s0.reg r + j)).val) hi fun j hj =>
            q5 j (by
              have hg5' := hg5
              rw [htk] at hg5'
              cases hfs : rg.fromStart <;> simp only [hfs, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte] at hg5' ⊢ <;> omega) hj
        have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
            (.bytes ((List.range hi).map fun j => (st.mem (s0.reg r + j)).val)) :=
          hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
        refine ⟨ρ5, c15, ?_⟩
        unfold Ensure.holds
        refine ⟨r, n, 0, (hi : Int), (List.range hi).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
          vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by omega, ?_⟩
        intro k hk
        rw [hmem]
        simp
      next =>
        have bvs5 : EnvB s5.nvars (params.zip vs) := (EnvB.zip params vs bd1).mono c25.mono
        have vvs5 : EnvV ctx s0 ρ5 (params.zip vs) :=
          (EnvV.zip params vs rv1).agree (EnvB.zip params vs bd1) c25.agree
        obtain ⟨ρ6, c6, hfill⟩ := filled_sound E hw tailK (if rg.fromStart then hi - tailK else 0) h3
          c25.holds c25.wf bvs5 vvs5 (bounded_const s5.nvars 0)
        have all := c15.then c6
        have ag16 : Agree s.nvars ρ ρ6 := Agree.trans c25.mono c25.agree c6.agree
        have same15 : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ5) :=
          List.map_congr_left fun v hv => semv_agree (bd1 v hv) c25.agree
        have same16 : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ6) :=
          List.map_congr_left fun v hv => semv_agree (bd1 v hv) ag16
        have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ))) d.body
            (.bytes ((List.range hi).map fun j => (st.mem (s0.reg r + j)).val)) := by
          rw [hbody, hparams]
          refine Value.each_bytes (fun j => (st.mem (s0.reg r + j)).val) hi fun j hj => ?_
          cases hfs : rg.fromStart with
          | true =>
            simp only [hfs, ↓reduceIte] at hg5 hfill
            by_cases hlt : j < hi - tailK
            · rw [same15]
              exact q5 j (by simp only [hfs, ↓reduceIte]; omega) hj
            · have ht : j - (hi - tailK) < tailK := by omega
              have hfj := hfill (j - (hi - tailK)) ht
              have hidx : hi - tailK + (j - (hi - tailK)) = j := by omega
              rw [semEnv_zip, ev_const, Int.zero_add, hidx, ← same16] at hfj
              simpa using hfj
          | false =>
            simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hg5 hfill
            by_cases hlt : j < tailK
            · have hfj := hfill j hlt
              rw [semEnv_zip, ev_const, Int.zero_add, Nat.zero_add, ← same16] at hfj
              simpa using hfj
            · rw [same15]
              exact q5 j (by simp only [hfs, Bool.false_eq_true, ↓reduceIte]; omega) hj
        have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
            (.bytes ((List.range hi).map fun j => (st.mem (s0.reg r + j)).val)) :=
          hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
        refine ⟨ρ6, all, ?_⟩
        unfold Ensure.holds
        refine ⟨r, n, 0, (hi : Int), (List.range hi).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
          vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by omega, ?_⟩
        intro k hk
        rw [hmem]
        simp

/-- `symEnsureFilled` is sound: if every output byte `0..hi-1` is known written and matches the body `b`
of the `(each b x 0 hi)` definition `f`, then `e.holds` at return. -/
theorem symEnsureFilled_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {env : List (String × SVal)} {s s' : Sym} {e : Ensure} {w n : Nat} {r : Nat}
    {f : String} {vs : List SVal} {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (hw : ctx.contract.outs[w]? = some (e.run, r, n))
    (hres : EachResolved ctx.defs (ctx.contract.envAfter s0 st') e.value f (vs.map (semv ctx s0 ρ)))
    (bd1 : ∀ v ∈ vs, v.bounded s.nvars) (rv1 : ∀ v ∈ vs, v.valid ctx s0 ρ)
    (h : symEnsureFilled ctx env s e w n f vs items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st')
    (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureFilled at h
  have c1 : Carried ctx s0 ρ s ρ s st := Carried.here H wf
  cases heach : eachOf ctx f vs.length with
  | none => simp only [heach] at h; exact (refuse_ok h).elim
  | some pxbh =>
    obtain ⟨params, x, b, hi⟩ := pxbh
    simp only [heach] at h
    obtain ⟨⟨lo, s5⟩, _, eb, h⟩ := V.bind_ok h
    split at h
    next => exact (refuse_ok h).elim
    next hhin =>
      have hhi_le : hi ≤ n := Nat.le_of_not_lt hhin
      obtain ⟨ρ5, c25, blo5, lo0_5, vlo, vhi⟩ := evalEnsureBounds_sound E env eb H wf hb hv
      have c15 := c1.then c25
      have bvs5 : EnvB s5.nvars (params.zip vs) := (EnvB.zip params vs bd1).mono c25.mono
      have vvs5 : EnvV ctx s0 ρ5 (params.zip vs) :=
        (EnvV.zip params vs rv1).agree (EnvB.zip params vs bd1) c25.agree
      obtain ⟨ρ6, c6, hfill⟩ := filled_sound E hw hi 0 h c25.holds c25.wf bvs5 vvs5 blo5
      have all := c15.then c6
      rw [henv ρ5 c15.agree] at vlo vhi
      have ag16 : Agree s.nvars ρ ρ6 := Agree.trans c25.mono c25.agree c6.agree
      have lo0 : ev ρ6 lo = 0 := by rw [← ev_agree blo5 c6.agree]; exact lo0_5
      obtain ⟨_, _, d, hd, hparams, hbody, _⟩ := eachOf_spec heach
      have same : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ6) :=
        List.map_congr_left fun v hv => semv_agree (bd1 v hv) ag16
      have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ))) d.body
          (.bytes ((List.range hi).map fun j => (st.mem (s0.reg r + j)).val)) := by
        rw [hbody, hparams, same]
        refine Value.each_bytes (fun j => (st.mem (s0.reg r + j)).val) hi fun j hj => ?_
        have hfj := hfill j hj
        rw [semEnv_zip, lo0] at hfj
        simpa using hfj
      have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
          (.bytes ((List.range hi).map fun j => (st.mem (s0.reg r + j)).val)) :=
        hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
      refine ⟨ρ6, all, ?_⟩
      unfold Ensure.holds
      refine ⟨r, n, 0, (hi : Int), (List.range hi).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
        vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by omega, ?_⟩
      intro k hk
      rw [hmem]
      simp

private theorem bumpFresh {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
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
  refine ⟨ag, ?_, ?_⟩
  · refine ⟨H'.entry, H'.data, H'.reg, H'.small, H'.zf, H'.cf, H'.frame, H'.frameW, H'.frameB, H'.frameRuns,
      ?_, H'.bytes, ?_, H'.mem, H'.wrote, H'.words, H'.known, H'.range, H'.vecIntact⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hfh r hr
      · exact H'.facts r hr
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hsh f hf
      · exact H'.spec f hf
  · refine ⟨Nat.le_trans wf.base le, fun r hr => bounded_mono le (wf.reg r hr),
      Flag.bounded_mono le wf.zf, Flag.bounded_mono le wf.cf,
      fun o v m => bounded_mono le (wf.frame o v m),
      wf.frameW,
      fun o v m => bounded_mono le (wf.frameB o v m),
      fun fr m => FrameRun.bounded_mono le (wf.frameRuns fr m),
      ?_, fun k o v m => ⟨Nat.lt_of_lt_of_le (wf.bytes k o v m).1 le, bounded_mono le (wf.bytes k o v m).2⟩,
      ?_, fun w o v m => ⟨bounded_mono le (wf.wrote w o v m).1, bounded_mono le (wf.wrote w o v m).2⟩,
      wf.words.mono rfl rfl rfl le,
      fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
      fun r0 hr0 => ⟨bounded_mono le (wf.range r0 hr0).1, fun v mv => SVal.bounded_mono le ((wf.range r0 hr0).2 v mv)⟩⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hfb r hr
      · exact bounded_mono le (wf.facts r hr)
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hsb f hf
      · exact SFact.bounded_mono le (wf.spec f hf)

private theorem checkRangeArgsNonneg_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) :
    ∀ {args : List SVal} {it rest : Items}, checkRangeArgsNonneg s args it = .ok ((), rest) →
      ∀ a ∈ args, match a with | .lin r => 0 ≤ ev ρ r | .seq _ _ _ => False | _ => True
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
    | seq _ _ _ =>
      simp only at h
      obtain ⟨_, _, h1, _⟩ := V.bind_ok h
      exact (refuse_ok h1).elim
    | region _ | slice _ _ _ | bool _ =>
      simp only at h
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact checkRangeArgsNonneg_sound H h x hx

/-- `symEnsureRangeEquiv` is sound: if a completed written range `rg` covers `[0..hiE)` of output run `w`
and the written comprehension body equals the required comprehension body for a fresh universal byte index
`0 ≤ idx < hiE`, then `e.holds` at return. -/
theorem symEnsureRangeEquiv_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {env : List (String × SVal)} {s s' : Sym} {e : Ensure} {w n : Nat} {r : Nat}
    {rg : RangeF} {f : String} {vs : List SVal} {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (hw : ctx.contract.outs[w]? = some (e.run, r, n))
    (hres : EachResolved ctx.defs (ctx.contract.envAfter s0 st') e.value f (vs.map (semv ctx s0 ρ)))
    (bd1 : ∀ v ∈ vs, v.bounded s.nvars) (rv1 : ∀ v ∈ vs, v.valid ctx s0 ρ)
    (hrange : s.range = some rg) (hrgw : rg.w = w) (hrgfs : rg.fromStart = true)
    (h : symEnsureRangeEquiv ctx env s e w n rg f vs items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st')
    (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsureRangeEquiv at h
  let s1 := s
  let ρ1 := ρ
  have c1 : Carried ctx s0 ρ s ρ1 s1 st := Carried.here H wf
  have hb1 : EnvB s1.nvars env := hb
  have hv1 : EnvV ctx s0 ρ1 env := hv
  cases heachE : eachOf ctx f vs.length with
  | none => simp only [heachE] at h; exact (refuse_ok h).elim
  | some qE =>
    cases heachR : eachOf ctx rg.f rg.args.length with
    | none => simp only [heachE, heachR] at h; exact (refuse_ok h).elim
    | some qR =>
      obtain ⟨paramsE, xE, bE, hiE⟩ := qE
      obtain ⟨paramsR, xR, bR, hiR⟩ := qR
      simp only [heachE, heachR] at h
      split at h
      · exact (refuse_ok h).elim
      next hlenOk =>
        have hlenOk' : hiE = hiR ∧ hiE ≤ n := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hlenOk
          omega
        obtain ⟨hEqHi, hHiLe⟩ := hlenOk'
        subst hEqHi
        obtain ⟨_, _, hnnV, h⟩ := V.bind_ok h
        have hnnAll := checkRangeArgsNonneg_sound c1.holds hnnV
        obtain ⟨⟨_, s2⟩, _, eb, h⟩ := V.bind_ok h
        obtain ⟨_, _, hloGe, h⟩ := V.bind_ok h
        obtain ⟨ρ2, c2, _, _, vlo, vhi⟩ := evalEnsureBounds_sound E env eb c1.holds c1.wf hb1 hv1
        have c12 := c1.then c2
        rw [henv ρ2 c12.agree] at vlo vhi
        have hlo_ge_hi : (hiE : Int) ≤ ev ρ2 rg.lo := by
          have := entail_sound hloGe ρ2 c2.holds.facts
          simp only [ev_sub, ev_const] at this; omega
        have hrg_b := wf.range rg hrange
        have hrg2 := RangeHolds.agree hrg_b.1 hrg_b.2 c12.agree (H.range rg hrange)
        obtain ⟨name', r', n', paramsR', xR', bR', hiR', q1, q2, q3, q4, q5⟩ := hrg2
        rw [hrgw, hw] at q1
        injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
        subst q1 qn
        rw [heachR] at q2
        injection q2 with q2; injection q2 with p1 q2; injection q2 with p2 q2; injection q2 with p3 p4
        subst p1 p2 p3 p4
        have hEachPt : ∀ j : Nat, j < hiE →
            Value ctx.defs ((xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ1))) bE (.int (st.mem (s0.reg r + j))) := by
          intro j hj
          split at h
          next h0 =>
            have : hiE = 0 := by simpa using h0
            omega
          next hne0 =>
              have hidx_b : bounded (s2.nvars + 1) (Lin.var s2.nvars) := bounded_var (Nat.lt_succ_self _)
              have hhi_b : bounded (s2.nvars + 1) (Lin.sub (Lin.const ((hiE : Int) - 1)) (Lin.var s2.nvars)) :=
                bounded_sub (by simp [bounded, Lin.const]) hidx_b
              obtain ⟨ag1, H1, wf1⟩ := bumpFresh c2.holds c2.wf (j : Int)
                [Lin.var s2.nvars, Lin.sub (Lin.const ((hiE : Int) - 1)) (Lin.var s2.nvars)] []
                (fun _ hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption)
                (fun _ hm => nomatch hm)
                (fun _ hm => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with rfl | rfl
                  · simp [holds_iff, ev_var]
                  · simp [holds_iff, ev_sub, ev_const, ev_var]; omega)
                (fun _ hm => nomatch hm)
              let ρ3 : Nat → Int := fun k => if k = s2.nvars then (j : Int) else ρ2 k
              obtain ⟨⟨resR, s3⟩, _, erR, h⟩ := V.bind_ok h
              have hbR : EnvB (s2.nvars + 1) ((xR, .lin (Lin.var s2.nvars)) :: paramsR.zip rg.args) := by
                intro kv hkv
                rcases List.mem_cons.mp hkv with rfl | hkv
                · exact hidx_b
                · exact SVal.bounded_mono (Nat.le_trans c12.mono (Nat.le_succ _)) (hrg_b.2 kv.2 (mem_zip_right hkv))
              have hvR : EnvV ctx s0 ρ3 ((xR, .lin (Lin.var s2.nvars)) :: paramsR.zip rg.args) := by
                intro kv hkv
                rcases List.mem_cons.mp hkv with rfl | hkv
                · trivial
                · have ha := hnnAll kv.2 (mem_zip_right hkv)
                  cases hkv2 : kv.2 with
                  | seq _ _ _ => simp [hkv2] at ha
                  | _ => simp [SVal.valid]
              have hnnR : EnvNonneg (semEnv ctx s0 ρ3 ((xR, .lin (Lin.var s2.nvars)) :: paramsR.zip rg.args)) := by
                intro kv hkv
                simp only [semEnv, List.map, List.mem_cons] at hkv
                rcases hkv with rfl | hkv
                · simp [semv, Val.nonneg, ev_var, ρ3]
                · rw [← semEnv, semEnv_zip] at hkv
                  obtain ⟨a, ha, heq⟩ := List.mem_map.mp (mem_zip_right hkv)
                  rw [← heq]
                  have hnn := hnnAll a ha
                  have hab : a.bounded s1.nvars := SVal.bounded_mono c1.mono (hrg_b.2 a ha)
                  have ag13 : Agree s1.nvars ρ1 ρ3 := Agree.trans c2.mono c2.agree ag1
                  rw [← semv_agree hab ag13]
                  cases a with
                  | lin r0 => exact hnn
                  | region _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
                  | slice _ _ _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
                  | bool _ => trivial
                  | seq _ _ _ => exact hnn.elim
              have hsemR_eq : semEnv ctx s0 ρ3 ((xR, .lin (Lin.var s2.nvars)) :: paramsR.zip rg.args) =
                  (xR, .int j) :: paramsR.zip (rg.args.map (semv ctx s0 ρ2)) := by
                simp only [semEnv, List.map, semv, ev_var, ρ3, ↓reduceIte]
                congr 1
                rw [← semEnv, semEnv_zip]
                congr 1
                exact List.map_congr_left fun a ha => (semv_agree (SVal.bounded_mono c12.mono (hrg_b.2 a ha)) ag1).symm
              have hvalR : ∃ v, Value ctx.defs (semEnv ctx s0 ρ3 ((xR, .lin (Lin.var s2.nvars)) :: paramsR.zip rg.args)) bR v ∧ v.isScalar := by
                rw [hsemR_eq]
                exact ⟨.int (st.mem (s0.reg r + j)), q5 j (by simp only [hrgfs, ↓reduceIte]; omega) hj, trivial⟩
              obtain ⟨ρ4, c4, semR, bdR, rvR⟩ := sevalAssume_sound_v E _ bR erR H1 wf1 hbR hvR hnnR hvalR
              have hsemR4 : semEnv ctx s0 ρ4 ((xR, .lin (Lin.var s2.nvars)) :: paramsR.zip rg.args) =
                  (xR, .int j) :: paramsR.zip (rg.args.map (semv ctx s0 ρ2)) := by
                rw [← semEnv_agree hbR c4.agree, hsemR_eq]
              rw [hsemR4] at semR
              have hq5j : Value ctx.defs ((xR, .int j) :: paramsR.zip (rg.args.map (semv ctx s0 ρ2))) bR (.int (st.mem (s0.reg r + j))) :=
                q5 j (by simp only [hrgfs, ↓reduceIte]; omega) hj
              have finishE : ∀ (vR : Row) (s4 : Sym) (ρ5 : Nat → Int) (it4 : Items),
                  Carried ctx s0 ρ4 s3 ρ5 s4 st → bounded s4.nvars vR →
                  ev ρ5 vR = (st.mem (s0.reg r + j) : Int) →
                  (do
                    let (resE, s5) ← seval ctx ((xE, .lin (Lin.var s2.nvars)) :: paramsE.zip vs) s4 bE
                    match resE with
                    | .val (.lin vE) => do
                      entail s5.facts (Lin.sub vR vE)
                      entail s5.facts (Lin.sub vE vR)
                      pure s2
                    | .tail cE _ => do
                      let _ ← specGoal ctx 32 s5 (.value cE vR)
                      pure s2
                    | _ => refuse "an `ensures`: list element is no number") it4 = .ok (s', rest) →
                  Value ctx.defs ((xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ1))) bE (.int (st.mem (s0.reg r + j))) := by
                intro vR s4 ρ5 it4 c5 bvR hevVR hcont
                have ag25 : Agree s2.nvars ρ2 ρ5 := Agree.trans (Nat.le_succ _) ag1 (Agree.trans c4.mono c4.agree c5.agree)
                have ag15 : Agree s1.nvars ρ1 ρ5 := Agree.trans c2.mono c2.agree ag25
                have c45_mono : s2.nvars + 1 ≤ s4.nvars := Nat.le_trans c4.mono c5.mono
                have hidx5 : ev ρ5 (Lin.var s2.nvars) = (j : Int) := by
                  rw [← ev_agree hidx_b (Agree.trans c4.mono c4.agree c5.agree)]
                  simp [ev_var]
                obtain ⟨⟨resE, s5⟩, _, erE, hcont⟩ := V.bind_ok hcont
                have hbE : EnvB s4.nvars ((xE, .lin (Lin.var s2.nvars)) :: paramsE.zip vs) := by
                  intro kv hkv
                  rcases List.mem_cons.mp hkv with rfl | hkv
                  · exact bounded_mono c45_mono hidx_b
                  · exact SVal.bounded_mono (Nat.le_trans c2.mono (Nat.le_trans (Nat.le_succ _) c45_mono)) (bd1 kv.2 (mem_zip_right hkv))
                have hvE : EnvV ctx s0 ρ5 ((xE, .lin (Lin.var s2.nvars)) :: paramsE.zip vs) := by
                  intro kv hkv
                  rcases List.mem_cons.mp hkv with rfl | hkv
                  · trivial
                  · exact (SVal.valid_agree (bd1 kv.2 (mem_zip_right hkv)) ag15).mp (rv1 kv.2 (mem_zip_right hkv))
                obtain ⟨ρ6, c6, semE, bdE, rvE⟩ := seval_sound_v E _ bE erE c5.holds c5.wf hbE hvE
                have ag16 : Agree s1.nvars ρ1 ρ6 := Agree.trans (Nat.le_trans c2.mono (Nat.le_trans (Nat.le_succ _) c45_mono)) ag15 c6.agree
                have hsemE6 : semEnv ctx s0 ρ6 ((xE, .lin (Lin.var s2.nvars)) :: paramsE.zip vs) =
                    (xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ1)) := by
                  simp only [semEnv, List.map, semv]
                  rw [← ev_agree (bounded_mono c45_mono hidx_b) c6.agree, hidx5]
                  congr 1
                  rw [← semEnv, semEnv_zip]
                  congr 1
                  exact List.map_congr_left fun a ha => (semv_agree (bd1 a ha) ag16).symm
                rw [hsemE6] at semE
                cases resE with
                | val svE =>
                  cases svE with
                  | lin vE =>
                    simp only at hcont
                    obtain ⟨_, _, ge1, hcont⟩ := V.bind_ok hcont
                    obtain ⟨_, _, ge2, hcont⟩ := V.bind_ok hcont
                    have h1 := entail_sound ge1 ρ6 c6.holds.facts
                    have h2 := entail_sound ge2 ρ6 c6.holds.facts
                    simp only [ev_sub] at h1 h2
                    have heqE : ev ρ6 vE = (st.mem (s0.reg r + j) : Int) := by
                      rw [← ev_agree bvR c6.agree, hevVR] at h1 h2; omega
                    simp only [SRes.sem, semv] at semE
                    rw [heqE] at semE
                    exact semE
                  | _ => simp only at hcont; exact (refuse_ok hcont).elim
                | tail cE _ =>
                  simp only at hcont
                  obtain ⟨_, _, hsg, _⟩ := V.bind_ok hcont
                  have bvR6 : bounded s5.nvars vR := bounded_mono c6.mono bvR
                  obtain ⟨ρ7, c7, hgc⟩ := specGoal_sound E 32 hsg c6.holds c6.wf ⟨bdE, bvR6⟩ rvE
                  simp only [SFact.holds] at hgc
                  have hev7 : ev ρ7 vR = (st.mem (s0.reg r + j) : Int) := by
                    rw [← ev_agree bvR6 c7.agree, ← ev_agree bvR c6.agree, hevVR]
                  rw [hev7] at hgc
                  have hcv6 : CallValue ctx s0 ρ6 cE (.int (st.mem (s0.reg r + j))) := (CallValue_agree bdE c7.agree _).mpr hgc.2
                  exact (semE.1 _).mpr hcv6
                | list _ | bit _ => simp only at hcont; exact (refuse_ok hcont).elim
              cases resR with
              | val sv =>
                cases sv with
                | lin rv =>
                  simp only at h
                  obtain ⟨⟨vR, s4⟩, _, erVR, h⟩ := V.bind_ok h
                  have := V.pure_ok erVR; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
                  have huniq := Value.unique semR hq5j
                  injection huniq with hv_eq
                  exact finishE vR s4 ρ4 _ (Carried.here c4.holds c4.wf) bdR hv_eq h
                | _ =>
                  simp only at h
                  obtain ⟨⟨_, _⟩, _, erVR, _⟩ := V.bind_ok h
                  exact (refuse_ok erVR).elim
              | tail cR hiR' =>
                simp only at h
                obtain ⟨⟨vR, s4⟩, _, erVR, h⟩ := V.bind_ok h
                have := V.pure_ok erVR; injection this with h1 _; injection h1 with h1 h2; subst h1 h2
                have hbv_b : bounded (s3.nvars + 1) (Lin.var s3.nvars) := bounded_var (Nat.lt_succ_self _)
                have h255_b : bounded (s3.nvars + 1) (Lin.sub (Lin.const 255) (Lin.var s3.nvars)) :=
                  bounded_sub (by simp [bounded, Lin.const]) hbv_b
                have hcvR : CallValue ctx s0 ρ4 cR (.int (st.mem (s0.reg r + j))) := (semR.1 _).mp hq5j
                have hblt : (st.mem (s0.reg r + j)).val < 256 := (st.mem (s0.reg r + j)).isLt
                have ag5' : Agree s3.nvars ρ4 (fun k => if k = s3.nvars then ((st.mem (s0.reg r + j)).val : Int) else ρ4 k) :=
                  fun k hk => by simp [Nat.ne_of_lt hk]
                obtain ⟨ag5, H5, wf5⟩ := bumpFresh c4.holds c4.wf ((st.mem (s0.reg r + j)).val : Int)
                  [Lin.var s3.nvars, Lin.sub (Lin.const 255) (Lin.var s3.nvars)]
                  [.value cR (Lin.var s3.nvars), .definedNat cR (some 256)]
                  (fun _ hm => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption)
                  (fun _ hm => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl
                    · exact ⟨SCall.bounded_mono (Nat.le_succ _) bdR, hbv_b⟩
                    · exact SCall.bounded_mono (Nat.le_succ _) bdR)
                  (fun _ hm => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl
                    · simp [holds_iff, ev_var]
                    · simp [holds_iff, ev_sub, ev_const, ev_var]; omega)
                  (fun _ hm => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                    rcases hm with rfl | rfl
                    · refine ⟨(SCall.valid_agree bdR ag5').mp rvR, ?_⟩
                      simp only [ev_var, ↓reduceIte]
                      exact (CallValue_agree bdR ag5' _).mp hcvR
                    · refine ⟨(SCall.valid_agree bdR ag5').mp rvR, (st.mem (s0.reg r + j)).val, fun b hb => ?_, (CallValue_agree bdR ag5' _).mp hcvR⟩
                      injection hb with hb; subst hb; exact hblt)
                exact finishE (Lin.var s3.nvars) _ _ _ ⟨ag5, Nat.le_succ _, H5, wf5⟩ hbv_b (by simp [ev_var]) h
              | list _ | bit _ =>
                simp only at h
                obtain ⟨⟨_, _⟩, _, erVR, _⟩ := V.bind_ok h
                exact (refuse_ok erVR).elim
        have hs'_eq : s' = s2 := by
          have finishS : ∀ (vR : Row) (s4 : Sym) (it4 : Items),
              (do
                let (resE, s5) ← seval ctx ((xE, .lin (Lin.var s2.nvars)) :: paramsE.zip vs) s4 bE
                match resE with
                | .val (.lin vE) => do
                  entail s5.facts (Lin.sub vR vE)
                  entail s5.facts (Lin.sub vE vR)
                  pure s2
                | .tail cE _ => do
                  let _ ← specGoal ctx 32 s5 (.value cE vR)
                  pure s2
                | _ => refuse "an `ensures`: list element is no number") it4 = .ok (s', rest) →
              s' = s2 := by
            intro vR s4 it4 hcont
            obtain ⟨⟨resE, s5⟩, _, _, hcont⟩ := V.bind_ok hcont
            cases resE with
            | val svE =>
              cases svE with
              | lin vE =>
                simp only at hcont
                obtain ⟨_, _, _, hcont⟩ := V.bind_ok hcont
                obtain ⟨_, _, _, hcont⟩ := V.bind_ok hcont
                cases V.pure_ok hcont; rfl
              | _ => simp only at hcont; exact (refuse_ok hcont).elim
            | tail cE _ =>
              simp only at hcont
              obtain ⟨_, _, _, hcont⟩ := V.bind_ok hcont
              cases V.pure_ok hcont; rfl
            | list _ | bit _ => simp only at hcont; exact (refuse_ok hcont).elim
          split at h
          · cases V.pure_ok h; rfl
          · obtain ⟨⟨resR, s3⟩, _, _, h⟩ := V.bind_ok h
            cases resR with
            | val sv =>
              cases sv with
              | lin rv =>
                simp only at h
                obtain ⟨⟨vR, s4⟩, _, _, h⟩ := V.bind_ok h
                exact finishS vR s4 _ h
              | _ =>
                simp only at h
                obtain ⟨⟨_, _⟩, _, erVR, _⟩ := V.bind_ok h
                exact (refuse_ok erVR).elim
            | tail cR _ =>
              simp only at h
              obtain ⟨⟨vR, s4⟩, _, _, h⟩ := V.bind_ok h
              exact finishS vR s4 _ h
            | list _ | bit _ =>
              simp only at h
              obtain ⟨⟨_, _⟩, _, erVR, _⟩ := V.bind_ok h
              exact (refuse_ok erVR).elim
        subst hs'_eq
        obtain ⟨_, _, d, hd, hparams, hbody, _⟩ := eachOf_spec heachE
        have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ1))) d.body
            (.bytes ((List.range hiE).map fun j => (st.mem (s0.reg r + j)).val)) := by
          rw [hbody, hparams]
          exact Value.each_bytes (fun j => (st.mem (s0.reg r + j)).val) hiE hEachPt
        have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
            (.bytes ((List.range hiE).map fun j => (st.mem (s0.reg r + j)).val)) :=
          hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
        refine ⟨ρ2, c12, ?_⟩
        unfold Ensure.holds
        refine ⟨r, n, 0, (hiE : Int), (List.range hiE).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
          vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by omega, ?_⟩
        intro k hk
        rw [hmem]
        simp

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
  obtain ⟨_, r10, g5, h⟩ := V.bind_ok h
  have := V.pure_ok h
  injection this with h1 _
  subst h1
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
  have ag35 : Agree s3.nvars ρ3 ρ5 := Agree.trans c4.mono c4.agree c5.agree
  have ag15 : Agree s1.nvars ρ1 ρ5 := Agree.trans c2.mono c2.agree (Agree.trans c3.mono c3.agree ag35)
  rw [listOf_agree b1 ag15] at v1
  rw [ev_agree blo ag35] at vlo
  have g1 := entail_sound g1 ρ5 c5.holds.facts
  have g2 := entail_sound g2 ρ5 c5.holds.facts
  have g3 := entail_sound g3 ρ5 c5.holds.facts
  have g4 := entail_sound g4 ρ5 c5.holds.facts
  simp only [ev_sub, ev_add, ev_const] at g2 g3 g4
  have wr := written_sound (ρ := ρ5) c5.holds.facts g5
  refine ⟨ρ5, c1.then (c2.then (c3.then (c4.then c5))), ?_⟩
  unfold Ensure.holds
  refine ⟨r, n, ev ρ5 lo, ev ρ5 hi, listOf ρ5 rows, List.mem_of_getElem? hw, vlo, vhi, v1, g1, ?_, by omega, ?_⟩
  · simp only [listOf, List.length_map]; omega
  · intro k hk
    have hk' : k < rows.length := by simpa [listOf] using hk
    obtain ⟨o, x, m, eo, ex⟩ := wr k hk'
    obtain ⟨name', r', n', q1, q2, q3, q4⟩ := c5.holds.wrote w o x m
    rw [hw] at q1
    injection q1 with q1
    injection q1 with _ q1
    injection q1 with q1 qn
    subst q1 qn
    have z := z1 rows[k] (List.getElem_mem hk')
    rw [ev_agree (b1 _ (List.getElem_mem hk')) ag15] at z
    rw [hmem]
    simp only [listOf, List.getElem_map]
    have eo' : ev ρ5 o = ev ρ5 lo + (k : Int) := by rw [eo]; simp
    have : s0.reg r + (ev ρ5 lo).toNat + k = s0.reg r + (ev ρ5 o).toNat := by
      rw [eo']
      omega
    rw [this]
    have ex' : ev ρ5 x = ev ρ5 rows[k] := ex
    omega

/-- **One `ensures`.** Where the verifier has passed it, it holds of the state at the return (`st'`, whose
memory is that of the state `st` the verifier is at). -/
theorem symEnsure_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym}
    {e : Ensure} {items rest : Items} {ρ : Nat → Int} {st st' : State}
    (h : symEnsure ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (henv : ∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') (hmem : st'.mem = st.mem) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ e.holds ctx.contract ctx.defs s0 st' := by
  unfold symEnsure at h
  cases hfo : findOutNamed e.run ctx.contract.outs 0 with
  | none => simp only [hfo] at h; exact (refuse_ok h).elim
  | some wn =>
    obtain ⟨w, n⟩ := wn
    simp only [hfo] at h
    obtain ⟨r, _, hw⟩ := findOutNamed_spec hfo
    simp only [Nat.sub_zero] at hw
    cases hv_e : e.value with
    | call f args =>
      simp only [hv_e] at h
      split at h
      next =>
        obtain ⟨⟨f', vs, s1⟩, _, eres, h⟩ := V.bind_ok h
        obtain ⟨ρ1, c1, bd1, rv1, hres⟩ := resolveEachCall_sound E DEEP eres H wf hb hv
        rw [henv ρ1 c1.agree, ← hv_e] at hres
        have hb1 : EnvB s1.nvars env := hb.mono c1.mono
        have hv1 : EnvV ctx s0 ρ1 env := hv.agree hb c1.agree
        have henv1 : ∀ ρ', Agree s1.nvars ρ1 ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st' :=
          fun ρ' a => henv ρ' (Agree.trans c1.mono c1.agree a)
        cases hrg : s1.range with
        | none =>
          simp only [hrg] at h
          obtain ⟨ρ2, c2, hh⟩ := symEnsureFilled_sound E hw hres bd1 rv1 h c1.holds c1.wf hb1 hv1 henv1 hmem
          exact ⟨ρ2, c1.then c2, hh⟩
        | some rg =>
          simp only [hrg] at h
          split at h
          next hrf =>
            have hrf : rg.w = w ∧ rg.f = f' := by simpa using hrf
            rw [← hrf.2] at hres
            obtain ⟨ρ2, c2, hh⟩ := symEnsureRange_sound E hw hrg hres bd1 rv1 h c1.holds c1.wf hb1 hv1 henv1 hmem
            exact ⟨ρ2, c1.then c2, hh⟩
          next =>
            split at h
            next hcond =>
              have hc' : (rg.w = w ∧ rg.fromStart = true) ∧ s1.wrote = [] := by simpa using hcond
              obtain ⟨ρ2, c2, hh⟩ := symEnsureRangeEquiv_sound E hw hres bd1 rv1 hrg hc'.1.1 hc'.1.2 h c1.holds c1.wf hb1 hv1 henv1 hmem
              exact ⟨ρ2, c1.then c2, hh⟩
            next =>
              obtain ⟨ρ2, c2, hh⟩ := symEnsureFilled_sound E hw hres bd1 rv1 h c1.holds c1.wf hb1 hv1 henv1 hmem
              exact ⟨ρ2, c1.then c2, hh⟩
      next =>
        exact symEnsureList_sound E hw h H wf hb hv henv hmem
    | _ =>
      simp only [hv_e] at h
      exact symEnsureList_sound E hw h H wf hb hv henv hmem

/-- Every `ensures` of a list. -/
theorem symEnsures_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} :
    ∀ {es : List Ensure} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st st' : State},
    fold (symEnsure ctx env) s es items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (∀ ρ', Agree s.nvars ρ ρ' → semEnv ctx s0 ρ' env = ctx.contract.envAfter s0 st') → st'.mem = st.mem →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ e ∈ es, e.holds ctx.contract ctx.defs s0 st'
  | [], s, s', items, rest, ρ, st, st', h, H, wf, _, _, _, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf, (fun _ m => nomatch m)⟩
  | e :: more, s, s', items, rest, ρ, st, st', h, H, wf, hb, hv, henv, hmem => by
    simp only [fold] at h
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, he⟩ := symEnsure_sound E e1 H wf hb hv henv hmem
    obtain ⟨ρ2, c2, hrest⟩ := symEnsures_sound E h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      (fun ρ' a => henv ρ' (Agree.trans c1.mono c1.agree a)) hmem
    refine ⟨ρ2, c1.then c2, ?_⟩
    intro e' m
    rcases List.mem_cons.mp m with rfl | m
    · exact he
    · exact hrest e' m

end Ode
