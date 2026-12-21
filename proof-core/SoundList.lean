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
        | lin _ | region _ | slice _ _ _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ =>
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
        | lin _ | region _ | slice _ _ _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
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

theorem eachOfStrided_spec {ctx : Ctx} {f : String} {n : Nat} {params : List String} {x : String} {b : SExpr} {hi eb : Nat}
    (h : eachOfStrided ctx f n = some (params, x, b, hi, eb)) :
    (f == "len") = false ∧ own.contains f = false ∧ (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧
    ∃ d, findDef ctx.defs f = some d ∧ d.params = params ∧ d.params.length = n ∧
      ((eb = 1 ∧ d.body = .each b x (.num 0) (.num (hi : Int))) ∨
       d.body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil))) := by
  unfold eachOfStrided at h
  split at h
  next => cases h
  next hc =>
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    cases hd : findDef ctx.defs f with
    | none => simp [hd] at h
    | some d =>
      simp only [hd] at h
      split at h
      next => cases h
      next hlen =>
        have hlen' : d.params.length = n := by simpa using hlen
        split at h
        · next b' x' hi' hbody =>
          split at h
          · next hcond =>
            have hge : 0 ≤ hi' := of_decide_eq_true hcond
            injection h with h
            injection h with h1 h; injection h with h2 h; injection h with h3 h; injection h with h4 h5
            subst h1 h2 h3 h4 h5
            exact ⟨hc.1, hc.2, Or.inl rfl, d, rfl, rfl, hlen', Or.inl ⟨rfl, by rw [hbody, Int.toNat_of_nonneg hge]⟩⟩
          · cases h
        · next ebi b' x' hi' hbody =>
          split at h
          · next hcond =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨hebi, hge⟩ := hcond
            injection h with h
            injection h with h1 h; injection h with h2 h; injection h with h3 h; injection h with h4 h5
            subst h1 h2 h3 h4 h5
            have heb : ebi.toNat = 1 ∨ ebi.toNat = 2 ∨ ebi.toNat = 4 ∨ ebi.toNat = 8 := by omega
            have hebi_eq : (ebi.toNat : Int) = ebi := by omega
            exact ⟨hc.1, hc.2, heb, d, rfl, rfl, hlen', Or.inr (by rw [hbody, hebi_eq, Int.toNat_of_nonneg hge])⟩
          · cases h
        · cases h

theorem eachOfStrided_body_value {defs : List Def} {env : List (String × Val)} {d : Def} {x : String} {b : SExpr}
    {hi eb : Nat} (mem : Nat → Byte) (base : Nat)
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbody : (eb = 1 ∧ d.body = .each b x (.num 0) (.num (hi : Int))) ∨
             d.body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    (hpt : ∀ j : Nat, j < hi → Value defs ((x, .int j) :: env) b (.int (load mem (base + j * eb) eb))) :
    Value defs env d.body (.bytes ((List.range (hi * eb)).map fun j => (mem (base + j)).val)) := by
  rcases hbody with ⟨rfl, hbd⟩ | hbd
  · rw [hbd, Nat.mul_one]
    refine Value.each_bytes (fun j => (mem (base + j)).val) hi fun j hj => ?_
    have h := hpt j hj
    simpa [load] using h
  · rw [hbd]
    have heach : Value defs env (.each b x (.num 0) (.num (hi : Int)))
        (.list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))) := by
      simpa only [Val.bytes, List.map_map, Function.comp_def] using Value.each_bytes (fun j => load mem (base + j * eb) eb) hi hpt
    obtain ⟨f1, hf1⟩ := heach
    refine ⟨f1 + 2, ?_⟩
    have hown : own.contains "le_bytes" = true := by decide
    have hlen : ("le_bytes" == "len") = false := by decide
    have hbi : builtin "le_bytes" [.int (eb : Int), .list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))] =
        some (.bytes ((List.range (hi * eb)).map fun j => (mem (base + j)).val)) := by
      have heb_cond : (((eb : Int) == 1 || (eb : Int) == 2 || (eb : Int) == 4 || (eb : Int) == 8)) = true := by
        rcases heb with rfl | rfl | rfl | rfl <;> decide
      simp only [builtin, beq_self_eq_true, heb_cond, Bool.and_self, ↓reduceIte, Int.toNat_natCast]
      rw [ofIntsLE_load_range mem eb hi base]
      simp only [Option.map_some, Val.bytes, List.map_map, Function.comp_def]
    have hev1 : evalSpec defs (f1 + 1) env (.each b x (.num 0) (.num (hi : Int))) =
        some (.list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))) :=
      evalSpec_mono defs f1 hf1 (f1 + 1) (Nat.le_succ _)
    have hevL : evalList (evalSpec defs (f1 + 1) env) (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)) =
        some [.int (eb : Int), .list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))] := by
      unfold evalList
      rw [show evalSpec defs (f1 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) from rfl]
      unfold evalList
      rw [hev1]
      rfl
    show evalSpec defs (f1 + 2) env (.call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil))) = _
    unfold evalSpec
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, hevL, hown]
    exact hbi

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

theorem wroteElemAt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {w : Nat} {name : String} {r n : Nat}
    (hw : ctx.contract.outs[w]? = some (name, r, n)) :
    ∀ (eb : Nat) {byteOff val : Row},
    wroteElemAt s.facts w byteOff s.wrote eb = some val →
    bounded s.nvars val ∧
    (0 < eb → 0 ≤ ev ρ byteOff) ∧
    ev ρ val = (load st.mem (s0.reg r + (ev ρ byteOff).toNat) eb : Int)
  | 0, byteOff, val, h => by
    simp only [wroteElemAt, Option.some.injEq] at h; subst h
    exact ⟨bounded_const _ _, fun h0 => absurd h0 (Nat.lt_irrefl _), by simp [load, ev_const]⟩
  | 1, byteOff, val, h => by
    simp only [wroteElemAt] at h
    obtain ⟨o, mo, eo⟩ := wroteAtWith_spec H.facts h
    obtain ⟨name', r', n', q1, q2, q3, q4⟩ := H.wrote w o val mo
    rw [hw] at q1
    injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
    subst q1 qn
    refine ⟨(wf.wrote w o val mo).2, fun _ => by omega, ?_⟩
    simp only [load, Nat.mul_zero, Nat.add_zero]
    rw [eo] at q4
    exact q4.symm
  | k + 2, byteOff, val, h => by
    simp only [wroteElemAt] at h
    cases h0 : wroteAtWith s.facts w byteOff s.wrote with
    | none => simp [h0] at h
    | some b0 =>
      cases h1 : wroteElemAt s.facts w (Lin.add byteOff (Lin.const 1)) s.wrote (k + 1) with
      | none => simp [h0, h1] at h
      | some hi =>
        simp only [h0, h1, Option.some.injEq] at h; subst h
        obtain ⟨o0, mo0, eo0⟩ := wroteAtWith_spec H.facts h0
        obtain ⟨name', r', n', q1, q2, q3, q4⟩ := H.wrote w o0 b0 mo0
        rw [hw] at q1
        injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
        subst q1 qn
        obtain ⟨bhi, hnn1, hev1⟩ := wroteElemAt_sound H wf hw (k + 1) h1
        have hnn0 : 0 ≤ ev ρ byteOff := by omega
        have ha1 : (ev ρ (Lin.add byteOff (Lin.const 1))).toNat = (ev ρ byteOff).toNat + 1 := by
          rw [ev_add, ev_const]; omega
        refine ⟨bounded_add (wf.wrote w o0 b0 mo0).2 (bounded_scale _ bhi), fun _ => hnn0, ?_⟩
        rw [eo0] at q4
        rw [ev_add, ev_scale, hev1, ha1, ← Nat.add_assoc, ← q4]
        show ((st.mem (s0.reg r + (ev ρ byteOff).toNat)).val : Int) + 256 * (load st.mem (s0.reg r + (ev ρ byteOff).toNat + 1) (k + 1) : Int) =
          (load st.mem (s0.reg r + (ev ρ byteOff).toNat) (k + 2) : Int)
        simp only [load, Int.natCast_add, Int.natCast_mul]
        rfl

theorem filled_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {x : String}
    {b : SExpr} {w : Nat} {lo : Row} {eb : Nat} {useSpec : Bool} {name : String} {r n : Nat} (hw : ctx.contract.outs[w]? = some (name, r, n)) :
    ∀ (count k : Nat) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    filled ctx env x b w lo eb useSpec k count s items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env → bounded s.nvars lo → (eb > 0) → (0 ≤ ev ρ lo) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧
      ∀ t, t < count → Value ctx.defs ((x, .int (ev ρ' lo + ((k + t : Nat) : Int))) :: semEnv ctx s0 ρ' env) b
        (.int (load st.mem (s0.reg r + (ev ρ' lo + ((k + t : Nat) : Int)).toNat * eb) eb))
  | 0, k, s, s', items, rest, ρ, st, h, H, wf, _, _, _, _, _ => by
    simp only [filled] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf, fun t ht => absurd ht (by omega)⟩
  | count + 1, k, s, s', items, rest, ρ, st, h, H, wf, hb, hv, bl, heb0, hlo0 => by
    unfold filled at h
    dsimp only at h
    let here := Lin.add lo (Lin.const (k : Int))
    let byteOff := if eb == 1 then here else Lin.scale (eb : Int) here
    cases hat : wroteElemAt s.facts w (if eb == 1 then Lin.add lo (Lin.const (k : Int)) else Lin.scale (eb : Int) (Lin.add lo (Lin.const (k : Int)))) s.wrote eb with
    | none => simp only [hat] at h; exact (refuse_ok h).elim
    | some val =>
      simp only [hat] at h
      obtain ⟨⟨res, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨bval, _, hev_val⟩ := wroteElemAt_sound H wf hw eb hat
      have bhere : bounded s.nvars here := bounded_add bl (bounded_const _ _)
      have hb' : EnvB s.nvars ((x, SVal.lin here) :: env) := by
        intro nv m
        rcases List.mem_cons.mp m with rfl | m
        · exact bhere
        · exact hb nv m
      have hv' : EnvV ctx s0 ρ ((x, SVal.lin here) :: env) := by
        intro nv m
        rcases List.mem_cons.mp m with rfl | m
        · trivial
        · exact hv nv m
      obtain ⟨ρ1, c1, sem1, bd1, rv1⟩ := seval_sound_v E _ b e1 H wf hb' hv'
      dsimp only at h
      have hstep : ∃ s2 ρ2 r2, Carried ctx s0 ρ1 s1 ρ2 s2 st ∧
          Value ctx.defs (semEnv ctx s0 ρ1 ((x, SVal.lin here) :: env)) b (.int (ev ρ val)) ∧
          filled ctx env x b w lo eb useSpec (k + 1) count s2 r2 = .ok (s', rest) := by
        cases res with
        | val v0 =>
          cases v0 with
          | lin v =>
            simp only at h
            obtain ⟨_, _, g1, h1⟩ := V.bind_ok h
            obtain ⟨_, _, g2, h2⟩ := V.bind_ok h1
            obtain ⟨s2, r2, ep, hf⟩ := V.bind_ok h2
            have hp := V.pure_ok ep
            injection hp with hs2 _; subst hs2
            have g1 := entail_sound g1 ρ1 c1.holds.facts
            have g2 := entail_sound g2 ρ1 c1.holds.facts
            simp only [ev_sub] at g1 g2
            have eval_eq : ev ρ1 val = ev ρ val := (ev_agree bval c1.agree).symm
            have hv_eq : ev ρ1 v = ev ρ val := by omega
            refine ⟨s2, ρ1, r2, Carried.here c1.holds c1.wf, ?_, hf⟩
            simpa only [SRes.sem, semv, hv_eq] using sem1
          | region _ | slice _ _ _ | bool _ | seq _ _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ =>
            simp only at h
            obtain ⟨_, _, er, _⟩ := V.bind_ok h
            exact (refuse_ok er).elim
        | tail c hi =>
          simp only at h
          split at h
          · obtain ⟨s2, r2, eg, hf⟩ := V.bind_ok h
            obtain ⟨ρ2, c2, hcv2⟩ := specGoal_sound E SPEC_FUEL eg c1.holds c1.wf ⟨bd1, bounded_mono c1.mono bval⟩ rv1
            refine ⟨s2, ρ2, r2, c2, ?_, hf⟩
            have hcv1 : CallValue ctx s0 ρ1 c (.int (ev ρ val)) := by
              have hval_eq : ev ρ2 val = ev ρ val := (ev_agree bval (c1.then c2).agree).symm
              simp only [SFact.holds] at hcv2
              rw [hval_eq] at hcv2
              exact (CallValue_agree bd1 c2.agree _).mpr hcv2.2
            exact (sem1.1 (.int (ev ρ val))).mpr hcv1
          · obtain ⟨⟨v, s2'⟩, _, en, h1⟩ := V.bind_ok h
            obtain ⟨ρ2, c2, sem2, _⟩ := numberV_sound (opener_sound E DEEP) c1.holds c1.wf en sem1 bd1 rv1
            obtain ⟨_, _, g1, h2⟩ := V.bind_ok h1
            obtain ⟨_, _, g2, h3⟩ := V.bind_ok h2
            obtain ⟨s2, r2, ep, hf⟩ := V.bind_ok h3
            have hp := V.pure_ok ep
            injection hp with hs2 _; subst hs2
            have g1 := entail_sound g1 ρ2 c2.holds.facts
            have g2 := entail_sound g2 ρ2 c2.holds.facts
            simp only [ev_sub] at g1 g2
            have eval_eq : ev ρ2 val = ev ρ val := (ev_agree bval (c1.then c2).agree).symm
            have hv_eq : ev ρ2 v = ev ρ val := by omega
            refine ⟨s2, ρ2, r2, c2, ?_, hf⟩
            rw [hv_eq] at sem2
            exact sem2
        | list _ | bit _ =>
          simp only at h
          obtain ⟨_, _, er, _⟩ := V.bind_ok h
          exact (refuse_ok er).elim
      obtain ⟨s2, ρ2, r2, c2, sem, h⟩ := hstep
      have c12 := c1.then c2
      have hlo2 : 0 ≤ ev ρ2 lo := by rw [← ev_agree bl c12.agree]; exact hlo0
      obtain ⟨ρ3, c3, rest3⟩ := filled_sound E hw count (k + 1) h c2.holds c2.wf (hb.mono c12.mono) (hv.agree hb c12.agree) (bounded_mono c12.mono bl) heb0 hlo2
      refine ⟨ρ3, c12.then c3, ?_⟩
      intro t ht
      cases t with
      | succ t =>
        have := rest3 t (by omega)
        have e : k + 1 + t = k + (t + 1) := by omega
        rw [e] at this
        exact this
      | zero =>
        have c23 := c2.then c3
        have envE : semEnv ctx s0 ρ1 ((x, SVal.lin here) :: env) =
            (x, Val.int (ev ρ3 lo + ((k + 0 : Nat) : Int))) :: semEnv ctx s0 ρ3 env := by
          show (x, semv ctx s0 ρ1 (SVal.lin here)) :: semEnv ctx s0 ρ1 env = _
          rw [semEnv_agree (hb.mono c1.mono) c23.agree]
          congr 2
          show Val.int (ev ρ1 here) = _
          rw [ev_add, ev_const, ev_agree (bounded_mono c1.mono bl) c23.agree]
          rfl
        rw [envE] at sem
        have el := ev_agree bl (c12.then c3).agree
        have hbo : (ev ρ byteOff).toNat = (ev ρ3 lo + ((k + 0 : Nat) : Int)).toNat * eb := by
          have hhere_eq : ev ρ here = ev ρ3 lo + ((k + 0 : Nat) : Int) := by
            simp only [here, ev_add, ev_const, Nat.add_zero, el]
          simp only [byteOff]
          split
          · next h1 =>
            have heb1 : eb = 1 := beq_iff_eq.mp h1
            rw [hhere_eq, heb1, Nat.mul_one]
          · rw [ev_scale, hhere_eq]
            have hnn : 0 ≤ ev ρ3 lo + ((k + 0 : Nat) : Int) := by rw [← el]; omega
            have : (eb : Int) * (ev ρ3 lo + ((k + 0 : Nat) : Int)) = (((ev ρ3 lo + ((k + 0 : Nat) : Int)).toNat * eb : Nat) : Int) := by
              rw [Nat.mul_comm, Int.natCast_mul, Int.toNat_of_nonneg hnn]
            rw [this, Int.toNat_natCast]
        rw [hev_val, hbo] at sem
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
    cases heach : eachOfStrided ctx rg.f vs.length with
    | none => simp only [heach] at h; exact (refuse_ok h).elim
    | some q =>
      obtain ⟨params, x, b, hi, eb⟩ := q
      simp only [heach] at h
      split at h
      next => exact (refuse_ok h).elim
      next heb_eq =>
      have heb_eq : eb = rg.elemBytes := by simpa using heb_eq
      obtain ⟨⟨lo, s5⟩, _, ebd, h2⟩ := V.bind_ok h
      simp only at h2
      generalize htk_def :
        (if ((eb != 1) || (w != rg.w)) = true then 0
         else if rg.fromStart = true then wroteTailCount w s5.wrote hi 64
         else wroteHeadCount w s5.wrote hi 0 64) = tailK at h2
      obtain ⟨_, _, g5, h3⟩ := V.bind_ok h2
      split at h3
      next => exact (refuse_ok h3).elim
      next hww =>
      have hww : w = rg.w := by simpa using hww
      obtain ⟨ρ5, c25, _, _, vlo, vhi⟩ := evalEnsureBounds_sound E env ebd H wf hb hv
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
      obtain ⟨name', r', n', params', x', b', hi', q1, q2, heb', q3, q4, _, q5, _⟩ :=
        RangeHolds.agree (wf.range _ hrange).1 (wf.range _ hrange).2 c15.agree (H.range _ hrange)
      rw [← hww, hw] at q1
      injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
      subst q1 qn
      rw [← hvs] at q2 q5
      rw [heach] at q2
      injection q2 with q2
      injection q2 with p1 q2; injection q2 with p2 q2; injection q2 with p3 q2; injection q2 with p4 p5
      subst p1 p2 p3 p4
      obtain ⟨_, _, heb_or, d, hd, hparams, _, hbody⟩ := eachOfStrided_spec heach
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
            (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) := by
          rw [hparams, same]
          exact eachOfStrided_body_value st.mem (s0.reg r) heb_or hbody fun j hj => by
            have := q5 j (by
              have hg5' := hg5
              rw [htk] at hg5'
              cases hfs : rg.fromStart <;> simp only [hfs, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte] at hg5' ⊢ <;> omega) hj
            rwa [← heb_eq] at this
        have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
            (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) :=
          hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
        refine ⟨ρ5, c15, ?_⟩
        unfold Ensure.holds
        refine ⟨r, n, 0, ((hi * eb : Nat) : Int), (List.range (hi * eb)).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
          vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by rw [← heb_eq] at q3; omega, ?_⟩
        intro k hk
        rw [hmem]
        simp
      next htk_ne =>
        have heb1 : eb = 1 := by
          by_cases h1 : eb = 1
          · exact h1
          · exfalso
            have ht0 : tailK = 0 := by
              rw [← htk_def]
              have : (eb != 1) = true := bne_iff_ne.mpr h1
              simp [this]
            exact htk_ne (by simp [ht0])
        have hrgb1 : rg.elemBytes = 1 := heb_eq.symm.trans heb1
        have bvs5 : EnvB s5.nvars (params.zip vs) := (EnvB.zip params vs bd1).mono c25.mono
        have vvs5 : EnvV ctx s0 ρ5 (params.zip vs) :=
          (EnvV.zip params vs rv1).agree (EnvB.zip params vs bd1) c25.agree
        obtain ⟨ρ6, c6, hfill⟩ := filled_sound E hw tailK (if rg.fromStart then hi - tailK else 0) h3
          c25.holds c25.wf bvs5 vvs5 (bounded_const s5.nvars 0) (by omega) (by rw [ev_const]; omega)
        have all := c15.then c6
        have ag16 : Agree s.nvars ρ ρ6 := Agree.trans c25.mono c25.agree c6.agree
        have same15 : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ5) :=
          List.map_congr_left fun v hv => semv_agree (bd1 v hv) c25.agree
        have same16 : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ6) :=
          List.map_congr_left fun v hv => semv_agree (bd1 v hv) ag16
        have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ))) d.body
            (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) := by
          rw [hparams]
          refine eachOfStrided_body_value st.mem (s0.reg r) heb_or hbody fun j hj => ?_
          rw [heb1]
          cases hfs : rg.fromStart with
          | true =>
            simp only [hfs, ↓reduceIte] at hg5 hfill
            by_cases hlt : j < hi - tailK
            · rw [same15]
              have := q5 j (by simp only [hfs, ↓reduceIte]; omega) hj
              rwa [hrgb1] at this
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
              have := q5 j (by simp only [hfs, Bool.false_eq_true, ↓reduceIte]; omega) hj
              rwa [hrgb1] at this
        have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
            (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) :=
          hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
        refine ⟨ρ6, all, ?_⟩
        unfold Ensure.holds
        refine ⟨r, n, 0, ((hi * eb : Nat) : Int), (List.range (hi * eb)).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
          vlo, vhi, val, by omega, by simp only [List.length_map, List.length_range]; omega, by rw [← heb_eq] at q3; omega, ?_⟩
        intro k hk
        rw [hmem]
        simp

/-- `symEnsureFilled` is sound: if every output element `0..hi-1` (`eb` bytes each) is known written and
matches the body `b` of `f`, then `e.holds` at return. -/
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
  cases heach : eachOfStrided ctx f vs.length with
  | none => simp only [heach] at h; exact (refuse_ok h).elim
  | some pxbhe =>
    obtain ⟨params, x, b, hi, eb⟩ := pxbhe
    simp only [heach] at h
    obtain ⟨⟨lo, s5⟩, _, ebd, h⟩ := V.bind_ok h
    split at h
    next => exact (refuse_ok h).elim
    next hhin =>
      have hhi_le : hi * eb ≤ n := Nat.le_of_not_lt hhin
      obtain ⟨ρ5, c25, blo5, lo0_5, vlo, vhi⟩ := evalEnsureBounds_sound E env ebd H wf hb hv
      have c15 := c1.then c25
      have bvs5 : EnvB s5.nvars (params.zip vs) := (EnvB.zip params vs bd1).mono c25.mono
      have vvs5 : EnvV ctx s0 ρ5 (params.zip vs) :=
        (EnvV.zip params vs rv1).agree (EnvB.zip params vs bd1) c25.agree
      obtain ⟨_, _, heb_or, d, hd, hparams, _, hbody⟩ := eachOfStrided_spec heach
      have heb_pos : eb > 0 := by rcases heb_or with rfl | rfl | rfl | rfl <;> omega
      let loUse := if eb == 1 then lo else Lin.const 0
      have bloUse : bounded s5.nvars loUse := by
        simp only [loUse]
        split
        · exact blo5
        · exact bounded_const _ _
      have hloUse0 : ev ρ5 loUse = 0 := by
        simp only [loUse]
        split
        · exact lo0_5
        · rw [ev_const]
      obtain ⟨ρ6, c6, hfill⟩ := filled_sound E hw hi 0 h c25.holds c25.wf bvs5 vvs5 bloUse heb_pos (by rw [hloUse0]; omega)
      have all := c15.then c6
      rw [henv ρ5 c15.agree] at vlo vhi
      have ag16 : Agree s.nvars ρ ρ6 := Agree.trans c25.mono c25.agree c6.agree
      have lo0 : ev ρ6 loUse = 0 := by rw [← ev_agree bloUse c6.agree]; exact hloUse0
      have same : vs.map (semv ctx s0 ρ) = vs.map (semv ctx s0 ρ6) :=
        List.map_congr_left fun v hv => semv_agree (bd1 v hv) ag16
      have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ))) d.body
          (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) := by
        rw [hparams, same]
        refine eachOfStrided_body_value st.mem (s0.reg r) heb_or hbody fun j hj => ?_
        have hfj := hfill j hj
        rw [semEnv_zip, lo0] at hfj
        simpa using hfj
      have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
          (.bytes ((List.range (hi * eb)).map fun j => (st.mem (s0.reg r + j)).val)) :=
        hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
      refine ⟨ρ6, all, ?_⟩
      unfold Ensure.holds
      refine ⟨r, n, 0, ((hi * eb : Nat) : Int), (List.range (hi * eb)).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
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
      ?_, H'.bytes, ?_, H'.mem, H'.wrote, H'.words, H'.known, H'.range, H'.vecIntact, H'.muts, H'.mutBytes⟩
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
      fun r0 hr0 => ⟨bounded_mono le (wf.range r0 hr0).1, fun v mv => SVal.bounded_mono le ((wf.range r0 hr0).2 v mv)⟩,
      fun w mv bc m => SVal.bounded_mono le (wf.muts w mv bc m),
      fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 le, SVal.bounded_mono le (wf.mutBytes v mv o m).2.1, bounded_mono le (wf.mutBytes v mv o m).2.2⟩,
      wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩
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
    | region _ | slice _ _ _ | bool _ | seq _ _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ =>
      simp only at h
      rcases List.mem_cons.mp hx with rfl | hx
      · trivial
      · exact checkRangeArgsNonneg_sound H h x hx

/-- Single-element soundness for `symEnsureRangePoint`, shared by both universal-index and `t each`
pointwise range-equivalence checks. -/
theorem symEnsureRangePoint_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {paramsR paramsE : List String} {xR xE : String} {bR bE : SExpr}
    {rgArgs vs : List SVal} {eb j : Nat} {idx : Row} {s_in : Sym} {items rest : Items}
    {ρ_in : Nat → Int} {st : State} {addr : Nat}
    (hpt : symEnsureRangePoint ctx paramsR xR bR rgArgs paramsE xE bE vs eb idx s_in items = .ok ((), rest))
    (H : Holds ctx s0 ρ_in s_in st) (wf : WF ctx s_in)
    (hidx_b : bounded s_in.nvars idx) (hidx_v : ev ρ_in idx = (j : Int))
    (hbR : ∀ a ∈ rgArgs, a.bounded s_in.nvars) (hvR : ∀ a ∈ rgArgs, a.valid ctx s0 ρ_in)
    (hnnR : ∀ a ∈ rgArgs, (semv ctx s0 ρ_in a).nonneg)
    (hbE : ∀ a ∈ vs, a.bounded s_in.nvars) (hvE : ∀ a ∈ vs, a.valid ctx s0 ρ_in)
    (hq5j : Value ctx.defs ((xR, .int j) :: paramsR.zip (rgArgs.map (semv ctx s0 ρ_in))) bR
        (.int (load st.mem addr eb))) :
    Value ctx.defs ((xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ_in))) bE
        (.int (load st.mem addr eb)) := by
  unfold symEnsureRangePoint at hpt
  obtain ⟨⟨resR, s3⟩, _, erR, h⟩ := V.bind_ok hpt
  have hEnvBR : EnvB s_in.nvars ((xR, .lin idx) :: paramsR.zip rgArgs) := by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact hidx_b
    · exact hbR kv.2 (mem_zip_right hkv)
  have hEnvVR : EnvV ctx s0 ρ_in ((xR, .lin idx) :: paramsR.zip rgArgs) := by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · trivial
    · exact hvR kv.2 (mem_zip_right hkv)
  have hEnvNNR : EnvNonneg (semEnv ctx s0 ρ_in ((xR, .lin idx) :: paramsR.zip rgArgs)) := by
    intro kv hkv
    simp only [semEnv, List.map, List.mem_cons] at hkv
    rcases hkv with rfl | hkv
    · simp [semv, Val.nonneg, hidx_v]
    · rw [← semEnv, semEnv_zip] at hkv
      obtain ⟨a, ha, heq⟩ := List.mem_map.mp (mem_zip_right hkv)
      rw [← heq]
      exact hnnR a ha
  have hsemR_eq : semEnv ctx s0 ρ_in ((xR, .lin idx) :: paramsR.zip rgArgs) =
      (xR, .int j) :: paramsR.zip (rgArgs.map (semv ctx s0 ρ_in)) := by
    simp only [semEnv, List.map, semv, hidx_v]
    congr 1
    rw [← semEnv, semEnv_zip]
  have hvalR : ∃ v, Value ctx.defs (semEnv ctx s0 ρ_in ((xR, .lin idx) :: paramsR.zip rgArgs)) bR v ∧ v.isScalar := by
    rw [hsemR_eq]
    exact ⟨.int (load st.mem addr eb), hq5j, trivial⟩
  obtain ⟨ρ4, c4, semR, bdR, rvR⟩ := sevalAssume_sound_v E _ bR erR H wf hEnvBR hEnvVR hEnvNNR hvalR
  have hsemR4 : semEnv ctx s0 ρ4 ((xR, .lin idx) :: paramsR.zip rgArgs) =
      (xR, .int j) :: paramsR.zip (rgArgs.map (semv ctx s0 ρ_in)) := by
    rw [← semEnv_agree hEnvBR c4.agree, hsemR_eq]
  rw [hsemR4] at semR
  have finishE : ∀ (vR : Row) (s4 : Sym) (ρ5 : Nat → Int) (it4 : Items),
      Carried ctx s0 ρ4 s3 ρ5 s4 st → bounded s4.nvars vR →
      ev ρ5 vR = (load st.mem addr eb : Int) →
      (do
        let (resE, s5) ← seval ctx ((xE, .lin idx) :: paramsE.zip vs) s4 bE
        match resE with
        | .val (.lin vE) => do
          entail s5.facts (Lin.sub vR vE)
          entail s5.facts (Lin.sub vE vR)
        | .tail cE _ => do
          let _ ← specGoal ctx SPEC_FUEL s5 (.value cE vR)
          pure ()
        | _ => refuse "an `ensures`: list element is no number") it4 = .ok ((), rest) →
      Value ctx.defs ((xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ_in))) bE (.int (load st.mem addr eb)) := by
    intro vR s4 ρ5 it4 c5 bvR hevVR hcont
    have ag_in5 : Agree s_in.nvars ρ_in ρ5 := Agree.trans c4.mono c4.agree c5.agree
    have c45_mono : s_in.nvars ≤ s4.nvars := Nat.le_trans c4.mono c5.mono
    have hidx5 : ev ρ5 idx = (j : Int) := by
      rw [← ev_agree hidx_b ag_in5, hidx_v]
    obtain ⟨⟨resE, s5⟩, _, erE, hcont⟩ := V.bind_ok hcont
    have hEnvBE : EnvB s4.nvars ((xE, .lin idx) :: paramsE.zip vs) := by
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact bounded_mono c45_mono hidx_b
      · exact SVal.bounded_mono c45_mono (hbE kv.2 (mem_zip_right hkv))
    have hEnvVE : EnvV ctx s0 ρ5 ((xE, .lin idx) :: paramsE.zip vs) := by
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hkv
      · trivial
      · exact (SVal.valid_agree (hbE kv.2 (mem_zip_right hkv)) ag_in5).mp (hvE kv.2 (mem_zip_right hkv))
    obtain ⟨ρ6, c6, semE, bdE, rvE⟩ := seval_sound_v E _ bE erE c5.holds c5.wf hEnvBE hEnvVE
    have ag_in6 : Agree s_in.nvars ρ_in ρ6 := Agree.trans c45_mono ag_in5 c6.agree
    have hsemE6 : semEnv ctx s0 ρ6 ((xE, .lin idx) :: paramsE.zip vs) =
        (xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ_in)) := by
      simp only [semEnv, List.map, semv]
      rw [← ev_agree (bounded_mono c45_mono hidx_b) c6.agree, hidx5]
      congr 1
      rw [← semEnv, semEnv_zip]
      congr 1
      exact List.map_congr_left fun a ha => (semv_agree (hbE a ha) ag_in6).symm
    rw [hsemE6] at semE
    cases resE with
    | val svE =>
      cases svE with
      | lin vE =>
        simp only at hcont
        obtain ⟨_, _, ge1, hcont⟩ := V.bind_ok hcont
        have h1 := entail_sound ge1 ρ6 c6.holds.facts
        have h2 := entail_sound hcont ρ6 c6.holds.facts
        simp only [ev_sub] at h1 h2
        have heqE : ev ρ6 vE = (load st.mem addr eb : Int) := by
          rw [← ev_agree bvR c6.agree, hevVR] at h1 h2; omega
        simp only [SRes.sem, semv] at semE
        rw [heqE] at semE
        exact semE
      | _ => simp only at hcont; exact (refuse_ok hcont).elim
    | tail cE _ =>
      simp only at hcont
      obtain ⟨_, _, hsg, _⟩ := V.bind_ok hcont
      have bvR6 : bounded s5.nvars vR := bounded_mono c6.mono bvR
      obtain ⟨ρ7, c7, hgc⟩ := specGoal_sound E SPEC_FUEL hsg c6.holds c6.wf ⟨bdE, bvR6⟩ rvE
      simp only [SFact.holds] at hgc
      have hev7 : ev ρ7 vR = (load st.mem addr eb : Int) := by
        rw [← ev_agree bvR6 c7.agree, ← ev_agree bvR c6.agree, hevVR]
      rw [hev7] at hgc
      have hcv6 : CallValue ctx s0 ρ6 cE (.int (load st.mem addr eb)) := (CallValue_agree bdE c7.agree _).mpr hgc.2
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
    have hbd_b : bounded (s3.nvars + 1) (Lin.sub (Lin.const (((256 ^ eb : Nat) : Int) - 1)) (Lin.var s3.nvars)) :=
      bounded_sub (by simp [bounded, Lin.const]) hbv_b
    have hcvR : CallValue ctx s0 ρ4 cR (.int (load st.mem addr eb)) := (semR.1 _).mp hq5j
    have hblt : load st.mem addr eb < 256 ^ eb := load_lt st.mem _ eb
    have ag5' : Agree s3.nvars ρ4 (fun k => if k = s3.nvars then (load st.mem addr eb : Int) else ρ4 k) :=
      fun k hk => by simp [Nat.ne_of_lt hk]
    obtain ⟨ag5, H5, wf5⟩ := bumpFresh c4.holds c4.wf (load st.mem addr eb : Int)
      [Lin.var s3.nvars, Lin.sub (Lin.const (((256 ^ eb : Nat) : Int) - 1)) (Lin.var s3.nvars)]
      [.value cR (Lin.var s3.nvars), .definedNat cR (some (256 ^ eb))]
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
        · simp only [holds_iff, ev_sub, ev_const, ev_var, ↓reduceIte]
          have hblt' : (load st.mem addr eb : Int) < ((256 ^ eb : Nat) : Int) := Int.ofNat_lt.mpr hblt
          omega)
      (fun _ hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · refine ⟨(SCall.valid_agree bdR ag5').mp rvR, ?_⟩
          simp only [ev_var, ↓reduceIte]
          exact (CallValue_agree bdR ag5' _).mp hcvR
        · refine ⟨(SCall.valid_agree bdR ag5').mp rvR, load st.mem addr eb, fun b hb => ?_, (CallValue_agree bdR ag5' _).mp hcvR⟩
          injection hb with hb; subst hb; exact hblt)
    exact finishE (Lin.var s3.nvars) _ _ _ ⟨ag5, Nat.le_succ _, H5, wf5⟩ hbv_b (by simp [ev_var]) h
  | list _ | bit _ =>
    simp only at h
    obtain ⟨⟨_, _⟩, _, erVR, _⟩ := V.bind_ok h
    exact (refuse_ok erVR).elim

theorem symEnsureRangePoints_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {paramsR paramsE : List String} {xR xE : String} {bR bE : SExpr}
    {rgArgs vs : List SVal} {eb : Nat} {s_in : Sym} {ρ_in : Nat → Int} {st : State} {base : Nat}
    (H : Holds ctx s0 ρ_in s_in st) (wf : WF ctx s_in)
    (hbR : ∀ a ∈ rgArgs, a.bounded s_in.nvars) (hvR : ∀ a ∈ rgArgs, a.valid ctx s0 ρ_in)
    (hnnR : ∀ a ∈ rgArgs, (semv ctx s0 ρ_in a).nonneg)
    (hbE : ∀ a ∈ vs, a.bounded s_in.nvars) (hvE : ∀ a ∈ vs, a.valid ctx s0 ρ_in) :
    ∀ k n items rest,
      symEnsureRangePoints ctx paramsR xR bR rgArgs paramsE xE bE vs eb s_in k n items = .ok ((), rest) →
      (∀ j, k ≤ j → j < k + n →
        Value ctx.defs ((xR, .int j) :: paramsR.zip (rgArgs.map (semv ctx s0 ρ_in))) bR
          (.int (load st.mem (base + j * eb) eb))) →
      ∀ j, k ≤ j → j < k + n →
        Value ctx.defs ((xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ_in))) bE
          (.int (load st.mem (base + j * eb) eb))
  | _, 0, _, _, _, _, j, h1, h2 => by omega
  | k, n + 1, items, rest, hpts, hq, j, h1, h2 => by
    unfold symEnsureRangePoints at hpts
    obtain ⟨_, _, h1pt, hrest⟩ := V.bind_ok hpts
    by_cases hjk : j = k
    · subst hjk
      exact symEnsureRangePoint_sound E h1pt H wf (by simp [bounded, Lin.const]) (by simp [ev_const])
        hbR hvR hnnR hbE hvE (hq j (Nat.le_refl _) (by omega))
    · exact symEnsureRangePoints_sound E H wf hbR hvR hnnR hbE hvE (k + 1) n _ rest hrest
        (fun j' h1' h2' => hq j' (by omega) (by omega)) j (by omega) (by omega)

/-- `symEnsureRangeEquiv` is sound: if a completed written range `rg` covers `[0..hiE)` of output run `w`
and the written comprehension body equals the required comprehension body either for a fresh universal index
`0 ≤ idx < hiE` or pointwise for every `0 ≤ k < hiE` (`t each`), then `e.holds` at return. -/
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
  cases heachE : eachOfStrided ctx f vs.length with
  | none => simp only [heachE] at h; exact (refuse_ok h).elim
  | some qE =>
    cases heachR : eachOfStrided ctx rg.f rg.args.length with
    | none => simp only [heachE, heachR] at h; exact (refuse_ok h).elim
    | some qR =>
      obtain ⟨paramsE, xE, bE, hiE, ebE⟩ := qE
      obtain ⟨paramsR, xR, bR, hiR, ebR⟩ := qR
      simp only [heachE, heachR] at h
      split at h
      · exact (refuse_ok h).elim
      next hlenOk =>
        have hlenOk' : hiE = hiR ∧ ebE = ebR ∧ ebR = rg.elemBytes ∧ hiE * ebE ≤ n := by
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hlenOk
          omega
        obtain ⟨hEqHi, hEqEb, hEqRgb, hHiLe⟩ := hlenOk'
        subst hEqHi hEqEb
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
        obtain ⟨name', r', n', paramsR', xR', bR', hiR', q1, q2, heb', q3, q4, qvalid, q5, _⟩ := hrg2
        rw [hrgw, hw] at q1
        injection q1 with q1; injection q1 with _ q1; injection q1 with q1 qn
        subst q1 qn
        rw [heachR] at q2
        injection q2 with q2; injection q2 with p1 q2; injection q2 with p2 q2; injection q2 with p3 q2; injection q2 with p4 p5
        subst p1 p2 p3 p4
        have hbR2 : ∀ a ∈ rg.args, a.bounded s2.nvars := fun a ha => SVal.bounded_mono c12.mono (hrg_b.2 a ha)
        have hvR2 : ∀ a ∈ rg.args, a.valid ctx s0 ρ2 := qvalid
        have hnnR2 : ∀ a ∈ rg.args, (semv ctx s0 ρ2 a).nonneg := fun a ha => by
          have hab : a.bounded s1.nvars := SVal.bounded_mono c1.mono (hrg_b.2 a ha)
          rw [← semv_agree hab c2.agree]
          cases a with
          | lin r0 => exact hnnAll (.lin r0) ha
          | region _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
          | slice _ _ _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
          | bool _ => trivial
          | seq _ _ _ _ => exact Val.nonneg_bytes _
          | inRun _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
          | mutCall _ _ _ => simp only [semv]; exact Val.nonneg_bytes _
          | put base pv vv cl =>
            have hva : SVal.valid ctx s0 ρ1 (.put base pv vv cl) :=
              (SVal.valid_agree hab c2.agree).mpr (qvalid (.put base pv vv cl) ha)
            cases hml : mutValLen ctx base with
            | none => simp [SVal.valid, hml] at hva
            | some n =>
              obtain ⟨bs, _, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.put base pv vv cl) = some n from hml) hva
              rw [hsem]; exact Val.nonneg_bytes bs
        have hbE2 : ∀ a ∈ vs, a.bounded s2.nvars := fun a ha => SVal.bounded_mono c2.mono (bd1 a ha)
        have hvE2 : ∀ a ∈ vs, a.valid ctx s0 ρ2 := fun a ha => (SVal.valid_agree (bd1 a ha) c2.agree).mp (rv1 a ha)
        have hvs_eq2 : vs.map (semv ctx s0 ρ2) = vs.map (semv ctx s0 ρ1) :=
          List.map_congr_left fun a ha => (semv_agree (bd1 a ha) c2.agree).symm
        have hBoth : s' = s2 ∧ ∀ j : Nat, j < hiE →
            Value ctx.defs ((xE, .int j) :: paramsE.zip (vs.map (semv ctx s0 ρ1))) bE (.int (load st.mem (s0.reg r + j * ebE) ebE)) := by
          by_cases hhi0 : hiE = 0
          · simp only [hhi0, beq_self_eq_true, ↓reduceIte] at h
            cases V.pure_ok h
            exact ⟨rfl, fun j hj => by omega⟩
          · have hhi_ne : (hiE == 0) = false := beq_false_of_ne hhi0
            simp only [hhi_ne, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · split at h
              · cases hpts : symEnsureRangePoints ctx paramsR xR bR rg.args paramsE xE bE vs ebE s2 0 hiE _ with
                | error _ => rw [hpts] at h; cases h
                | ok p =>
                  rw [hpts] at h
                  have hs' : s' = s2 := (Prod.mk.inj (Except.ok.inj h)).1.symm
                  refine ⟨hs', fun j hj => ?_⟩
                  have := symEnsureRangePoints_sound E c2.holds c2.wf hbR2 hvR2 hnnR2 hbE2 hvE2 0 hiE _ _ hpts
                    (fun j' _ hj' => by
                      have hq := q5 j' (by simp only [hrgfs, ↓reduceIte]; omega) (by omega)
                      rwa [← hEqRgb] at hq) j (Nat.zero_le _) (by omega)
                  rwa [hvs_eq2] at this
              · cases h
            · cases hpt : symEnsureRangePoint ctx paramsR xR bR rg.args paramsE xE bE vs ebE (Lin.var s2.nvars)
                  { s2 with nvars := s2.nvars + 1, facts := Lin.var s2.nvars :: Lin.sub (Lin.const ((hiE : Int) - 1)) (Lin.var s2.nvars) :: s2.facts } _ with
              | error _ => rw [hpt] at h; cases h
              | ok p =>
                rw [hpt] at h
                have hs' : s' = s2 := (Prod.mk.inj (Except.ok.inj h)).1.symm
                refine ⟨hs', fun j hj => ?_⟩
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
                have hrg_eq3 : rg.args.map (semv ctx s0 ρ3) = rg.args.map (semv ctx s0 ρ2) :=
                  List.map_congr_left fun a ha => (semv_agree (hbR2 a ha) ag1).symm
                have hvs_eq3 : vs.map (semv ctx s0 ρ3) = vs.map (semv ctx s0 ρ1) := by
                  rw [← hvs_eq2]
                  exact List.map_congr_left fun a ha => (semv_agree (hbE2 a ha) ag1).symm
                have hq3 : Value ctx.defs ((xR, .int j) :: paramsR.zip (rg.args.map (semv ctx s0 ρ3))) bR (.int (load st.mem (s0.reg r + j * ebE) ebE)) := by
                  rw [hrg_eq3]
                  have hq := q5 j (by simp only [hrgfs, ↓reduceIte]; omega) hj
                  rwa [← hEqRgb] at hq
                have := symEnsureRangePoint_sound E hpt H1 wf1 hidx_b (by simp [ev_var, ρ3])
                  (fun a ha => SVal.bounded_mono (Nat.le_succ _) (hbR2 a ha))
                  (fun a ha => (SVal.valid_agree (hbR2 a ha) ag1).mp (hvR2 a ha))
                  (fun a ha => by rw [← semv_agree (hbR2 a ha) ag1]; exact hnnR2 a ha)
                  (fun a ha => SVal.bounded_mono (Nat.le_succ _) (hbE2 a ha))
                  (fun a ha => (SVal.valid_agree (hbE2 a ha) ag1).mp (hvE2 a ha))
                  hq3
                rwa [hvs_eq3] at this
        obtain ⟨hs'_eq, hEachPt⟩ := hBoth
        subst hs'_eq
        obtain ⟨_, _, heb_or, d, hd, hparams, _, hbody⟩ := eachOfStrided_spec heachE
        have body : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ1))) d.body
            (.bytes ((List.range (hiE * ebE)).map fun j => (st.mem (s0.reg r + j)).val)) := by
          rw [hparams]
          exact eachOfStrided_body_value st.mem (s0.reg r) heb_or hbody hEachPt
        have val : Value ctx.defs (ctx.contract.envAfter s0 st') e.value
            (.bytes ((List.range (hiE * ebE)).map fun j => (st.mem (s0.reg r + j)).val)) :=
          hres.value fun d' hd' _ => by rw [hd] at hd'; cases hd'; exact body
        refine ⟨ρ2, c12, ?_⟩
        unfold Ensure.holds
        refine ⟨r, n, 0, ((hiE * ebE : Nat) : Int), (List.range (hiE * ebE)).map fun j => st.mem (s0.reg r + j), List.mem_of_getElem? hw,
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

private theorem peelPuts_mutValLen (ctx : Ctx) : ∀ (mv : SVal), mutValLen ctx (peelPuts mv).1 = mutValLen ctx mv
  | .put base _ _ _ => by simp only [peelPuts]; exact peelPuts_mutValLen ctx base
  | .lin _ | .region _ | .slice _ _ _ | .bool _ | .seq _ _ _ _ | .inRun _ | .mutCall _ _ _ => rfl

private theorem peelPuts_props {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv n : Nat} :
    ∀ {mv : SVal} {bs : List Nat},
    mv.bounded nv → mv.valid ctx s0 ρ → mutValLen ctx mv = some n →
    semv ctx s0 ρ mv = .bytes bs → (hblen : bs.length = n) →
    ∃ bs0 : List Nat, ∃ (hlen0 : bs0.length = n), semv ctx s0 ρ (peelPuts mv).1 = .bytes bs0 ∧
      (∀ p ∈ (peelPuts mv).2, bounded nv p.1 ∧ bounded nv p.2 ∧ 0 ≤ ev ρ p.1 ∧ ev ρ p.1 < n) ∧
      (∀ (k : Nat) (hk : k < n), (∀ p ∈ (peelPuts mv).2, (ev ρ p.1).toNat ≠ k) →
        bs[k]'(by rw [hblen]; exact hk) = bs0[k]'(by rw [hlen0]; exact hk))
  | .put baseRow pv vv cl, bs, hbmv, hval, hml, hsem, hblen => by
    simp only [mutValLen] at hml
    simp only [SVal.valid, hml] at hval
    obtain ⟨hvbase, hp0, hplt, hvv0, hvvlt⟩ := hval
    obtain ⟨bs1, hlen1, _, hsem1⟩ := SVal.mut_bytes hml hvbase
    have hsem_eq : semv ctx s0 ρ (.put baseRow pv vv cl) = .bytes (bs1.set (ev ρ pv).toNat (ev ρ vv).toNat) := by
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
  | .seq _ _ _ _, _, _, _, hml, _, _ => by cases hml

private theorem peelPuts_linear_eq (ctx : Ctx) (s0 : State) {ρ : Nat → Int} {facts : List Row}
    (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {mv1 mv2 : SVal} {items rest : Items},
    (peelPuts mv1).1 = (peelPuts mv2).1 →
    mutLinearMatch facts (peelPuts mv1).2 (peelPuts mv2).2 = true →
    entailPutPairs facts (peelPuts mv1).2 (peelPuts mv2).2 items = .ok ((), rest) →
    semv ctx s0 ρ mv1 = semv ctx s0 ρ mv2
  | .put b1 o1 v1 _, .put b2 o2 v2 _, items, rest, hbase, hlm, hep => by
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
  | .put _ _ _ _, .lin _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _ _, .region _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _ _, .slice _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _ _, .bool _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _ _, .seq _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _ _, .inRun _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .put _ _ _ _, .mutCall _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .lin _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .region _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .slice _ _ _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .bool _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .seq _ _ _ _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .inRun _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
  | .mutCall _ _ _, .put _ _ _ _, _, _, _, hlm, _ => by simp [peelPuts, mutLinearMatch] at hlm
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
    obtain ⟨ρ1, c1, hbv1, hv1_ev⟩ := readMutByte_sound E e1 H wf hb1 hbidx hml1 hv1 hsem1 hlen1 hi0 hilt
    have hb2_1 := SVal.bounded_mono c1.mono hb2
    have hv2_1 := (SVal.valid_agree hb2 c1.agree).mp hv2
    have hsem2_1 : semv ctx s0 ρ1 mv2 = .bytes bs2 := by rw [← semv_agree hb2 c1.agree, hsem2]
    have eidx1 : ev ρ1 idx = ev ρ idx := (ev_agree hbidx c1.agree).symm
    obtain ⟨ρ2, c2, hbv2, hv2_ev⟩ :=
      readMutByte_sound E e2 c1.holds c1.wf hb2_1 (bounded_mono c1.mono hbidx) hml2 hv2_1 hsem2_1 hlen2
        (by rw [eidx1]; exact hi0) (by rw [eidx1]; exact hilt)
    have p1 := entail_sound g1 ρ2 c2.holds.facts
    have p2 := entail_sound g2 ρ2 c2.holds.facts
    simp only [ev_sub] at p1 p2
    have ev1_2 : ev ρ2 v1 = ev ρ1 v1 := (ev_agree hbv1 c2.agree).symm
    have hidx_eq : (ev ρ1 idx).toNat = (ev ρ idx).toNat := congrArg Int.toNat eidx1
    have hv2_ev' : ev ρ2 v2 = (bs2[(ev ρ idx).toNat]'(by rw [hlen2]; omega) : Int) := by
      have : bs2[(ev ρ1 idx).toNat]'(by rw [hlen2, eidx1]; omega) = bs2[(ev ρ idx).toNat]'(by rw [hlen2]; omega) := by
        congr 1
      rw [← this]; exact hv2_ev
    have hbit : bs1[(ev ρ idx).toNat]? = bs2[(ev ρ idx).toNat]? := by
      rw [List.getElem?_eq_getElem (by rw [hlen1]; omega), List.getElem?_eq_getElem (by rw [hlen2]; omega)]
      congr 1; omega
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
    exact applyPuts_mutValLen h (show mutValLen ctx (.put cur io vo false) = some n from hml)
  | [.lin _], _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .region _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .slice _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .bool _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .seq _ _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .inRun _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .put _ _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .lin _ :: .mutCall _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .region _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .slice _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .bool _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .seq _ _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .inRun _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .put _ _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim
  | .mutCall _ _ _ :: _, _, _, _, _, h, _ => by simp only [applyPuts] at h; exact (refuse_ok h).elim

theorem peelPuts_base_props {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nv n : Nat} :
    ∀ {mv : SVal}, mv.bounded nv → mv.valid ctx s0 ρ → mutValLen ctx mv = some n →
      (peelPuts mv).1.bounded nv ∧ (peelPuts mv).1.valid ctx s0 ρ ∧ mutValLen ctx (peelPuts mv).1 = some n
  | .put base _ _ _, hb, hv, hml => peelPuts_base_props (mv := base) hb.1 hv.1 hml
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
private theorem findMutCallIn_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars n : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {act m : SVal}, findMutCallIn facts n f args act = some m →
      act.bounded nvars → act.valid ctx s0 ρ →
      ∃ vs', m = .mutCall n f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | .mutCall n' f' vs', m, h, hb, hv => by
    unfold findMutCallIn at h
    by_cases hm : (n' == n && f' == f && mutArgsPlainEq facts vs' args) = true
    · simp only [hm, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, ha⟩ := hm
      exact ⟨vs', rfl, hb, hv, ha⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      have hvb : SVal.validList ctx s0 ρ vs' := by
        simp only [SVal.valid] at hv
        cases hfd : findDef ctx.defs f' with
        | none => simp [hfd] at hv
        | some d => simp only [hfd] at hv; exact hv.1
      exact findMutCallInList_sound h hb hvb
  | .put base _ _ _, m, h, hb, hv => by
    unfold findMutCallIn at h
    exact findMutCallIn_sound h hb.1 hv.1
  | .lin _, _, h, _, _ | .region _, _, h, _, _ | .slice _ _ _, _, h, _, _
  | .bool _, _, h, _, _ | .seq _ _ _ _, _, h, _, _ | .inRun _, _, h, _, _ => by
    simp [findMutCallIn] at h

private theorem findMutCallInList_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {nvars n : Nat}
    {facts : List Row} {f : String} {args : List SVal} :
    ∀ {vs : List SVal} {m : SVal}, findMutCallInList facts n f args vs = some m →
      SVal.boundedList nvars vs → SVal.validList ctx s0 ρ vs →
      ∃ vs', m = .mutCall n f vs' ∧ m.bounded nvars ∧ m.valid ctx s0 ρ ∧
        mutArgsPlainEq facts vs' args = true
  | [], _, h, _, _ => by simp [findMutCallInList] at h
  | v :: more, m, h, hb, hv => by
    unfold findMutCallInList at h
    cases hf : findMutCallIn facts n f args v with
    | some m0 =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact findMutCallIn_sound hf hb.1 hv.1
    | none =>
      simp only [hf] at h
      exact findMutCallInList_sound h hb.2 hv.2
end

private theorem evalMutArg_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {n : Nat} {actBase : SVal} {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items}
    {env : List (String × Val)} {e : SExpr} {ρ : Nat → Int} {st : State}
    (h : evalMutArg ctx n actBase s res items = .ok ((v, s'), rest))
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
    cases hfm : findMutCallIn s.facts n c.f c.args actBase with
    | some m =>
      simp only [hfm] at h
      have hp := V.pure_ok h; injection hp with hp _; injection hp with hv' hs'; subst hv' hs'
      obtain ⟨vs', rfl, hmB, hmV, ha⟩ := findMutCallIn_sound hfm habB habV
      have hcv := mutCall_semv_of_args hmV (mutArgsPlainEq_sound H.facts ha)
      exact ⟨ρ, Carried.here H wf, (sem.1 _).mpr hcv, hmB, hmV⟩
    | none =>
      simp only [hfm] at h
      exact hscalar h

private theorem evalMutArgList_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    {n : Nat} {actBase : SVal} {env : List (String × SVal)} :
    ∀ {args : SExpr} {s s' : Sym} {vs : List SVal} {items rest : Items} {ρ : Nat → Int} {st : State},
      evalMutArgList ctx n actBase env s args items = .ok ((vs, s'), rest) →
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
  | .withx _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .record _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .field _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ | .theNumber _ _ _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _
  | .thePower _ _ _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by
    unfold evalMutArgList at h; exact (refuse_ok h).elim

theorem evalMutSpec_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {n : Nat} {actBase : SVal} :
    ∀ (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {mv : SVal} {items rest : Items}
      {ρ : Nat → Int} {st : State},
    evalMutSpec ctx n actBase fuel env s e items = .ok ((mv, s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    actBase.bounded s.nvars → actBase.valid ctx s0 ρ → mutValLen ctx actBase = some n →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ mv.bounded s'.nvars ∧ mv.valid ctx s0 ρ' ∧
      mutValLen ctx mv = some n ∧
      Value ctx.defs (semEnv ctx s0 ρ' env) e (semv ctx s0 ρ' mv)
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp only [evalMutSpec] at h; exact (refuse_ok h).elim
  | fuel + 1, env, s, s', e, mv, items, rest, ρ, st, h, H, wf, habB, habV, habL, hb, hv => by
    cases e with
    | name x =>
      simp only [evalMutSpec] at h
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
      simp only [evalMutSpec] at h
      obtain ⟨⟨rv, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨v, s2⟩, r2, e2, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sr1, br1, vr1⟩ := seval_sound_v E env rhs e1 H wf hb hv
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
      obtain ⟨ρ3, c3, bmv, vmv, hml, hvb⟩ := evalMutSpec_sound E fuel h c2.holds c2.wf
        (SVal.bounded_mono c2.mono habB1) ((SVal.valid_agree habB1 c2.agree).mp habV1) habL hb2' hv2'
      have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) rhs (semv ctx s0 ρ3 v) := by
        rw [← semEnv_agree (hb.mono c1.mono) (c2.then c3).agree, ← semv_agree bv2 c3.agree]; exact hve2
      exact ⟨ρ3, c12.then c3, bmv, vmv, hml, (Value.letx_iff hve3 _).mpr hvb⟩
    | ifx c a b =>
      simp only [evalMutSpec] at h
      obtain ⟨⟨cv, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sc1, bc1, vc1⟩ := seval_sound_v E env c e1 H wf hb hv
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      have habB1 := SVal.bounded_mono c1.mono habB
      have habV1 := (SVal.valid_agree habB c1.agree).mp habV
      cases cv with
      | list _ | tail _ _ => exact (refuse_ok h).elim
      | val cv =>
        cases cv with
        | bool t =>
          simp only at h
          obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalMutSpec_sound E fuel h c1.holds c1.wf habB1 habV1 habL hb1 hv1
          have sc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool t) := by
            rw [← semEnv_agree hb1 c2.agree]; exact sc1
          exact ⟨ρ2, c1.then c2, bmv, vmv, hml, (Value.ifx sc2 _).mpr hvb⟩
        | lin _ | region _ | slice _ _ _ | seq _ _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
      | bit r =>
        simp only at h
        obtain ⟨lt, r2, e2, h⟩ := V.bind_ok h
        have hlt := isBelow_sound e2 ρ1 c1.holds.facts
        rw [ev_const] at hlt
        obtain ⟨hr0, hr1, hvc⟩ := sc1
        obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalMutSpec_sound E fuel h c1.holds c1.wf habB1 habV1 habL hb1 hv1
        have hvc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool (decide (ev ρ1 r = 1))) := by
          rw [← semEnv_agree hb1 c2.agree]; exact hvc
        refine ⟨ρ2, c1.then c2, bmv, vmv, hml, ?_⟩
        cases lt with
        | true =>
          have h0 : ev ρ1 r = 0 := by simp at hlt; omega
          rw [h0] at hvc2
          exact (Value.ifx hvc2 _).mpr hvb
        | false =>
          have h1 : ev ρ1 r = 1 := by simp at hlt; omega
          rw [h1] at hvc2
          exact (Value.ifx hvc2 _).mpr hvb
    | withx a puts =>
      simp only [evalMutSpec] at h
      obtain ⟨⟨base, s1⟩, r1, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, r2, e2, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, bb1, vb1, hml1, hva1⟩ := evalMutSpec_sound E fuel e1 H wf habB habV habL hb hv
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      obtain ⟨ρ2, c2, sp2, bp2, vp2⟩ := seval_sound_v E env puts e2 c1.holds c1.wf hb1 hv1
      cases pv with
      | val _ | tail _ _ | bit _ => exact (refuse_ok h).elim
      | list ps =>
        simp only at h
        obtain ⟨mv', r3, e3, h⟩ := V.bind_ok h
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
      simp only [evalMutSpec] at h
      by_cases hbad : ((f == "len") || own.contains f) = true
      · simp only [hbad, ↓reduceIte] at h; exact (refuse_ok h).elim
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      have hfl : (f == "len") = false := by cases h1 : (f == "len") <;> simp_all
      have hown : own.contains f = false := by cases h2 : own.contains f <;> simp_all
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
        have hunfold : ∀ {it}, evalMutSpec ctx n actBase fuel (d.params.zip vs) s1 d.body it = .ok ((mv, s'), rest) →
            ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ mv.bounded s'.nvars ∧ mv.valid ctx s0 ρ' ∧
              mutValLen ctx mv = some n ∧ Value ctx.defs (semEnv ctx s0 ρ' env) (.call f args) (semv ctx s0 ρ' mv) := by
          intro it hu
          have hb_d : EnvB s1.nvars (d.params.zip vs) := fun nv m => bv1 nv.2 (mem_zip_right m)
          have hv_d : EnvV ctx s0 ρ1 (d.params.zip vs) := fun nv m => vv1 nv.2 (mem_zip_right m)
          obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalMutSpec_sound E fuel hu c1.holds c1.wf habB1 habV1 habL hb_d hv_d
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
        | lin _ | region _ | slice _ _ _ | bool _ | seq _ _ _ _ | inRun _ | put _ _ _ _ => exact hunfold h1
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ | slice _ _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp only [evalMutSpec] at h; exact (refuse_ok h).elim

/-- Soundness of `evalPlaceMut`: constructs a valid, bounded byte-list `SVal` of length `n` equal to the
place expression `e` (using the arrival witness `hwit` when `allowCall = true` for `.mutCall`). -/
theorem evalPlaceMut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {n : Nat} :
    ∀ (allowCall : Bool) (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {mv : SVal}
      {items rest : Items} {ρ : Nat → Int} {st : State},
    evalPlaceMut ctx n allowCall fuel env s e items = .ok ((mv, s'), rest) →
    Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (allowCall = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
      Value ctx.defs (semEnv ctx s0 ρ env) e (.bytes bs)) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ mv.bounded s'.nvars ∧ mv.valid ctx s0 ρ' ∧
      mutValLen ctx mv = some n ∧
      Value ctx.defs (semEnv ctx s0 ρ' env) e (semv ctx s0 ρ' mv)
  | _, 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp only [evalPlaceMut] at h; exact (refuse_ok h).elim
  | allowCall, fuel + 1, env, s, s', e, mv, items, rest, ρ, st, h, H, wf, hb, hv, hwit => by
    cases e with
    | name x =>
      simp only [evalPlaceMut] at h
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
      simp only [evalPlaceMut] at h
      obtain ⟨⟨rv, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨v, s2⟩, _, e2, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sr1, br1, vr1⟩ := seval_sound_v E env rhs e1 H wf hb hv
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
      have hwit2 : allowCall = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
          Value ctx.defs (semEnv ctx s0 ρ2 ((x, v) :: env)) body (.bytes bs) := fun ha => by
        obtain ⟨bs, hlen, hlt, hv0⟩ := hwit ha
        rw [semEnv_agree hb c12.agree] at hv0
        exact ⟨bs, hlen, hlt, (Value.letx_iff hve2' _).mp hv0⟩
      obtain ⟨ρ3, c3, bmv, vmv, hml, hvb⟩ := evalPlaceMut_sound E allowCall fuel h c2.holds c2.wf hb2' hv2' hwit2
      have hve3 : Value ctx.defs (semEnv ctx s0 ρ3 env) rhs (semv ctx s0 ρ3 v) := by
        rw [← semEnv_agree hb2 c3.agree, ← semv_agree bv2 c3.agree]; exact hve2'
      exact ⟨ρ3, c12.then c3, bmv, vmv, hml, (Value.letx_iff hve3 _).mpr hvb⟩
    | ifx c a b =>
      simp only [evalPlaceMut] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, sc1, bc1, vc1⟩ := seval_sound_v E env c e1 H wf hb hv
      have hb1 := hb.mono c1.mono
      have hv1 := hv.agree hb c1.agree
      cases cv with
      | list _ | tail _ _ => exact (refuse_ok h).elim
      | val cv =>
        cases cv with
        | bool t =>
          simp only at h
          have hwit1 : allowCall = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
              Value ctx.defs (semEnv ctx s0 ρ1 env) (if t = true then a else b) (.bytes bs) := fun ha => by
            obtain ⟨bs, hlen, hlt, hv0⟩ := hwit ha
            rw [semEnv_agree hb c1.agree] at hv0
            exact ⟨bs, hlen, hlt, (Value.ifx sc1 _).mp hv0⟩
          obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalPlaceMut_sound E allowCall fuel h c1.holds c1.wf hb1 hv1 hwit1
          have sc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool t) := by
            rw [← semEnv_agree hb1 c2.agree]; exact sc1
          exact ⟨ρ2, c1.then c2, bmv, vmv, hml, (Value.ifx sc2 _).mpr hvb⟩
        | lin _ | region _ | slice _ _ _ | seq _ _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
      | bit r =>
        simp only at h
        obtain ⟨lt, _, e2, h⟩ := V.bind_ok h
        have hlt := isBelow_sound e2 ρ1 c1.holds.facts
        rw [ev_const] at hlt
        obtain ⟨hr0, hr1, hvc⟩ := sc1
        have hcond_eq : decide (ev ρ1 r = 1) = !lt := by
          cases lt <;> simp at hlt ⊢ <;> omega
        have hwit1 : allowCall = true → ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
            Value ctx.defs (semEnv ctx s0 ρ1 env) (if lt = true then b else a) (.bytes bs) := fun ha => by
          obtain ⟨bs, hlen, hlt', hv0⟩ := hwit ha
          rw [semEnv_agree hb c1.agree] at hv0
          rw [hcond_eq] at hvc
          have hbr := (Value.ifx hvc _).mp hv0
          cases lt <;> exact ⟨bs, hlen, hlt', by simpa using hbr⟩
        obtain ⟨ρ2, c2, bmv, vmv, hml, hvb⟩ := evalPlaceMut_sound E allowCall fuel h c1.holds c1.wf hb1 hv1 hwit1
        have hvc2 : Value ctx.defs (semEnv ctx s0 ρ2 env) c (.bool (!lt)) := by
          rw [← semEnv_agree hb1 c2.agree, ← hcond_eq]; exact hvc
        refine ⟨ρ2, c1.then c2, bmv, vmv, hml, ?_⟩
        cases lt <;> exact (Value.ifx hvc2 _).mpr (by simpa using hvb)
    | withx a puts =>
      simp only [evalPlaceMut] at h
      obtain ⟨⟨base, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, bb1, vb1, hml1, hva1⟩ := evalPlaceMut_sound E false fuel e1 H wf hb hv (fun hc => by cases hc)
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
      simp only [evalPlaceMut] at h
      cases allowCall with
      | false => simp only [Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hbad : ((f == "len") || own.contains f) = true
        · simp only [hbad, ↓reduceIte] at h; exact (refuse_ok h).elim
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        have hfl : (f == "len") = false := by cases h1 : (f == "len") <;> simp_all
        have hown : own.contains f = false := by cases h2 : own.contains f <;> simp_all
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
            obtain ⟨bs, hbs_len, hbs_lt, hv_call⟩ := hwit rfl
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
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ | slice _ _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp only [evalPlaceMut] at h; exact (refuse_ok h).elim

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
    cases hlk : s.muts.lookup (.out w) with
    | none => simp only [hlk] at h; exact (refuse_ok h).elim
    | some pmb =>
      rcases pmb with ⟨mvAct, bcAct⟩
      simp only [hlk] at h
      obtain ⟨⟨mvSpec, s1⟩, r1, e1, h⟩ := V.bind_ok h
      have hmut_mem : (.out w, (mvAct, bcAct)) ∈ s.muts := lookup_mem hlk
      obtain ⟨base', n', bsAct, hloc, hmlAct, hvAct, hsemAct, hlenAct, hmemAct⟩ := H.muts (.out w) mvAct bcAct hmut_mem
      obtain ⟨_, nm', r', ho', rfl⟩ := hloc
      rw [hw] at ho'; injection ho' with ho'; injection ho' with _ ho'; injection ho' with hr' hn'; subst hr' hn'
      have hbAct : mvAct.bounded s.nvars := wf.muts (.out w) mvAct bcAct hmut_mem
      obtain ⟨habB, habV, habL⟩ := peelPuts_base_props hbAct hvAct hmlAct
      obtain ⟨ρ1, c1, hbSpec, hvSpec, hmlSpec, hvalSpec⟩ := evalMutSpec_sound E MUT_FUEL e1 H wf habB habV habL hb hv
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
        have hm := hmemAct k (by rw [hlenAct, ← hbsLen]; exact hk)
        simpa only [hbs_eq] using hm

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
    split at h
    · exact symEnsureMut_sound E hw h H wf hb hv henv hmem
    · cases hv_e : e.value with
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

private theorem slistEach_muts {ctx : Ctx} {env : List (String × SVal)} {x : String} {b : SExpr} :
    ∀ {k n : Nat} {s s' : Sym} {rows : List Row} {items rest : Items},
      slistEach ctx env x b k n s items = .ok ((rows, s'), rest) → s'.muts = s.muts
  | _, 0, _, _, _, _, _, h => by unfold slistEach at h; cases V.pure_ok h; rfl
  | k, n + 1, _, _, _, _, _, h => by
    unfold slistEach at h
    obtain ⟨⟨v, s1⟩, _, hv, h⟩ := V.bind_ok h
    obtain ⟨⟨r, s2⟩, _, hr, h⟩ := V.bind_ok h
    obtain ⟨_, _, _, h⟩ := V.bind_ok h
    obtain ⟨⟨more, s3⟩, _, hm, h⟩ := V.bind_ok h
    cases V.pure_ok h
    exact (slistEach_muts hm).trans ((numberVWith_muts (opener_muts DEEP) hr).trans (seval_muts hv))

theorem slist_muts {ctx : Ctx} :
    ∀ (fuel : Nat) {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {rows : List Row} {items rest : Items},
      slist ctx fuel env s e items = .ok ((rows, s'), rest) → s'.muts = s.muts
  | 0, _, _, _, _, _, _, _, h => by unfold slist at h; exact (refuse_ok h).elim
  | fuel + 1, env, e, s, s', rows, items, rest, h => by
    cases e with
    | list itemsE =>
      unfold slist at h
      obtain ⟨⟨vs, s1⟩, _, hv, h⟩ := V.bind_ok h
      cases vs with
      | list vs => obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; exact seval_muts hv
      | _ => exact (refuse_ok h).elim
    | bin op a b =>
      unfold slist at h
      by_cases hop : (op == "++") = true
      · simp only [hop, ↓reduceIte] at h
        obtain ⟨⟨_, s1⟩, _, ha, h⟩ := V.bind_ok h
        obtain ⟨⟨_, s2⟩, _, hb, h⟩ := V.bind_ok h
        cases V.pure_ok h
        exact (slist_muts fuel hb).trans (slist_muts fuel ha)
      · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
    | ifx c a b =>
      unfold slist at h
      obtain ⟨⟨vc, s1⟩, _, hc, h⟩ := V.bind_ok h
      cases vc with
      | val vv =>
        cases vv with
        | bool t =>
          have hbr : s'.muts = s1.muts := by
            cases t <;> (simp only [↓reduceIte, Bool.false_eq_true] at h; exact slist_muts fuel h)
          exact hbr.trans (seval_muts hc)
        | _ => exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | letx x e restE =>
      unfold slist at h
      obtain ⟨⟨v, s1⟩, _, he, h⟩ := V.bind_ok h
      have hm1 := seval_muts he
      cases v with
      | val vv =>
        cases vv with
        | bool _ => exact (refuse_ok h).elim
        | _ =>
          obtain ⟨⟨v', s2⟩, _, hv, h⟩ := V.bind_ok h
          exact ((slist_muts fuel h).trans (argumentV_muts (opener_muts DEEP) hv)).trans hm1
      | _ =>
        obtain ⟨⟨v', s2⟩, _, hv, h⟩ := V.bind_ok h
        exact ((slist_muts fuel h).trans (argumentV_muts (opener_muts DEEP) hv)).trans hm1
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
              · simp only [hhi, ↓reduceIte] at h; exact slistEach_muts h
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
          · simp only [hpe, ↓reduceIte] at h; exact (slist_muts fuel h).trans (seval_muts ha)
          · simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
    | num _ | name _ | index _ _ | nil | cons _ _ | slice _ _ _ | withx _ _
    | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      unfold slist at h; exact (refuse_ok h).elim

private theorem evalMutArg_muts {ctx : Ctx} {n : Nat} {actBase : SVal} {s s' : Sym} {res : SRes} {v : SVal} {items rest : Items}
    (h : evalMutArg ctx n actBase s res items = .ok ((v, s'), rest)) : s'.muts = s.muts := by
  unfold evalMutArg at h
  cases res with
  | list _ | bit _ => exact (refuse_ok h).elim
  | val _ => cases V.pure_ok h; rfl
  | tail c hi =>
    have hsc : ∀ {it}, (do let (r, s1) ← heldFor ctx (opener ctx DEEP) false hi s c; pure (SVal.lin r, s1)) it = .ok ((v, s'), rest) → s'.muts = s.muts := by
      intro it hs; obtain ⟨⟨_, s1⟩, _, e1, hs⟩ := V.bind_ok hs; cases V.pure_ok hs; exact heldFor_muts (opener_muts DEEP) e1
    cases hfm : findMutCallIn s.facts n c.f c.args actBase with
    | some _ => simp only [hfm] at h; cases V.pure_ok h; rfl
    | none => simp only [hfm] at h; exact hsc h

private theorem evalMutArgList_muts {ctx : Ctx} {n : Nat} {actBase : SVal} {env : List (String × SVal)} :
    ∀ {args : SExpr} {s s' : Sym} {vs : List SVal} {items rest : Items},
    evalMutArgList ctx n actBase env s args items = .ok ((vs, s'), rest) → s'.muts = s.muts
  | .nil, _, _, _, _, _, h => by unfold evalMutArgList at h; cases V.pure_ok h; rfl
  | .cons a restE, _, _, _, _, _, h => by
    unfold evalMutArgList at h
    obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
    obtain ⟨⟨_, s3⟩, _, e3, h⟩ := V.bind_ok h
    cases V.pure_ok h
    exact ((evalMutArgList_muts e3).trans (evalMutArg_muts e2)).trans (seval_muts e1)
  | .num _, _, _, _, _, _, h | .name _, _, _, _, _, _, h | .bin _ _ _, _, _, _, _, _, h
  | .ifx _ _ _, _, _, _, _, _, h | .index _ _, _, _, _, _, _, h | .call _ _, _, _, _, _, _, h
  | .list _, _, _, _, _, _, h | .letx _ _ _, _, _, _, _, _, h | .each _ _ _ _, _, _, _, _, _, h
  | .slice _ _ _, _, _, _, _, _, h | .withx _ _, _, _, _, _, _, h | .record _ _, _, _, _, _, _, h
  | .field _ _, _, _, _, _, _, h | .theNumber _ _ _ _ _, _, _, _, _, _, h | .thePower _ _ _, _, _, _, _, _, h => by
    unfold evalMutArgList at h; exact (refuse_ok h).elim

theorem evalMutSpec_muts {ctx : Ctx} {n : Nat} {actBase : SVal} :
    ∀ (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {mv : SVal} {items rest : Items},
    evalMutSpec ctx n actBase fuel env s e items = .ok ((mv, s'), rest) → s'.muts = s.muts
  | 0, _, _, _, _, _, _, _, h => by simp only [evalMutSpec] at h; exact (refuse_ok h).elim
  | fuel + 1, env, s, s', e, mv, items, rest, h => by
    cases e with
    | name x =>
      simp only [evalMutSpec] at h
      cases hl : env.lookup x with
      | none => simp only [hl] at h; exact (refuse_ok h).elim
      | some v =>
        simp only [hl] at h; split at h
        · cases V.pure_ok h; rfl
        · exact (refuse_ok h).elim
    | letx x rhs body =>
      simp only [evalMutSpec] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      exact ((evalMutSpec_muts fuel h).trans (evalMutArg_muts e2)).trans (seval_muts e1)
    | ifx c a b =>
      simp only [evalMutSpec] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases cv with
      | val vv =>
        cases vv with
        | bool _ => exact (evalMutSpec_muts fuel h).trans (seval_muts e1)
        | _ => exact (refuse_ok h).elim
      | bit _ =>
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        exact (evalMutSpec_muts fuel h).trans (seval_muts e1)
      | _ => exact (refuse_ok h).elim
    | withx a puts =>
      simp only [evalMutSpec] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      cases pv with
      | list _ =>
        obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h
        exact (seval_muts e2).trans (evalMutSpec_muts fuel e1)
      | _ => exact (refuse_ok h).elim
    | call f args =>
      simp only [evalMutSpec] at h
      split at h
      · exact (refuse_ok h).elim
      · cases hfd : findDef ctx.defs f with
        | none => simp only [hfd] at h; exact (refuse_ok h).elim
        | some d =>
          simp only [hfd] at h
          obtain ⟨⟨vs, s1⟩, _, e1, h1⟩ := V.bind_ok h; clear h
          have hm1 := evalMutArgList_muts e1
          split at h1
          · exact (refuse_ok h1).elim
          · cases actBase with
            | mutCall _ _ _ =>
              dsimp only at h1
              split at h1
              · split at h1
                · cases V.pure_ok h1; exact hm1
                · split at h1
                  · exact (evalMutSpec_muts fuel h1).trans hm1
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
                            · exact (evalMutSpec_muts fuel h2).trans hm1
                            · exact (refuse_ok h2).elim
                        | succ _ => exact (refuse_ok h2).elim
                      | proof _ | know _ | clear => exact (refuse_ok h2).elim
              · exact (evalMutSpec_muts fuel h1).trans hm1
            | _ => exact (evalMutSpec_muts fuel h1).trans hm1
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ | slice _ _ _
    | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp only [evalMutSpec] at h; exact (refuse_ok h).elim

theorem evalPlaceMut_muts {ctx : Ctx} {n : Nat} :
    ∀ (allowCall : Bool) (fuel : Nat) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {mv : SVal} {items rest : Items},
    evalPlaceMut ctx n allowCall fuel env s e items = .ok ((mv, s'), rest) → s'.muts = s.muts
  | _, 0, _, _, _, _, _, _, _, h => by simp only [evalPlaceMut] at h; exact (refuse_ok h).elim
  | allowCall, fuel + 1, env, s, s', e, mv, items, rest, h => by
    cases e with
    | name x =>
      simp only [evalPlaceMut] at h
      cases hl : env.lookup x with
      | none => simp only [hl] at h; exact (refuse_ok h).elim
      | some v =>
        simp only [hl] at h; split at h
        · cases V.pure_ok h; rfl
        · exact (refuse_ok h).elim
    | letx x rhs body =>
      simp only [evalPlaceMut] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s2⟩, _, e2, h⟩ := V.bind_ok h
      exact ((evalPlaceMut_muts allowCall fuel h).trans (argumentV_muts (opener_muts DEEP) e2)).trans (seval_muts e1)
    | ifx c a b =>
      simp only [evalPlaceMut] at h
      obtain ⟨⟨cv, s1⟩, _, e1, h⟩ := V.bind_ok h
      cases cv with
      | val vv =>
        cases vv with
        | bool _ => exact (evalPlaceMut_muts allowCall fuel h).trans (seval_muts e1)
        | _ => exact (refuse_ok h).elim
      | bit _ => obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact (evalPlaceMut_muts allowCall fuel h).trans (seval_muts e1)
      | _ => exact (refuse_ok h).elim
    | withx a puts =>
      simp only [evalPlaceMut] at h
      obtain ⟨⟨_, s1⟩, _, e1, h⟩ := V.bind_ok h
      obtain ⟨⟨pv, s2⟩, _, e2, h⟩ := V.bind_ok h
      cases pv with
      | list _ => obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; exact (seval_muts e2).trans (evalPlaceMut_muts false fuel e1)
      | _ => exact (refuse_ok h).elim
    | call f args =>
      simp only [evalPlaceMut] at h
      split at h
      · exact (refuse_ok h).elim
      · split at h
        · exact (refuse_ok h).elim
        · cases hfd : findDef ctx.defs f with
          | none => simp only [hfd] at h; exact (refuse_ok h).elim
          | some d =>
            simp only [hfd] at h
            obtain ⟨⟨av, s1⟩, _, e1, h⟩ := V.bind_ok h
            cases av with
            | list _ =>
              dsimp only at h
              split at h
              · exact (refuse_ok h).elim
              · cases V.pure_ok h; exact seval_muts e1
            | _ => exact (refuse_ok h).elim
    | num _ | bin _ _ _ | index _ _ | list _ | nil | cons _ _ | each _ _ _ _ | slice _ _ _
    | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp only [evalPlaceMut] at h; exact (refuse_ok h).elim

theorem mutEq_muts {ctx : Ctx} {s s' : Sym} {mv1 mv2 : SVal} {items rest : Items}
    (h : mutEq ctx s mv1 mv2 items = .ok (s', rest)) : s'.muts = s.muts := by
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
            pure s2) s0 ps it0 = .ok (s1, it1) → s1.muts = s0.muts := by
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
          exact ((ih hrest).trans (readMutByte_muts e2)).trans (readMutByte_muts e1)
      exact hfold _ h

end Ode
