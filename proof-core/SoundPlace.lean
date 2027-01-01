import SoundLoad
/-!
# Why the verifier's yes is right, 6: a place, and what holds there
-/
namespace Ode
open Arithmetic

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ m => nomatch m

theorem all_one {α : Type} {P : α → Prop} {a : α} (h : P a) : ∀ x ∈ [a], P x := fun x m => by
  simp only [List.mem_singleton] at m
  subst m
  exact h

theorem all_two {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) : ∀ x ∈ [a, b], P x := fun x m => by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
  rcases m with rfl | rfl
  · exact ha
  · exact hb

theorem Asserts.says {defs : List Def} {env : List (String × Val)} : ∀ {e : SExpr}, Asserts defs env e → LineSays defs env e
  | .bin op a b, h => by
    unfold Asserts at h; unfold LineSays
    split
    · next ha => rw [if_pos ha] at h; exact ⟨h.1.says, h.2.says⟩
    · next ha =>
      rw [if_neg ha] at h
      split
      · next ho => rw [if_pos ho] at h; exact h.imp Asserts.says Asserts.says
      · next ho =>
        rw [if_neg ho] at h
        split
        · next he =>
          rw [if_pos he] at h
          obtain ⟨v, h1, h2⟩ := h
          exact fun w => ⟨fun hw => Value.unique hw h1 ▸ h2, fun hw => Value.unique hw h2 ▸ h1⟩
        · next he => rw [if_neg he] at h; exact h
  | .num _, h | .name _, h | .ifx _ _ _, h | .index _ _, h | .call _ _, h | .list _, h | .nil, h
  | .cons _ _, h | .letx _ _ _, h | .each _ _ _ _, h | .slice _ _ _, h | .withx _ _, h => by simp only [Asserts] at h

/-- `e` is a comparison, and its left side has a value. -/
def Left (defs : List Def) (env : List (String × Val)) (e : SExpr) : Prop :=
  ∃ op a b v, e = .bin op a b ∧ (op == "&&") = false ∧ (op == "||") = false ∧ Value defs env a v

theorem LineSays.asserts {defs : List Def} {env : List (String × Val)} {e : SExpr} (h : LineSays defs env e) (l : Left defs env e) :
    Asserts defs env e := by
  obtain ⟨op, a, b, v, rfl, ha, ho, hv⟩ := l
  simp only [LineSays, ha, ho, Bool.false_eq_true, if_false] at h
  simp only [Asserts, ha, ho, Bool.false_eq_true, if_false]
  split
  · next he => rw [if_pos he] at h; exact ⟨v, hv, (h v).mp hv⟩
  · next he => rw [if_neg he] at h; exact h

theorem Meant.says {p : Bool} {defs : List Def} {env : List (String × Val)} {e : SExpr} (h : Meant p defs env e) : LineSays defs env e := by
  cases p
  · exact h
  · exact Asserts.says h

theorem meant_and {p : Bool} {defs : List Def} {env : List (String × Val)} {op : String} {a b : SExpr} (h : (op == "&&") = true) :
    Meant p defs env (.bin op a b) ↔ Meant p defs env a ∧ Meant p defs env b := by
  cases p <;> simp only [Meant, LineSays, Asserts, h, if_true]

theorem meant_or {p : Bool} {defs : List Def} {env : List (String × Val)} {op : String} {a b : SExpr} (h1 : (op == "&&") = false)
    (h : (op == "||") = true) : Meant p defs env (.bin op a b) ↔ Meant p defs env a ∨ Meant p defs env b := by
  cases p <;> simp only [Meant, LineSays, Asserts, h1, h, Bool.false_eq_true, if_false, if_true]

theorem mem_asked {p : Bool} {facts : List SFact} {f : SFact} (h : f ∈ asked p facts) :
    f ∈ facts ∨ ∃ a b, .same a b ∈ facts ∧ f = .number a := by
  unfold asked at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact .inl h
    · obtain ⟨g, mg, hg⟩ := List.mem_filterMap.mp h
      cases g with
      | same a b => simp only [Option.some.injEq] at hg; exact .inr ⟨a, b, mg, hg.symm⟩
      | _ => cases hg
  · exact .inl h

theorem asserts_rel {defs : List Def} {env : List (String × Val)} {op : String} {a b : SExpr} {X Y : Int} {P : Prop}
    (hna : (op == "&&") = false) (hno : (op == "||") = false) (hne : (op == "==") = false)
    (sa : Value defs env a (.int X)) (sb : Value defs env b (.int Y))
    (hP : binop op (.int X) (.int Y) = some (.bool true) ↔ P) : LineSays defs env (.bin op a b) ↔ P := by
  simp only [LineSays, hna, hno, hne, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    have ex := Value.unique h1 sa
    have ey := Value.unique h2 sb
    injection ex with ex
    injection ey with ey
    subst ex ey
    exact hP.mp h3
  · exact fun h => ⟨X, Y, sa, sb, hP.mpr h⟩

theorem asserts_eq {defs : List Def} {env : List (String × Val)} {a b : SExpr} {X Y : Int}
    (sa : Value defs env a (.int X)) (sb : Value defs env b (.int Y)) : LineSays defs env (.bin "==" a b) ↔ X = Y := by
  have h1 : ("==" == "&&") = false := rfl
  have h2 : ("==" == "||") = false := rfl
  simp only [LineSays, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
  constructor
  · intro h
    have := Value.unique ((h _).mp sa) sb
    injection this
  · intro h v
    subst h
    constructor
    · intro hv; rw [Value.unique hv sa]; exact sb
    · intro hv; rw [Value.unique hv sb]; exact sa

theorem asserts_call {defs : List Def} {env : List (String × Val)} {a b : SExpr} {V : Int} {Q : Val → Prop}
    (sa : ∀ x, Value defs env a x ↔ Q x) (sb : Value defs env b (.int V)) : LineSays defs env (.bin "==" a b) ↔ Q (.int V) := by
  have h1 : ("==" == "&&") = false := rfl
  have h2 : ("==" == "||") = false := rfl
  simp only [LineSays, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
  constructor
  · intro h; exact (sa _).mp ((h _).mpr sb)
  · intro h v
    have ha := (sa _).mpr h
    constructor
    · intro hv; rw [Value.unique hv ha]; exact sb
    · intro hv; rw [Value.unique hv sb]; exact ha

theorem asserts_symm {defs : List Def} {env : List (String × Val)} {a b : SExpr} :
    LineSays defs env (.bin "==" a b) ↔ LineSays defs env (.bin "==" b a) := by
  have h1 : ("==" == "&&") = false := rfl
  have h2 : ("==" == "||") = false := rfl
  simp only [LineSays, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
  exact ⟨fun h v => (h v).symm, fun h v => (h v).symm⟩

/-- The row of an order holds exactly when what the order says is so. -/
theorem orderRow_sound {op : String} {x y row : Row} {items rest : Items} {n : Nat} {ρ : Nat → Int} {defs : List Def} {env : List (String × Val)} {a b : SExpr}
    (h : orderRow op x y items = .ok (row, rest)) (hne : (op == "==") = false) (bx : bounded n x) (by' : bounded n y)
    (sa : Value defs env a (.int (ev ρ x))) (sb : Value defs env b (.int (ev ρ y))) :
    bounded n row ∧ Left defs env (.bin op a b) ∧ (row.holds ρ ↔ LineSays defs env (.bin op a b)) := by
  unfold orderRow at h
  split at h
  next is =>
    cases V.pure_ok h; have fe : op = "<=" := by simpa using is
    subst fe
    refine ⟨bounded_sub by' bx, ⟨_, _, _, _, rfl, rfl, rfl, sa⟩, ?_⟩
    rw [asserts_rel rfl rfl hne sa sb (P := ev ρ x ≤ ev ρ y) (by simp [binop]), holds_iff, ev_sub]; omega
  split at h
  next is =>
    cases V.pure_ok h; have fe : op = "<" := by simpa using is
    subst fe
    refine ⟨bounded_sub (bounded_sub by' bx) (bounded_const _ _), ⟨_, _, _, _, rfl, rfl, rfl, sa⟩, ?_⟩
    rw [asserts_rel rfl rfl hne sa sb (P := ev ρ x < ev ρ y) (by simp [binop]), holds_iff, ev_sub, ev_sub, ev_const]; omega
  split at h
  next is =>
    cases V.pure_ok h; have fe : op = ">=" := by simpa using is
    subst fe
    refine ⟨bounded_sub bx by', ⟨_, _, _, _, rfl, rfl, rfl, sa⟩, ?_⟩
    rw [asserts_rel rfl rfl hne sa sb (P := ev ρ y ≤ ev ρ x) (by simp [binop]), holds_iff, ev_sub]; omega
  split at h
  next is =>
    cases V.pure_ok h; have fe : op = ">" := by simpa using is
    subst fe
    refine ⟨bounded_sub (bounded_sub bx by') (bounded_const _ _), ⟨_, _, _, _, rfl, rfl, rfl, sa⟩, ?_⟩
    rw [asserts_rel rfl rfl hne sa sb (P := ev ρ y < ev ρ x) (by simp [binop]), holds_iff, ev_sub, ev_sub, ev_const]; omega
  exact (refuse_ok h).elim

/-- A line of a place worked out on symbols: the rows and facts that come out hold exactly when what the
line says is so. -/
theorem assertion_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {rows : List Row} {sfacts : List SFact} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : assertion false false ctx env s e items = .ok ((rows, sfacts, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ r ∈ rows, bounded s'.nvars r) ∧ (∀ f ∈ sfacts, f.bounded s'.nvars) ∧
      (∀ f ∈ sfacts, f.valid ctx s0 ρ') ∧
      ((∀ f ∈ sfacts, f.holds ctx s0 ρ') → (∀ c c', .same c c' ∈ sfacts → (SFact.number c).holds ctx s0 ρ') → Left ctx.defs (semEnv ctx s0 ρ' env) e) ∧
      (((∀ r ∈ rows, r.holds ρ') ∧ (∀ f ∈ sfacts, f.holds ctx s0 ρ')) ↔ LineSays ctx.defs (semEnv ctx s0 ρ' env) e) := by
  cases e with
  | num _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | list _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | letx _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | each _ _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | slice _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | withx _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | name _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | ifx _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | index _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | call _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | nil => simp only [assertion] at h; exact (refuse_ok h).elim
  | cons _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | bin op a b =>
    simp only [assertion, Bool.false_and] at h
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, sa, ba, va⟩ := seval_sound_v E env a e1 H wf hb hv
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    obtain ⟨ρ2, c2, sb, bb, vb⟩ := seval_sound_v E env b e2 c1.holds c1.wf hb1 hv1
    have sa2 := SRes.sem_agree sa ba hb1 c2.agree
    have ba2 := SRes.bounded_mono c2.mono ba
    have va2 := SRes.valid_agree ba c2.agree va
    have nomem : ∀ (f : SFact), f ∈ ([] : List SFact) → f.holds ctx s0 ρ2 := all_nil
    have norow : ∀ (r : Row), r ∈ ([] : List Row) → r.holds ρ2 := all_nil
    split at h
    next hop =>
      have fe : op = "==" := by simpa using hop
      subst fe
      cases x with
      | list _ | bit _ => cases y <;> exact (refuse_ok h).elim
      | val vx =>
        cases vx with
        | lin x =>
          cases y with
          | list _ | bit _ => exact (refuse_ok h).elim
          | tail c _ =>
            simp only at h
            have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
            refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨bb, ba2⟩, all_one vb, fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, sa2⟩, ?_⟩
            rw [asserts_symm, asserts_call sb.1 sa2]
            exact ⟨fun hh => (hh.2 _ (List.mem_singleton.mpr rfl)).2, fun hh => ⟨norow, all_one ⟨vb, hh⟩⟩⟩
          | val vy =>
            cases vy with
            | lin y =>
              simp only at h
              simp only [SRes.sem, semv] at sa2 sb
              have bx : bounded s2.nvars x := ba2
              have by' : bounded s2.nvars y := bb
              have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
              refine ⟨ρ2, c1.then c2, all_two (bounded_sub bx by') (bounded_sub by' bx), all_nil, all_nil, fun _ _ => ⟨_, _, _, _, rfl, rfl, rfl, sa2⟩, ?_⟩
              rw [asserts_eq sa2 sb]
              constructor
              · intro hh
                have h1 := hh.1 _ (List.mem_cons_self ..)
                have h2 := hh.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                rw [holds_iff, ev_sub] at h1 h2
                omega
              · intro hh
                refine ⟨fun r m => ?_, nomem⟩
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
                rcases m with rfl | rfl <;> rw [holds_iff, ev_sub] <;> omega
            | _ => exact (refuse_ok h).elim
        | _ => cases y <;> exact (refuse_ok h).elim
      | tail c _ =>
        cases y with
        | list _ | bit _ => exact (refuse_ok h).elim
        | tail c' _ =>
          simp only at h
          have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
          refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨ba2, bb⟩, all_one ⟨va2, vb⟩, fun _ hn => (hn c c' (List.mem_singleton.mpr rfl)).2.elim fun _ hx => ⟨_, _, _, _, rfl, rfl, rfl, (sa2.1 _).mpr hx⟩, ?_⟩
          have h1 : ("==" == "&&") = false := rfl
          have h2 : ("==" == "||") = false := rfl
          simp only [LineSays, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
          constructor
          · intro hh v
            have := (hh.2 _ (List.mem_singleton.mpr rfl)).2.2 v
            exact (sa2.1 v).trans (this.trans (sb.1 v).symm)
          · intro hh
            refine ⟨norow, fun f m => ?_⟩
            simp only [List.mem_singleton] at m; subst m
            exact ⟨va2, vb, fun v => (sa2.1 v).symm.trans ((hh v).trans (sb.1 v))⟩
        | val vy =>
          cases vy with
          | lin y =>
            simp only at h
            have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
            refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨ba2, bb⟩, all_one va2, fun hf _ => ⟨_, _, _, _, rfl, rfl, rfl, (sa2.1 _).mpr (hf _ (List.mem_singleton.mpr rfl)).2⟩, ?_⟩
            rw [asserts_call sa2.1 sb]
            exact ⟨fun hh => (hh.2 _ (List.mem_singleton.mpr rfl)).2, fun hh => ⟨norow, all_one ⟨va2, hh⟩⟩⟩
          | _ => exact (refuse_ok h).elim
    next hop =>
      obtain ⟨⟨x, s3⟩, r3, e3, h⟩ := V.bind_ok h
      obtain ⟨⟨y, s4⟩, r4, e4, h⟩ := V.bind_ok h
      obtain ⟨row, r5, e5, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with e6 e7; injection e7 with e7 e8; subst e6 e7 e8
      have D := opener_sound E DEEP
      obtain ⟨ρ3, c3, ax, bx⟩ := numberV_sound D c2.holds c2.wf e3 sa2 ba2 va2
      obtain ⟨ρ4, c4, ay, by'⟩ := numberV_sound D c3.holds c3.wf e4 (SRes.sem_agree sb bb (hb1.mono c2.mono) c3.agree) (SRes.bounded_mono c3.mono bb) (SRes.valid_agree bb c3.agree vb)
      have env4 := semEnv_agree (ctx := ctx) (s0 := s0) (hb1.mono (Nat.le_trans c2.mono c3.mono)) c4.agree
      rw [semEnv_agree (hb1.mono c2.mono) c3.agree, env4, ev_agree bx c4.agree] at ax
      rw [env4] at ay
      obtain ⟨br, left, says⟩ := orderRow_sound e5 (by simpa using hop) (bounded_mono c4.mono bx) by' ax ay
      exact ⟨ρ4, ((c1.then c2).then c3).then c4, all_one br, all_nil, all_nil, fun _ _ => left, ⟨fun hh => says.mp (hh.1 _ (List.mem_singleton.mpr rfl)), fun hh => ⟨all_one (says.mpr hh), all_nil⟩⟩⟩

theorem Agree.symm {n : Nat} {ρ ρ' : Nat → Int} (a : Agree n ρ ρ') : Agree n ρ' ρ := fun k hk => (a k hk).symm

/-- Facts of the specification the verifier has come to, one after another: all are so. -/
theorem specGoals_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) :
    ∀ (goals : List SFact) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (specGoal ctx SPEC_FUEL) s goals items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    (∀ f ∈ goals, f.bounded s.nvars) → (∀ f ∈ goals, f.valid ctx s0 ρ) →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ f ∈ goals, f.holds ctx s0 ρ'
  | [], s, s', items, rest, ρ, st, h, H, wf, _, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf, all_nil⟩
  | g :: more, s, s', items, rest, ρ, st, h, H, wf, hb, hv => by
    simp only [fold] at h
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, g1⟩ := specGoal_sound E SPEC_FUEL e1 H wf (hb g (List.mem_cons_self ..)) (hv g (List.mem_cons_self ..))
    obtain ⟨ρ2, c2, g2⟩ := specGoals_sound E more h c1.holds c1.wf
      (fun f m => SFact.bounded_mono c1.mono (hb f (List.mem_cons_of_mem _ m)))
      (fun f m => SFact.valid_agree (hb f (List.mem_cons_of_mem _ m)) c1.agree (hv f (List.mem_cons_of_mem _ m)))
    refine ⟨ρ2, c1.then c2, fun f m => ?_⟩
    cases m with
    | head => exact SFact.holds_agree (SFact.bounded_mono c1.mono (hb g (List.mem_cons_self ..))) c2.agree g1
    | tail _ m => exact g2 f m

/-- `entailRow` shows `r.holds ρ` either by the 32-bit word shortcut or by `entail`. -/
theorem entailRow_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {g : Row} {items rest : Items}
    (H : Holds ctx s0 ρ s st) (h : entailRow s g items = .ok ((), rest)) : g.holds ρ := by
  unfold entailRow at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    have hlt : ev ρ (Lin.sub (Lin.const g.constant) g) < W32i := by
      rcases hc.2 with hw | hb
      · exact (isWord32Row_sound H hw).2
      · exact (knownBelow_sound H hb).2
    rw [ev_sub, ev_const] at hlt
    rw [holds_iff]; unfold W32i at *; omega
  · exact entail_sound h ρ H.facts

/-- Helper: atomic case of `establish_sound`. -/
private theorem establishAtom_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {q : Bool} (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : establishAtom q ctx env s e items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Meant q ctx.defs (semEnv ctx s0 ρ' env) e := by
  unfold establishAtom at h
  obtain ⟨⟨rows, sfacts, s1⟩, r1, e1, h⟩ := V.bind_ok h
  obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨ρ1, c1, br, bf, vf, left, iff1⟩ := assertion_sound E env e1 H wf hb hv
  have hrows : ∀ r ∈ rows, r.holds ρ1 := fun r m => by
    obtain ⟨items', r', hr⟩ := each_mem e2 r m
    exact entailRow_sound c1.holds hr
  have bg : ∀ f ∈ asked q sfacts, f.bounded s1.nvars := fun f m => (mem_asked m).elim (bf f) fun ⟨_, _, m, e⟩ => e ▸ (bf _ m).1
  have vg : ∀ f ∈ asked q sfacts, f.valid ctx s0 ρ1 := fun f m => (mem_asked m).elim (vf f) fun ⟨_, _, m, e⟩ => e ▸ (vf _ m).1
  obtain ⟨ρ2, c2, hf⟩ := specGoals_sound E (asked q sfacts) h c1.holds c1.wf bg vg
  have hf1 : ∀ f ∈ asked q sfacts, f.holds ctx s0 ρ1 := fun f m => SFact.holds_agree (bg f m) c2.agree.symm (hf f m)
  have A : Meant q ctx.defs (semEnv ctx s0 ρ1 env) e := by
    cases q with
    | false => exact iff1.mp ⟨hrows, hf1⟩
    | true =>
      have hs : ∀ f ∈ sfacts, f.holds ctx s0 ρ1 := fun f m => hf1 f (List.mem_append_left _ m)
      exact (iff1.mp ⟨hrows, hs⟩).asserts (left hs fun c c' m => hf1 _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, m, rfl⟩)))
  rw [semEnv_agree (hb.mono c1.mono) c2.agree] at A
  exact ⟨ρ2, c1.then c2, A⟩

theorem specGoal_shape {ctx : Ctx} :
    ∀ (fuel : Nat) {s s' : Sym} {goal : SFact} {items rest : Items},
    specGoal ctx fuel s goal items = .ok (s', rest) → s'.shape = s.shape
  | 0, _, _, _, _, _, h => by simp only [specGoal] at h; exact (refuse_ok h).elim
  | fuel + 1, s, s', goal, items, rest, h => by
    simp only [specGoal] at h
    split at h
    · cases V.pure_ok h; rfl
    · obtain ⟨tk, _, _, h⟩ := V.bind_ok h
      cases tk with
      | none => cases h
      | some tok =>
        cases tok with
        | tag nm n =>
          dsimp only at h
          split at h
          · cases hm : (callsOf s.spec goal)[n]? with
            | none => simp only [hm] at h; exact (refuse_ok h).elim
            | some c =>
              simp only [hm] at h
              obtain ⟨s1, _, eo, h⟩ := V.bind_ok h
              exact (specGoal_shape fuel h).trans (openCall_shape eo)
          · split at h
            · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
            · split at h
              · cases h1 : (callsOf s.spec goal)[n / 256]? <;> cases h2 : (callsOf s.spec goal)[n % 256]? <;> simp only [h1, h2] at h
                · exact (refuse_ok h).elim
                · exact (refuse_ok h).elim
                · exact (refuse_ok h).elim
                · obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact (specGoal_shape fuel h).trans rfl
              · exact (refuse_ok h).elim
        | proof _ | know _ | clear => exact (refuse_ok h).elim

private theorem specGoals_shape {ctx : Ctx} :
    ∀ (sfacts : List SFact) {s s' : Sym} {items rest : Items},
    fold (specGoal ctx SPEC_FUEL) s sfacts items = .ok (s', rest) → s'.shape = s.shape
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    exact (specGoals_shape more h).trans (specGoal_shape SPEC_FUEL e1)

theorem assertion_shape {assumed promised : Bool} {ctx : Ctx} {env : List (String × SVal)} {s s' : Sym} {e : SExpr}
    {rows : List Row} {sfacts : List SFact} {items rest : Items}
    (h : assertion assumed promised ctx env s e items = .ok ((rows, sfacts, s'), rest)) : s'.shape = s.shape := by
  cases e with
  | bin op a b =>
    simp only [assertion] at h
    obtain ⟨⟨x, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, _, e2, h⟩ := V.bind_ok h
    have h12 : s2.shape = s.shape := (sevalWith_shape (opener_shape DEEP) e2).trans (sevalWith_shape (opener_shape DEEP) e1)
    split at h
    · cases x with
      | list _ | bit _ => cases y <;> exact (refuse_ok h).elim
      | tail _ _ =>
        cases y with
        | list _ | bit _ => exact (refuse_ok h).elim
        | tail _ _ => cases V.pure_ok h; exact h12
        | val v => cases v <;> first | exact (refuse_ok h).elim | (cases V.pure_ok h; exact h12)
      | val v =>
        cases v with
        | lin _ =>
          cases y with
          | list _ | bit _ => exact (refuse_ok h).elim
          | tail _ _ => cases V.pure_ok h; exact h12
          | val v => cases v <;> first | exact (refuse_ok h).elim | (cases V.pure_ok h; exact h12)
        | _ => cases y <;> exact (refuse_ok h).elim
    · obtain ⟨⟨_, s3⟩, _, e3, h⟩ := V.bind_ok h
      obtain ⟨⟨_, s4⟩, _, e4, h⟩ := V.bind_ok h
      obtain ⟨_, _, _, h⟩ := V.bind_ok h
      cases V.pure_ok h
      exact ((numberVWith_shape (opener_shape DEEP) e4).trans (numberVWith_shape (opener_shape DEEP) e3)).trans h12
  | _ => simp only [assertion] at h; exact (refuse_ok h).elim

private theorem establishAtom_shape {ctx : Ctx} {q : Bool} {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {items rest : Items}
    (h : establishAtom q ctx env s e items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold establishAtom at h
  obtain ⟨⟨_, sfacts, _⟩, _, ea, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  exact (specGoals_shape _ h).trans (assertion_shape ea)

private theorem rowOf_shape {ctx : Ctx} {env : List (String × SVal)} {e : SExpr} {k : Nat} {s s' : Sym} {r : Row} {items rest : Items}
    (h : rowOf ctx env e s k items = .ok ((r, s'), rest)) : s'.shape = s.shape := by
  unfold rowOf at h
  cases hc : (comparisons e)[k / 2]? with
  | none => rw [hc] at h; exact (refuse_ok h).elim
  | some c =>
    rw [hc] at h
    obtain ⟨⟨rows, _, _⟩, _, e1, h⟩ := V.bind_ok h
    dsimp only at h
    cases hr : rows[k % 2]? with
    | none => rw [hr] at h; exact (refuse_ok h).elim
    | some _ => rw [hr] at h; cases V.pure_ok h; exact assertion_shape e1

private theorem rowOf_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) {e : SExpr} {k : Nat}
    {s s' : Sym} {r : Row} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : rowOf ctx env e s k items = .ok ((r, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars r := by
  unfold rowOf at h
  cases hc : (comparisons e)[k / 2]? with
  | none => rw [hc] at h; exact (refuse_ok h).elim
  | some c =>
    rw [hc] at h
    obtain ⟨⟨rows, sfacts, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, br, _⟩ := assertion_sound E env e1 H wf hb hv
    dsimp only at h
    cases hr : rows[k % 2]? with
    | none => rw [hr] at h; exact (refuse_ok h).elim
    | some _ => rw [hr] at h; cases V.pure_ok h; exact ⟨ρ1, c1, br _ (List.mem_of_getElem? hr)⟩

/-- What is supposed of a row that has a value: the facts are more, and all else is as it was. -/
theorem supposed {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {r : Row} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (b : bounded s.nvars r) (hr : 0 ≤ ev ρ r) : Carried ctx s0 ρ s ρ { s with facts := [r] ++ s.facts } st :=
  ⟨Agree.refl _ _, Nat.le_refl _, { H with facts := fun f m => (Facts.mem_more.mp m).elim (fun eq => eq ▸ hr) (H.facts f) },
   { wf with facts := fun f m => (Facts.mem_more.mp m).elim (fun eq => eq ▸ b) (wf.facts f), words := wf.words.mono rfl rfl (Nat.le_refl _) }, Ext.refl _⟩

private theorem semEnv_lookup {ctx : Ctx} {s0 : State} {ρ : Nat → Int} :
    ∀ (env : List (String × SVal)) (x : String),
    (semEnv ctx s0 ρ env).lookup x = (env.lookup x).map (semv ctx s0 ρ)
  | [], _ => rfl
  | (y, sv) :: rest, x => by
    simp only [semEnv, List.map_cons, List.lookup]
    cases hxy : x == y
    · exact semEnv_lookup rest x
    · rfl

private theorem isFlatBytes_list {ctx : Ctx} {s0 : State} {ρ : Nat → Int} :
    ∀ (sv : SVal), sv.isFlatBytes = true → ∃ l : List Val, semv ctx s0 ρ sv = .list l ∧ ∀ z ∈ l, z.isScalar
  | .region r, _ => by
    simp only [semv]
    split <;> exact ⟨_, rfl, fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; trivial⟩
  | .slice r off len, _ => by
    simp only [semv]
    split <;> exact ⟨_, rfl, fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; trivial⟩
  | .inRun w, _ => by
    simp only [semv]
    split <;> exact ⟨_, rfl, fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; trivial⟩
  | .inSlice w off len, _ => by
    simp only [semv]
    split <;> exact ⟨_, rfl, fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; trivial⟩
  | .mutCall _ f args, _ =>
    ⟨(mutCallBytes ctx.defs f (semvList ctx s0 ρ args)).map fun b : Nat => .int b, rfl,
      fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; trivial⟩
  | .put base o v, h => by
    obtain ⟨l, hl, hall⟩ := isFlatBytes_list (ctx := ctx) (s0 := s0) (ρ := ρ) base h
    refine ⟨l.set (ev ρ o).toNat (.int (ev ρ v)), by simp only [semv, hl], fun z hz => ?_⟩
    rcases List.mem_or_eq_of_mem_set hz with hm | rfl
    · exact hall z hm
    · trivial
  | .lin _, h | .bool _, h | .made _ _ _ _ _ _, h | .items _, h => nomatch h

theorem envNonnegB_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) : ∀ {env : List (String × SVal)},
    EnvV ctx s0 ρ env → envNonnegB s env = true → EnvNonneg (semEnv ctx s0 ρ env)
  | [], _, _ => nofun
  | (x, sv) :: rest, hv, h => by
    simp only [envNonnegB, List.all_cons, Bool.and_eq_true] at h
    intro kv m
    simp only [semEnv, List.map_cons, List.mem_cons] at m
    rcases m with rfl | m
    · dsimp only
      have hsv : sv.valid ctx s0 ρ := hv (x, sv) (List.mem_cons_self ..)
      cases sv with
      | lin r => exact knownNonneg_sound H h.1
      | region _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
      | slice _ _ _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
      | bool _ => trivial
      | made _ _ _ _ _ _ => exact Val.nonneg_bytes _
      | inRun _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
      | inSlice _ _ _ => simp only [semv]; split <;> exact Val.nonneg_bytes _
      | put base pv vv =>
        cases hml : mutValLen ctx base with
        | none => simp [SVal.valid, hml] at hsv
        | some n =>
          obtain ⟨bs, _, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.put base pv vv) = some n from hml) hsv
          rw [hsem]; exact Val.nonneg_bytes bs
      | mutCall len _ _ =>
        obtain ⟨bs, _, _, hsem⟩ := SVal.mut_bytes (show mutValLen ctx (.mutCall len _ _) = some len from rfl) hsv
        rw [hsem]; exact Val.nonneg_bytes bs
      | items _ => cases h.1
    · exact envNonnegB_sound H (fun y my => hv y (List.mem_cons_of_mem _ my)) h.2 kv m

private theorem alwaysInt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {env : List (String × SVal)} {e : SExpr}
    (h : e.alwaysInt env = true) : ∃ k : Int, Value ctx.defs (semEnv ctx s0 ρ env) e (.int k) := by
  cases e with
  | num n =>
    have hn : 0 ≤ n := of_decide_eq_true h
    exact ⟨n, 1, by simp [evalSpec, hn]⟩
  | name x =>
    simp only [SExpr.alwaysInt] at h
    cases hlk : env.lookup x with
    | none => rw [hlk] at h; cases h
    | some sv =>
      rw [hlk] at h
      cases sv with
      | lin r => exact ⟨ev ρ r, 1, by simp [evalSpec, semEnv_lookup, hlk, semv]⟩
      | _ => cases h
  | _ => cases h

private theorem scalarVal_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {env : List (String × SVal)} {e : SExpr} {v : Val}
    (h : e.scalarVal env = true) (hv : Value ctx.defs (semEnv ctx s0 ρ env) e v) : v.isScalar := by
  obtain ⟨fuel, hf⟩ := hv
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ fuel =>
    cases e with
    | num n =>
      simp only [evalSpec] at hf
      split at hf
      · injection hf with hf; subst hf; trivial
      · cases hf
    | bin op a b =>
      simp only [evalSpec] at hf
      cases ha : evalSpec ctx.defs fuel (semEnv ctx s0 ρ env) a with
      | none => simp [ha] at hf
      | some va0 =>
        cases hb : evalSpec ctx.defs fuel (semEnv ctx s0 ρ env) b with
        | none => simp [ha, hb] at hf
        | some vb0 =>
          simp only [ha, hb] at hf
          cases va0 with
          | int ia =>
            cases vb0 with
            | int ib => have hbi := binop_ints op ia ib; rw [hf] at hbi; exact hbi
            | _ => simp [binop] at hf
          | _ => simp [binop] at hf
    | name x =>
      simp only [SExpr.scalarVal] at h
      simp only [evalSpec, semEnv_lookup] at hf
      cases hlk : env.lookup x with
      | none => simp [hlk] at hf
      | some sv =>
        rw [hlk] at h hf; simp only [Option.map_some, Option.some.injEq] at hf; subst hf
        cases sv <;> first | trivial | cases h
    | index arr idx =>
      cases arr with
      | name x =>
        simp only [SExpr.scalarVal] at h
        cases hlk : env.lookup x with
        | none => rw [hlk] at h; cases h
        | some sv =>
          rw [hlk] at h; dsimp only [Option.any] at h
          obtain ⟨l, hl, hall⟩ := isFlatBytes_list (ctx := ctx) (s0 := s0) (ρ := ρ) sv h
          simp only [evalSpec] at hf
          cases ha : evalSpec ctx.defs fuel (semEnv ctx s0 ρ env) (.name x) with
          | none => simp [ha] at hf
          | some va0 =>
            cases hi : evalSpec ctx.defs fuel (semEnv ctx s0 ρ env) idx with
            | none => simp [ha, hi] at hf
            | some vi0 =>
              simp only [ha, hi] at hf
              have hax : Value ctx.defs (semEnv ctx s0 ρ env) (.name x) (.list l) := ⟨1, by simp only [evalSpec, semEnv_lookup, hlk, Option.map_some, hl]⟩
              have heq := Value.unique ⟨fuel, ha⟩ hax; subst heq
              cases vi0 with
              | int k =>
                by_cases hk0 : 0 ≤ k
                · simp only [hk0, ↓reduceIte] at hf
                  exact hall v (List.mem_of_getElem? hf)
                · simp [hk0] at hf
              | _ => cases hf
      | _ => cases h
    | call f args =>
      by_cases hlen : f = "len"
      · subst hlen; simp only [evalSpec, beq_self_eq_true, ↓reduceIte] at hf
        cases hev : evalList (evalSpec ctx.defs fuel (semEnv ctx s0 ρ env)) args with
        | none => simp [hev] at hf
        | some vs =>
          simp only [hev] at hf
          cases vs with
          | nil => simp at hf
          | cons v0 rest =>
            cases v0 <;> cases rest <;> simp at hf
            subst hf; trivial
      · cases args with
        | cons a1 r1 =>
          cases r1 with
          | cons a2 r2 =>
            cases r2 with
            | nil =>
              simp only [SExpr.scalarVal, bne_iff_ne, ne_eq] at h
              have hown := viewWidth_own h
              have hfl : (f == "len") = false := beq_false_of_ne hlen
              have hleb : (f == "le_bytes") = false := beq_false_of_ne fun he => by subst he; exact h rfl
              simp only [evalSpec, hfl, hown, Bool.false_eq_true, ↓reduceIte] at hf
              cases hvs : evalList (evalSpec ctx.defs fuel (semEnv ctx s0 ρ env)) (.cons a1 (.cons a2 .nil)) with
              | none => simp [hvs] at hf
              | some vs =>
                simp only [hvs] at hf
                simp only [evalList] at hvs
                cases h1 : evalSpec ctx.defs fuel (semEnv ctx s0 ρ env) a1 with
                | none => simp [h1] at hvs
                | some v1 =>
                  cases h2 : evalSpec ctx.defs fuel (semEnv ctx s0 ρ env) a2 with
                  | none => simp [h1, h2] at hvs
                  | some v2 =>
                    simp only [h1, h2, evalList, Option.some.injEq] at hvs
                    subst hvs
                    cases v1 with
                    | list l0 =>
                      cases v2 with
                      | int i0 =>
                        simp only [builtin] at hf
                        by_cases hbad : viewWidth f = 0 ∨ i0 < 0
                        · simp [hbad] at hf
                        · simp only [hbad, ↓reduceIte] at hf
                          obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hf; trivial
                      | _ => simp [builtin] at hf
                    | int i0 =>
                      cases v2 with
                      | list l0 => simp [builtin, hleb] at hf
                      | _ => simp [builtin] at hf
                    | bool _ => simp [builtin] at hf
            | _ => simp [SExpr.scalarVal, hlen] at h
          | _ => simp [SExpr.scalarVal, hlen] at h
        | _ => simp [SExpr.scalarVal, hlen] at h
    | _ => cases h

private theorem mul_wrap_eq {va vb : Int} (ha : 0 ≤ va) (hb : 0 ≤ vb) (hlt : va * vb < M64) :
    (((va.toNat * vb.toNat) % M64 : Nat) : Int) = va * vb := by
  have heq : ((va.toNat * vb.toNat : Nat) : Int) = va * vb := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  have hlt_nat : va.toNat * vb.toNat < M64 := by
    have : ((va.toNat * vb.toNat : Nat) : Int) < (M64 : Nat) := by rw [heq]; exact hlt
    exact Int.ofNat_lt.mp this
  rw [Nat.mod_eq_of_lt hlt_nat, heq]

private theorem val_num {defs : List Def} {env : List (String × Val)} {k a : Int} (h : Value defs env (.num k) (.int a)) : a = k := by
  obtain ⟨fuel, hf⟩ := h
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ _ =>
    simp only [evalSpec] at hf
    split at hf
    · injection hf with hf; injection hf with hf; exact hf.symm
    · cases hf

private theorem smallProd_meant {p : Bool} {defs : List Def} {env : List (String × Val)} {e : SExpr}
    (hnn : EnvNonneg env) (A : Meant p defs env e) : Meant p defs env (smallProd e) := by
  have relMeant : ∀ {op : String} {x y : SExpr}, (op == "&&") = false → (op == "||") = false → (op == "==") = false →
      (Meant p defs env (.bin op x y) ↔ ∃ vx vy : Int, Value defs env x (.int vx) ∧ Value defs env y (.int vy) ∧ binop op (.int vx) (.int vy) = some (.bool true)) := by
    intro op x y h1 h2 h3; cases p <;> simp [Meant, Asserts, LineSays, h1, h2, h3]
  have mulVal : ∀ {a b : SExpr} {v : Int}, Value defs env (.bin "*" a b) (.int v) → v < M64 → Value defs env (.bin "*%" a b) (.int v) := by
    intro a b v ⟨fuel, hf⟩ hlt
    cases fuel with
    | zero => simp [evalSpec] at hf
    | succ fuel =>
      simp only [evalSpec] at hf
      cases ha : evalSpec defs fuel env a with
      | none => simp [ha] at hf
      | some va0 =>
        cases hb : evalSpec defs fuel env b with
        | none => simp [ha, hb] at hf
        | some vb0 =>
          simp only [ha, hb] at hf
          cases va0 <;> cases vb0 <;> try (simp [binop] at hf)
          next va vb =>
            subst hf
            have hva0 : 0 ≤ va := evalSpec_nonneg defs fuel hnn ha
            have hvb0 : 0 ≤ vb := evalSpec_nonneg defs fuel hnn hb
            refine ⟨fuel + 1, ?_⟩
            have hev_bin : evalSpec defs (fuel + 1) env (.bin "*%" a b) = binop "*%" (.int va) (.int vb) := by simp [evalSpec, ha, hb]
            rw [hev_bin]
            have hbm : binop "*%" (.int va) (.int vb) = some (.int (((va.toNat * vb.toNat) % M64 : Nat) : Int)) := by
              change (if 0 ≤ va ∧ 0 ≤ vb then some (Val.int (((va.toNat * vb.toNat) % M64 : Nat) : Int)) else none) = _
              rw [ite_eq_left ⟨hva0, hvb0⟩]
            rw [hbm, mul_wrap_eq hva0 hvb0 hlt]
  cases e with
  | bin op lhs rhs =>
    cases lhs with
    | bin mop a b =>
      cases rhs with
      | num k =>
        dsimp only [smallProd]
        by_cases hc : (mop == "*" && ((op == "<" && decide (k ≤ M64)) || (op == "<=" && decide (k < M64)))) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨hmop, hc⟩ := hc; subst hmop
          rcases hc with ⟨hop, hk⟩ | ⟨hop, hk⟩ <;> subst hop
          · obtain ⟨vx, vy, hx, hy, hb⟩ := (relMeant rfl rfl rfl).mp A
            have heq := val_num hy; subst heq
            have hlt : vx < vy := by simp [binop] at hb; exact hb
            exact (relMeant rfl rfl rfl).mpr ⟨vx, vy, mulVal hx (by omega), hy, hb⟩
          · obtain ⟨vx, vy, hx, hy, hb⟩ := (relMeant rfl rfl rfl).mp A
            have heq := val_num hy; subst heq
            have hle : vx ≤ vy := by simp [binop] at hb; exact hb
            exact (relMeant rfl rfl rfl).mpr ⟨vx, vy, mulVal hx (by omega), hy, hb⟩
        · rw [ite_eq_right hc]; exact A
      | _ => exact A
    | num k =>
      cases rhs with
      | bin mop a b =>
        dsimp only [smallProd]
        by_cases hc : (mop == "*" && ((op == ">" && decide (k ≤ M64)) || (op == ">=" && decide (k < M64)))) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨hmop, hc⟩ := hc; subst hmop
          rcases hc with ⟨hop, hk⟩ | ⟨hop, hk⟩ <;> subst hop
          · obtain ⟨vx, vy, hx, hy, hb⟩ := (relMeant rfl rfl rfl).mp A
            have heq := val_num hx; subst heq
            have hlt : vy < vx := by simp [binop] at hb; exact hb
            exact (relMeant rfl rfl rfl).mpr ⟨vx, vy, hx, mulVal hy (by omega), hb⟩
          · obtain ⟨vx, vy, hx, hy, hb⟩ := (relMeant rfl rfl rfl).mp A
            have heq := val_num hx; subst heq
            have hle : vy ≤ vx := by simp [binop] at hb; exact hb
            exact (relMeant rfl rfl rfl).mpr ⟨vx, vy, hx, mulVal hy (by omega), hb⟩
        · rw [ite_eq_right hc]; exact A
      | _ => exact A
    | _ => exact A
  | _ => exact A

def NotLogic : SExpr → Prop
  | .bin op _ _ => (op == "&&") = false ∧ (op == "||") = false
  | _ => True

private theorem smallProd_notLogic : ∀ {e : SExpr}, NotLogic e → NotLogic (smallProd e)
  | .bin op lhs rhs, ⟨h1, h2⟩ => by
    cases lhs with
    | bin mop a b => cases rhs <;> dsimp only [smallProd] <;> (try split) <;> exact ⟨h1, h2⟩
    | num k => cases rhs <;> dsimp only [smallProd] <;> (try split) <;> exact ⟨h1, h2⟩
    | _ => exact ⟨h1, h2⟩
  | .num _, _ | .name _, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _ | .list _, _
  | .nil, _ | .cons _ _, _ | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ => trivial

/-- `assertion true promised` under an assumed `Meant promised`: the rows and specification facts emitted hold. -/
private theorem assertion_assumed_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {promised : Bool}
    (env : List (String × SVal)) {e : SExpr} {s s' : Sym} {rows : List Row} {sfacts : List SFact}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : assertion true promised ctx env s e items = .ok ((rows, sfacts, s'), rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (hna : NotLogic e)
    (A : Meant promised ctx.defs (semEnv ctx s0 ρ env) e) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ r ∈ rows, bounded s'.nvars r) ∧ (∀ f ∈ sfacts, f.bounded s'.nvars) ∧
      (∀ r ∈ rows, r.holds ρ') ∧ (∀ f ∈ sfacts, f.holds ctx s0 ρ') := by
  cases e with
  | bin op a b =>
    obtain ⟨hopA, hopO⟩ := hna
    have Asays : LineSays ctx.defs (semEnv ctx s0 ρ env) (.bin op a b) := A.says
    simp only [assertion] at h
    let hold := true && envNonnegB s env && (op != "==" || (if promised then a.scalarVal env || b.scalarVal env else a.alwaysInt env || b.alwaysInt env))
    have hdef : hold = true → EnvNonneg (semEnv ctx s0 ρ env) ∧
        (∃ va, Value ctx.defs (semEnv ctx s0 ρ env) a va ∧ va.isScalar) ∧
        (∃ vb, Value ctx.defs (semEnv ctx s0 ρ env) b vb ∧ vb.isScalar) := by
      intro hh
      simp only [hold, Bool.true_and, Bool.and_eq_true] at hh
      have hnn := envNonnegB_sound H hv hh.1
      refine ⟨hnn, ?_⟩
      by_cases heq : (op == "==") = true
      · have hbr := hh.2
        simp only [bne, heq, Bool.not_true, Bool.false_or] at hbr
        cases promised with
        | true =>
          simp only [↓reduceIte, Bool.or_eq_true] at hbr
          simp only [Meant, Asserts, hopA, hopO, heq, Bool.false_eq_true, ↓reduceIte] at A
          obtain ⟨v, hva, hvb⟩ := A
          have hsc : v.isScalar := by
            rcases hbr with hsa | hsb
            · exact scalarVal_sound hsa hva
            · exact scalarVal_sound hsb hvb
          exact ⟨⟨v, hva, hsc⟩, ⟨v, hvb, hsc⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hbr
          simp only [LineSays, hopA, hopO, heq, Bool.false_eq_true, ↓reduceIte] at Asays
          rcases hbr with hia | hib
          · obtain ⟨k, hk⟩ := alwaysInt_sound (ctx := ctx) (s0 := s0) (ρ := ρ) hia
            exact ⟨⟨.int k, hk, trivial⟩, ⟨.int k, (Asays (.int k)).mp hk, trivial⟩⟩
          · obtain ⟨k, hk⟩ := alwaysInt_sound (ctx := ctx) (s0 := s0) (ρ := ρ) hib
            exact ⟨⟨.int k, (Asays (.int k)).mpr hk, trivial⟩, ⟨.int k, hk, trivial⟩⟩
      · have heqf : (op == "==") = false := Bool.eq_false_iff.mpr heq
        simp only [LineSays, hopA, hopO, heqf, Bool.false_eq_true, ↓reduceIte] at Asays
        obtain ⟨vx, vy, hx, hy, _⟩ := Asays
        exact ⟨⟨.int vx, hx, trivial⟩, ⟨.int vy, hy, trivial⟩⟩
    obtain ⟨⟨x, s1⟩, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, r2, e2, h⟩ := V.bind_ok h
    have D := opener_sound E DEEP
    obtain ⟨ρ1, c1, sa, ba, va⟩ := sevalWith_sound E D env a e1 H wf hb hv (fun hh => ⟨(hdef hh).1, (hdef hh).2.1⟩)
    have hb1 := hb.mono c1.mono
    have hv1 := hv.agree hb c1.agree
    have hagr1 := semEnv_agree (ctx := ctx) (s0 := s0) hb c1.agree
    obtain ⟨ρ2, c2, sb, bb, vb⟩ := sevalWith_sound E D env b e2 c1.holds c1.wf hb1 hv1
      (fun hh => ⟨hagr1 ▸ (hdef hh).1, hagr1 ▸ (hdef hh).2.2⟩)
    have sa2 := SRes.sem_agree sa ba hb1 c2.agree
    have ba2 := SRes.bounded_mono c2.mono ba
    have va2 := SRes.valid_agree ba c2.agree va
    have hagr2 := semEnv_agree (ctx := ctx) (s0 := s0) hb (c1.then c2).agree
    rw [hagr2] at Asays
    have nomem : ∀ (f : SFact), f ∈ ([] : List SFact) → f.holds ctx s0 ρ2 := all_nil
    have norow : ∀ (r : Row), r ∈ ([] : List Row) → r.holds ρ2 := all_nil
    split at h
    next hop =>
      have fe : op = "==" := by simpa using hop
      subst fe
      cases x with
      | list _ | bit _ => cases y <;> exact (refuse_ok h).elim
      | val vx =>
        cases vx with
        | lin x =>
          cases y with
          | list _ | bit _ => exact (refuse_ok h).elim
          | tail c _ =>
            have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
            rw [asserts_symm, asserts_call sb.1 sa2] at Asays
            exact ⟨ρ2, c1.then c2, all_nil, all_one ⟨bb, ba2⟩, norow, all_one ⟨vb, Asays⟩⟩
          | val vy =>
            cases vy with
            | lin y =>
              simp only [SRes.sem, semv] at sa2 sb
              have bx : bounded s2.nvars x := ba2
              have by' : bounded s2.nvars y := bb
              have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
              rw [asserts_eq sa2 sb] at Asays
              refine ⟨ρ2, c1.then c2, all_two (bounded_sub bx by') (bounded_sub by' bx), all_nil, fun r m => ?_, nomem⟩
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at m
              rcases m with rfl | rfl <;> rw [holds_iff, ev_sub] <;> omega
            | _ => exact (refuse_ok h).elim
        | _ => cases y <;> exact (refuse_ok h).elim
      | tail c _ =>
        cases y with
        | list _ | bit _ => exact (refuse_ok h).elim
        | tail c' _ =>
          have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
          have h1 : ("==" == "&&") = false := rfl
          have h2 : ("==" == "||") = false := rfl
          simp only [LineSays, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true] at Asays
          refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨ba2, bb⟩, norow, fun f m => ?_⟩
          simp only [List.mem_singleton] at m; subst m
          exact ⟨va2, vb, fun v => (sa2.1 v).symm.trans ((Asays v).trans (sb.1 v))⟩
        | val vy =>
          cases vy with
          | lin y =>
            have := V.pure_ok h; injection this with hp _; injection hp with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
            rw [asserts_call sa2.1 sb] at Asays
            exact ⟨ρ2, c1.then c2, all_nil, all_one ⟨ba2, bb⟩, norow, all_one ⟨va2, Asays⟩⟩
          | _ => exact (refuse_ok h).elim
    next hop =>
      have heqf : (op == "==") = false := by simpa using hop
      have Asays0 := Asays
      simp only [LineSays, hopA, hopO, heqf, Bool.false_eq_true, ↓reduceIte] at Asays0
      obtain ⟨vx, vy, hvx, hvy, _⟩ := Asays0
      obtain ⟨⟨x, s3⟩, r3, e3, h⟩ := V.bind_ok h
      obtain ⟨⟨y, s4⟩, r4, e4, h⟩ := V.bind_ok h
      obtain ⟨row, r5, e5, h⟩ := V.bind_ok h
      have := V.pure_ok h; injection this with hp _; injection hp with e6 e7; injection e7 with e7 e8; subst e6 e7 e8
      have hdef_a : hold = true → ∃ n : Nat, Value ctx.defs (semEnv ctx s0 ρ2 env) a (.int n) := fun hh => by
        have hnn2 : EnvNonneg (semEnv ctx s0 ρ2 env) := hagr2 ▸ (hdef hh).1
        have hvx' := hvx
        obtain ⟨fa, hfa⟩ := hvx'
        have ha0 : 0 ≤ vx := evalSpec_nonneg ctx.defs fa hnn2 hfa
        exact ⟨vx.toNat, by rw [Int.toNat_of_nonneg ha0]; exact hvx⟩
      obtain ⟨ρ3, c3, ax, bx⟩ := numberVWith_sound D c2.holds c2.wf e3 sa2 ba2 va2 hdef_a
      have hagr3 := semEnv_agree (ctx := ctx) (s0 := s0) (hb1.mono c2.mono) c3.agree
      have hdef_b : hold = true → ∃ n : Nat, Value ctx.defs (semEnv ctx s0 ρ3 env) b (.int n) := fun hh => by
        have hnn3 : EnvNonneg (semEnv ctx s0 ρ3 env) := hagr3 ▸ hagr2 ▸ (hdef hh).1
        have hvy3 : Value ctx.defs (semEnv ctx s0 ρ3 env) b (.int vy) := hagr3 ▸ hvy
        have hvy3' := hvy3
        obtain ⟨fb, hfb⟩ := hvy3'
        have hb0 : 0 ≤ vy := evalSpec_nonneg ctx.defs fb hnn3 hfb
        exact ⟨vy.toNat, by rw [Int.toNat_of_nonneg hb0]; exact hvy3⟩
      obtain ⟨ρ4, c4, ay, by'⟩ := numberVWith_sound D c3.holds c3.wf e4 (SRes.sem_agree sb bb (hb1.mono c2.mono) c3.agree) (SRes.bounded_mono c3.mono bb) (SRes.valid_agree bb c3.agree vb) hdef_b
      have env4 := semEnv_agree (ctx := ctx) (s0 := s0) (hb1.mono (Nat.le_trans c2.mono c3.mono)) c4.agree
      rw [hagr3, env4, ev_agree bx c4.agree] at ax
      rw [env4] at ay
      rw [hagr3, env4] at Asays
      obtain ⟨br, _, says⟩ := orderRow_sound e5 heqf (bounded_mono c4.mono bx) by' ax ay
      exact ⟨ρ4, ((c1.then c2).then c3).then c4, all_one br, all_nil, all_one (says.mpr Asays), all_nil⟩
  | _ => simp only [assertion] at h; exact (refuse_ok h).elim

/-- What a comparison says is taken as known, of a state of which it is so: what the verifier then holds is so. -/
theorem supposeAtom_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {promised : Bool} (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : supposeAtom promised ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (hna : NotLogic e)
    (A : Meant promised ctx.defs (semEnv ctx s0 ρ env) e) : ∃ ρ', Carried ctx s0 ρ s ρ' s' st := by
  unfold supposeAtom at h
  obtain ⟨⟨rows, sfacts, s1⟩, r1, e1, h⟩ := V.bind_ok h
  have := V.pure_ok h
  injection this with h1 _
  subst h1
  have hna' : NotLogic (if envNonnegB s env then smallProd e else e) := by
    split
    · exact smallProd_notLogic hna
    · exact hna
  have A' : Meant promised ctx.defs (semEnv ctx s0 ρ env) (if envNonnegB s env then smallProd e else e) := by
    split
    · next hnn => exact smallProd_meant (envNonnegB_sound H hv hnn) A
    · exact A
  obtain ⟨ρ1, c1, br, bf, hr, hf⟩ := assertion_assumed_sound E env e1 H wf hb hv hna' A'
  exact ⟨ρ1, c1.agree, c1.mono,
    { c1.holds with
      facts := fun f m => (Facts.mem_append.mp m).elim (hr f) (c1.holds.facts f)
      spec := fun f m => (List.mem_append.mp m).elim (hf f) (c1.holds.spec f) },
    { c1.wf with
      words := c1.wf.words.mono rfl rfl (Nat.le_refl _)
      facts := fun f m => (Facts.mem_append.mp m).elim (br f) (c1.wf.facts f)
      spec := fun f m => (List.mem_append.mp m).elim (bf f) (c1.wf.spec f) }, c1.ext⟩

theorem supposeAtom_shape {promised : Bool} {ctx : Ctx} {env : List (String × SVal)} {s s1 : Sym} {e : SExpr} {items rest : Items}
    (h : supposeAtom promised ctx env s e items = .ok (s1, rest)) : s1.shape = s.shape := by
  unfold supposeAtom at h
  obtain ⟨⟨_, _, s0'⟩, _, ea, hp⟩ := V.bind_ok h
  have := V.pure_ok hp; injection this with hs1 _; subst hs1
  show s0'.shape = s.shape; exact assertion_shape ea

/-- An assertion that is taken as known, of a state of which it is so. -/
theorem suppose_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {promised : Bool} (env : List (String × SVal)) :
    ∀ {e : SExpr} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    suppose promised ctx env s e items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    Meant promised ctx.defs (semEnv ctx s0 ρ env) e → ∃ ρ', Carried ctx s0 ρ s ρ' s' st
  | .bin op a b, s, s', _, _, ρ, st, h, H, wf, hb, hv, A => by
    simp only [suppose] at h
    split at h
    next ha =>
      have A' := (meant_and ha).mp A
      obtain ⟨s1, _, h1, h2⟩ := V.bind_ok h
      obtain ⟨ρ1, c1⟩ := suppose_sound E env h1 H wf hb hv A'.1
      obtain ⟨ρ2, c2⟩ := suppose_sound E env h2 c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree) (by rw [← semEnv_agree hb c1.agree]; exact A'.2)
      exact ⟨ρ2, c1.then c2⟩
    next ha =>
      have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      split at h
      next ho =>
        have A' := (meant_or haf ho).mp A
        cases V.pure_ok h
        refine ⟨ρ, Agree.refl _ _, Nat.le_refl _, { H with choices := fun c m => ?_ }, { wf with choices := fun c m => ?_, words := wf.words.mono rfl rfl (Nat.le_refl _) }, Ext.refl _⟩
        · rcases List.mem_append.mp m with m | m
          · exact H.choices c m
          · cases List.mem_singleton.mp m; exact ⟨hv, A'⟩
        · rcases List.mem_append.mp m with m | m
          · exact wf.choices c m
          · cases List.mem_singleton.mp m; exact hb
      next ho =>
        exact supposeAtom_sound E env h H wf hb hv ⟨haf, Bool.eq_false_iff.mpr ho⟩ A
  | .num _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .name _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .ifx _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .index _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .call _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .list _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .nil, _, _, _, _, _, _, h, H, wf, hb, hv, A | .cons _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .letx _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .each _ _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .slice _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .withx _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A =>
    supposeAtom_sound E env h H wf hb hv trivial A

theorem suppose_shape {promised : Bool} {ctx : Ctx} {env : List (String × SVal)} :
    ∀ {e : SExpr} {s s' : Sym} {items rest : Items}, suppose promised ctx env s e items = .ok (s', rest) → s'.shape = s.shape
  | .bin op a b, s, s', _, _, h => by
    simp only [suppose] at h
    split at h
    · obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
      exact (suppose_shape h2).trans (suppose_shape h1)
    · split at h
      · cases V.pure_ok h; rfl
      · exact supposeAtom_shape h
  | .num _, _, _, _, _, h | .name _, _, _, _, _, h | .ifx _ _ _, _, _, _, _, h | .index _ _, _, _, _, _, h | .call _ _, _, _, _, _, h
  | .list _, _, _, _, _, h | .nil, _, _, _, _, h | .cons _ _, _, _, _, _, h | .letx _ _ _, _, _, _, _, h | .each _ _ _ _, _, _, _, _, h
  | .slice _ _ _, _, _, _, _, h | .withx _ _, _, _, _, _, h => supposeAtom_shape h

theorem suppose_all {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {promised : Bool} (env : List (String × SVal)) :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (suppose promised ctx env) s facts items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    (∀ e ∈ facts, Meant promised ctx.defs (semEnv ctx s0 ρ env) e) → ∃ ρ', Carried ctx s0 ρ s ρ' s' st
  | [], _, _, _, _, ρ, _, h, H, wf, _, _, _ => by simp only [fold] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf⟩
  | e :: more, _, _, _, _, _, _, h, H, wf, hb, hv, A => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1⟩ := suppose_sound E env e1 H wf hb hv (A e (List.mem_cons_self ..))
    obtain ⟨ρ2, c2⟩ := suppose_all E env more h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      (fun x m => by rw [← semEnv_agree hb c1.agree]; exact A x (List.mem_cons_of_mem _ m))
    exact ⟨ρ2, c1.then c2⟩

theorem suppose_all_shape {promised : Bool} {ctx : Ctx} {env : List (String × SVal)} :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items}, fold (suppose promised ctx env) s facts items = .ok (s', rest) → s'.shape = s.shape
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    exact (suppose_all_shape more h).trans (suppose_shape e1)

/-! ## Cases -/

/-- Two reads of one array at one place are one number. -/
theorem Sym.alike_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {r : Row} {items rest : Items}
    (h : s.alike r items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) : Carried ctx s0 ρ s ρ s' st := by
  unfold Sym.alike at h
  cases ha : findSpanVar (r.coeff.findIdx (· == 1)) s.spans with
  | none => rw [ha] at h; exact (refuse_ok h).elim
  | some x =>
  cases hb : findSpanVar (r.coeff.findIdx (· == -1)) s.spans with
  | none => rw [ha, hb] at h; exact (refuse_ok h).elim
  | some y =>
    obtain ⟨src, o, w⟩ := x; obtain ⟨src', o', w'⟩ := y
    rw [ha, hb] at h; dsimp only at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨er, es⟩, ew⟩ := hc
      subst es ew
      obtain ⟨_, _, e1, h⟩ := V.bind_ok h
      obtain ⟨_, _, e2, h⟩ := V.bind_ok h
      cases V.pure_ok h
      obtain ⟨_, _, sa, _, _, _, va⟩ := H.spans _ _ _ _ (findSpanVar_mem ha)
      obtain ⟨_, _, sb, _, _, _, vb⟩ := H.spans _ _ _ _ (findSpanVar_mem hb)
      obtain ⟨_, rfl⟩ := SpanSource.unique sa sb
      have g1 := holds_iff.mp ((tightenRow_holds_iff _ ρ).mp (entail_sound e1 ρ H.facts))
      have g2 := holds_iff.mp ((tightenRow_holds_iff _ ρ).mp (entail_sound e2 ρ H.facts))
      rw [ev_sub] at g1 g2
      have zero : ev ρ r = 0 := by rw [er, ev_sub, ev_var, ev_var, va, vb, show ev ρ o' = ev ρ o by omega]; omega
      have b : bounded s.nvars r := by rw [er]; exact bounded_sub (bounded_var (wf.spans _ _ _ _ (findSpanVar_mem ha)).1) (bounded_var (wf.spans _ _ _ _ (findSpanVar_mem hb)).1)
      exact carried_addFacts (rows := [r, Lin.scale (-1) r]) (Carried.here H wf)
        (fun f hf => by rcases List.mem_cons.mp hf with e | hf
                        · rw [e, holds_iff]; omega
                        · rw [List.mem_singleton.mp hf, holds_iff, ev_scale]; omega)
        (fun f hf => by rcases List.mem_cons.mp hf with e | hf
                        · exact e ▸ b
                        · rw [List.mem_singleton.mp hf]; exact bounded_scale _ b)
    next => exact (refuse_ok h).elim

/-- **A thing that is shown in cases is so.** `G`: what is shown. In the state `t`, which has come from `s`, its rows and the thing itself are sound. -/
theorem Sym.alike_shape {s s' : Sym} {r : Row} {items rest : Items} (h : s.alike r items = .ok (s', rest)) : s'.shape = s.shape := by
  unfold Sym.alike at h
  cases ha : findSpanVar (r.coeff.findIdx (· == 1)) s.spans with
  | none => rw [ha] at h; exact (refuse_ok h).elim
  | some x =>
  cases hb : findSpanVar (r.coeff.findIdx (· == -1)) s.spans with
  | none => rw [ha, hb] at h; exact (refuse_ok h).elim
  | some y =>
    rw [ha, hb] at h; dsimp only at h
    split at h
    · obtain ⟨_, _, _, h⟩ := V.bind_ok h; obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
    · exact (refuse_ok h).elim

theorem symAlike_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {st : State} :
    ∀ (fuel : Nat) {s s' : Sym} {items rest : Items}, symAlike fuel s items = .ok (s', rest) →
      Holds ctx s0 ρ s st → WF ctx s → Carried ctx s0 ρ s ρ s' st
  | 0, _, _, _, _, h, H, wf => by simp only [symAlike] at h; cases V.pure_ok h; exact Carried.here H wf
  | fuel + 1, s, s', items, rest, h, H, wf => by
    simp only [symAlike] at h
    split at h
    · split at h
      · obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
        have c1 := Sym.alike_sound h1 H wf
        exact c1.then (symAlike_sound fuel h2 c1.holds c1.wf)
      · cases h
    · injection h with h; injection h with h1 _; subst h1; exact Carried.here H wf

theorem symAlike_shape : ∀ (fuel : Nat) {s s' : Sym} {items rest : Items}, symAlike fuel s items = .ok (s', rest) → s'.shape = s.shape
  | 0, _, _, _, _, h => by simp only [symAlike] at h; cases V.pure_ok h; rfl
  | fuel + 1, _, _, _, _, h => by
    simp only [symAlike] at h
    split at h
    · split at h
      · obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
        exact (symAlike_shape fuel h2).trans (Sym.alike_shape h1)
      · cases h
    · injection h with h; injection h with h1 _; subst h1; rfl

theorem byCases_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {row : Option (Sym → Nat → V (Row × Sym))} {goal : Sym → V Sym} {G : Prop}
    {s : Sym} {ρ : Nat → Int} {st : State}
    (hrow : ∀ {t t' : Sym} {ρt : Nat → Int} {k : Nat} {r : Row} {items rest : Items}, Carried ctx s0 ρ s ρt t st → row.getD noRow t k items = .ok ((r, t'), rest) →
      ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ bounded t'.nvars r)
    (hgoal : ∀ {t t' : Sym} {ρt : Nat → Int} {items rest : Items}, Carried ctx s0 ρ s ρt t st → goal t items = .ok (t', rest) →
      ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ G) :
    ∀ (n : Nat) {t t' : Sym} {ρt : Nat → Int} {items rest : Items}, Carried ctx s0 ρ s ρt t st → byCases ctx row goal n t items = .ok (t', rest) →
      ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ G
  | 0, _, _, _, _, _, c, h => by
    simp only [byCases] at h
    obtain ⟨t0, _, ha, h⟩ := V.bind_ok h
    have ca := symAlike_sound KNOWN ha c.holds c.wf
    obtain ⟨ρ', c', g⟩ := hgoal (c.then ca) h
    exact ⟨ρ', ca.then c', g⟩
  | n + 1, t, t', ρt, _, _, c, h => by
    simp only [byCases] at h
    obtain ⟨t0, _, ha, h⟩ := V.bind_ok h
    have ca := symAlike_sound KNOWN ha c.holds c.wf
    have c0 := c.then ca
    obtain ⟨which, _, _, h⟩ := V.bind_ok h
    have two : ∀ {w : Cases} {it rs : Items}, (do
        let (r, s) ← w.about (row.getD noRow) t0
        let _ ← byCases ctx row goal n { s with facts := [r] ++ s.facts }
        let _ ← byCases ctx row goal n { s with facts := [Lin.sub (Lin.const (-1)) r] ++ s.facts }
        pure s : V Sym) it = .ok (t', rs) → ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ G := by
      intro w it rs h
      obtain ⟨⟨r, t1⟩, _, h0, h⟩ := V.bind_ok h
      obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      obtain ⟨_, _, h2, h⟩ := V.bind_ok h
      cases V.pure_ok h
      obtain ⟨ρ1, c1, br⟩ : ∃ ρ', Carried ctx s0 ρt t0 ρ' t' st ∧ bounded t'.nvars r := by
        cases w with
        | either _ => simp only [Cases.about] at h0; exact (refuse_ok h0).elim
        | row k => exact hrow c0 h0
        | split x =>
          simp only [Cases.about] at h0
          split at h0
          next hx => cases V.pure_ok h0; exact ⟨ρt, Carried.here c0.holds c0.wf, by simpa [bounded] using hx⟩
          · exact (refuse_ok h0).elim
      refine ⟨ρ1, ca.then c1, ?_⟩
      by_cases pos : 0 ≤ ev ρ1 r
      · obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n ((c0.then c1).then (supposed c1.holds c1.wf br pos)) h1
        exact g
      · have c2 := supposed c1.holds c1.wf (bounded_sub (bounded_const _ _) br) (show 0 ≤ ev ρ1 (Lin.sub (Lin.const (-1)) r) by rw [ev_sub, ev_const]; omega)
        obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n ((c0.then c1).then c2) h2
        exact g
    cases which with
    | none =>
      obtain ⟨ρ', c', g⟩ := hgoal c0 h
      exact ⟨ρ', ca.then c', g⟩
    | some w =>
      cases w with
      | row _ => exact two h
      | split _ => exact two h
      | either k =>
        dsimp only at h
        cases hk : t0.choices[k]? with
        | none => rw [hk] at h; exact (refuse_ok h).elim
        | some x =>
          rw [hk] at h
          obtain ⟨a, _, h1, h⟩ := V.bind_ok h
          obtain ⟨_, _, h2, h⟩ := V.bind_ok h
          obtain ⟨b, _, h3, h⟩ := V.bind_ok h
          obtain ⟨_, _, h4, h⟩ := V.bind_ok h
          cases V.pure_ok h
          have m := List.mem_of_getElem? hk
          have hb := c0.wf.choices x m
          obtain ⟨hv, side⟩ := c0.holds.choices x m
          refine ⟨ρt, ca, ?_⟩
          rcases side with A | A
          · obtain ⟨_, c1⟩ := suppose_sound E x.env h1 c0.holds c0.wf hb hv A
            obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n (c0.then c1) h2
            exact g
          · obtain ⟨_, c1⟩ := suppose_sound E x.env h3 c0.holds c0.wf hb hv A
            obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n (c0.then c1) h4
            exact g

theorem byCases_shape {ctx : Ctx} {row : Option (Sym → Nat → V (Row × Sym))} {goal : Sym → V Sym}
    (hrow : ∀ {t t' : Sym} {k : Nat} {r : Row} {items rest : Items}, row.getD noRow t k items = .ok ((r, t'), rest) → t'.shape = t.shape)
    (hgoal : ∀ {t t' : Sym} {items rest : Items}, goal t items = .ok (t', rest) → t'.shape = t.shape) :
    ∀ (n : Nat) {t t' : Sym} {items rest : Items}, byCases ctx row goal n t items = .ok (t', rest) → t'.shape = t.shape
  | 0, _, _, _, _, h => by
    simp only [byCases] at h
    obtain ⟨_, _, ha, h⟩ := V.bind_ok h
    exact (hgoal h).trans (symAlike_shape KNOWN ha)
  | n + 1, t, _, _, _, h => by
    simp only [byCases] at h
    obtain ⟨t0, _, ha, h⟩ := V.bind_ok h
    have sh := symAlike_shape KNOWN ha
    obtain ⟨which, _, _, h⟩ := V.bind_ok h
    cases which with
    | none => exact (hgoal h).trans sh
    | some w =>
      cases w with
      | either k =>
        dsimp only at h
        cases hk : t0.choices[k]? with
        | none => rw [hk] at h; exact (refuse_ok h).elim
        | some x =>
          rw [hk] at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          cases V.pure_ok h; exact sh
      | row _ | split _ =>
        obtain ⟨⟨_, _⟩, _, h0, h⟩ := V.bind_ok h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        cases V.pure_ok h
        simp only [Cases.about] at h0
        first
        | exact (hrow h0).trans sh
        | (split at h0
           · cases V.pure_ok h0; exact sh
           · exact (refuse_ok h0).elim)

/-- An assertion that the verifier has shown of a state: what it says is so. -/
theorem establish_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {q : Bool} (env : List (String × SVal)) :
    ∀ {e : SExpr} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    establish q ctx env s e items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Meant q ctx.defs (semEnv ctx s0 ρ' env) e := by
  intro e
  induction e with
  | bin op a b iha ihb =>
    intro s s' items rest ρ st h H wf hb hv
    simp only [establish] at h
    split at h
    next ha =>
      obtain ⟨s1, _, h1, h2⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, ha1⟩ := iha h1 H wf hb hv
      obtain ⟨ρ2, c2, hb2⟩ := ihb h2 c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      exact ⟨ρ2, c1.then c2, (meant_and ha).mpr ⟨by rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact ha1, hb2⟩⟩
    next ha =>
      have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      split at h
      next ho =>
        obtain ⟨ρ', c, g⟩ := byCases_sound (row := some (rowOf ctx env (.bin op a b))) (G := Meant q ctx.defs (semEnv ctx s0 ρ env) (.bin op a b)) E
          (fun c h => rowOf_sound E env h c.holds c.wf (hb.mono c.mono) (hv.agree hb c.agree))
          (fun {_ _ _ _ _} c h => by
            have hb1 := hb.mono c.mono
            have hv1 := hv.agree hb c.agree
            obtain ⟨tok, _, _, h⟩ := V.bind_ok h
            split at h
            · exact (need_ok h).elim
            · obtain ⟨ρ1, c1, m⟩ := iha h c.holds c.wf hb1 hv1
              exact ⟨ρ1, c1, by rw [semEnv_agree hb (c.then c1).agree]; exact (meant_or haf ho).mpr (Or.inl m)⟩
            · obtain ⟨ρ1, c1, m⟩ := ihb h c.holds c.wf hb1 hv1
              exact ⟨ρ1, c1, by rw [semEnv_agree hb (c.then c1).agree]; exact (meant_or haf ho).mpr (Or.inr m)⟩
            · exact (refuse_ok h).elim)
          CASES_DEPTH (Carried.here H wf) h
        exact ⟨ρ', c, by rw [← semEnv_agree hb c.agree]; exact g⟩
      next => exact establishAtom_sound E env h H wf hb hv
  | _ => intro s s' items rest ρ st h H wf hb hv; simp only [establish] at h; exact establishAtom_sound E env h H wf hb hv

theorem establish_shape {ctx : Ctx} {q : Bool} {env : List (String × SVal)} {e : SExpr} :
    ∀ {s s' : Sym} {items rest : Items}, establish q ctx env s e items = .ok (s', rest) → s'.shape = s.shape := by
  induction e with
  | bin op a b iha ihb =>
    intro s s' items rest h
    simp only [establish] at h
    split at h
    · obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
      exact (ihb h2).trans (iha h1)
    · split at h
      · refine byCases_shape (row := some (rowOf ctx env _)) rowOf_shape (fun h => ?_) CASES_DEPTH h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        split at h
        · exact (need_ok h).elim
        · exact iha h
        · exact ihb h
        · exact (refuse_ok h).elim
      · exact establishAtom_shape h
  | _ => intro s s' items rest h; simp only [establish] at h; exact establishAtom_shape h

theorem establish_fold {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {q : Bool} (env : List (String × SVal)) :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (establish q ctx env) s facts items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ e ∈ facts, Meant q ctx.defs (semEnv ctx s0 ρ' env) e
  | [], s, s', items, rest, ρ, st, h, H, wf, _, _ => by
    simp only [fold] at h; have := V.pure_ok h; injection this with h1 _; subst h1; exact ⟨ρ, Carried.here H wf, all_nil⟩
  | e :: more, s, s', items, rest, ρ, st, h, H, wf, hb, hv => by
    simp only [fold] at h
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, a1⟩ := establish_sound E env e1 H wf hb hv
    obtain ⟨ρ2, c2, a2⟩ := establish_fold E env more h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
    refine ⟨ρ2, c1.then c2, fun x m => ?_⟩
    cases m with
    | head => rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact a1
    | tail _ m => exact a2 x m

theorem establish_all {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {q : Bool} (env : List (String × SVal))
    (facts : List SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : establishAll q ctx env s facts items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ e ∈ facts, Meant q ctx.defs (semEnv ctx s0 ρ' env) e := by
  obtain ⟨ρ', c, g⟩ := byCases_sound (row := none) (G := ∀ e ∈ facts, Meant q ctx.defs (semEnv ctx s0 ρ env) e) E
    (fun _ h => by simp [noRow] at h; exact (refuse_ok h).elim)
    (fun c h => by
      obtain ⟨ρ2, c2, a⟩ := establish_fold E env facts h c.holds c.wf (hb.mono c.mono) (hv.agree hb c.agree)
      exact ⟨ρ2, c2, fun e m => by rw [semEnv_agree hb (c.then c2).agree]; exact a e m⟩)
    CASES_DEPTH (Carried.here H wf) h
  exact ⟨ρ', c, fun e m => by rw [← semEnv_agree hb c.agree]; exact g e m⟩

private theorem establish_fold_shape {ctx : Ctx} {q : Bool} {env : List (String × SVal)} :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items}, fold (establish q ctx env) s facts items = .ok (s', rest) → s'.shape = s.shape
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by simp only [fold] at h; obtain ⟨_, _, e1, h⟩ := V.bind_ok h; exact (establish_fold_shape more h).trans (establish_shape e1)

theorem establish_all_shape {ctx : Ctx} {q : Bool} {env : List (String × SVal)} (facts : List SExpr) {s s' : Sym} {items rest : Items}
    (h : establishAll q ctx env s facts items = .ok (s', rest)) : s'.shape = s.shape :=
  byCases_shape (row := none) (fun h => by simp [noRow] at h; exact (refuse_ok h).elim) (establish_fold_shape facts) CASES_DEPTH h

/-! ## Closed definitions (`asksOk`) and free-name agreement (`namesOk`) -/

private theorem findDef_append_left_of_mem (defs extra : List Def) (f : String)
    (h : (defs.map Def.name).contains f = true) :
    findDef (defs ++ extra) f = findDef defs f := by
  induction defs with
  | nil => simp at h
  | cons d rest ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    unfold findDef
    simp only [List.cons_append, List.find?_cons]
    by_cases hdf : d.name == f
    · simp [hdf]
    · simp only [hdf]
      rcases h with rfl | hr
      · simp at hdf
      · exact ih hr

private theorem evalSpec_closed_append (defs extra : List Def)
    (hdefs : defs.all (fun d => closedSExpr (defs.map Def.name) d.body) = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (e : SExpr),
      closedSExpr (defs.map Def.name) e = true →
      evalSpec (defs ++ extra) fuel env e = evalSpec defs fuel env e := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    have ihList : ∀ env args, closedSExpr (defs.map Def.name) args = true →
        evalList (evalSpec (defs ++ extra) fuel env) args = evalList (evalSpec defs fuel env) args := by
      intro env args
      induction args with
      | nil => intro _; rfl
      | cons a rest _ iha =>
        intro hc; simp only [closedSExpr, Bool.and_eq_true] at hc
        unfold evalList; rw [ih env a hc.1, iha hc.2]
      | _ => intro _; rfl
    have ihEach : ∀ (ev1 ev2 : Int → Option Val) (cnt : Nat) (i : Int),
        (∀ k, ev1 k = ev2 k) → evalEach ev1 cnt i = evalEach ev2 cnt i := by
      intro ev1 ev2 cnt
      induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ihe => intro i he; simp only [evalEach, he i, ihe (i + 1) he]
    intro env e hc
    cases e with
    | num _ | name _ | nil | cons _ _ => rfl
    | bin op a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1, ih env b hc.2]
    | ifx c a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env c hc.1.1, ih env a hc.1.2, ih env b hc.2]
    | index a i =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1, ih env i hc.2]
    | call f args =>
      simp only [closedSExpr, Bool.and_eq_true, Bool.or_eq_true] at hc
      simp only [evalSpec, ihList env args hc.2]
      cases evalList (evalSpec defs fuel env) args with
      | none => rfl
      | some vs =>
        by_cases hlen : (f == "len") = true
        · simp [hlen]
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          by_cases hown : own.contains f = true
          · simp only [hown, ↓reduceIte]
          · simp only [hown, Bool.false_eq_true, ↓reduceIte]
            have hmem : (defs.map Def.name).contains f = true := by
              rcases hc.1 with (h1 | h2) | h3
              · exact (hlen h1).elim
              · exact (hown h2).elim
              · exact h3
            rw [findDef_append_left_of_mem defs extra f hmem]
            cases hfd : findDef defs f with
            | none => rfl
            | some d =>
              by_cases hpl : (d.params.length == vs.length) = true
              · simp only [hpl, ↓reduceIte]
                exact ih (d.params.zip vs) d.body (List.all_eq_true.mp hdefs d (List.mem_of_find?_eq_some hfd))
              · simp [hpl]
    | list items =>
      simp only [closedSExpr] at hc; simp only [evalSpec, ihList env items hc]
    | letx x a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1]
      cases evalSpec defs fuel env a with
      | none => rfl
      | some v => exact ih ((x, v) :: env) b hc.2
    | each body x a b =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1.2, ih env b hc.2]
      cases evalSpec defs fuel env a with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec defs fuel env b with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi => simp only; rw [ihEach _ _ _ lo (fun k => ih ((x, .int k) :: env) body hc.1.1)]
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1.1, ih env lo hc.1.2, ih env hi hc.2]
    | withx a puts =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1, ihList env puts hc.2]

private theorem asserts_closed_append {defs extra : List Def}
    (hd : defs.all (fun d => closedSExpr (defs.map Def.name) d.body) = true) (env : List (String × Val)) :
    ∀ (e : SExpr), closedSExpr (defs.map Def.name) e = true →
      (Asserts (defs ++ extra) env e ↔ Asserts defs env e)
  | .bin op a b, h => by
    simp only [closedSExpr, Bool.and_eq_true] at h
    have va : ∀ v, Value (defs ++ extra) env a v ↔ Value defs env a v := fun v =>
      exists_congr fun f => by rw [evalSpec_closed_append defs extra hd f env a h.1]
    have vb : ∀ v, Value (defs ++ extra) env b v ↔ Value defs env b v := fun v =>
      exists_congr fun f => by rw [evalSpec_closed_append defs extra hd f env b h.2]
    simp only [Asserts, va, vb, asserts_closed_append hd env a h.1, asserts_closed_append hd env b h.2]
  | .num _, _ | .name _, _ | .nil, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _ | .list _, _ | .cons _ _, _
  | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ => by simp only [Asserts]

theorem asksOk_asserts_iff {c : Contract} {defs : List Def} {env : List (String × Val)} {e : SExpr}
    (hok : c.asksOk defs = true) (hm : e ∈ c.asks) :
    Asserts c.defs env e ↔ Asserts defs env e := by
  unfold Contract.asksOk at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with (heq | hcl0) | ⟨⟨htk, hcle⟩, hcld⟩
  · rw [heq]
  · have he0 : closedSExpr (([] : List Def).map Def.name) e = true := List.all_eq_true.mp hcl0 e hm
    have h1 := asserts_closed_append (defs := []) (extra := c.defs) rfl env e he0
    have h2 := asserts_closed_append (defs := []) (extra := defs) rfl env e he0
    simpa using h1.trans h2.symm
  · have hdefs : defs = c.defs ++ defs.drop c.defs.length := by
      have := (List.take_append_drop c.defs.length defs).symm
      rwa [htk] at this
    rw [hdefs]
    exact (asserts_closed_append hcld env e (List.all_eq_true.mp hcle e hm)).symm

private theorem evalSpec_names_agree (defs : List Def) :
    ∀ (fuel : Nat) (e : SExpr) (bound : List String) (env1 env2 : List (String × Val)),
      (∀ x, bound.contains x = true ∨ e.namesOk (· != x) bound = false → env1.lookup x = env2.lookup x) →
      (∀ y, bound.contains y = true → env1.lookup y = env2.lookup y) →
      evalSpec defs fuel env1 e = evalSpec defs fuel env2 e := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro e bound env1 env2 hfree hbd
    have ihSub : ∀ (a : SExpr), (∀ x, a.namesOk (· != x) bound = false → e.namesOk (· != x) bound = false) →
        evalSpec defs fuel env1 a = evalSpec defs fuel env2 a := fun a hsub =>
      ih a bound env1 env2 (fun x hx => hfree x (hx.imp id (hsub x))) hbd
    have ihList : ∀ (args : SExpr),
        (∀ x, args.namesOk (· != x) bound = false → e.namesOk (· != x) bound = false) →
        evalList (evalSpec defs fuel env1) args = evalList (evalSpec defs fuel env2) args := by
      intro args
      induction args with
      | nil => intro _; rfl
      | cons a rest _ iha =>
        intro hsub
        have ha : evalSpec defs fuel env1 a = evalSpec defs fuel env2 a := ihSub a fun x hx => hsub x (by simp [SExpr.namesOk, hx])
        have hr : evalList (evalSpec defs fuel env1) rest = evalList (evalSpec defs fuel env2) rest := iha fun x hx => hsub x (by simp [SExpr.namesOk, hx])
        simp only [evalList, ha, hr]
      | _ => intro _; rfl
    have ihEach : ∀ (ev1 ev2 : Int → Option Val) (cnt : Nat) (i : Int),
        (∀ k, ev1 k = ev2 k) → evalEach ev1 cnt i = evalEach ev2 cnt i := by
      intro ev1 ev2 cnt
      induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ihe => intro i he; simp only [evalEach, he i, ihe (i + 1) he]
    cases e with
    | num _ | nil | cons _ _ => rfl
    | name x =>
      simp only [evalSpec]
      cases hbx : bound.contains x
      · exact hfree x (Or.inr (by simp only [SExpr.namesOk, hbx, bne_self_eq_false, Bool.or_self]))
      · exact hbd x hbx
    | bin op a b =>
      simp only [evalSpec, ihSub a (fun x hx => by simp [SExpr.namesOk, hx]), ihSub b (fun x hx => by simp [SExpr.namesOk, hx])]
    | ifx c a b =>
      simp only [evalSpec, ihSub c (fun x hx => by simp [SExpr.namesOk, hx]),
        ihSub a (fun x hx => by simp [SExpr.namesOk, hx]), ihSub b (fun x hx => by simp [SExpr.namesOk, hx])]
    | index a i =>
      simp only [evalSpec, ihSub a (fun x hx => by simp [SExpr.namesOk, hx]), ihSub i (fun x hx => by simp [SExpr.namesOk, hx])]
    | call f args =>
      simp only [evalSpec, ihList args (fun x hx => by simp [SExpr.namesOk, hx])]
    | list items =>
      simp only [evalSpec, ihList items (fun x hx => by simp [SExpr.namesOk, hx])]
    | letx y a b =>
      have ha := ihSub a (fun x hx => by simp [SExpr.namesOk, hx])
      simp only [evalSpec, ha]
      cases evalSpec defs fuel env2 a with
      | none => rfl
      | some v =>
        refine ih b (y :: bound) ((y, v) :: env1) ((y, v) :: env2) (fun x hx => ?_) (fun z hz => ?_)
        · by_cases hxy : x = y
          · subst hxy; simp [List.lookup]
          · have h1 : (x == y) = false := beq_false_of_ne hxy
            have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            simp only [List.lookup, h1]
            rcases hx with hb0 | hno
            · simp only [List.contains_cons, h1, h2, Bool.false_or] at hb0
              exact hfree x (Or.inl hb0)
            · exact hfree x (Or.inr (by simp [SExpr.namesOk, hno]))
        · by_cases hzy : z = y
          · subst hzy; simp [List.lookup]
          · have h1 : (z == y) = false := beq_false_of_ne hzy
            have h2 : (y == z) = false := beq_false_of_ne (Ne.symm hzy)
            simp only [List.lookup, h1]
            simp only [List.contains_cons, h1, h2, Bool.false_or] at hz
            exact hbd z hz
    | each body y a b =>
      have ha := ihSub a (fun x hx => by simp [SExpr.namesOk, hx])
      have hb := ihSub b (fun x hx => by simp [SExpr.namesOk, hx])
      simp only [evalSpec, ha, hb]
      cases evalSpec defs fuel env2 a with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec defs fuel env2 b with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi =>
              simp only
              rw [ihEach _ _ _ lo fun k => ih body (y :: bound) ((y, .int k) :: env1) ((y, .int k) :: env2) (fun x hx => ?_) (fun z hz => ?_)]
              · by_cases hxy : x = y
                · subst hxy; simp [List.lookup]
                · have h1 : (x == y) = false := beq_false_of_ne hxy
                  have h2 : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
                  simp only [List.lookup, h1]
                  rcases hx with hb0 | hno
                  · simp only [List.contains_cons, h1, h2, Bool.false_or] at hb0
                    exact hfree x (Or.inl hb0)
                  · exact hfree x (Or.inr (by simp [SExpr.namesOk, hno]))
              · by_cases hzy : z = y
                · subst hzy; simp [List.lookup]
                · have h1 : (z == y) = false := beq_false_of_ne hzy
                  have h2 : (y == z) = false := beq_false_of_ne (Ne.symm hzy)
                  simp only [List.lookup, h1]
                  simp only [List.contains_cons, h1, h2, Bool.false_or] at hz
                  exact hbd z hz
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [evalSpec, ihSub a (fun x hx => by simp [SExpr.namesOk, hx]),
        ihSub lo (fun x hx => by simp [SExpr.namesOk, hx]), ihSub hi (fun x hx => by simp [SExpr.namesOk, hx])]
    | withx a puts =>
      simp only [evalSpec, ihSub a (fun x hx => by simp [SExpr.namesOk, hx]),
        ihList puts (fun x hx => by simp [SExpr.namesOk, hx])]

theorem namesOk_asserts_iff {defs : List Def} {env1 env2 : List (String × Val)} :
    ∀ (e : SExpr), (∀ x, (!e.namesOk (· != x) []) = true → env1.lookup x = env2.lookup x) →
      (Asserts defs env1 e ↔ Asserts defs env2 e)
  | .bin op a b, h => by
    have ha : ∀ x, (!a.namesOk (· != x) []) = true → env1.lookup x = env2.lookup x := fun x hx =>
      h x (by simp only [Bool.not_eq_true'] at hx ⊢; simp [SExpr.namesOk, hx])
    have hb : ∀ x, (!b.namesOk (· != x) []) = true → env1.lookup x = env2.lookup x := fun x hx =>
      h x (by simp only [Bool.not_eq_true'] at hx ⊢; simp [SExpr.namesOk, hx])
    have va : ∀ v, Value defs env1 a v ↔ Value defs env2 a v := fun v =>
      exists_congr fun f => by rw [evalSpec_names_agree defs f a [] env1 env2 (fun x hx => ha x (by cases hx with | inl h0 => cases h0 | inr h0 => simp [h0])) (fun _ hy => by cases hy)]
    have vb : ∀ v, Value defs env1 b v ↔ Value defs env2 b v := fun v =>
      exists_congr fun f => by rw [evalSpec_names_agree defs f b [] env1 env2 (fun x hx => hb x (by cases hx with | inl h0 => cases h0 | inr h0 => simp [h0])) (fun _ hy => by cases hy)]
    simp only [Asserts, va, vb, namesOk_asserts_iff a ha, namesOk_asserts_iff b hb]
  | .num _, _ | .name _, _ | .nil, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _ | .list _, _ | .cons _ _, _
  | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ => by simp only [Asserts]

end Ode
