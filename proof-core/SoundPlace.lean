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

/-- What an assertion says where a contract promises it, and where a place says it. -/
def Meant : Bool → List Def → List (String × Val) → SExpr → Prop
  | true => Asserts
  | false => LineSays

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
    (h : assertion ctx env s e items = .ok ((rows, sfacts, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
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
    simp only [assertion] at h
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
    exact entail_sound hr ρ1 c1.holds.facts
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

theorem assertion_shape {ctx : Ctx} {env : List (String × SVal)} {s s' : Sym} {e : SExpr}
    {rows : List Row} {sfacts : List SFact} {items rest : Items}
    (h : assertion ctx env s e items = .ok ((rows, sfacts, s'), rest)) : s'.shape = s.shape := by
  cases e with
  | bin op a b =>
    simp only [assertion] at h
    obtain ⟨⟨x, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, _, e2, h⟩ := V.bind_ok h
    have h12 : s2.shape = s.shape := (seval_shape e2).trans (seval_shape e1)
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

/-- What a comparison says is taken as known, of a state of which it is so: what the verifier then holds is so. -/
theorem supposeAtom_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : supposeAtom ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (A : LineSays ctx.defs (semEnv ctx s0 ρ env) e) : ∃ ρ', Carried ctx s0 ρ s ρ' s' st := by
  unfold supposeAtom at h
  obtain ⟨⟨rows, sfacts, s1⟩, r1, e1, h⟩ := V.bind_ok h
  have := V.pure_ok h
  injection this with h1 _
  subst h1
  obtain ⟨ρ1, c1, br, bf, _, _, iff1⟩ := assertion_sound E env e1 H wf hb hv
  rw [semEnv_agree hb c1.agree] at A
  obtain ⟨hr, hf⟩ := iff1.mpr A
  exact ⟨ρ1, c1.agree, c1.mono,
    { c1.holds with
      facts := fun f m => (Facts.mem_append.mp m).elim (hr f) (c1.holds.facts f)
      spec := fun f m => (List.mem_append.mp m).elim (hf f) (c1.holds.spec f) },
    { c1.wf with
      words := c1.wf.words.mono rfl rfl (Nat.le_refl _)
      facts := fun f m => (Facts.mem_append.mp m).elim (br f) (c1.wf.facts f)
      spec := fun f m => (List.mem_append.mp m).elim (bf f) (c1.wf.spec f) }, c1.ext⟩

theorem supposeAtom_shape {ctx : Ctx} {env : List (String × SVal)} {s s1 : Sym} {e : SExpr} {items rest : Items}
    (h : supposeAtom ctx env s e items = .ok (s1, rest)) : s1.shape = s.shape := by
  unfold supposeAtom at h
  obtain ⟨⟨_, _, s0'⟩, _, ea, hp⟩ := V.bind_ok h
  have := V.pure_ok hp; injection this with hs1 _; subst hs1
  show s0'.shape = s.shape; exact assertion_shape ea

/-- An assertion that is taken as known, of a state of which it is so. -/
theorem suppose_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ {e : SExpr} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    suppose ctx env s e items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    LineSays ctx.defs (semEnv ctx s0 ρ env) e → ∃ ρ', Carried ctx s0 ρ s ρ' s' st
  | .bin op a b, s, s', _, _, ρ, st, h, H, wf, hb, hv, A => by
    simp only [suppose] at h
    split at h
    next ha =>
      simp only [LineSays, ha, ↓reduceIte] at A
      obtain ⟨s1, _, h1, h2⟩ := V.bind_ok h
      obtain ⟨ρ1, c1⟩ := suppose_sound E env h1 H wf hb hv A.1
      obtain ⟨ρ2, c2⟩ := suppose_sound E env h2 c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree) (by rw [← semEnv_agree hb c1.agree]; exact A.2)
      exact ⟨ρ2, c1.then c2⟩
    next ha =>
      split at h
      next ho =>
        simp only [LineSays, ha, ho, ↓reduceIte, Bool.false_eq_true] at A
        cases V.pure_ok h
        refine ⟨ρ, Agree.refl _ _, Nat.le_refl _, { H with choices := fun c m => ?_ }, { wf with choices := fun c m => ?_, words := wf.words.mono rfl rfl (Nat.le_refl _) }, Ext.refl _⟩
        · rcases List.mem_append.mp m with m | m
          · exact H.choices c m
          · cases List.mem_singleton.mp m; exact ⟨hv, A⟩
        · rcases List.mem_append.mp m with m | m
          · exact wf.choices c m
          · cases List.mem_singleton.mp m; exact hb
      next => exact supposeAtom_sound E env h H wf hb hv A
  | .num _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .name _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .ifx _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .index _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .call _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .list _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .nil, _, _, _, _, _, _, h, H, wf, hb, hv, A | .cons _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .letx _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .each _ _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .slice _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .withx _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A =>
    supposeAtom_sound E env h H wf hb hv A

theorem suppose_shape {ctx : Ctx} {env : List (String × SVal)} :
    ∀ {e : SExpr} {s s' : Sym} {items rest : Items}, suppose ctx env s e items = .ok (s', rest) → s'.shape = s.shape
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

theorem suppose_all {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (suppose ctx env) s facts items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s → EnvB s.nvars env → EnvV ctx s0 ρ env →
    (∀ e ∈ facts, LineSays ctx.defs (semEnv ctx s0 ρ env) e) → ∃ ρ', Carried ctx s0 ρ s ρ' s' st
  | [], _, _, _, _, ρ, _, h, H, wf, _, _, _ => by simp only [fold] at h; cases V.pure_ok h; exact ⟨ρ, Carried.here H wf⟩
  | e :: more, _, _, _, _, _, _, h, H, wf, hb, hv, A => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    obtain ⟨_, c1⟩ := suppose_sound E env e1 H wf hb hv (A e (List.mem_cons_self ..))
    obtain ⟨ρ2, c2⟩ := suppose_all E env more h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      (fun x m => by rw [← semEnv_agree hb c1.agree]; exact A x (List.mem_cons_of_mem _ m))
    exact ⟨ρ2, c1.then c2⟩

theorem suppose_all_shape {ctx : Ctx} {env : List (String × SVal)} :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items}, fold (suppose ctx env) s facts items = .ok (s', rest) → s'.shape = s.shape
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨_, _, e1, h⟩ := V.bind_ok h
    exact (suppose_all_shape more h).trans (suppose_shape e1)

/-! ## Cases -/

/-- **A thing that is shown in cases is so.** `G`: what is shown. In the state `t`, which has come from `s`, its rows and the thing itself are sound. -/
theorem byCases_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {row : Option (Sym → Nat → V (Row × Sym))} {goal : Sym → V Sym} {G : Prop}
    {s : Sym} {ρ : Nat → Int} {st : State}
    (hrow : ∀ {t t' : Sym} {ρt : Nat → Int} {k : Nat} {r : Row} {items rest : Items}, Carried ctx s0 ρ s ρt t st → row.getD noRow t k items = .ok ((r, t'), rest) →
      ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ bounded t'.nvars r)
    (hgoal : ∀ {t t' : Sym} {ρt : Nat → Int} {items rest : Items}, Carried ctx s0 ρ s ρt t st → goal t items = .ok (t', rest) →
      ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ G) :
    ∀ (n : Nat) {t t' : Sym} {ρt : Nat → Int} {items rest : Items}, Carried ctx s0 ρ s ρt t st → byCases ctx row goal n t items = .ok (t', rest) →
      ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ G
  | 0, _, _, _, _, _, c, h => hgoal c h
  | n + 1, t, t', ρt, _, _, c, h => by
    simp only [byCases] at h
    obtain ⟨which, _, _, h⟩ := V.bind_ok h
    have two : ∀ {w : Cases} {it rs : Items}, (do
        let (r, s) ← w.about (row.getD noRow) t
        let _ ← byCases ctx row goal n { s with facts := [r] ++ s.facts }
        let _ ← byCases ctx row goal n { s with facts := [Lin.sub (Lin.const (-1)) r] ++ s.facts }
        pure s : V Sym) it = .ok (t', rs) → ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ G := by
      intro w it rs h
      obtain ⟨⟨r, t1⟩, _, h0, h⟩ := V.bind_ok h
      obtain ⟨_, _, h1, h⟩ := V.bind_ok h
      obtain ⟨_, _, h2, h⟩ := V.bind_ok h
      cases V.pure_ok h
      obtain ⟨ρ1, c1, br⟩ : ∃ ρ', Carried ctx s0 ρt t ρ' t' st ∧ bounded t'.nvars r := by
        cases w with
        | either _ => simp only [Cases.about] at h0; exact (refuse_ok h0).elim
        | row k => exact hrow c h0
        | split x =>
          simp only [Cases.about] at h0
          split at h0
          next hx => cases V.pure_ok h0; exact ⟨ρt, Carried.here c.holds c.wf, by simpa [bounded] using hx⟩
          · exact (refuse_ok h0).elim
      refine ⟨ρ1, c1, ?_⟩
      by_cases pos : 0 ≤ ev ρ1 r
      · obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n ((c.then c1).then (supposed c1.holds c1.wf br pos)) h1
        exact g
      · have c2 := supposed c1.holds c1.wf (bounded_sub (bounded_const _ _) br) (show 0 ≤ ev ρ1 (Lin.sub (Lin.const (-1)) r) by rw [ev_sub, ev_const]; omega)
        obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n ((c.then c1).then c2) h2
        exact g
    cases which with
    | none => exact hgoal c h
    | some w =>
      cases w with
      | row _ => exact two h
      | split _ => exact two h
      | either k =>
        dsimp only at h
        cases hk : t.choices[k]? with
        | none => rw [hk] at h; exact (refuse_ok h).elim
        | some x =>
          rw [hk] at h
          obtain ⟨a, _, h1, h⟩ := V.bind_ok h
          obtain ⟨_, _, h2, h⟩ := V.bind_ok h
          obtain ⟨b, _, h3, h⟩ := V.bind_ok h
          obtain ⟨_, _, h4, h⟩ := V.bind_ok h
          cases V.pure_ok h
          have m := List.mem_of_getElem? hk
          have hb := c.wf.choices x m
          obtain ⟨hv, side⟩ := c.holds.choices x m
          refine ⟨ρt, Carried.here c.holds c.wf, ?_⟩
          rcases side with A | A
          · obtain ⟨_, c1⟩ := suppose_sound E x.env h1 c.holds c.wf hb hv A
            obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n (c.then c1) h2
            exact g
          · obtain ⟨_, c1⟩ := suppose_sound E x.env h3 c.holds c.wf hb hv A
            obtain ⟨_, _, g⟩ := byCases_sound E hrow hgoal n (c.then c1) h4
            exact g

theorem byCases_shape {ctx : Ctx} {row : Option (Sym → Nat → V (Row × Sym))} {goal : Sym → V Sym}
    (hrow : ∀ {t t' : Sym} {k : Nat} {r : Row} {items rest : Items}, row.getD noRow t k items = .ok ((r, t'), rest) → t'.shape = t.shape)
    (hgoal : ∀ {t t' : Sym} {items rest : Items}, goal t items = .ok (t', rest) → t'.shape = t.shape) :
    ∀ (n : Nat) {t t' : Sym} {items rest : Items}, byCases ctx row goal n t items = .ok (t', rest) → t'.shape = t.shape
  | 0, _, _, _, _, h => hgoal h
  | n + 1, t, _, _, _, h => by
    simp only [byCases] at h
    obtain ⟨which, _, _, h⟩ := V.bind_ok h
    cases which with
    | none => exact hgoal h
    | some w =>
      cases w with
      | either k =>
        dsimp only at h
        cases hk : t.choices[k]? with
        | none => rw [hk] at h; exact (refuse_ok h).elim
        | some x =>
          rw [hk] at h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          obtain ⟨_, _, _, h⟩ := V.bind_ok h
          cases V.pure_ok h; rfl
      | row _ | split _ =>
        obtain ⟨⟨_, _⟩, _, h0, h⟩ := V.bind_ok h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        obtain ⟨_, _, _, h⟩ := V.bind_ok h
        cases V.pure_ok h
        simp only [Cases.about] at h0
        first
        | exact hrow h0
        | (split at h0
           · cases V.pure_ok h0; rfl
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

end Ode
