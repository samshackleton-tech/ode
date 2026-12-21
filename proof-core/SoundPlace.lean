import SoundSpec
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

theorem asserts_rel {defs : List Def} {env : List (String × Val)} {op : String} {a b : SExpr} {X Y : Int} {P : Prop}
    (hna : (op == "&&") = false) (hno : (op == "||") = false) (hne : (op == "==") = false)
    (sa : Value defs env a (.int X)) (sb : Value defs env b (.int Y))
    (hP : binop op (.int X) (.int Y) = some (.bool true) ↔ P) : Asserts defs env (.bin op a b) ↔ P := by
  simp only [Asserts, hna, hno, hne, Bool.false_eq_true, if_false]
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
    (sa : Value defs env a (.int X)) (sb : Value defs env b (.int Y)) : Asserts defs env (.bin "==" a b) ↔ X = Y := by
  have h1 : ("==" == "&&") = false := rfl
  have h2 : ("==" == "||") = false := rfl
  simp only [Asserts, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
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
    (sa : ∀ x, Value defs env a x ↔ Q x) (sb : Value defs env b (.int V)) : Asserts defs env (.bin "==" a b) ↔ Q (.int V) := by
  have h1 : ("==" == "&&") = false := rfl
  have h2 : ("==" == "||") = false := rfl
  simp only [Asserts, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
  constructor
  · intro h; exact (sa _).mp ((h _).mpr sb)
  · intro h v
    have ha := (sa _).mpr h
    constructor
    · intro hv; rw [Value.unique hv ha]; exact sb
    · intro hv; rw [Value.unique hv sb]; exact ha

theorem asserts_symm {defs : List Def} {env : List (String × Val)} {a b : SExpr} :
    Asserts defs env (.bin "==" a b) ↔ Asserts defs env (.bin "==" b a) := by
  have h1 : ("==" == "&&") = false := rfl
  have h2 : ("==" == "||") = false := rfl
  simp only [Asserts, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
  exact ⟨fun h v => (h v).symm, fun h v => (h v).symm⟩

/-- A line of a place worked out on symbols: the rows and facts that come out hold exactly when what the
line says is so. -/
theorem assertion_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {rows : List Row} {sfacts : List SFact} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : assertion ctx env s e items = .ok ((rows, sfacts, s'), rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ (∀ r ∈ rows, bounded s'.nvars r) ∧ (∀ f ∈ sfacts, f.bounded s'.nvars) ∧
      (∀ f ∈ sfacts, f.valid ctx s0 ρ') ∧
      (((∀ r ∈ rows, r.holds ρ') ∧ (∀ f ∈ sfacts, f.holds ctx s0 ρ')) ↔ Asserts ctx.defs (semEnv ctx s0 ρ' env) e) := by
  cases e with
  | num _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | list _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | letx _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | each _ _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | slice _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | withx _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | record _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | field _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | theNumber _ _ _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
  | thePower _ _ _ => simp only [assertion] at h; exact (refuse_ok h).elim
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
    cases x with
    | list _ | bit _ => cases y <;> exact (refuse_ok h).elim
    | val vx =>
      cases vx with
      | region _ | slice _ _ _ | bool _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => cases y <;> exact (refuse_ok h).elim
      | lin x =>
        cases y with
        | list _ | bit _ => exact (refuse_ok h).elim
        | tail c _ =>
          simp only at h
          split at h
          next hop =>
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            injection e2 with e2 e3
            subst e1 e2 e3
            have fe : op = "==" := by simpa using hop
            subst fe
            refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨bb, ba2⟩, all_one vb, ?_⟩
            rw [asserts_symm, asserts_call sb.1 sa2]
            exact ⟨fun hh => (hh.2 _ (List.mem_singleton.mpr rfl)).2, fun hh => ⟨norow, all_one ⟨vb, hh⟩⟩⟩
          next => exact (refuse_ok h).elim
        | val vy =>
          cases vy with
          | region _ | slice _ _ _ | bool _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
          | lin y =>
            simp only at h
            simp only [SRes.sem, semv] at sa2 sb
            have bx : bounded s2.nvars x := ba2
            have by' : bounded s2.nvars y := bb
            split at h
            next hop =>
              have := V.pure_ok h
              injection this with hp _
              injection hp with e1 e2
              injection e2 with e2 e3
              subst e1 e2 e3
              have fe : op = "==" := by simpa using hop
              subst fe
              refine ⟨ρ2, c1.then c2, all_two (bounded_sub bx by') (bounded_sub by' bx), all_nil, all_nil, ?_⟩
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
            next hop =>
              have hne : (op == "==") = false := by simpa using hop
              split at h
              next hop2 =>
                have := V.pure_ok h
                injection this with hp _
                injection hp with e1 e2
                injection e2 with e2 e3
                subst e1 e2 e3
                have fe : op = "<=" := by simpa using hop2
                subst fe
                refine ⟨ρ2, c1.then c2, all_one (bounded_sub by' bx), all_nil, all_nil, ?_⟩
                rw [asserts_rel rfl rfl hne sa2 sb (P := ev ρ2 x ≤ ev ρ2 y) (by simp [binop])]
                constructor
                · intro hh
                  have h1 := hh.1 _ (List.mem_singleton.mpr rfl)
                  rw [holds_iff, ev_sub] at h1
                  omega
                · intro hh
                  refine ⟨fun r m => ?_, nomem⟩
                  simp only [List.mem_singleton] at m; subst m
                  rw [holds_iff, ev_sub]; omega
              next hop2 =>
                split at h
                next hop3 =>
                  have := V.pure_ok h
                  injection this with hp _
                  injection hp with e1 e2
                  injection e2 with e2 e3
                  subst e1 e2 e3
                  have fe : op = "<" := by simpa using hop3
                  subst fe
                  refine ⟨ρ2, c1.then c2, all_one (bounded_sub (bounded_sub by' bx) (bounded_const _ _)), all_nil, all_nil, ?_⟩
                  rw [asserts_rel rfl rfl hne sa2 sb (P := ev ρ2 x < ev ρ2 y) (by simp [binop])]
                  constructor
                  · intro hh
                    have h1 := hh.1 _ (List.mem_singleton.mpr rfl)
                    rw [holds_iff] at h1; simp only [ev_sub, ev_const] at h1
                    omega
                  · intro hh
                    refine ⟨fun r m => ?_, nomem⟩
                    simp only [List.mem_singleton] at m; subst m
                    rw [holds_iff]; simp only [ev_sub, ev_const]; omega
                next hop3 =>
                  split at h
                  next hop4 =>
                    have := V.pure_ok h
                    injection this with hp _
                    injection hp with e1 e2
                    injection e2 with e2 e3
                    subst e1 e2 e3
                    have fe : op = ">=" := by simpa using hop4
                    subst fe
                    refine ⟨ρ2, c1.then c2, all_one (bounded_sub bx by'), all_nil, all_nil, ?_⟩
                    rw [asserts_rel rfl rfl hne sa2 sb (P := ev ρ2 y ≤ ev ρ2 x) (by simp [binop])]
                    constructor
                    · intro hh
                      have h1 := hh.1 _ (List.mem_singleton.mpr rfl)
                      rw [holds_iff, ev_sub] at h1
                      omega
                    · intro hh
                      refine ⟨fun r m => ?_, nomem⟩
                      simp only [List.mem_singleton] at m; subst m
                      rw [holds_iff, ev_sub]; omega
                  next hop4 =>
                    split at h
                    next hop5 =>
                      have := V.pure_ok h
                      injection this with hp _
                      injection hp with e1 e2
                      injection e2 with e2 e3
                      subst e1 e2 e3
                      have fe : op = ">" := by simpa using hop5
                      subst fe
                      refine ⟨ρ2, c1.then c2, all_one (bounded_sub (bounded_sub bx by') (bounded_const _ _)), all_nil, all_nil, ?_⟩
                      rw [asserts_rel rfl rfl hne sa2 sb (P := ev ρ2 y < ev ρ2 x) (by simp [binop])]
                      constructor
                      · intro hh
                        have h1 := hh.1 _ (List.mem_singleton.mpr rfl)
                        rw [holds_iff] at h1; simp only [ev_sub, ev_const] at h1
                        omega
                      · intro hh
                        refine ⟨fun r m => ?_, nomem⟩
                        simp only [List.mem_singleton] at m; subst m
                        rw [holds_iff]; simp only [ev_sub, ev_const]; omega
                    next => exact (refuse_ok h).elim
    | tail c _ =>
      cases y with
      | list _ | bit _ => exact (refuse_ok h).elim
      | tail c' _ =>
        simp only at h
        split at h
        next hop =>
          have := V.pure_ok h
          injection this with hp _
          injection hp with e1 e2
          injection e2 with e2 e3
          subst e1 e2 e3
          have fe : op = "==" := by simpa using hop
          subst fe
          refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨ba2, bb⟩, all_one ⟨va2, vb⟩, ?_⟩
          have h1 : ("==" == "&&") = false := rfl
          have h2 : ("==" == "||") = false := rfl
          simp only [Asserts, h1, h2, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
          constructor
          · intro hh v
            have := (hh.2 _ (List.mem_singleton.mpr rfl)).2.2 v
            exact (sa2.1 v).trans (this.trans (sb.1 v).symm)
          · intro hh
            refine ⟨norow, fun f m => ?_⟩
            simp only [List.mem_singleton] at m; subst m
            exact ⟨va2, vb, fun v => (sa2.1 v).symm.trans ((hh v).trans (sb.1 v))⟩
        next => exact (refuse_ok h).elim
      | val vy =>
        cases vy with
        | region _ | slice _ _ _ | bool _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
        | lin y =>
          simp only at h
          split at h
          next hop =>
            have := V.pure_ok h
            injection this with hp _
            injection hp with e1 e2
            injection e2 with e2 e3
            subst e1 e2 e3
            have fe : op = "==" := by simpa using hop
            subst fe
            refine ⟨ρ2, c1.then c2, all_nil, all_one ⟨ba2, bb⟩, all_one va2, ?_⟩
            rw [asserts_call sa2.1 sb]
            exact ⟨fun hh => (hh.2 _ (List.mem_singleton.mpr rfl)).2, fun hh => ⟨norow, all_one ⟨va2, hh⟩⟩⟩
          next => exact (refuse_ok h).elim

theorem Agree.symm {n : Nat} {ρ ρ' : Nat → Int} (a : Agree n ρ ρ') : Agree n ρ' ρ := fun k hk => (a k hk).symm

theorem each_mem {α : Type} {f : α → V Unit} : ∀ {l : List α} {items : Items} {r : Unit × Items},
    each f l items = .ok r → ∀ a ∈ l, ∃ items' r', f a items' = .ok r'
  | [], _, _, _, _, m => nomatch m
  | x :: more, items, r, h, a, m => by
    simp only [each] at h
    obtain ⟨_, r1, e1, h⟩ := V.bind_ok h
    cases m with
    | head => exact ⟨items, _, e1⟩
    | tail _ m => exact each_mem h a m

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
private theorem establishAtom_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : establishAtom ctx env s e items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Asserts ctx.defs (semEnv ctx s0 ρ' env) e := by
  unfold establishAtom at h
  obtain ⟨⟨rows, sfacts, s1⟩, r1, e1, h⟩ := V.bind_ok h
  obtain ⟨_, r2, e2, h⟩ := V.bind_ok h
  obtain ⟨ρ1, c1, br, bf, vf, iff1⟩ := assertion_sound E env e1 H wf hb hv
  have hrows : ∀ r ∈ rows, r.holds ρ1 := fun r m => by
    obtain ⟨items', r', hr⟩ := each_mem e2 r m
    exact entail_sound hr ρ1 c1.holds.facts
  obtain ⟨ρ2, c2, hf⟩ := specGoals_sound E sfacts h c1.holds c1.wf bf vf
  have hf1 : ∀ f ∈ sfacts, f.holds ctx s0 ρ1 := fun f m => SFact.holds_agree (bf f m) c2.agree.symm (hf f m)
  have A := iff1.mp ⟨hrows, hf1⟩
  rw [semEnv_agree (hb.mono c1.mono) c2.agree] at A
  exact ⟨ρ2, c1.then c2, A⟩

/-- Core case of `establish_sound` (including `t split` + `k ROW` at `||` nodes). -/
private theorem establishCore_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal))
    (fuel : Nat) (e : SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : establishCore fuel ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Asserts ctx.defs (semEnv ctx s0 ρ' env) e := by
  cases e with
  | bin op a b =>
    unfold establishCore at h
    dsimp only at h
    by_cases ha : (op == "&&") = true
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨s1, _, h1, h2⟩ := V.bind_ok h
      obtain ⟨ρ1, c1, ha1⟩ := establishCore_sound E env fuel a h1 H wf hb hv
      obtain ⟨ρ2, c2, hb2⟩ := establishCore_sound E env fuel b h2 c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      refine ⟨ρ2, c1.then c2, ?_⟩
      simp only [Asserts, ha, ↓reduceIte]
      exact ⟨by rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact ha1, hb2⟩
    · have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ho : (op == "||") = true
      · simp only [ho, ↓reduceIte] at h
        cases hp : pop items with
        | error _ => simp [hp] at h
        | ok pr =>
          simp only [hp] at h
          rcases pr with ⟨tok, items1⟩
          cases tok with
          | none => cases h
          | some it =>
            cases it with
            | tag nm k =>
              by_cases hl : (k == 0 && nm == "left") = true
              · simp only [hl, ↓reduceIte] at h
                obtain ⟨ρ1, c1, ha1⟩ := establishCore_sound E env fuel a h H wf hb hv
                refine ⟨ρ1, c1, ?_⟩
                simp only [Asserts, haf, ho, Bool.false_eq_true, ↓reduceIte]
                exact Or.inl ha1
              · have hlf : (k == 0 && nm == "left") = false := Bool.eq_false_iff.mpr hl
                simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hr : (k == 0 && nm == "right") = true
                · simp only [hr, ↓reduceIte] at h
                  obtain ⟨ρ1, c1, hb1⟩ := establishCore_sound E env fuel b h H wf hb hv
                  refine ⟨ρ1, c1, ?_⟩
                  simp only [Asserts, haf, ho, Bool.false_eq_true, ↓reduceIte]
                  exact Or.inr hb1
                · have hrf : (k == 0 && nm == "right") = false := Bool.eq_false_iff.mpr hr
                  simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hsp : (nm == "split") = true
                  · simp only [hsp, ↓reduceIte] at h
                    cases fuel with
                    | zero => cases h
                    | succ fuel' =>
                      dsimp only at h
                      cases hln : items1.line items1.next with
                      | none => simp [hln] at h
                      | some it2 =>
                        simp only [hln] at h
                        cases it2 with
                        | know r =>
                          dsimp only at h
                          split at h
                          · next hbd =>
                            have hb_r : bounded s.nvars r := by simpa [bounded] using hbd
                            cases h1 : establishCore fuel' ctx env { s with facts := r :: s.facts } (.bin op a b) { items1 with next := items1.next + 1 } with
                            | error _ => simp [h1] at h
                            | ok res1 =>
                              simp only [h1] at h
                              cases h2 : establishCore fuel' ctx env { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } (.bin op a b) res1.2 with
                              | error _ => simp [h2] at h
                              | ok res2 =>
                                simp only [h2] at h
                                injection h with hpair; injection hpair with hs' _; subst hs'
                                by_cases hpos : 0 ≤ ev ρ r
                                · have H1 : Holds ctx s0 ρ { s with facts := r :: s.facts } st :=
                                    { H with facts := fun f m => (List.mem_cons.mp m).elim (fun eq => eq ▸ hpos) (H.facts f) }
                                  have wf1 : WF ctx { s with facts := r :: s.facts } :=
                                    { wf with facts := fun f m => (List.mem_cons.mp m).elim (fun eq => eq ▸ hb_r) (wf.facts f),
                                              words := ⟨wf.words.1, wf.words.2, wf.words.3, wf.words.4, wf.words.5, wf.words.6⟩ }
                                  obtain ⟨ρ1, c1, a1⟩ := establishCore_sound E env fuel' (.bin op a b) h1 H1 wf1 hb hv
                                  rw [← semEnv_agree hb c1.agree] at a1
                                  exact ⟨ρ, Carried.here H wf, a1⟩
                                · have hneg : 0 ≤ ev ρ (Lin.sub (Lin.const (-1)) r) := by rw [ev_sub, ev_const]; omega
                                  have hb_neg : bounded s.nvars (Lin.sub (Lin.const (-1)) r) := bounded_sub (bounded_const _ _) hb_r
                                  have H2 : Holds ctx s0 ρ { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } st :=
                                    { H with facts := fun f m => (List.mem_cons.mp m).elim (fun eq => eq ▸ hneg) (H.facts f) }
                                  have wf2 : WF ctx { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } :=
                                    { wf with facts := fun f m => (List.mem_cons.mp m).elim (fun eq => eq ▸ hb_neg) (wf.facts f),
                                              words := ⟨wf.words.1, wf.words.2, wf.words.3, wf.words.4, wf.words.5, wf.words.6⟩ }
                                  obtain ⟨ρ2, c2, a2⟩ := establishCore_sound E env fuel' (.bin op a b) h2 H2 wf2 hb hv
                                  rw [← semEnv_agree hb c2.agree] at a2
                                  exact ⟨ρ, Carried.here H wf, a2⟩
                          · cases h
                        | _ => cases h
                  · have hspf : (nm == "split") = false := Bool.eq_false_iff.mpr hsp
                    simp only [hspf, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | _ => cases h
      · have hof : (op == "||") = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
        exact establishAtom_sound E env h H wf hb hv
  | num _ | name _ | ifx _ _ _ | index _ _ | call _ _ | list _ | nil | cons _ _
  | letx _ _ _ | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _
  | theNumber _ _ _ _ _ | thePower _ _ _ =>
    unfold establishCore at h; exact establishAtom_sound E env h H wf hb hv
termination_by (fuel, sizeOf e)

/-- An assertion (`Atom`, `&&`, `||`, with optional `t split` at `||`) the verifier has shown of a state: what it says is so. -/
theorem establish_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal))
    {e : SExpr} {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : establish ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ Asserts ctx.defs (semEnv ctx s0 ρ' env) e :=
  establishCore_sound E env ESTABLISH_SPLIT_DEPTH e h H wf hb hv

theorem establish_all {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (establish ctx env) s facts items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ e ∈ facts, Asserts ctx.defs (semEnv ctx s0 ρ' env) e
  | [], s, s', items, rest, ρ, st, h, H, wf, _, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf, all_nil⟩
  | e :: more, s, s', items, rest, ρ, st, h, H, wf, hb, hv => by
    simp only [fold] at h
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1, a1⟩ := establish_sound E env e1 H wf hb hv
    obtain ⟨ρ2, c2, a2⟩ := establish_all E env more h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
    refine ⟨ρ2, c1.then c2, fun x m => ?_⟩
    cases m with
    | head => rw [← semEnv_agree (hb.mono c1.mono) c2.agree]; exact a1
    | tail _ m => exact a2 x m

/-- A line of a place taken as known of a state of which it is so: what the verifier then holds is so. -/
theorem suppose_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) {e : SExpr}
    {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : suppose ctx env s e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (A : Asserts ctx.defs (semEnv ctx s0 ρ env) e) : ∃ ρ', Carried ctx s0 ρ s ρ' s' st := by
  unfold suppose at h
  obtain ⟨⟨rows, sfacts, s1⟩, r1, e1, h⟩ := V.bind_ok h
  have := V.pure_ok h
  injection this with h1 _
  subst h1
  obtain ⟨ρ1, c1, br, bf, _, iff1⟩ := assertion_sound E env e1 H wf hb hv
  rw [semEnv_agree hb c1.agree] at A
  obtain ⟨hr, hf⟩ := iff1.mpr A
  have H1 := c1.holds
  have w1 := c1.wf
  exact ⟨ρ1, c1.agree, c1.mono,
    ⟨H1.entry, H1.data, H1.reg, H1.small, H1.zf, H1.cf, H1.frame, H1.frameW, H1.frameB, H1.frameRuns,
     fun f m => (List.mem_append.mp m).elim (hr f) (H1.facts f), H1.bytes,
     fun f m => (List.mem_append.mp m).elim (hf f) (H1.spec f), H1.mem, H1.wrote, H1.words, H1.known, H1.range, H1.vecIntact, H1.muts, H1.mutBytes⟩,
    ⟨w1.base, w1.reg, w1.zf, w1.cf, w1.frame, w1.frameW, w1.frameB, w1.frameRuns,
     fun f m => (List.mem_append.mp m).elim (br f) (w1.facts f), w1.bytes,
     fun f m => (List.mem_append.mp m).elim (bf f) (w1.spec f), w1.wrote, w1.words.mono rfl rfl rfl (Nat.le_refl _), w1.known, w1.range,
     w1.muts, w1.mutBytes, w1.noMutWrote, w1.noMutWroteW, w1.noMutRange⟩⟩

theorem suppose_all {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    fold (suppose ctx env) s facts items = .ok (s', rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env →
    (∀ e ∈ facts, Asserts ctx.defs (semEnv ctx s0 ρ env) e) → ∃ ρ', Carried ctx s0 ρ s ρ' s' st
  | [], s, s', items, rest, ρ, st, h, H, wf, _, _, _ => by
    simp only [fold] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ, Carried.here H wf⟩
  | e :: more, s, s', items, rest, ρ, st, h, H, wf, hb, hv, A => by
    simp only [fold] at h
    obtain ⟨s1, r1, e1, h⟩ := V.bind_ok h
    obtain ⟨ρ1, c1⟩ := suppose_sound E env e1 H wf hb hv (A e (List.mem_cons_self ..))
    obtain ⟨ρ2, c2⟩ := suppose_all E env more h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      (fun x m => by rw [← semEnv_agree hb c1.agree]; exact A x (List.mem_cons_of_mem _ m))
    exact ⟨ρ2, c1.then c2⟩

theorem specGoal_muts {ctx : Ctx} :
    ∀ (fuel : Nat) {s s' : Sym} {goal : SFact} {items rest : Items},
    specGoal ctx fuel s goal items = .ok (s', rest) → s'.muts = s.muts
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
              exact (specGoal_muts fuel h).trans (openCall_muts eo)
          · split at h
            · obtain ⟨_, _, _, h⟩ := V.bind_ok h; cases V.pure_ok h; rfl
            · split at h
              · cases h1 : (callsOf s.spec goal)[n / 256]? <;> cases h2 : (callsOf s.spec goal)[n % 256]? <;> simp only [h1, h2] at h
                · exact (refuse_ok h).elim
                · exact (refuse_ok h).elim
                · exact (refuse_ok h).elim
                · obtain ⟨_, _, _, h⟩ := V.bind_ok h; exact (specGoal_muts fuel h).trans rfl
              · exact (refuse_ok h).elim
        | proof _ | know _ | clear => exact (refuse_ok h).elim

private theorem specGoals_muts {ctx : Ctx} :
    ∀ (sfacts : List SFact) {s s' : Sym} {items rest : Items},
    fold (specGoal ctx SPEC_FUEL) s sfacts items = .ok (s', rest) → s'.muts = s.muts
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    exact (specGoals_muts more h).trans (specGoal_muts SPEC_FUEL e1)

theorem assertion_muts {ctx : Ctx} {env : List (String × SVal)} {s s' : Sym} {e : SExpr}
    {rows : List Row} {sfacts : List SFact} {items rest : Items}
    (h : assertion ctx env s e items = .ok ((rows, sfacts, s'), rest)) : s'.muts = s.muts := by
  cases e with
  | bin op a b =>
    simp only [assertion] at h
    obtain ⟨⟨x, s1⟩, _, e1, h⟩ := V.bind_ok h
    obtain ⟨⟨y, s2⟩, _, e2, h⟩ := V.bind_ok h
    have h12 : s2.muts = s.muts := (seval_muts e2).trans (seval_muts e1)
    cases x with
    | list _ | bit _ => cases y <;> exact (refuse_ok h).elim
    | val vx =>
      cases vx with
      | lin _ =>
        cases y with
        | val vy =>
          cases vy with
          | lin _ =>
            simp only at h
            split at h; · cases V.pure_ok h; exact h12
            split at h; · cases V.pure_ok h; exact h12
            split at h; · cases V.pure_ok h; exact h12
            split at h; · cases V.pure_ok h; exact h12
            split at h; · cases V.pure_ok h; exact h12
            exact (refuse_ok h).elim
          | _ => exact (refuse_ok h).elim
        | tail _ _ =>
          simp only at h
          split at h
          · cases V.pure_ok h; exact h12
          · exact (refuse_ok h).elim
        | _ => exact (refuse_ok h).elim
      | _ => cases y <;> exact (refuse_ok h).elim
    | tail _ _ =>
      cases y with
      | val vy =>
        cases vy with
        | lin _ =>
          simp only at h
          split at h
          · cases V.pure_ok h; exact h12
          · exact (refuse_ok h).elim
        | _ => exact (refuse_ok h).elim
      | tail _ _ =>
        simp only at h
        split at h
        · cases V.pure_ok h; exact h12
        · exact (refuse_ok h).elim
      | _ => exact (refuse_ok h).elim
  | _ => simp only [assertion] at h; exact (refuse_ok h).elim

private theorem establishAtom_muts {ctx : Ctx} {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {items rest : Items}
    (h : establishAtom ctx env s e items = .ok (s', rest)) : s'.muts = s.muts := by
  unfold establishAtom at h
  obtain ⟨⟨_, sfacts, _⟩, _, ea, h⟩ := V.bind_ok h
  obtain ⟨_, _, _, h⟩ := V.bind_ok h
  exact (specGoals_muts sfacts h).trans (assertion_muts ea)

private theorem establishCore_muts {ctx : Ctx} {env : List (String × SVal)}
    (fuel : Nat) (e : SExpr) {s s' : Sym} {items rest : Items}
    (h : establishCore fuel ctx env s e items = .ok (s', rest)) : s'.muts = s.muts := by
  cases e with
  | bin op a b =>
    unfold establishCore at h
    dsimp only at h
    by_cases ha : (op == "&&") = true
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
      exact (establishCore_muts fuel b h2).trans (establishCore_muts fuel a h1)
    · have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ho : (op == "||") = true
      · simp only [ho, ↓reduceIte] at h
        cases hp : pop items with
        | error _ => simp [hp] at h
        | ok pr =>
          simp only [hp] at h
          rcases pr with ⟨tok, items1⟩
          cases tok with
          | none => cases h
          | some it =>
            cases it with
            | tag nm k =>
              by_cases hl : (k == 0 && nm == "left") = true
              · simp only [hl, ↓reduceIte] at h; exact establishCore_muts fuel a h
              · have hlf : (k == 0 && nm == "left") = false := Bool.eq_false_iff.mpr hl
                simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hr : (k == 0 && nm == "right") = true
                · simp only [hr, ↓reduceIte] at h; exact establishCore_muts fuel b h
                · have hrf : (k == 0 && nm == "right") = false := Bool.eq_false_iff.mpr hr
                  simp only [hrf, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hsp : (nm == "split") = true
                  · simp only [hsp, ↓reduceIte] at h
                    cases fuel with
                    | zero => cases h
                    | succ fuel' =>
                      dsimp only at h
                      cases hln : items1.line items1.next with
                      | none => simp [hln] at h
                      | some it2 =>
                        simp only [hln] at h
                        cases it2 with
                        | know r =>
                          dsimp only at h
                          split at h
                          · cases h1 : establishCore fuel' ctx env { s with facts := r :: s.facts } (.bin op a b) { items1 with next := items1.next + 1 } with
                            | error _ => simp [h1] at h
                            | ok res1 =>
                              simp only [h1] at h
                              cases h2 : establishCore fuel' ctx env { s with facts := Lin.sub (Lin.const (-1)) r :: s.facts } (.bin op a b) res1.2 with
                              | error _ => simp [h2] at h
                              | ok res2 => simp only [h2] at h; injection h with hpair; injection hpair with hs' _; subst hs'; rfl
                          · cases h
                        | _ => cases h
                  · have hspf : (nm == "split") = false := Bool.eq_false_iff.mpr hsp
                    simp only [hspf, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | _ => cases h
      · have hof : (op == "||") = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
        exact establishAtom_muts h
  | num _ | name _ | ifx _ _ _ | index _ _ | call _ _ | list _ | nil | cons _ _
  | letx _ _ _ | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _
  | theNumber _ _ _ _ _ | thePower _ _ _ =>
    unfold establishCore at h; exact establishAtom_muts h
termination_by (fuel, sizeOf e)

theorem establish_muts {ctx : Ctx} {env : List (String × SVal)} {e : SExpr} {s s' : Sym} {items rest : Items}
    (h : establish ctx env s e items = .ok (s', rest)) : s'.muts = s.muts :=
  establishCore_muts ESTABLISH_SPLIT_DEPTH e h

theorem establish_all_muts {ctx : Ctx} {env : List (String × SVal)} :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items},
    fold (establish ctx env) s facts items = .ok (s', rest) → s'.muts = s.muts
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, _, _, _, _, h => by
    simp only [fold] at h
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    exact (establish_all_muts more h).trans (establish_muts e1)

theorem pruneBranch_sound {ctx : Ctx} {s0 : State} {s : Sym} {gs : List Sym} {items rest : Items}
    {ρ : Nat → Int} {st : State}
    (h : pruneBranch s items = .ok (gs, rest)) (H : Holds ctx s0 ρ s st) :
    s ∈ gs := by
  unfold pruneBranch at h
  dsimp only at h
  by_cases hp : plain s.facts (Lin.const (-1)) = true
  · have hcontra := plain_sound hp ρ H.facts
    rw [ev_const] at hcontra; omega
  · have hpf : plain s.facts (Lin.const (-1)) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases he : entail s.facts (Lin.const (-1)) { items with next := items.next + 1 } with
      | error _ => simp [he] at h
      | ok _ =>
        have hcontra := entail_sound he ρ H.facts
        rw [ev_const] at hcontra; omega
    · injection h with h1; injection h1 with h1 _; subst h1; exact List.mem_singleton_self s

theorem pruneBranch_mem {s g : Sym} {gs : List Sym} {items rest : Items}
    (h : pruneBranch s items = .ok (gs, rest)) (hg : g ∈ gs) : g = s := by
  unfold pruneBranch at h
  dsimp only at h
  by_cases hp : plain s.facts (Lin.const (-1)) = true
  · simp only [hp, ↓reduceIte] at h; injection h with h1; injection h1 with h1 _; subst h1; cases hg
  · have hpf : plain s.facts (Lin.const (-1)) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases he : entail s.facts (Lin.const (-1)) { items with next := items.next + 1 } with
      | error _ => simp [he] at h
      | ok _ => simp only [he] at h; injection h with h1; injection h1 with h1 _; subst h1; cases hg
    · injection h with h1; injection h1 with h1 _; subst h1; exact List.mem_singleton.mp hg

theorem flatMapBounded_mem {f : Sym → V (List Sym)} :
    ∀ {gs out : List Sym} {items rest : Items} {g' : Sym},
    flatMapBounded f gs items = .ok (out, rest) → g' ∈ out →
    ∃ g ∈ gs, ∃ g1 it1 r1, f g it1 = .ok (g1, r1) ∧ g' ∈ g1
  | [], _, _, _, _, h, hm => by simp only [flatMapBounded] at h; cases V.pure_ok h; cases hm
  | g :: more, _, _, _, g', h, hm => by
    simp only [flatMapBounded] at h
    obtain ⟨g1, r1, hf, h⟩ := V.bind_ok h
    obtain ⟨g2, r2, hm2, h⟩ := V.bind_ok h
    split at h
    · exact (refuse_ok h).elim
    · have hp := V.pure_ok h; injection hp with ho _; subst ho
      rcases List.mem_append.mp hm with h1 | h2
      · exact ⟨g, List.mem_cons_self .., g1, _, r1, hf, h1⟩
      · obtain ⟨g0, mg0, g1', it1, r1', hf', hm'⟩ := flatMapBounded_mem hm2 h2
        exact ⟨g0, List.mem_cons_of_mem _ mg0, g1', it1, r1', hf', hm'⟩

theorem flatMapBounded_all {f : Sym → V (List Sym)} :
    ∀ {gs out : List Sym} {items rest : Items},
    flatMapBounded f gs items = .ok (out, rest) →
    ∀ g ∈ gs, ∃ g1 it1 r1, f g it1 = .ok (g1, r1) ∧ ∀ g' ∈ g1, g' ∈ out
  | [], _, _, _, _, _, mg => nomatch mg
  | g0 :: more, _, _, _, h, g, mg => by
    simp only [flatMapBounded] at h
    obtain ⟨g1, r1, hf, h⟩ := V.bind_ok h
    obtain ⟨g2, r2, hm2, h⟩ := V.bind_ok h
    split at h
    · exact (refuse_ok h).elim
    · have hp0 := V.pure_ok h; injection hp0 with ho _; subst ho
      cases mg with
      | head => exact ⟨g1, _, r1, hf, fun g' m => List.mem_append_left g2 m⟩
      | tail _ mt =>
        obtain ⟨g1', it1, r1', hf', hsub⟩ := flatMapBounded_all hm2 g mt
        exact ⟨g1', it1, r1', hf', fun g' m => List.mem_append_right g1 (hsub g' m)⟩

/-- Helper: atomic case of `supposeList_sound`. -/
private theorem supposeList_atom_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0)
    (env : List (String × SVal)) {e : SExpr} {s : Sym} {gs : List Sym} {items rest : Items}
    {ρ : Nat → Int} {st : State}
    (h : (do let s1 ← suppose ctx env s e; pruneBranch s1) items = .ok (gs, rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (A : Asserts ctx.defs (semEnv ctx s0 ρ env) e) :
    ∃ g ∈ gs, ∃ ρ', Carried ctx s0 ρ s ρ' g st := by
  obtain ⟨s1, _, hs, hp⟩ := V.bind_ok h
  obtain ⟨ρ1, c1⟩ := suppose_sound E env hs H wf hb hv A
  exact ⟨s1, pruneBranch_sound hp c1.holds, ρ1, c1⟩

/-- Assuming an assertion (`Atom`, `&&`, `||`) covers every concrete state satisfying `Asserts`. -/
theorem supposeList_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ {e : SExpr} {s : Sym} {gs : List Sym} {items rest : Items} {ρ : Nat → Int} {st : State},
    supposeList ctx env s e items = .ok (gs, rest) → Holds ctx s0 ρ s st → WF ctx s →
    EnvB s.nvars env → EnvV ctx s0 ρ env → Asserts ctx.defs (semEnv ctx s0 ρ env) e →
    ∃ g ∈ gs, ∃ ρ', Carried ctx s0 ρ s ρ' g st
  | .bin op a b, s, gs, _, _, ρ, st, h, H, wf, hb, hv, A => by
    simp only [supposeList] at h
    by_cases ha : (op == "&&") = true
    · simp only [ha, ↓reduceIte] at h
      simp only [Asserts, ha, ↓reduceIte] at A
      obtain ⟨ga, _, h1, h2⟩ := V.bind_ok h
      obtain ⟨g1, mg1, ρ1, c1⟩ := supposeList_sound E env h1 H wf hb hv A.1
      obtain ⟨gb, _, _, hfb, hsub⟩ := flatMapBounded_all h2 g1 mg1
      have Ab : Asserts ctx.defs (semEnv ctx s0 ρ1 env) b := by rw [← semEnv_agree hb c1.agree]; exact A.2
      obtain ⟨g2, mg2, ρ2, c2⟩ := supposeList_sound E env hfb c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree) Ab
      exact ⟨g2, hsub g2 mg2, ρ2, c1.then c2⟩
    · have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ho : (op == "||") = true
      · simp only [ho, ↓reduceIte] at h
        simp only [Asserts, haf, ho, Bool.false_eq_true, ↓reduceIte] at A
        obtain ⟨ga, _, h1, h2⟩ := V.bind_ok h
        obtain ⟨gb, _, h3, h4⟩ := V.bind_ok h2
        split at h4
        · exact (refuse_ok h4).elim
        · have hp := V.pure_ok h4; injection hp with ho' _; subst ho'
          rcases A with Aa | Ab
          · obtain ⟨g1, mg1, ρ1, c1⟩ := supposeList_sound E env h1 H wf hb hv Aa
            exact ⟨g1, List.mem_append_left gb mg1, ρ1, c1⟩
          · obtain ⟨g2, mg2, ρ2, c2⟩ := supposeList_sound E env h3 H wf hb hv Ab
            exact ⟨g2, List.mem_append_right ga mg2, ρ2, c2⟩
      · have hof : (op == "||") = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
        exact supposeList_atom_sound E env h H wf hb hv A
  | .num _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .name _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .ifx _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .index _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .call _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .list _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .nil, _, _, _, _, _, _, h, H, wf, hb, hv, A | .cons _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .letx _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .each _ _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .slice _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .withx _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .record _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .field _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A
  | .theNumber _ _ _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A | .thePower _ _ _, _, _, _, _, _, _, h, H, wf, hb, hv, A =>
    supposeList_atom_sound E env h H wf hb hv A

theorem supposeMany_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) (env : List (String × SVal)) :
    ∀ (facts : List SExpr) {gs out : List Sym} {items rest : Items} {g0 : Sym} {ρ : Nat → Int} {st : State},
    supposeMany ctx env gs facts items = .ok (out, rest) →
    g0 ∈ gs → Holds ctx s0 ρ g0 st → WF ctx g0 →
    EnvB g0.nvars env → EnvV ctx s0 ρ env →
    (∀ e ∈ facts, Asserts ctx.defs (semEnv ctx s0 ρ env) e) →
    ∃ g ∈ out, ∃ ρ', Carried ctx s0 ρ g0 ρ' g st
  | [], gs, out, _, _, g0, ρ, st, h, mg, H, wf, _, _, _ => by
    simp only [supposeMany] at h
    have hp := V.pure_ok h; injection hp with ho _; subst ho
    exact ⟨g0, mg, ρ, Carried.here H wf⟩
  | e :: more, gs, out, _, _, g0, ρ, st, h, mg, H, wf, hb, hv, A => by
    simp only [supposeMany] at h
    obtain ⟨gs1, _, h1, h2⟩ := V.bind_ok h
    obtain ⟨g1s, it1, r1, hf1, hsub⟩ := flatMapBounded_all h1 g0 mg
    obtain ⟨g1, mg1, ρ1, c1⟩ := supposeList_sound E env hf1 H wf hb hv (A e (List.mem_cons_self ..))
    obtain ⟨g2, mg2, ρ2, c2⟩ := supposeMany_sound E env more h2 (hsub g1 mg1) c1.holds c1.wf
      (hb.mono c1.mono) (hv.agree hb c1.agree)
      (fun x mx => by rw [← semEnv_agree hb c1.agree]; exact A x (List.mem_cons_of_mem _ mx))
    exact ⟨g2, mg2, ρ2, c1.then c2⟩

theorem suppose_muts {ctx : Ctx} {env : List (String × SVal)} {s s1 : Sym} {e : SExpr} {items rest : Items}
    (h : suppose ctx env s e items = .ok (s1, rest)) : s1.muts = s.muts := by
  unfold suppose at h
  obtain ⟨⟨_, _, s0'⟩, _, ea, hp⟩ := V.bind_ok h
  have := V.pure_ok hp; injection this with hs1 _; subst hs1
  dsimp only
  exact assertion_muts ea

theorem supposeList_muts {ctx : Ctx} {env : List (String × SVal)} :
    ∀ {e : SExpr} {s g : Sym} {gs : List Sym} {items rest : Items},
    supposeList ctx env s e items = .ok (gs, rest) → g ∈ gs → g.muts = s.muts
  | .bin op a b, s, g, gs, _, _, h, mg => by
    simp only [supposeList] at h
    by_cases ha : (op == "&&") = true
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨ga, _, h1, h2⟩ := V.bind_ok h
      obtain ⟨g1, mg1, gb, _, _, hfb, mgb⟩ := flatMapBounded_mem h2 mg
      exact (supposeList_muts hfb mgb).trans (supposeList_muts h1 mg1)
    · have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ho : (op == "||") = true
      · simp only [ho, ↓reduceIte] at h
        obtain ⟨ga, _, h1, h2⟩ := V.bind_ok h
        obtain ⟨gb, _, h3, h4⟩ := V.bind_ok h2
        split at h4
        · exact (refuse_ok h4).elim
        · have hp := V.pure_ok h4; injection hp with ho' _; subst ho'
          rcases List.mem_append.mp mg with m1 | m2
          · exact supposeList_muts h1 m1
          · exact supposeList_muts h3 m2
      · have hof : (op == "||") = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s1, _, hs, hp⟩ := V.bind_ok h
        have eq := pruneBranch_mem hp mg; subst eq
        exact suppose_muts hs
  | .num _, _, _, _, _, _, h, mg | .name _, _, _, _, _, _, h, mg
  | .ifx _ _ _, _, _, _, _, _, h, mg | .index _ _, _, _, _, _, _, h, mg
  | .call _ _, _, _, _, _, _, h, mg | .list _, _, _, _, _, _, h, mg
  | .nil, _, _, _, _, _, h, mg | .cons _ _, _, _, _, _, _, h, mg
  | .letx _ _ _, _, _, _, _, _, h, mg | .each _ _ _ _, _, _, _, _, _, h, mg
  | .slice _ _ _, _, _, _, _, _, h, mg | .withx _ _, _, _, _, _, _, h, mg
  | .record _ _, _, _, _, _, _, h, mg | .field _ _, _, _, _, _, _, h, mg
  | .theNumber _ _ _ _ _, _, _, _, _, _, h, mg | .thePower _ _ _, _, _, _, _, _, h, mg => by
    simp only [supposeList] at h
    obtain ⟨s1, _, hs, hp⟩ := V.bind_ok h
    have eq := pruneBranch_mem hp mg; subst eq
    exact suppose_muts hs

theorem supposeMany_muts {ctx : Ctx} {env : List (String × SVal)} :
    ∀ (facts : List SExpr) {gs out : List Sym} {g : Sym} {items rest : Items},
    supposeMany ctx env gs facts items = .ok (out, rest) → g ∈ out →
    ∃ g0 ∈ gs, g.muts = g0.muts
  | [], _, _, g, _, _, h, mg => by
    simp only [supposeMany] at h
    have hp := V.pure_ok h; injection hp with ho _; subst ho
    exact ⟨g, mg, rfl⟩
  | e :: more, _, _, g, _, _, h, mg => by
    simp only [supposeMany] at h
    obtain ⟨gs1, _, h1, h2⟩ := V.bind_ok h
    obtain ⟨g1, mg1, p2⟩ := supposeMany_muts more h2 mg
    obtain ⟨g0, mg0, g1s, _, _, hf1, mg1s⟩ := flatMapBounded_mem h1 mg1
    exact ⟨g0, mg0, p2.trans (supposeList_muts hf1 mg1s)⟩

private theorem evalList_congr {f1 f2 : SExpr → Option Val} {ok : String → Bool} {bound : List String} :
    ∀ {e : SExpr}, e.namesOk ok bound = true →
    (∀ sub, sub.namesOk ok bound = true → f1 sub = f2 sub) →
    evalList f1 e = evalList f2 e
  | .nil, _, _ => rfl
  | .cons a rest, hok, hfg => by
    simp only [SExpr.namesOk, Bool.and_eq_true] at hok
    simp only [evalList, hfg a hok.1, evalList_congr hok.2 hfg]
  | .num _, _, _ | .name _, _, _ | .bin _ _ _, _, _ | .ifx _ _ _, _, _ | .index _ _, _, _
  | .call _ _, _, _ | .list _, _, _ | .letx _ _ _, _, _ | .each _ _ _ _, _, _
  | .slice _ _ _, _, _ | .withx _ _, _, _ | .record _ _, _, _ | .field _ _, _, _
  | .theNumber _ _ _ _ _, _, _ | .thePower _ _ _, _, _ => rfl

private theorem evalEach_congr {f1 f2 : Int → Option Val} (h : ∀ i, f1 i = f2 i) :
    ∀ n lo, evalEach f1 n lo = evalEach f2 n lo
  | 0, _ => rfl
  | n + 1, lo => by simp only [evalEach, h lo, evalEach_congr h n (lo + 1)]

private theorem firstWith_congr {f1 f2 : Int → Option Val} (h : ∀ i, f1 i = f2 i) :
    ∀ xs, firstWith f1 xs = firstWith f2 xs
  | [] => rfl
  | x :: xs => by simp only [firstWith, h x, firstWith_congr h xs]

private theorem bind_agree {ok : String → Bool} {env1 env2 : List (String × Val)} {bound : List String}
    (hag : ∀ x, (bound.contains x = true ∨ ok x = true) → env1.lookup x = env2.lookup x)
    (v : Val) (x y : String) (hy : ((x :: bound).contains y = true ∨ ok y = true)) :
    ((x, v) :: env1).lookup y = ((x, v) :: env2).lookup y := by
  by_cases hxy : y = x
  · subst hxy; simp [List.lookup]
  · have hne : (y == x) = false := beq_false_of_ne hxy
    simp only [List.lookup, hne]
    apply hag y
    rcases hy with hb | ho
    · simp only [List.contains_cons, hne, Bool.false_or] at hb; exact Or.inl hb
    · exact Or.inr ho

theorem evalSpec_namesOk_agree {defs : List Def} {ok : String → Bool} :
    ∀ (fuel : Nat) {env1 env2 : List (String × Val)} {e : SExpr} {bound : List String},
    e.namesOk ok bound = true →
    (∀ x, (bound.contains x = true ∨ ok x = true) → env1.lookup x = env2.lookup x) →
    evalSpec defs fuel env1 e = evalSpec defs fuel env2 e
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, env1, env2, e, bound, hok, hag => by
    cases e with
    | num n => rfl
    | name x =>
      simp only [SExpr.namesOk, Bool.or_eq_true] at hok
      simp only [evalSpec]; exact hag x hok
    | bin op a b =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1 hag, evalSpec_namesOk_agree fuel hok.2 hag]
    | ifx c a b =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1.1 hag,
        evalSpec_namesOk_agree fuel hok.1.2 hag, evalSpec_namesOk_agree fuel hok.2 hag]
    | index a i =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1 hag, evalSpec_namesOk_agree fuel hok.2 hag]
    | call f args =>
      simp only [SExpr.namesOk] at hok
      simp only [evalSpec, evalList_congr hok (fun sub hs => evalSpec_namesOk_agree fuel hs hag)]
    | list items =>
      simp only [SExpr.namesOk] at hok
      simp only [evalSpec, evalList_congr hok (fun sub hs => evalSpec_namesOk_agree fuel hs hag)]
    | nil => rfl
    | cons _ _ => rfl
    | letx x rhs body =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1 hag]
      cases evalSpec defs fuel env2 rhs with
      | none => rfl
      | some v => exact evalSpec_namesOk_agree fuel hok.2 (bind_agree hag v x)
    | each body x a b =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1.1 hag, evalSpec_namesOk_agree fuel hok.1.2 hag]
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
              dsimp only
              rw [evalEach_congr (fun i => evalSpec_namesOk_agree fuel hok.2 (bind_agree hag (.int i) x))]
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1.1 hag,
        evalSpec_namesOk_agree fuel hok.1.2 hag, evalSpec_namesOk_agree fuel hok.2 hag]
    | withx a puts =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1 hag,
        evalList_congr hok.2 (fun sub hs => evalSpec_namesOk_agree fuel hs hag)]
    | record names items =>
      simp only [SExpr.namesOk] at hok
      simp only [evalSpec, evalList_congr hok (fun sub hs => evalSpec_namesOk_agree fuel hs hag)]
    | field e x =>
      simp only [SExpr.namesOk] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok hag]
    | theNumber greatest x a b cond =>
      simp only [SExpr.namesOk, Bool.and_eq_true] at hok
      simp only [evalSpec, evalSpec_namesOk_agree fuel hok.1.1 hag, evalSpec_namesOk_agree fuel hok.1.2 hag]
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
              exact firstWith_congr (fun i => evalSpec_namesOk_agree fuel hok.2 (bind_agree hag (.int i) x)) _
            | _ => rfl
        | _ => rfl
    | thePower greatest x cond =>
      simp only [SExpr.namesOk] at hok
      simp only [evalSpec]
      exact firstWith_congr (fun i => evalSpec_namesOk_agree fuel hok (bind_agree hag (.int i) x)) _

theorem value_namesOk_agree {defs : List Def} {ok : String → Bool} {env1 env2 : List (String × Val)}
    {e : SExpr} {v : Val} {bound : List String}
    (hv : Value defs env1 e v) (hok : e.namesOk ok bound = true)
    (hag : ∀ x, (bound.contains x = true ∨ ok x = true) → env1.lookup x = env2.lookup x) :
    Value defs env2 e v := by
  obtain ⟨fuel, hf⟩ := hv
  exact ⟨fuel, (evalSpec_namesOk_agree fuel hok hag).symm.trans hf⟩

theorem asserts_namesOk_agree {defs : List Def} {ok : String → Bool} {env1 env2 : List (String × Val)}
    (hag : ∀ x, ok x = true → env1.lookup x = env2.lookup x) :
    ∀ {e : SExpr}, e.namesOk ok [] = true → (Asserts defs env1 e ↔ Asserts defs env2 e)
  | .bin op a b, hok => by
    simp only [SExpr.namesOk, Bool.and_eq_true] at hok
    have hag1 : ∀ x, ([].contains x = true ∨ ok x = true) → env1.lookup x = env2.lookup x :=
      fun x h => hag x (h.elim (by simp) id)
    have hag2 : ∀ x, ([].contains x = true ∨ ok x = true) → env2.lookup x = env1.lookup x :=
      fun x h => (hag1 x h).symm
    by_cases ha : op == "&&"
    · simp only [Asserts, ha, ↓reduceIte]
      exact and_congr (asserts_namesOk_agree hag hok.1) (asserts_namesOk_agree hag hok.2)
    · by_cases ho : op == "||"
      · simp only [Asserts, ha, ho, Bool.false_eq_true, ↓reduceIte]
        exact or_congr (asserts_namesOk_agree hag hok.1) (asserts_namesOk_agree hag hok.2)
      · by_cases he : op == "=="
        · simp only [Asserts, ha, ho, he, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h v; exact ⟨fun h1 => value_namesOk_agree ((h v).mp (value_namesOk_agree h1 hok.1 hag2)) hok.2 hag1,
                              fun h2 => value_namesOk_agree ((h v).mpr (value_namesOk_agree h2 hok.2 hag2)) hok.1 hag1⟩
          · intro h v; exact ⟨fun h1 => value_namesOk_agree ((h v).mp (value_namesOk_agree h1 hok.1 hag1)) hok.2 hag2,
                              fun h2 => value_namesOk_agree ((h v).mpr (value_namesOk_agree h2 hok.2 hag1)) hok.1 hag2⟩
        · simp only [Asserts, ha, ho, he, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨x, y, h1, h2, h3⟩; exact ⟨x, y, value_namesOk_agree h1 hok.1 hag1, value_namesOk_agree h2 hok.2 hag1, h3⟩
          · rintro ⟨x, y, h1, h2, h3⟩; exact ⟨x, y, value_namesOk_agree h1 hok.1 hag2, value_namesOk_agree h2 hok.2 hag2, h3⟩
  | .num _, _ | .name _, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _ | .list _, _ | .nil, _
  | .cons _ _, _ | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _
  | .record _ _, _ | .field _ _, _ | .theNumber _ _ _ _ _, _ | .thePower _ _ _, _ => by
    simp only [Asserts]

/-- Two-state coverage for `supposeList` (used by `explore_trace`): when two concrete states satisfy `e`,
and whenever `e.hasOr` the two environments agree on all free names of `e`, BOTH concrete states land in
the SAME branch `g ∈ gs`! -/
theorem supposeList_two_sound {ctx : Ctx} {p : Program} {a0 b0 : State}
    (Ea : Setting ctx p a0) (Eb : Setting ctx p b0) (env : List (String × SVal)) (ok : String → Bool) :
    ∀ {e : SExpr} {s : Sym} {gs : List Sym} {items rest : Items} {ρa ρb : Nat → Int} {sta stb : State},
    supposeList ctx env s e items = .ok (gs, rest) →
    Holds ctx a0 ρa s sta → Holds ctx b0 ρb s stb → WF ctx s →
    EnvB s.nvars env → EnvV ctx a0 ρa env → EnvV ctx b0 ρb env →
    Asserts ctx.defs (semEnv ctx a0 ρa env) e → Asserts ctx.defs (semEnv ctx b0 ρb env) e →
    (e.hasOr = true → e.namesOk ok [] = true ∧ ∀ x, ok x = true → (semEnv ctx a0 ρa env).lookup x = (semEnv ctx b0 ρb env).lookup x) →
    ∃ g ∈ gs, (∃ ρa', Carried ctx a0 ρa s ρa' g sta) ∧ (∃ ρb', Carried ctx b0 ρb s ρb' g stb)
  | .bin op a b, s, gs, _, _, ρa, ρb, sta, stb, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, hcl => by
    simp only [supposeList] at h
    by_cases ha : (op == "&&") = true
    · simp only [ha, ↓reduceIte] at h
      simp only [Asserts, ha, ↓reduceIte] at Aa Ab
      have hop : op = "&&" := by simpa using ha
      subst hop
      obtain ⟨ga, _, h1, h2⟩ := V.bind_ok h
      have hcla : a.hasOr = true → a.namesOk ok [] = true ∧ ∀ x, ok x = true → (semEnv ctx a0 ρa env).lookup x = (semEnv ctx b0 ρb env).lookup x := by
        intro ho
        have ⟨hn, hag⟩ := hcl (by simp [SExpr.hasOr, ho])
        simp only [SExpr.namesOk, Bool.and_eq_true] at hn
        exact ⟨hn.1, hag⟩
      obtain ⟨g1, mg1, ⟨ρa1, ca1⟩, ⟨ρb1, cb1⟩⟩ := supposeList_two_sound Ea Eb env ok h1 Ha Hb wf hb hva hvb Aa.1 Ab.1 hcla
      obtain ⟨gb, _, _, hfb, hsub⟩ := flatMapBounded_all h2 g1 mg1
      have hclb : b.hasOr = true → b.namesOk ok [] = true ∧ ∀ x, ok x = true → (semEnv ctx a0 ρa1 env).lookup x = (semEnv ctx b0 ρb1 env).lookup x := by
        intro ho
        have ⟨hn, hag⟩ := hcl (by simp [SExpr.hasOr, ho])
        simp only [SExpr.namesOk, Bool.and_eq_true] at hn
        refine ⟨hn.2, fun x hx => ?_⟩
        rw [← semEnv_agree hb ca1.agree, ← semEnv_agree hb cb1.agree]
        exact hag x hx
      have Aba : Asserts ctx.defs (semEnv ctx a0 ρa1 env) b := by rw [← semEnv_agree hb ca1.agree]; exact Aa.2
      have Abb : Asserts ctx.defs (semEnv ctx b0 ρb1 env) b := by rw [← semEnv_agree hb cb1.agree]; exact Ab.2
      obtain ⟨g2, mg2, ⟨ρa2, ca2⟩, ⟨ρb2, cb2⟩⟩ :=
        supposeList_two_sound Ea Eb env ok hfb ca1.holds cb1.holds ca1.wf (hb.mono ca1.mono)
          (hva.agree hb ca1.agree) (hvb.agree hb cb1.agree) Aba Abb hclb
      exact ⟨g2, hsub g2 mg2, ⟨ρa2, ca1.then ca2⟩, ⟨ρb2, cb1.then cb2⟩⟩
    · have haf : (op == "&&") = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ho : (op == "||") = true
      · simp only [ho, ↓reduceIte] at h
        simp only [Asserts, haf, ho, Bool.false_eq_true, ↓reduceIte] at Aa Ab
        have hop : op = "||" := by simpa using ho
        subst hop
        obtain ⟨ga, _, h1, h2⟩ := V.bind_ok h
        obtain ⟨gb, _, h3, h4⟩ := V.bind_ok h2
        split at h4
        · exact (refuse_ok h4).elim
        · have hp := V.pure_ok h4; injection hp with ho' _; subst ho'
          have ⟨hn, hag⟩ := hcl (by simp [SExpr.hasOr])
          simp only [SExpr.namesOk, Bool.and_eq_true] at hn
          rcases Aa with Aaa | Aab
          · have Aba : Asserts ctx.defs (semEnv ctx b0 ρb env) a := (asserts_namesOk_agree hag hn.1).mp Aaa
            obtain ⟨g1, mg1, ha1, hb1⟩ :=
              supposeList_two_sound Ea Eb env ok h1 Ha Hb wf hb hva hvb Aaa Aba (fun _ => ⟨hn.1, hag⟩)
            exact ⟨g1, List.mem_append_left gb mg1, ha1, hb1⟩
          · have Abb : Asserts ctx.defs (semEnv ctx b0 ρb env) b := (asserts_namesOk_agree hag hn.2).mp Aab
            obtain ⟨g2, mg2, ha2, hb2⟩ :=
              supposeList_two_sound Ea Eb env ok h3 Ha Hb wf hb hva hvb Aab Abb (fun _ => ⟨hn.2, hag⟩)
            exact ⟨g2, List.mem_append_right ga mg2, ha2, hb2⟩
      · have hof : (op == "||") = false := Bool.eq_false_iff.mpr ho
        simp only [hof, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨s1, _, hs, hp⟩ := V.bind_ok h
        obtain ⟨ρa1, ca1⟩ := suppose_sound Ea env hs Ha wf hb hva Aa
        obtain ⟨ρb1, cb1⟩ := suppose_sound Eb env hs Hb wf hb hvb Ab
        exact ⟨s1, pruneBranch_sound hp ca1.holds, ⟨ρa1, ca1⟩, ⟨ρb1, cb1⟩⟩
  | .num _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .name _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .ifx _ _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .index _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .call _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .list _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .nil, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .cons _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .letx _ _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .each _ _ _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .slice _ _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .withx _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .record _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .field _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .theNumber _ _ _ _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _
  | .thePower _ _ _, _, _, _, _, _, _, _, _, h, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, _ => by
    simp only [supposeList] at h
    obtain ⟨s1, _, hs, hp⟩ := V.bind_ok h
    obtain ⟨ρa1, ca1⟩ := suppose_sound Ea env hs Ha wf hb hva Aa
    obtain ⟨ρb1, cb1⟩ := suppose_sound Eb env hs Hb wf hb hvb Ab
    exact ⟨s1, pruneBranch_sound hp ca1.holds, ⟨ρa1, ca1⟩, ⟨ρb1, cb1⟩⟩

theorem supposeMany_two_sound {ctx : Ctx} {p : Program} {a0 b0 : State}
    (Ea : Setting ctx p a0) (Eb : Setting ctx p b0) (env : List (String × SVal)) (ok : String → Bool) :
    ∀ (facts : List SExpr) {gs out : List Sym} {items rest : Items} {g0 : Sym} {ρa ρb : Nat → Int} {sta stb : State},
    supposeMany ctx env gs facts items = .ok (out, rest) →
    g0 ∈ gs → Holds ctx a0 ρa g0 sta → Holds ctx b0 ρb g0 stb → WF ctx g0 →
    EnvB g0.nvars env → EnvV ctx a0 ρa env → EnvV ctx b0 ρb env →
    (∀ e ∈ facts, Asserts ctx.defs (semEnv ctx a0 ρa env) e) →
    (∀ e ∈ facts, Asserts ctx.defs (semEnv ctx b0 ρb env) e) →
    (∀ e ∈ facts, e.hasOr = true → e.namesOk ok [] = true) →
    (∀ x, ok x = true → (semEnv ctx a0 ρa env).lookup x = (semEnv ctx b0 ρb env).lookup x) →
    ∃ g ∈ out, (∃ ρa', Carried ctx a0 ρa g0 ρa' g sta) ∧ (∃ ρb', Carried ctx b0 ρb g0 ρb' g stb)
  | [], _, _, _, _, g0, ρa, ρb, _, _, h, mg, Ha, Hb, wf, _, _, _, _, _, _, _ => by
    simp only [supposeMany] at h
    have hp := V.pure_ok h; injection hp with ho _; subst ho
    exact ⟨g0, mg, ⟨ρa, Carried.here Ha wf⟩, ⟨ρb, Carried.here Hb wf⟩⟩
  | e :: more, _, _, _, _, g0, ρa, ρb, sta, stb, h, mg, Ha, Hb, wf, hb, hva, hvb, Aa, Ab, hcl, hag => by
    simp only [supposeMany] at h
    obtain ⟨gs1, _, h1, h2⟩ := V.bind_ok h
    obtain ⟨g1s, _, _, hf1, hsub⟩ := flatMapBounded_all h1 g0 mg
    obtain ⟨g1, mg1, ⟨ρa1, ca1⟩, ⟨ρb1, cb1⟩⟩ :=
      supposeList_two_sound Ea Eb env ok hf1 Ha Hb wf hb hva hvb
        (Aa e (List.mem_cons_self ..)) (Ab e (List.mem_cons_self ..))
        (fun ho => ⟨hcl e (List.mem_cons_self ..) ho, hag⟩)
    obtain ⟨g2, mg2, ⟨ρa2, ca2⟩, ⟨ρb2, cb2⟩⟩ :=
      supposeMany_two_sound Ea Eb env ok more h2 (hsub g1 mg1) ca1.holds cb1.holds ca1.wf
        (hb.mono ca1.mono) (hva.agree hb ca1.agree) (hvb.agree hb cb1.agree)
        (fun x mx => by rw [← semEnv_agree hb ca1.agree]; exact Aa x (List.mem_cons_of_mem _ mx))
        (fun x mx => by rw [← semEnv_agree hb cb1.agree]; exact Ab x (List.mem_cons_of_mem _ mx))
        (fun x mx ho => hcl x (List.mem_cons_of_mem _ mx) ho)
        (fun x hx => by rw [← semEnv_agree hb ca1.agree, ← semEnv_agree hb cb1.agree]; exact hag x hx)
    exact ⟨g2, mg2, ⟨ρa2, ca1.then ca2⟩, ⟨ρb2, cb1.then cb2⟩⟩

theorem suppose_all_muts {ctx : Ctx} {env : List (String × SVal)} :
    ∀ (facts : List SExpr) {s s' : Sym} {items rest : Items},
    fold (suppose ctx env) s facts items = .ok (s', rest) → s'.muts = s.muts
  | [], _, _, _, _, h => by simp only [fold] at h; cases V.pure_ok h; rfl
  | _ :: more, s, s', _, _, h => by
    simp only [fold] at h
    obtain ⟨s1, _, e1, h⟩ := V.bind_ok h
    unfold suppose at e1
    obtain ⟨⟨_, _, s0'⟩, _, ea, e1⟩ := V.bind_ok e1
    have hp := V.pure_ok e1; injection hp with hs1 _; subst hs1
    have h1 := suppose_all_muts more h
    dsimp only at h1
    exact h1.trans (assertion_muts ea)

end Ode
