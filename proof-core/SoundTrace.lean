import SoundMarks
import SoundWide
import Plain
/-!
# Two-run trace and result soundness helpers

Supporting lemmas for `verify_all_trace` and `verify_all_result` in `SoundTop.lean`:
- `RunsPlain` relates directly to `EndsP` (plain execution without marks);
- `traceClean_same`: every expression allowed by `Contract.traceClean` evaluates to the same `Value`
  in any two entry states satisfying `Contract.traceAgree`;
- `callExprClean_same` & `callQuiet_same`: at a call or tail call approved by `callQuiet`, the states in
  which the called function starts satisfy `c.traceAgree`, and every expression approved by
  `callExprClean` takes the same `Value` in both runs;
- `initMarks`: constructs shared entry marks from `traceAgree` so the exported trace theorem needs
  no mention of `Marks`, `Alike`, or `quietAt`;
- `unmarkReg_alike`: clearing a register whose value agrees in both runs preserves `Alike`;
- `FlagEq` & `symStmtQ_flagEq`: an unmarked flag computed by `equal` or `below` has identical
  operands in both runs, so both runs always follow the same symbolic branch in `flagWays`.
-/
namespace Ode
open Arithmetic

/-! ## Plain-machine lemmas (`RunsPlain` and `EndsP`) -/

theorem str_beq_comm (a b : String) : (a == b) = (b == a) := by
  cases h : (b == a) with
  | true => simp [beq_iff_eq.mp h]
  | false =>
    cases h2 : (a == b) with
    | false => rfl
    | true => rw [beq_iff_eq.mp h2] at h; simp at h

theorem runsPlain_mono {world : List Program} {perm : Perm} {p : Program} {Q R : State → Prop}
    (imp : ∀ s, Q s → R s) {s : State} (h : RunsPlain world perm p Q s) : RunsPlain world perm p R s := by
  induction h with
  | step perm p Q s i hf hn _ hr ih =>
    exact RunsPlain.step perm p R s i hf hn (fun u s' hx => ih u s' hx imp) (fun u s' hx => imp s' (hr u s' hx))
  | call perm p Q s i name q inner M kept hf hc hw hstack hir hiw hq hk _ _ ihp =>
    exact RunsPlain.call perm p R s i name q inner M kept hf hc hw hstack hir hiw hq hk (fun s' h' => ihp s' h' imp)
  | tail perm p Q s i name q inner hf ht hw hir hiw _ ihq =>
    exact RunsPlain.tail perm p R s i name q inner hf ht hw hir hiw (ihq imp)

theorem plain_eq_fields {s1 s2 : State} (h : s1.plain = s2.plain) :
    s1.rip = s2.rip ∧ s1.reg = s2.reg ∧ s1.zf = s2.zf ∧ s1.cf = s2.cf ∧
    s1.mem = s2.mem ∧ s1.vec = s2.vec ∧ s1.trace = s2.trace :=
  ⟨show s1.plain.rip = s2.plain.rip from congrArg State.rip h,
   show s1.plain.reg = s2.plain.reg from congrArg State.reg h,
   show s1.plain.zf = s2.plain.zf from congrArg State.zf h,
   show s1.plain.cf = s2.plain.cf from congrArg State.cf h,
   show s1.plain.mem = s2.plain.mem from congrArg State.mem h,
   show s1.plain.vec = s2.plain.vec from congrArg State.vec h,
   show s1.plain.trace = s2.plain.trace from congrArg State.trace h⟩

theorem exec_eq_plain {perm : Perm} {p : Program} {i : Instr} {u : Nat → Nat} {s1 s2 : State}
    (hp : s1.plain = s2.plain) {o1 : Outcome} (h : exec perm p i u s1 = some o1) :
    ∃ o2, exec perm p i u s2 = some o2 ∧ o1.plain = o2.plain := by
  have h1 : (exec perm p i u s1).map Outcome.plain = (exec perm p i u s2).map Outcome.plain := by
    rw [← exec_plain, hp, exec_plain]
  rw [h] at h1
  cases h2 : exec perm p i u s2 with
  | none => rw [h2] at h1; cases h1
  | some o2 => rw [h2] at h1; exact ⟨o2, rfl, Option.some.inj h1⟩

theorem runsPlain_of_plain_aux {world : List Program} {perm : Perm} {p : Program} {Q : State → Prop} {s1 : State}
    (h : RunsPlain world perm p Q s1) :
    ∀ s2, s1.plain = s2.plain → RunsPlain world perm p (fun t => ∃ t0, Q t0 ∧ t0.plain = t.plain) s2 := by
  induction h with
  | step perm p Q s i hf hn _ hr ih =>
    intro s2 hp
    have hrip : s2.rip = s.rip := (plain_eq_fields hp).1.symm
    refine RunsPlain.step perm p _ s2 i (by rw [hrip]; exact hf) ?_ ?_ ?_
    · intro u he
      cases e1 : exec perm p i u s with
      | none => exact absurd e1 (hn u)
      | some o1 =>
        obtain ⟨o2, e2, _⟩ := exec_eq_plain hp e1
        rw [he] at e2; cases e2
    · intro u t2 e2
      cases e1 : exec perm p i u s with
      | none => exact absurd e1 (hn u)
      | some o1 =>
        obtain ⟨o2, e2', ho⟩ := exec_eq_plain hp e1
        rw [e2] at e2'; injection e2' with e2'; subst e2'
        obtain ⟨t1, rfl, ht⟩ := outcome_next (show o1.plain = .next t2.plain from ho)
        exact ih u t1 e1 t2 ht.symm
    · intro u t2 e2
      cases e1 : exec perm p i u s with
      | none => exact absurd e1 (hn u)
      | some o1 =>
        obtain ⟨o2, e2', ho⟩ := exec_eq_plain hp e1
        rw [e2] at e2'; injection e2' with e2'; subst e2'
        obtain ⟨t1, rfl, ht⟩ := outcome_returned (show o1.plain = .returned t2.plain from ho)
        exact ⟨t1, hr u t1 e1, ht.symm⟩
  | call perm p Q s i name q inner R kept hf hc hw hstack hir hiw _ hk _ ihq ihp =>
    intro s2 hp
    have ⟨hrip, hreg, _, _, _, _, _⟩ := plain_eq_fields hp
    have hac : (afterCall p q i s).plain = (afterCall p q i s2).plain := by
      rw [← afterCallP_plain, hp, afterCallP_plain]
    refine RunsPlain.call perm p _ s2 i name q inner (fun t => ∃ t0, R t0 ∧ t0.plain = t.plain) kept
      (by rw [← hrip]; exact hf) hc hw
      (fun hl => by rw [← hreg]; exact hstack hl) hir hiw
      (ihq (afterCall p q i s2) hac)
      (fun s' ⟨t0, ht0, hpt⟩ r hr => by
        rw [← hreg, ← (plain_eq_fields hpt).2.1]
        exact hk t0 ht0 r hr)
      (fun s' ⟨t0, ht0, hpt⟩ => ihp t0 ht0 (backFrom kept s2 s') (by
        have ⟨r1, r2, r3, r4, r5, r6, r7⟩ := plain_eq_fields hpt
        simp only [backFrom, State.plain, hreg, r1, r2, r3, r4, r5, r6, r7]))
  | tail perm p Q s i name q inner hf ht hw hir hiw _ ihq =>
    intro s2 hp
    have ⟨hrip, hreg, hzf, hcf, hmem, hvec, htrace⟩ := plain_eq_fields hp
    have hat : (afterTail q s).plain = (afterTail q s2).plain := by
      simp only [afterTail, State.plain, hrip, hreg, hzf, hcf, hmem, hvec, htrace]
    exact RunsPlain.tail perm p _ s2 i name q inner (by rw [← hrip]; exact hf) ht hw hir hiw (ihq (afterTail q s2) hat)

theorem runsPlain_of_plain {world : List Program} {perm : Perm} {p : Program} {Q : State → Prop}
    (hQ : ∀ s1 s2, s1.plain = s2.plain → Q s1 → Q s2) {s1 : State}
    (h : RunsPlain world perm p Q s1) : ∀ s2, s1.plain = s2.plain → RunsPlain world perm p Q s2 :=
  fun s2 hp => runsPlain_mono (fun _ ⟨t0, ht0, hpt⟩ => hQ t0 _ hpt ht0) (runsPlain_of_plain_aux h s2 hp)

/-- Every `EndsP` run from `s.plain` is covered by `RunsPlain` from `s`, ending in a state satisfying `Q`. -/
theorem runsPlain_endsP {world : List Program} {perm : Perm} {p : Program} {Q : State → Prop} {s : State}
    (h : RunsPlain world perm p Q s) : ∀ {t : State}, EndsP world p s.plain t → ∃ s', Q s' ∧ t = s'.plain := by
  induction h with
  | step perm p Q s i hf hn _ hr ih =>
    intro t E
    have both : ∀ u, ∃ o, exec perm p i u s = some o ∧ execP Perm.all p i u s.plain = some o.plain := by
      intro u
      cases e : exec perm p i u s with
      | none => exact absurd e (hn u)
      | some o => exact ⟨o, rfl, by rw [exec_plain, exec_all e]; rfl⟩
    cases E with
    | ret _ _ i2 u s' hf2 hx =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      obtain ⟨o, eq, e'⟩ := both u
      rw [hx] at e'
      obtain ⟨s2, rfl, rfl⟩ := outcome_returned (Option.some.inj e').symm
      exact ⟨s2, hr u s2 eq, rfl⟩
    | step _ _ i2 u s1 _ hf2 hx E1 =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      obtain ⟨o, eq, e'⟩ := both u
      rw [hx] at e'
      obtain ⟨s2, rfl, rfl⟩ := outcome_next (Option.some.inj e').symm
      exact ih u s2 eq E1
    | call _ _ i2 name q s1 _ hf2 hc _ _ _ =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      exact absurd (exec_call hc perm (fun _ => 0) s) (hn _)
    | tail _ _ i2 name q _ hf2 ht _ _ =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      exact absurd (exec_tail ht perm (fun _ => 0) s) (hn _)
  | call perm p Q s i name q inner R kept hf hc hw hstack hir hiw _ hk _ ihq ihp =>
    intro t E
    have no : ∀ u, execP Perm.all p i u s.plain = none := by
      intro u; rw [exec_plain, exec_call hc]; rfl
    cases E with
    | ret _ _ i2 u s' hf2 hx =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [no u] at hx; cases hx
    | step _ _ i2 u s1 _ hf2 hx _ =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [no u] at hx; cases hx
    | call _ _ i2 name2 q2 s1 _ hf2 hc2 hw2 Ein Eout =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [hc] at hc2; injection hc2 with e; subst e
      rw [hw] at hw2; injection hw2 with e; subst e
      rw [afterCallP_plain] at Ein
      obtain ⟨s1', r1, rfl⟩ := ihq Ein
      exact ihp s1' r1 Eout
    | tail _ _ i2 name2 q2 _ hf2 ht2 _ _ =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [tailTarget_not_call ht2] at hc; cases hc
  | tail perm p Q s i name q inner hf ht hw hir hiw _ ihq =>
    intro t E
    have no : ∀ u, execP Perm.all p i u s.plain = none := by
      intro u; rw [exec_plain, exec_tail ht]; rfl
    cases E with
    | ret _ _ i2 u s' hf2 hx =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [no u] at hx; cases hx
    | step _ _ i2 u s1 _ hf2 hx _ =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [no u] at hx; cases hx
    | call _ _ i2 name2 q2 s1 _ hf2 hc2 _ _ _ =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [tailTarget_not_call ht] at hc2; cases hc2
    | tail _ _ i2 name2 q2 _ hf2 ht2 hw2 Ein =>
      have e : i2 = i := by have := hf2; rw [show s.plain.rip = s.rip from rfl, hf] at this; exact (Option.some.inj this).symm
      subst e
      rw [ht] at ht2; injection ht2 with e; subst e
      rw [hw] at hw2; injection hw2 with e; subst e
      have hpl : afterTail q s.plain = (afterTail q s).plain := rfl
      rw [hpl] at Ein
      exact ihq Ein

/-! ## Little-endian byte uniqueness for `load` -/

theorem load_eq_bytes {m1 m2 : Nat → Byte} :
    ∀ (n a : Nat), load m1 a n = load m2 a n → ∀ k, k < n → m1 (a + k) = m2 (a + k)
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, h, k, hk => by
    simp only [load] at h
    have b1 := (m1 a).isLt
    have b2 := (m2 a).isLt
    have h0 : (m1 a).val = (m2 a).val := by omega
    have hr : load m1 (a + 1) n = load m2 (a + 1) n := by omega
    cases k with
    | zero => exact Fin.ext h0
    | succ k =>
      have := load_eq_bytes n (a + 1) hr k (by omega)
      rwa [show a + (k + 1) = a + 1 + k by omega]

/-! ## Specification evaluation helpers -/

theorem lookup_append_mem {α : Type} {x : String} {l1 l2 : List (String × α)} (h : (l1.map Prod.fst).contains x = true) :
    (l1 ++ l2).lookup x = l1.lookup x := by
  induction l1 with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.cons_append, List.lookup_cons]
    cases hpx : (x == a) with
    | true => rfl
    | false =>
      rcases h with h1 | h2
      · rw [h1] at hpx; simp at hpx
      · exact ih h2

theorem lookup_append_not_mem {α : Type} {x : String} {l1 l2 : List (String × α)} (h : (l1.map Prod.fst).contains x = false) :
    (l1 ++ l2).lookup x = l2.lookup x := by
  induction l1 with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [List.cons_append, List.lookup_cons, beq_false_of_ne h.1]
    exact ih h.2

/-- Lift a single-direction `Value` implication across `evalEach`, picking a common sufficient fuel. -/
theorem evalEach_lift {defs : List Def} {env1 env2 : List (String × Val)} {x : String} {body1 body2 : SExpr} {f1 : Nat} :
    ∀ (n : Nat) (lo : Int) {vs : List Val},
    evalEach (fun i => evalSpec defs f1 ((x, .int i) :: env1) body1) n lo = some vs →
    (∀ i v, evalSpec defs f1 ((x, .int i) :: env1) body1 = some v → Value defs ((x, .int i) :: env2) body2 v) →
    ∃ f2, evalEach (fun i => evalSpec defs f2 ((x, .int i) :: env2) body2) n lo = some vs
  | 0, _, _, h, _ => by
    simp only [evalEach, Option.some.injEq] at h; subst h; exact ⟨0, rfl⟩
  | n + 1, lo, vs, h, himp => by
    simp only [evalEach] at h
    cases ha : evalSpec defs f1 ((x, .int lo) :: env1) body1 with
    | none => simp [ha] at h
    | some v =>
      rw [ha] at h
      cases hr : evalEach (fun i => evalSpec defs f1 ((x, .int i) :: env1) body1) n (lo + 1) with
      | none => simp [hr] at h
      | some ws =>
        rw [hr] at h; injection h with h; subst h
        obtain ⟨fa, hva⟩ := himp lo v ha
        obtain ⟨fr, hvr⟩ := evalEach_lift n (lo + 1) hr himp
        refine ⟨max fa fr, ?_⟩
        simp only [evalEach]
        rw [evalSpec_mono defs fa hva (max fa fr) (Nat.le_max_left fa fr)]
        rw [evalEach_mono (fun _ _ hv => evalSpec_mono defs fr hv (max fa fr) (Nat.le_max_right fa fr)) n (lo + 1) hvr]

/-- Combined value & argument-list transfer relation between `(env1, e1)` and `(env2, e2)`. -/
def ExprImp (defs : List Def) (env1 env2 : List (String × Val)) (e1 e2 : SExpr) : Prop :=
  (∀ v, Value defs env1 e1 v → Value defs env2 e2 v) ∧
  (∀ f1 vs, evalList (evalSpec defs f1 env1) e1 = some vs →
    ∃ f2, evalList (evalSpec defs f2 env2) e2 = some vs)

theorem ExprImp.of_val {defs : List Def} {env1 env2 : List (String × Val)} {e1 e2 : SExpr}
    (hne1 : isExpr e1 = true) (hv : ∀ v, Value defs env1 e1 v → Value defs env2 e2 v) :
    ExprImp defs env1 env2 e1 e2 :=
  ⟨hv, fun _ _ hl => by cases e1 <;> simp [isExpr, evalList] at hne1 hl⟩

theorem ExprImp.bin {defs : List Def} {env1 env2 : List (String × Val)} {op : String} {a1 b1 a2 b2 : SExpr}
    (ha : ExprImp defs env1 env2 a1 a2) (hb : ExprImp defs env1 env2 b1 b2) :
    ExprImp defs env1 env2 (.bin op a1 b1) (.bin op a2 b2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h1 : evalSpec defs f env1 a1 with
      | none => simp [h1] at hf
      | some v1 =>
        rw [h1] at hf
        cases h2 : evalSpec defs f env1 b1 with
        | none => simp [h2] at hf
        | some v2 =>
          rw [h2] at hf
          obtain ⟨f1, hf1⟩ := ha.1 v1 ⟨f, h1⟩
          obtain ⟨f2, hf2⟩ := hb.1 v2 ⟨f, h2⟩
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs f1 hf1 (max f1 f2) (Nat.le_max_left f1 f2),
            evalSpec_mono defs f2 hf2 (max f1 f2) (Nat.le_max_right f1 f2)]
          exact hf

theorem ExprImp.ifx {defs : List Def} {env1 env2 : List (String × Val)} {c1 a1 b1 c2 a2 b2 : SExpr}
    (hc : ExprImp defs env1 env2 c1 c2) (ha : ExprImp defs env1 env2 a1 a2) (hb : ExprImp defs env1 env2 b1 b2) :
    ExprImp defs env1 env2 (.ifx c1 a1 b1) (.ifx c2 a2 b2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h0 : evalSpec defs f env1 c1 with
      | none => simp [h0] at hf
      | some vc =>
        rw [h0] at hf
        cases vc with
        | int _ | list _ | word _ | counter _ => simp at hf
        | bool tb =>
          obtain ⟨fc, hfc⟩ := hc.1 (.bool tb) ⟨f, h0⟩
          cases tb with
          | true =>
            obtain ⟨ft, hft⟩ := ha.1 v ⟨f, hf⟩
            exact ⟨max fc ft + 1, by simp only [evalSpec, evalSpec_mono defs fc hfc (max fc ft) (Nat.le_max_left fc ft), evalSpec_mono defs ft hft (max fc ft) (Nat.le_max_right fc ft)]⟩
          | false =>
            obtain ⟨ft, hft⟩ := hb.1 v ⟨f, hf⟩
            exact ⟨max fc ft + 1, by simp only [evalSpec, evalSpec_mono defs fc hfc (max fc ft) (Nat.le_max_left fc ft), evalSpec_mono defs ft hft (max fc ft) (Nat.le_max_right fc ft)]⟩

theorem ExprImp.index {defs : List Def} {env1 env2 : List (String × Val)} {a1 i1 a2 i2 : SExpr}
    (ha : ExprImp defs env1 env2 a1 a2) (hi : ExprImp defs env1 env2 i1 i2) :
    ExprImp defs env1 env2 (.index a1 i1) (.index a2 i2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h1 : evalSpec defs f env1 a1 with
      | none => simp [h1] at hf
      | some v1 =>
        rw [h1] at hf
        cases h2 : evalSpec defs f env1 i1 with
        | none => simp [h2] at hf
        | some v2 =>
          rw [h2] at hf
          obtain ⟨f1, hf1⟩ := ha.1 v1 ⟨f, h1⟩
          obtain ⟨f2, hf2⟩ := hi.1 v2 ⟨f, h2⟩
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs f1 hf1 (max f1 f2) (Nat.le_max_left f1 f2),
            evalSpec_mono defs f2 hf2 (max f1 f2) (Nat.le_max_right f1 f2)]
          exact hf

theorem ExprImp.call {defs : List Def} {env1 env2 : List (String × Val)} {fn : String} {args1 args2 : SExpr}
    (ha : ExprImp defs env1 env2 args1 args2) :
    ExprImp defs env1 env2 (.call fn args1) (.call fn args2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases hl : evalList (evalSpec defs f env1) args1 with
      | none => simp [hl] at hf
      | some vs =>
        simp only [hl] at hf
        obtain ⟨f2, hf2⟩ := ha.2 f vs hl
        refine ⟨max f f2 + 1, ?_⟩
        simp only [evalSpec, evalList_mono (fun _ _ hv => evalSpec_mono defs f2 hv (max f f2) (Nat.le_max_right f f2)) args2 hf2]
        by_cases hlen : (fn == "len") = true
        · simp only [hlen, ite_true] at hf ⊢; exact hf
        · simp only [hlen, ite_false] at hf ⊢
          by_cases hown : own.contains fn = true
          · simp only [hown, ite_true] at hf ⊢; exact hf
          · simp only [hown, ite_false] at hf ⊢
            cases hd : findDef defs fn with
            | none => simp [hd] at hf
            | some d =>
              simp only [hd] at hf ⊢
              by_cases hpl : (d.params.length == vs.length) = true
              · simp only [hpl, ite_true] at hf ⊢
                exact evalSpec_mono defs f hf (max f f2) (Nat.le_max_left f f2)
              · simp [hpl] at hf

theorem ExprImp.list {defs : List Def} {env1 env2 : List (String × Val)} {items1 items2 : SExpr}
    (hi : ExprImp defs env1 env2 items1 items2) :
    ExprImp defs env1 env2 (.list items1) (.list items2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases hl : evalList (evalSpec defs f env1) items1 with
      | none => simp [hl] at hf
      | some vs =>
        rw [hl] at hf
        obtain ⟨f2, hf2⟩ := hi.2 f vs hl
        exact ⟨f2 + 1, by simp only [evalSpec, hf2]; exact hf⟩

theorem ExprImp.cons {defs : List Def} {env1 env2 : List (String × Val)} {a1 r1 a2 r2 : SExpr}
    (ha : ExprImp defs env1 env2 a1 a2) (hr : ExprImp defs env1 env2 r1 r2) :
    ExprImp defs env1 env2 (.cons a1 r1) (.cons a2 r2) :=
  ⟨fun _ ⟨f, hf⟩ => by cases f <;> simp [evalSpec] at hf,
   fun f1 vs hl => by
     simp only [evalList] at hl
     cases h1 : evalSpec defs f1 env1 a1 with
     | none => simp [h1] at hl
     | some v =>
       rw [h1] at hl
       cases h2 : evalList (evalSpec defs f1 env1) r1 with
       | none => simp [h2] at hl
       | some ws =>
         rw [h2] at hl; injection hl with hl; subst hl
         obtain ⟨fa, hfa⟩ := ha.1 v ⟨f1, h1⟩
         obtain ⟨fr, hfr⟩ := hr.2 f1 ws h2
         refine ⟨max fa fr, ?_⟩
         simp only [evalList, evalSpec_mono defs fa hfa (max fa fr) (Nat.le_max_left fa fr),
           evalList_mono (fun _ _ hv => evalSpec_mono defs fr hv (max fa fr) (Nat.le_max_right fa fr)) r2 hfr]⟩

theorem ExprImp.letx {defs : List Def} {env1 env2 : List (String × Val)} {x : String} {r1 b1 r2 b2 : SExpr}
    (hr : ExprImp defs env1 env2 r1 r2)
    (hb : ∀ w, ExprImp defs ((x, w) :: env1) ((x, w) :: env2) b1 b2) :
    ExprImp defs env1 env2 (.letx x r1 b1) (.letx x r2 b2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h1 : evalSpec defs f env1 r1 with
      | none => simp [h1] at hf
      | some w =>
        rw [h1] at hf
        obtain ⟨fr, hfr⟩ := hr.1 w ⟨f, h1⟩
        obtain ⟨fb, hfb⟩ := (hb w).1 v ⟨f, hf⟩
        exact ⟨max fr fb + 1, by
          simp only [evalSpec, evalSpec_mono defs fr hfr (max fr fb) (Nat.le_max_left fr fb),
            evalSpec_mono defs fb hfb (max fr fb) (Nat.le_max_right fr fb)]⟩

theorem ExprImp.each {defs : List Def} {env1 env2 : List (String × Val)} {x : String} {body1 a1 b1 body2 a2 b2 : SExpr}
    (ha : ExprImp defs env1 env2 a1 a2) (hb : ExprImp defs env1 env2 b1 b2)
    (hbody : ∀ i : Int, ExprImp defs ((x, .int i) :: env1) ((x, .int i) :: env2) body1 body2) :
    ExprImp defs env1 env2 (.each body1 x a1 b1) (.each body2 x a2 b2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h1 : evalSpec defs f env1 a1 with
      | none => simp [h1] at hf
      | some v1 =>
        rw [h1] at hf
        cases h2 : evalSpec defs f env1 b1 with
        | none => simp [h2] at hf
        | some v2 =>
          rw [h2] at hf
          cases v1 with
          | bool _ | list _ | word _ | counter _ => simp at hf
          | int lo =>
            cases v2 with
            | bool _ | list _ | word _ | counter _ => simp at hf
            | int hi =>
              simp only at hf
              cases he : evalEach (fun i => evalSpec defs f ((x, .int i) :: env1) body1) (hi - lo).toNat lo with
              | none => simp [he] at hf
              | some vs =>
                simp only [he, Option.map_some, Option.some.injEq] at hf; subst hf
                obtain ⟨f1, hf1⟩ := ha.1 (.int lo) ⟨f, h1⟩
                obtain ⟨f2, hf2⟩ := hb.1 (.int hi) ⟨f, h2⟩
                obtain ⟨fe, hfe⟩ := evalEach_lift (hi - lo).toNat lo he (fun i w hw => (hbody i).1 w ⟨f, hw⟩)
                let F := max (max f1 f2) fe
                refine ⟨F + 1, ?_⟩
                simp only [evalSpec]
                rw [evalSpec_mono defs f1 hf1 F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
                    evalSpec_mono defs f2 hf2 F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))]
                simp only [evalEach_mono (fun _ _ hw => evalSpec_mono defs fe hw F (Nat.le_max_right _ _)) (hi - lo).toNat lo hfe]
                rfl

theorem ExprImp.slice {defs : List Def} {env1 env2 : List (String × Val)} {a1 lo1 hi1 a2 lo2 hi2 : SExpr}
    (ha : ExprImp defs env1 env2 a1 a2) (hlo : ExprImp defs env1 env2 lo1 lo2) (hhi : ExprImp defs env1 env2 hi1 hi2) :
    ExprImp defs env1 env2 (.slice a1 lo1 hi1) (.slice a2 lo2 hi2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h1 : evalSpec defs f env1 a1 with
      | none => simp [h1] at hf
      | some v1 =>
        rw [h1] at hf
        cases h2 : evalSpec defs f env1 lo1 with
        | none => simp [h2] at hf
        | some v2 =>
          rw [h2] at hf
          cases h3 : evalSpec defs f env1 hi1 with
          | none => simp [h3] at hf
          | some v3 =>
            rw [h3] at hf
            obtain ⟨f1, hf1⟩ := ha.1 v1 ⟨f, h1⟩
            obtain ⟨f2, hf2⟩ := hlo.1 v2 ⟨f, h2⟩
            obtain ⟨f3, hf3⟩ := hhi.1 v3 ⟨f, h3⟩
            let F := max (max f1 f2) f3
            refine ⟨F + 1, ?_⟩
            simp only [evalSpec,
              evalSpec_mono defs f1 hf1 F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
              evalSpec_mono defs f2 hf2 F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
              evalSpec_mono defs f3 hf3 F (Nat.le_max_right _ _)]
            exact hf

theorem ExprImp.withx {defs : List Def} {env1 env2 : List (String × Val)} {a1 p1 a2 p2 : SExpr}
    (ha : ExprImp defs env1 env2 a1 a2) (hp : ExprImp defs env1 env2 p1 p2) :
    ExprImp defs env1 env2 (.withx a1 p1) (.withx a2 p2) :=
  ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
    cases f with
    | zero => cases hf
    | succ f =>
      simp only [evalSpec] at hf
      cases h1 : evalSpec defs f env1 a1 with
      | none => simp [h1] at hf
      | some v1 =>
        rw [h1] at hf
        cases h2 : evalList (evalSpec defs f env1) p1 with
        | none => simp [h2] at hf
        | some ps =>
          rw [h2] at hf
          obtain ⟨f1, hf1⟩ := ha.1 v1 ⟨f, h1⟩
          obtain ⟨f2, hf2⟩ := hp.2 f ps h2
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs f1 hf1 (max f1 f2) (Nat.le_max_left f1 f2),
            evalList_mono (fun _ _ hv => evalSpec_mono defs f2 hv (max f1 f2) (Nat.le_max_right f1 f2)) p2 hf2]
          exact hf

/-! ## Agreement on `envIn` and `traceClean` -/

theorem regOfIn_eq_head {x y : String} {k : Kind} {args : List (String × Kind)} {r : Nat} {regs : List Nat}
    (hnd : (r :: regs).Nodup) (h : regOfIn y ((x, k) :: args) (r :: regs) = some r) : y = x := by
  simp only [regOfIn] at h
  cases hxy : (x == y) with
  | true => exact (beq_iff_eq.mp hxy).symm
  | false =>
    simp only [hxy, Bool.false_eq_true, ite_false] at h
    have hmem : r ∈ regs := regOfIn_mem y args regs r h
    exact absurd hmem (List.nodup_cons.mp hnd).1

theorem regOfIn_tail_ne {y : String} {x : String} {k : Kind} {args : List (String × Kind)} {r r' : Nat} {regs : List Nat}
    (hnd : (r :: regs).Nodup) (hne : r' ≠ r) (h : regOfIn y ((x, k) :: args) (r :: regs) = some r') :
    regOfIn y args regs = some r' := by
  simp only [regOfIn] at h
  cases hxy : (x == y) with
  | true => simp only [hxy, ite_true, Option.some.injEq] at h; exact absurd h.symm hne
  | false => simp only [hxy, Bool.false_eq_true, ite_false] at h; exact h

theorem inout_base_clean (c : Contract) {x : String} {r n : Nat} (hm : (x, r, n) ∈ c.inouts) :
    r ∈ c.cleanAtEntry := List.mem_cons_of_mem _ (by
  suffices ∀ args regs, (x, r, n) ∈ inoutsIn args regs → r ∈ cleanIn c args regs from this c.args c.argRegs hm
  intro args; induction args with
  | nil => intro regs h; simp [inoutsIn] at h
  | cons ak more ih =>
    intro regs h; cases regs with | nil => simp [inoutsIn] at h | cons r0 rs =>
    obtain ⟨nm, kd⟩ := ak; cases kd with
    | inout cnt =>
      simp only [inoutsIn] at h; rcases List.mem_cons.mp h with he | ht
      · injection he with _ he2; injection he2 with er _; subst er; exact List.mem_append_left _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (ih rs ht)
    | number | bytes _ | bytesConst _ | out _ | fixed _ =>
      simp only [inoutsIn] at h; exact List.mem_append_right _ (ih rs h))

theorem envIn_lookup_agree {c : Contract} {defs : List Def} {a b : State} (ta : c.traceAgree defs a b) :
    ∀ (args : List (String × Kind)) (regs : List Nat) (x : String),
    regs.Nodup →
    (∀ r ∈ cleanIn c args regs, r ∈ c.cleanAtEntry) →
    (∀ r l, (r, l) ∈ regionsIn c args regs → (r, l) ∈ c.regions) →
    (∀ nm r n, (nm, r, n) ∈ inoutsIn args regs → (nm, r, n) ∈ c.inouts) →
    (∀ y r, r ∈ regs → c.regOf y = some r → regOfIn y args regs = some r) →
    envArgIn c x args regs = true → x ∉ c.hidden →
    (envIn c a args regs).lookup x = (envIn c b args regs).lookup x
  | [], _, _, _, _, _, _, _, he, _ => by simp [envArgIn] at he
  | _ :: _, [], _, _, _, _, _, _, he, _ => by simp [envArgIn] at he
  | (n, k) :: args, r :: regs, x, hnd, hcl, hreg, hio, hro, he, hnh => by
    have hnd' : regs.Nodup := (List.nodup_cons.mp hnd).2
    have hnr : r ∉ regs := (List.nodup_cons.mp hnd).1
    have hcl' : ∀ r' ∈ cleanIn c args regs, r' ∈ c.cleanAtEntry := fun r' hm =>
      hcl r' (by simp only [cleanIn, List.mem_append]; exact Or.inr hm)
    have hreg' : ∀ r' l', (r', l') ∈ regionsIn c args regs → (r', l') ∈ c.regions := fun r' l' hm =>
      hreg r' l' (regionsIn_tail c (n, k) r hm)
    have hio' : ∀ nm r' n', (nm, r', n') ∈ inoutsIn args regs → (nm, r', n') ∈ c.inouts := fun nm r' n' hm =>
      hio nm r' n' (inoutsIn_tail (n, k) r hm)
    have hro' : ∀ y r', r' ∈ regs → c.regOf y = some r' → regOfIn y args regs = some r' := fun y r' hm hr =>
      regOfIn_tail_ne hnd (fun e => hnr (e ▸ hm)) (hro y r' (List.mem_cons_of_mem _ hm) hr)
    cases k with
    | number =>
      simp only [envIn, List.lookup_cons]
      cases hxn : (x == n) with
      | true =>
        have e : x = n := beq_iff_eq.mp hxn
        subst e
        have hr : r ∈ c.cleanAtEntry := hcl r (by simp [cleanIn, hnh])
        simp only
        rw [ta.2.2.2.2.1 r hr]
      | false =>
        simp only [envArgIn, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at he
        exact envIn_lookup_agree ta args regs x hnd' hcl' hreg' hio' hro' he hnh
    | bytes len =>
      cases hl : c.regOf len with
      | none =>
        simp only [envIn, hl]
        simp only [envArgIn, hl] at he
        cases hxn : (n == x) with
        | true => simp [hxn] at he
        | false => simp only [hxn, Bool.false_eq_true, ite_false] at he; exact envIn_lookup_agree ta args regs x hnd' hcl' hreg' hio' hro' he hnh
      | some l =>
        simp only [envIn, hl, List.lookup_cons]
        cases hxn : (x == n) with
        | true =>
          have e : x = n := beq_iff_eq.mp hxn
          subst e
          have hrl : (r, .reg l) ∈ c.regions := hreg r (.reg l) (by simp [regionsIn, hl])
          have hnhr : c.hiddenAt r = false := by
            unfold Contract.hiddenAt
            rw [List.any_eq_false]
            intro y hy
            cases hry : c.regOf y with
            | none => simp [hry]
            | some r' =>
              simp only [hry, beq_iff_eq]
              intro er
              injection er with er
              subst r'
              have h1 := hro y r (List.mem_cons_self ..) hry
              have h2 := regOfIn_eq_head hnd h1
              rw [h2] at hy
              exact hnh hy
          obtain ⟨hlen, hbytes⟩ := ta.2.2.2.2.2.1 r (.reg l) hrl hnhr
          simp only [RegionLen.val] at hlen hbytes
          simp only [hxn]
          congr 2
          rw [hlen]
          apply List.map_congr_left
          intro k hk
          have hk' : k < a.reg l := by rw [hlen]; exact List.mem_range.mp hk
          rw [hbytes k hk']
        | false =>
          simp only [envArgIn, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at he
          exact envIn_lookup_agree ta args regs x hnd' hcl' hreg' hio' hro' he hnh
    | bytesConst cnt =>
      simp only [envIn, List.lookup_cons]
      cases hxn : (x == n) with
      | true =>
        have e : x = n := beq_iff_eq.mp hxn
        subst e
        have hrl : (r, .const cnt) ∈ c.regions := hreg r (.const cnt) (by simp [regionsIn])
        have hnhr : c.hiddenAt r = false := by
          unfold Contract.hiddenAt
          rw [List.any_eq_false]
          intro y hy
          cases hry : c.regOf y with
          | none => simp [hry]
          | some r' =>
            simp only [hry, beq_iff_eq]
            intro er
            injection er with er
            subst r'
            have h1 := hro y r (List.mem_cons_self ..) hry
            have h2 := regOfIn_eq_head hnd h1
            rw [h2] at hy
            exact hnh hy
        obtain ⟨_, hbytes⟩ := ta.2.2.2.2.2.1 r (.const cnt) hrl hnhr
        simp only [RegionLen.val] at hbytes
        simp only [hxn]
        congr 2
        apply List.map_congr_left
        intro k hk
        rw [hbytes k (List.mem_range.mp hk)]
      | false =>
        simp only [envArgIn, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at he
        exact envIn_lookup_agree ta args regs x hnd' hcl' hreg' hio' hro' he hnh
    | inout cnt =>
      simp only [envIn, List.lookup_cons]
      cases hxn : (x == n) with
      | true =>
        have e : x = n := beq_iff_eq.mp hxn
        subst e
        have hmem : (x, r, cnt) ∈ c.inouts := hio x r cnt (by simp [inoutsIn])
        have hbytes := ta.2.2.2.2.2.2.2.1 x r cnt hmem hnh
        simp only [hxn]
        congr 2
        apply List.map_congr_left
        intro k hk
        rw [hbytes k (List.mem_range.mp hk)]
      | false =>
        simp only [envArgIn, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at he
        exact envIn_lookup_agree ta args regs x hnd' hcl' hreg' hio' hro' he hnh
    | out _ | fixed _ =>
      simp only [envIn]
      simp only [envArgIn] at he
      exact envIn_lookup_agree ta args regs x hnd' hcl' hreg' hio' hro' he hnh

theorem env_lookup_agree {c : Contract} {defs : List Def} {a b : State} (ta : c.traceAgree defs a b)
    {x : String} (he : c.envArg x = true) (hnh : x ∉ c.hidden) :
    (c.env a).lookup x = (c.env b).lookup x :=
  envIn_lookup_agree ta c.args c.argRegs x (argRegs_nodup c)
    (fun _ hr => List.mem_cons_of_mem _ hr) (fun _ _ hr => hr) (fun _ _ _ hr => hr) (fun _ _ _ h => h) he hnh

theorem traceAgree_symm {c : Contract} {defs : List Def} {a b : State} (ta : c.traceAgree defs a b) :
    c.traceAgree defs b a := by
  obtain ⟨hrip, htr, hrsp, hback, hclean, hreg, hfix, hinout, hexpr⟩ := ta
  refine ⟨hrip.symm, htr.symm, hrsp.symm, hback.symm, fun r hr => (hclean r hr).symm,
    fun r l hm hnh => ?_, fun x r n hm hnh k hk => (hfix x r n hm hnh k hk).symm,
    fun x r n hm hnh k hk => (hinout x r n hm hnh k hk).symm,
    fun e he v => (hexpr e he v).symm⟩
  obtain ⟨hl, hb⟩ := hreg r l hm hnh
  exact ⟨hl.symm, fun k hk => (hb k (hl ▸ hk)).symm⟩

theorem traceClean_imp {c : Contract} {defs : List Def} {a b : State} (ta : c.traceAgree defs a b) :
    ∀ (e : SExpr) (ext : List (String × Val)),
    traceCleanWith c (ext.map Prod.fst) e = true →
    ExprImp defs (ext ++ c.env a) (ext ++ c.env b) e e := by
  intro e
  induction e with
  | num n =>
    intro ext _
    exact ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
      cases f with | zero => cases hf | succ f => exact ⟨1, by simpa [evalSpec] using hf⟩
  | nil =>
    intro ext _
    exact ⟨fun _ ⟨f, hf⟩ => by cases f <;> simp [evalSpec] at hf,
      fun _ _ hl => by simp only [evalList, Option.some.injEq] at hl; subst hl; exact ⟨0, rfl⟩⟩
  | cons a1 r1 iha ihr =>
    intro ext htc
    unfold traceCleanWith at htc
    simp only [isExpr, Bool.false_and, Bool.false_eq_true, if_false, Bool.and_eq_true] at htc
    exact ExprImp.cons (iha ext htc.1) (ihr ext htc.2)
  | name x =>
    intro ext htc
    unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at htc
      exact ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
        cases f with
        | zero => cases hf
        | succ f =>
          simp only [evalSpec] at hf
          rcases htc with hbd | ⟨he, hnh⟩
          · rw [lookup_append_mem hbd] at hf
            exact ⟨1, by simp only [evalSpec, lookup_append_mem hbd]; exact hf⟩
          · cases hbd : (ext.map Prod.fst).contains x with
            | true =>
              rw [lookup_append_mem hbd] at hf
              exact ⟨1, by simp only [evalSpec, lookup_append_mem hbd]; exact hf⟩
            | false =>
              rw [lookup_append_not_mem hbd] at hf
              have hnot : x ∉ c.hidden := fun hm => by
                have := List.contains_iff_mem.mpr hm
                simp_all
              rw [env_lookup_agree ta he hnot] at hf
              exact ⟨1, by simp only [evalSpec, lookup_append_not_mem hbd]; exact hf⟩
  | bin op a1 b1 iha ihb =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.bin (iha ext htc.1) (ihb ext htc.2)
  | ifx cond a1 b1 ihc iha ihb =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.ifx (ihc ext htc.1.1) (iha ext htc.1.2) (ihb ext htc.2)
  | index a1 i1 iha ihi =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.index (iha ext htc.1) (ihi ext htc.2)
  | call fn args iha =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next => exact ExprImp.call (iha ext htc)
  | list items ihi =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next => exact ExprImp.list (ihi ext htc)
  | letx x r1 b1 ihr ihb =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.letx (ihr ext htc.1) (fun w => ihb ((x, w) :: ext) htc.2)
  | each body x a1 b1 ihb iha ihhi =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.each (iha ext htc.1.1) (ihhi ext htc.1.2) (fun i => ihb ((x, .int i) :: ext) htc.2)
  | slice a1 lo1 hi1 iha ihlo ihhi =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.slice (iha ext htc.1.1) (ihlo ext htc.1.2) (ihhi ext htc.2)
  | withx a1 p1 iha ihp =>
    intro ext htc; unfold traceCleanWith at htc
    split at htc
    next htop =>
      simp only [isExpr, Bool.true_and, Bool.and_eq_true, List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true, beq_iff_eq] at htop
      obtain ⟨rfl, e', he', heq⟩ := htop; subst heq
      exact ExprImp.of_val rfl fun v hv => (ta.2.2.2.2.2.2.2.2 _ he' v).mp hv
    next =>
      simp only [Bool.and_eq_true] at htc
      exact ExprImp.withx (iha ext htc.1) (ihp ext htc.2)

/-- Any expression allowed by `Contract.traceClean` takes the exact same `Value` in any two entry
states satisfying `Contract.traceAgree`. -/
theorem traceClean_same {c : Contract} {defs : List Def} {a b : State} (ta : c.traceAgree defs a b)
    {e : SExpr} (htc : c.traceClean e = true) (v : Val) :
    Value defs (c.env a) e v ↔ Value defs (c.env b) e v :=
  ⟨(traceClean_imp ta e [] htc).1 v, (traceClean_imp (traceAgree_symm ta) e [] htc).1 v⟩

/-! ## What a called function is given (`callExprClean_same` and `callQuiet_same`) -/

theorem region_base_clean (c : Contract) {r : Nat} {l : RegionLen} (hm : (r, l) ∈ c.regions) : r ∈ c.cleanAtEntry :=
  List.mem_cons_of_mem _ (by
    suffices ∀ args regs, (r, l) ∈ regionsIn c args regs → r ∈ cleanIn c args regs from this c.args c.argRegs hm
    intro args
    induction args with
    | nil => intro regs h; simp [regionsIn] at h
    | cons ak more ih =>
      intro regs h
      cases regs with
      | nil => simp [regionsIn] at h
      | cons r0 rs =>
        obtain ⟨nm, kd⟩ := ak
        cases kd with
        | bytes ln =>
          simp only [regionsIn] at h
          cases hrl : c.regOf ln with
          | none => rw [hrl] at h; exact List.mem_append_right _ (ih rs h)
          | some l0 =>
            rw [hrl] at h
            rcases List.mem_cons.mp h with he | ht
            · injection he with er _; subst er; exact List.mem_append_left _ (List.mem_cons_self ..)
            · exact List.mem_append_right _ (ih rs ht)
        | bytesConst cnt =>
          simp only [regionsIn] at h
          rcases List.mem_cons.mp h with he | ht
          · injection he with er _; subst er; exact List.mem_append_left _ (List.mem_cons_self ..)
          · exact List.mem_append_right _ (ih rs ht)
        | number | out _ | fixed _ | inout _ =>
          simp only [regionsIn] at h
          exact List.mem_append_right _ (ih rs h))

/-- The base of an array of a fixed count given only to read is not marked at entry. -/
theorem fixed_base_clean (c : Contract) {x : String} {r n : Nat} (hm : (x, r, n) ∈ c.fixeds) : r ∈ c.cleanAtEntry :=
  List.mem_cons_of_mem _ (by
    suffices ∀ args regs, (x, r, n) ∈ fixedsIn args regs → r ∈ cleanIn c args regs from this c.args c.argRegs hm
    intro args
    induction args with
    | nil => intro regs h; simp [fixedsIn] at h
    | cons ak more ih =>
      intro regs h
      cases regs with
      | nil => simp [fixedsIn] at h
      | cons r0 rs =>
        obtain ⟨nm, kd⟩ := ak
        cases kd with
        | fixed cnt =>
          simp only [fixedsIn] at h
          rcases List.mem_cons.mp h with he | ht
          · injection he with _ he2; injection he2 with er _; subst er
            exact List.mem_append_left _ (List.mem_cons_self ..)
          · exact List.mem_append_right _ (ih rs ht)
        | number | bytes _ | bytesConst _ | out _ | inout _ =>
          simp only [fixedsIn] at h
          exact List.mem_append_right _ (ih rs h))

/-- Two runs that are alike where a function starts agree on all that its contract lets the trace depend on, where that has no mark. -/
theorem Contract.quietAt.agree {c : Contract} {defs : List Def} {a b : State} (Q : c.quietAt a) (A : Alike a b)
    (lens : ∀ r l, (r, l) ∈ c.regions → c.hiddenAt r = false → l.val a = l.val b)
    (exprs : ∀ e ∈ c.traceExprs, ∀ v, Value defs (c.env a) e v ↔ Value defs (c.env b) e v) : c.traceAgree defs a b := by
  have base : ∀ r ∈ c.cleanAtEntry, a.reg r = b.reg r := fun r hr => A.reg r (Q.1 r hr)
  have rsp := base RSP (List.mem_cons_self ..)
  refine ⟨A.rip, A.trace, rsp, ?_, base, fun r l hm hnh => ⟨lens r l hm hnh, fun k hk => ?_⟩, fun x r n hm hnh k hk => ?_, fun x r n hm hnh k hk => ?_, exprs⟩
  · have q := Q.2.1
    unfold Contract.backQuiet at q
    unfold Contract.backTo
    cases ha : c.arm64 with
    | true => simp only [ha, ite_true] at q ⊢; exact A.reg LINK q
    | false =>
      simp only [ha, Bool.false_eq_true, ite_false] at q ⊢
      rw [← rsp]
      apply load_same
      intro x h1 h2
      have := q (x - a.reg RSP) (by omega)
      rw [Nat.add_sub_cancel' h1] at this
      exact A.mem x this
  · rw [← base r (region_base_clean c hm)]; exact A.mem _ (Q.2.2.1 r l hm hnh k hk)
  · rw [← base r (fixed_base_clean c hm)]; exact A.mem _ (Q.2.2.2.1 x r n hm hnh k hk)
  · rw [← base r (inout_base_clean c hm)]; exact A.mem _ (Q.2.2.2.2 x r n hm hnh k hk)

/-- An argument of the called function that is said to be quiet has one value in both runs. -/
theorem callArgClean_same {ctx : Ctx} {p : Program} {s0 st ea eb : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    (B : Begins ctx s0 st c ea) (A : Alike ea eb) (E : Setting ctx p s0) (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) :
    ∀ (args : List (String × Kind)) (regs : List Nat) (x : String), (∀ r ∈ regs, r ∈ c.argRegs) →
    callArgClean.go ctx s c x args regs = true → (envIn c ea args regs).lookup x = (envIn c eb args regs).lookup x
  | [], _, _, _, h => by simp [callArgClean.go] at h
  | _ :: _, [], _, _, h => by simp [callArgClean.go] at h
  | (n, k) :: args, r :: regs, x, hregs, h => by
    have hr : r ∈ c.argRegs := hregs r (List.mem_cons_self ..)
    have more := callArgClean_same B A E M Mm H wf args regs x fun r' hm => hregs r' (List.mem_cons_of_mem _ hm)
    have quiet : ∀ r, s.q.regq.contains r = true → ea.reg r = eb.reg r := fun r h => A.reg r (B.regq r (M.reg r (List.contains_iff_mem.mp h)))
    have bytes : ∀ m, s.q.regq.contains r = true → (∀ k, k < m → st.marks.mem (st.reg r + k) = false) →
        (List.range m).map (fun k => (ea.mem (ea.reg r + k)).val) = (List.range m).map fun k => (eb.mem (eb.reg r + k)).val := fun m hq h => by
      refine List.map_congr_left fun k hk => ?_
      rw [← quiet r hq, (B.arg r hr).2, A.mem _ (B.memq _ (h k (List.mem_range.mp hk)))]
    cases k with
    | number =>
      simp only [envIn, List.lookup_cons]
      simp only [callArgClean.go, str_beq_comm n x] at h
      cases hxn : x == n with
      | true => simp only [hxn, ite_true] at h; simp only [quiet r h]
      | false => simp only [hxn, Bool.false_eq_true, ite_false] at h; exact more h
    | bytes len =>
      simp only [callArgClean.go, str_beq_comm n x] at h
      cases hl : c.regOf len with
      | none =>
        simp only [envIn, hl]
        cases hxn : x == n with
        | true => simp [hxn, hl] at h
        | false => simp only [hxn, Bool.false_eq_true, ite_false] at h; exact more h
      | some l =>
        simp only [envIn, hl, List.lookup_cons]
        cases hxn : x == n with
        | true =>
          simp only [hxn, ite_true, hl] at h
          have la := regOfIn_mem len c.args c.argRegs l hl
          obtain ⟨q1, q2, q3⟩ := runClean_sound E M Mm H wf h (B.arg r hr).1 fun lr e => by injection e with e; subst e; exact (B.arg _ la).1
          have same := bytes (ea.reg l) q1 fun k hk => q3 k (by rw [(B.arg l la).2] at hk; exact hk)
          simp only [← quiet l (q2 l rfl), same]
        | false => simp only [hxn, Bool.false_eq_true, ite_false] at h; exact more h
    | bytesConst cnt =>
      simp only [envIn, List.lookup_cons]
      simp only [callArgClean.go, str_beq_comm n x] at h
      cases hxn : x == n with
      | true =>
        simp only [hxn, ite_true] at h
        obtain ⟨q1, _, q3⟩ := runClean_sound E M Mm H wf h (B.arg r hr).1 fun lr e => nomatch e
        have same := bytes cnt q1 q3
        simp only [same]
      | false => simp only [hxn, Bool.false_eq_true, ite_false] at h; exact more h
    | inout cnt =>
      simp only [envIn, List.lookup_cons]
      simp only [callArgClean.go, str_beq_comm n x] at h
      cases hxn : x == n with
      | true =>
        simp only [hxn, ite_true, Bool.and_eq_true] at h
        obtain ⟨q1, h⟩ := h
        cases hm : callerMutAt ctx s r cnt with
        | none => rw [hm] at h; cases h
        | some mc =>
          obtain ⟨a, o, v, q⟩ := mc
          rw [hm] at h; dsimp only at h; subst h
          have same := bytes cnt q1 (callerMutAt_marks E Mm H wf (B.arg r hr).1 hm)
          simp only [same]
      | false => simp only [hxn, Bool.false_eq_true, ite_false] at h; exact more h
    | out _ | fixed _ =>
      simp only [envIn]
      simp only [callArgClean.go] at h
      exact more h

/-- An expression of which every name is quiet has one value in both runs. -/
theorem callAllClean_same {ctx : Ctx} {s : Sym} {c : Contract} {ea eb : State}
    (same : ∀ x, callArgClean ctx s c x = true → (c.env ea).lookup x = (c.env eb).lookup x) :
    ∀ (e : SExpr) (ext : List (String × Val)),
    callAllClean ctx s c (ext.map Prod.fst) e = true →
    ExprImp ctx.defs (ext ++ c.env ea) (ext ++ c.env eb) e e := by
  intro e
  induction e with
  | num _ =>
    intro ext _
    exact ExprImp.of_val rfl fun v ⟨f, hf⟩ => by cases f with | zero => cases hf | succ f => exact ⟨1, by simpa [evalSpec] using hf⟩
  | nil =>
    intro ext _
    exact ⟨fun _ ⟨f, hf⟩ => by cases f <;> simp [evalSpec] at hf,
      fun _ _ hl => by simp only [evalList, Option.some.injEq] at hl; subst hl; exact ⟨0, rfl⟩⟩
  | cons a1 r1 iha ihr =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.cons (iha ext h.1) (ihr ext h.2)
  | name x =>
    intro ext h
    simp only [callAllClean, Bool.or_eq_true] at h
    exact ExprImp.of_val rfl fun v ⟨f, hf⟩ => by
      cases f with
      | zero => cases hf
      | succ f =>
        simp only [evalSpec] at hf
        rcases h with hbd | hcl
        · rw [lookup_append_mem hbd] at hf
          exact ⟨1, by simp only [evalSpec, lookup_append_mem hbd]; exact hf⟩
        · cases hbd : (ext.map Prod.fst).contains x with
          | true =>
            rw [lookup_append_mem hbd] at hf
            exact ⟨1, by simp only [evalSpec, lookup_append_mem hbd]; exact hf⟩
          | false =>
            rw [lookup_append_not_mem hbd] at hf
            rw [same x hcl] at hf
            exact ⟨1, by simp only [evalSpec, lookup_append_not_mem hbd]; exact hf⟩
  | bin op a1 b1 iha ihb =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.bin (iha ext h.1) (ihb ext h.2)
  | ifx cond a1 b1 ihc iha ihb =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.ifx (ihc ext h.1.1) (iha ext h.1.2) (ihb ext h.2)
  | index a1 i1 iha ihi =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.index (iha ext h.1) (ihi ext h.2)
  | call fn args iha =>
    intro ext h; simp only [callAllClean] at h
    exact ExprImp.call (iha ext h)
  | list items ihi =>
    intro ext h; simp only [callAllClean] at h
    exact ExprImp.list (ihi ext h)
  | letx x r1 b1 ihr ihb =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.letx (ihr ext h.1) (fun w => ihb ((x, w) :: ext) h.2)
  | each body x a1 b1 ihb iha ihhi =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.each (iha ext h.1.1) (ihhi ext h.1.2) (fun i => ihb ((x, .int i) :: ext) h.2)
  | slice a1 lo1 hi1 iha ihlo ihhi =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.slice (iha ext h.1.1) (ihlo ext h.1.2) (ihhi ext h.2)
  | withx a1 p1 iha ihp =>
    intro ext h; simp only [callAllClean, Bool.and_eq_true] at h
    exact ExprImp.withx (iha ext h.1) (ihp ext h.2)

/-- Helper: `callerNumName.go` returns a name not in `seen` whose lookup in `envIn` is `.int (s0.reg r0)`. -/
theorem callerNumName_spec {c : Contract} {s0 : State} {r0 : Nat} :
    ∀ (seen : List String) (args : List (String × Kind)) (regs : List Nat) (y : String),
    callerNumName.go r0 seen args regs = some y →
    seen.contains y = false ∧ (envIn c s0 args regs).lookup y = some (.int (s0.reg r0))
  | _, [], _, _, h => by simp [callerNumName.go] at h
  | _, _ :: _, [], _, h => by simp [callerNumName.go] at h
  | seen, (x, k) :: args, r :: regs, y, h => by
    cases k with
    | number =>
      simp only [callerNumName.go] at h
      split at h
      next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        injection h with h; subst h
        exact ⟨hc.2, by simp [envIn, hc.1]⟩
      next hc =>
        obtain ⟨hs, hl⟩ := callerNumName_spec (x :: seen) args regs y h
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
        exact ⟨hs.2, by simp only [envIn, List.lookup_cons, beq_false_of_ne hs.1]; exact hl⟩
    | bytes len =>
      simp only [callerNumName.go] at h
      obtain ⟨hs, hl⟩ := callerNumName_spec (x :: seen) args regs y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      refine ⟨hs.2, ?_⟩
      simp only [envIn]
      cases c.regOf len with
      | none => exact hl
      | some _ => simp only [List.lookup_cons, beq_false_of_ne hs.1]; exact hl
    | bytesConst _ =>
      simp only [callerNumName.go] at h
      obtain ⟨hs, hl⟩ := callerNumName_spec (x :: seen) args regs y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      exact ⟨hs.2, by simp only [envIn, List.lookup_cons, beq_false_of_ne hs.1]; exact hl⟩
    | inout _ =>
      simp only [callerNumName.go] at h
      obtain ⟨hs, hl⟩ := callerNumName_spec (x :: seen) args regs y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      exact ⟨hs.2, by simp only [envIn, List.lookup_cons, beq_false_of_ne hs.1]; exact hl⟩
    | out _ | fixed _ =>
      simp only [callerNumName.go] at h
      obtain ⟨hs, hl⟩ := callerNumName_spec (x :: seen) args regs y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      exact ⟨hs.2, by simp only [envIn]; exact hl⟩

/-- Helper: `callerRegionName.go` returns a name not in `seen` whose lookup in `envIn` matches `regionsIn[j - k]?`. -/
theorem callerRegionName_spec {c : Contract} {s0 : State} {j : Nat} :
    ∀ (seen : List String) (args : List (String × Kind)) (regs : List Nat) (k : Nat) (y : String),
    callerRegionName.go c j seen args regs k = some y →
    seen.contains y = false ∧
    ∃ b0 l0, (regionsIn c args regs)[j - k]? = some (b0, l0) ∧ k ≤ j ∧
      (envIn c s0 args regs).lookup y = some (.bytes ((List.range (l0.val s0)).map fun t => (s0.mem (s0.reg b0 + t)).val))
  | _, [], _, _, _, h => by simp [callerRegionName.go] at h
  | _, _ :: _, [], _, _, h => by simp [callerRegionName.go] at h
  | seen, (x, kind) :: args, r :: regs, k, y, h => by
    cases kind with
    | bytes len =>
      simp only [callerRegionName.go] at h
      cases hrl : c.regOf len with
      | none =>
        rw [hrl] at h
        obtain ⟨hs, b0, l0, hget, hle, hl⟩ := callerRegionName_spec (x :: seen) args regs k y h
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
        exact ⟨hs.2, b0, l0, by simpa [regionsIn, hrl] using hget, hle, by simpa [envIn, hrl] using hl⟩
      | some l =>
        simp only [hrl] at h
        split at h
        next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          injection h with h; subst h
          have hjk : j - k = 0 := by omega
          refine ⟨hc.2, r, .reg l, ?_, by omega, by simp [envIn, hrl, RegionLen.val]⟩
          simp [regionsIn, hrl, hjk]
        next hc =>
          obtain ⟨hs, b0, l0, hget, hle, hl⟩ := callerRegionName_spec (x :: seen) args regs (k + 1) y h
          simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
          refine ⟨hs.2, b0, l0, ?_, by omega, ?_⟩
          · have hsub : j - k = (j - (k + 1)) + 1 := by omega
            simp only [regionsIn, hrl, hsub, List.getElem?_cons_succ]
            exact hget
          · simp only [envIn, hrl, List.lookup_cons, beq_false_of_ne hs.1]
            exact hl
    | bytesConst cnt =>
      simp only [callerRegionName.go] at h
      split at h
      next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        injection h with h; subst h
        have hjk : j - k = 0 := by omega
        refine ⟨hc.2, r, .const cnt, ?_, by omega, by simp [envIn, RegionLen.val]⟩
        simp [regionsIn, hjk]
      next hc =>
        obtain ⟨hs, b0, l0, hget, hle, hl⟩ := callerRegionName_spec (x :: seen) args regs (k + 1) y h
        simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
        refine ⟨hs.2, b0, l0, ?_, by omega, ?_⟩
        · have hsub : j - k = (j - (k + 1)) + 1 := by omega
          simp only [regionsIn, hsub, List.getElem?_cons_succ]
          exact hget
        · simp only [envIn, List.lookup_cons, beq_false_of_ne hs.1]
          exact hl
    | number =>
      simp only [callerRegionName.go] at h
      obtain ⟨hs, b0, l0, hget, hle, hl⟩ := callerRegionName_spec (x :: seen) args regs k y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      exact ⟨hs.2, b0, l0, by simpa [regionsIn] using hget, hle,
        by simp only [envIn, List.lookup_cons, beq_false_of_ne hs.1]; exact hl⟩
    | inout _ =>
      simp only [callerRegionName.go] at h
      obtain ⟨hs, b0, l0, hget, hle, hl⟩ := callerRegionName_spec (x :: seen) args regs k y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      exact ⟨hs.2, b0, l0, by simpa [regionsIn] using hget, hle,
        by simp only [envIn, List.lookup_cons, beq_false_of_ne hs.1]; exact hl⟩
    | out _ | fixed _ =>
      simp only [callerRegionName.go] at h
      obtain ⟨hs, b0, l0, hget, hle, hl⟩ := callerRegionName_spec (x :: seen) args regs k y h
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hs
      exact ⟨hs.2, b0, l0, by simpa [regionsIn] using hget, hle, by simpa [envIn] using hl⟩

theorem findSome?_range_some {n : Nat} {α : Type} {f : Nat → Option α} {v : α}
    (h : (List.range n).findSome? f = some v) : ∃ r0, r0 < n ∧ f r0 = some v := by
  obtain ⟨r0, hr, hf⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨r0, List.mem_range.mp hr, hf⟩

theorem callArgExpr_spec {ctx : Ctx} {s0 st e : State} {ρ : Nat → Int} {s : Sym} {c : Contract} (B : Begins ctx s0 st c e) (H : Holds ctx s0 ρ s st) :
    ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (e' : SExpr),
    (∀ r ∈ regs, r ∈ c.argRegs) →
    callArgExpr.go ctx s c x args regs = some e' →
    ∃ v, (envIn c e args regs).lookup x = some v ∧
      ((∃ k, e' = .num k ∧ 0 ≤ k ∧ v = .int k) ∨
       (∃ y, e' = .name y ∧ (ctx.contract.env s0).lookup y = some v))
  | [], _, _, _, _, h => by simp [callArgExpr.go] at h
  | _ :: _, [], _, _, _, h => by simp [callArgExpr.go] at h
  | (n, k) :: args, r :: regs, x, e', hregs, h => by
    have hr_in : r ∈ c.argRegs := hregs r (List.mem_cons_self ..)
    have hregs' : ∀ r' ∈ regs, r' ∈ c.argRegs := fun r' hm => hregs r' (List.mem_cons_of_mem _ hm)
    obtain ⟨r16, rk⟩ := B.arg r hr_in
    cases k with
    | number =>
      simp only [envIn, List.lookup_cons]
      cases hxn : (x == n) with
      | true =>
        simp only [callArgExpr.go, str_beq_comm n x, hxn, ite_true] at h
        cases hc : Lin.isConst (s.reg r) with
        | some k =>
          simp only [hc] at h
          split at h
          next hk =>
            injection h with h; subst h
            have ev := ev_isConst (ρ := ρ) hc
            have vr := H.reg r r16
            have hval : (e.reg r : Int) = k := by rw [rk]; omega
            exact ⟨.int (e.reg r), by simp [hxn], Or.inl ⟨k, rfl, hk, by rw [hval]⟩⟩
          next => cases h
        | none =>
          simp only [hc] at h
          obtain ⟨r0, hr0, hf⟩ := findSome?_range_some h
          split at hf
          next heq =>
            have heq : s.reg r = Lin.var r0 := beq_iff_eq.mp heq
            cases hn : callerNumName ctx.contract r0 with
            | none => simp [hn] at hf
            | some y =>
              simp only [hn, Option.map_some, Option.some.injEq] at hf
              subst hf
              obtain ⟨_, hl⟩ := callerNumName_spec [] ctx.contract.args ctx.contract.argRegs y hn
              have vr : e.reg r = s0.reg r0 := by
                rw [rk]
                have h1 := H.reg r r16
                rw [heq, ev_var, H.entry r0 hr0] at h1
                omega
              exact ⟨.int (e.reg r), by simp [hxn], Or.inr ⟨y, rfl, by rw [vr]; exact hl⟩⟩
          next => cases hf
      | false =>
        simp only [callArgExpr.go, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at h
        exact callArgExpr_spec B H args regs x e' hregs' h
    | bytes len =>
      cases hrl : c.regOf len with
      | none =>
        simp only [envIn, hrl]
        simp only [callArgExpr.go] at h
        cases hnx : (n == x) with
        | true => simp [hnx, hrl] at h
        | false => simp only [hnx, Bool.false_eq_true, ite_false] at h; exact callArgExpr_spec B H args regs x e' hregs' h
      | some l =>
        simp only [envIn, hrl, List.lookup_cons]
        cases hxn : (x == n) with
        | true =>
          simp only [callArgExpr.go, str_beq_comm n x, hxn, ite_true, hrl] at h
          cases hf : findRun s r (s.reg l) ctx.contract.regions 0 with
          | none => simp [hf] at h
          | some j =>
            rw [hf] at h
            obtain ⟨b0, l0, _, hget, er, el⟩ := findRun_spec hf
            cases hn : callerRegionName ctx.contract j with
            | none => simp [hn] at h
            | some y =>
              simp only [hn, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨_, b0', l0', hget', _, hl⟩ := callerRegionName_spec [] ctx.contract.args ctx.contract.argRegs 0 y hn
              have hget0 : ctx.contract.regions[j]? = some (b0', l0') := by simpa [Contract.regions] using hget'
              have heq_bl : (b0, l0) = (b0', l0') := by
                have h1 : ctx.contract.regions[j]? = some (b0, l0) := by simpa using hget
                rw [h1] at hget0; exact Option.some.inj hget0
              injection heq_bl with eb0 el0
              subst eb0 el0
              have hmem : (b0, l0) ∈ ctx.contract.regions := List.mem_of_getElem? hget
              obtain ⟨hb0, hl0⟩ := regions_lt hmem
              have hl_in : l ∈ c.argRegs := regOfIn_mem len c.args c.argRegs l hrl
              obtain ⟨l16, lk⟩ := B.arg l hl_in
              have vr : e.reg r = s0.reg b0 := by
                rw [rk]; have := H.reg r r16; rw [er, ev_var, H.entry b0 hb0] at this; omega
              have vl : e.reg l = l0.val s0 := by
                rw [lk]; have := H.reg l l16; rw [el, RegionLen.ev_row H.entry l0 hl0] at this; omega
              have hbytes : ((List.range (e.reg l)).map fun t => (e.mem (e.reg r + t)).val) =
                  (List.range (l0.val s0)).map fun t => (s0.mem (s0.reg b0 + t)).val := by
                rw [vr, vl]
                apply List.map_congr_left
                intro t ht
                rw [B.run _ _ hmem _ (List.mem_range.mp ht)]
              exact ⟨.bytes ((List.range (e.reg l)).map fun t => (e.mem (e.reg r + t)).val),
                by simp [hxn], Or.inr ⟨y, rfl, by rw [hbytes]; exact hl⟩⟩
        | false =>
          simp only [callArgExpr.go, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at h
          exact callArgExpr_spec B H args regs x e' hregs' h
    | bytesConst cnt =>
      simp only [envIn, List.lookup_cons]
      cases hxn : (x == n) with
      | true =>
        simp only [callArgExpr.go, str_beq_comm n x, hxn, ite_true] at h
        cases hf : findRun s r (Lin.const cnt) ctx.contract.regions 0 with
        | none => simp [hf] at h
        | some j =>
          rw [hf] at h
          obtain ⟨b0, l0, _, hget, er, el⟩ := findRun_spec hf
          cases hn : callerRegionName ctx.contract j with
          | none => simp [hn] at h
          | some y =>
            simp only [hn, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨_, b0', l0', hget', _, hl⟩ := callerRegionName_spec [] ctx.contract.args ctx.contract.argRegs 0 y hn
            have hget0 : ctx.contract.regions[j]? = some (b0', l0') := by simpa [Contract.regions] using hget'
            have heq_bl : (b0, l0) = (b0', l0') := by
              have h1 : ctx.contract.regions[j]? = some (b0, l0) := by simpa using hget
              rw [h1] at hget0; exact Option.some.inj hget0
            injection heq_bl with eb0 el0
            subst eb0 el0
            have hmem : (b0, l0) ∈ ctx.contract.regions := List.mem_of_getElem? hget
            obtain ⟨hb0, hl0⟩ := regions_lt hmem
            have vr : e.reg r = s0.reg b0 := by
              rw [rk]; have := H.reg r r16; rw [er, ev_var, H.entry b0 hb0] at this; omega
            have vl : cnt = l0.val s0 := by
              have := RegionLen.ev_row H.entry l0 hl0; rw [← el, ev_const] at this; omega
            have hbytes : ((List.range cnt).map fun t => (e.mem (e.reg r + t)).val) =
                (List.range (l0.val s0)).map fun t => (s0.mem (s0.reg b0 + t)).val := by
              rw [vr, vl]
              apply List.map_congr_left
              intro t ht
              rw [B.run _ _ hmem _ (List.mem_range.mp ht)]
            exact ⟨.bytes ((List.range cnt).map fun t => (e.mem (e.reg r + t)).val),
              by simp [hxn], Or.inr ⟨y, rfl, by rw [hbytes]; exact hl⟩⟩
      | false =>
        simp only [callArgExpr.go, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at h
        exact callArgExpr_spec B H args regs x e' hregs' h
    | inout _ =>
      simp only [envIn, List.lookup_cons]
      cases hxn : (x == n) with
      | true => simp [callArgExpr.go, str_beq_comm n x, hxn] at h
      | false =>
        simp only [callArgExpr.go, str_beq_comm n x, hxn, Bool.false_eq_true, ite_false] at h
        exact callArgExpr_spec B H args regs x e' hregs' h
    | out _ | fixed _ =>
      simp only [envIn]
      simp only [callArgExpr.go] at h
      exact callArgExpr_spec B H args regs x e' hregs' h

/-- Substitution by `substCallExpr` preserves `Value` in BOTH directions between the callee's entry
environment and the caller's entry environment. -/
theorem substCallExpr_equiv {ctx : Ctx} {s0 st start : State} {ρ : Nat → Int} {s : Sym} {c : Contract} (B : Begins ctx s0 st c start) (H : Holds ctx s0 ρ s st) :
    ∀ (e : SExpr) (ext : List (String × Val)) {e' : SExpr},
    substCallExpr ctx s c (ext.map Prod.fst) e = some e' →
    ExprImp ctx.defs (ext ++ c.env start) (ext ++ ctx.contract.env s0) e e' ∧
    ExprImp ctx.defs (ext ++ ctx.contract.env s0) (ext ++ c.env start) e' e := by
  intro e
  induction e with
  | num n =>
    intro ext e' h; simp only [substCallExpr, Option.some.injEq] at h; subst h
    refine ⟨ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_, ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_⟩
    · cases f with | zero => cases hf | succ f => exact ⟨1, by simpa [evalSpec] using hf⟩
    · cases f with | zero => cases hf | succ f => exact ⟨1, by simpa [evalSpec] using hf⟩
  | nil =>
    intro ext e' h; simp only [substCallExpr, Option.some.injEq] at h; subst h
    refine ⟨⟨fun _ ⟨f, hf⟩ => by cases f <;> simp [evalSpec] at hf,
             fun _ _ hl => ⟨0, by simpa [evalList] using hl⟩⟩,
            ⟨fun _ ⟨f, hf⟩ => by cases f <;> simp [evalSpec] at hf,
             fun _ _ hl => ⟨0, by simpa [evalList] using hl⟩⟩⟩
  | cons a1 r1 iha ihr =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a2, ha, r2, hr, rfl⟩ := h
    obtain ⟨ha1, ha2⟩ := iha ext ha
    obtain ⟨hr1, hr2⟩ := ihr ext hr
    exact ⟨ExprImp.cons ha1 hr1, ExprImp.cons ha2 hr2⟩
  | name x =>
    intro ext e' h
    simp only [substCallExpr] at h
    cases hbd : (ext.map Prod.fst).contains x with
    | true =>
      simp only [hbd, ite_true, Option.some.injEq] at h; subst h
      refine ⟨ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_, ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_⟩
      · cases f with | zero => cases hf | succ f =>
        simp only [evalSpec, lookup_append_mem hbd] at hf
        exact ⟨1, by simp only [evalSpec, lookup_append_mem hbd]; exact hf⟩
      · cases f with | zero => cases hf | succ f =>
        simp only [evalSpec, lookup_append_mem hbd] at hf
        exact ⟨1, by simp only [evalSpec, lookup_append_mem hbd]; exact hf⟩
    | false =>
      simp only [hbd, Bool.false_eq_true, ite_false] at h
      cases harg : callArgExpr ctx s c x with
      | none => simp [harg] at h
      | some ex =>
        simp only [harg] at h
        obtain ⟨v0, hv0, hcase⟩ := callArgExpr_spec B H c.args c.argRegs x ex (fun _ hm => hm) harg
        rcases hcase with ⟨k, rfl, hk, rfl⟩ | ⟨y, rfl, hy⟩
        · injection h with h; subst h
          refine ⟨ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_, ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_⟩
          · cases f with | zero => cases hf | succ f =>
            simp only [evalSpec, lookup_append_not_mem hbd, Contract.env, hv0, Option.some.injEq] at hf
            subst hf; exact ⟨1, by simp [evalSpec, hk]⟩
          · cases f with | zero => cases hf | succ f =>
            simp only [evalSpec, hk, ite_true, Option.some.injEq] at hf
            subst hf; exact ⟨1, by simp only [evalSpec, lookup_append_not_mem hbd, Contract.env, hv0]⟩
        · simp only at h
          cases hby : (ext.map Prod.fst).contains y with
          | true => simp only [hby, ite_true] at h; cases h
          | false =>
            simp only [hby, Bool.false_eq_true, ite_false, Option.some.injEq] at h; subst h
            refine ⟨ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_, ExprImp.of_val rfl fun v ⟨f, hf⟩ => ?_⟩
            · cases f with | zero => cases hf | succ f =>
              simp only [evalSpec, lookup_append_not_mem hbd, Contract.env, hv0, Option.some.injEq] at hf
              subst hf; exact ⟨1, by simp only [evalSpec, lookup_append_not_mem hby, hy]⟩
            · cases f with | zero => cases hf | succ f =>
              simp only [evalSpec, lookup_append_not_mem hby, hy, Option.some.injEq] at hf
              subst hf; exact ⟨1, by simp only [evalSpec, lookup_append_not_mem hbd, Contract.env, hv0]⟩
  | bin op a1 b1 iha ihb =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a2, ha, b2, hb, rfl⟩ := h
    exact ⟨ExprImp.bin (iha ext ha).1 (ihb ext hb).1, ExprImp.bin (iha ext ha).2 (ihb ext hb).2⟩
  | ifx c1 a1 b1 ihc iha ihb =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨c2, hc, a2, ha, b2, hb, rfl⟩ := h
    exact ⟨ExprImp.ifx (ihc ext hc).1 (iha ext ha).1 (ihb ext hb).1, ExprImp.ifx (ihc ext hc).2 (iha ext ha).2 (ihb ext hb).2⟩
  | index a1 i1 iha ihi =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a2, ha, i2, hi, rfl⟩ := h
    exact ⟨ExprImp.index (iha ext ha).1 (ihi ext hi).1, ExprImp.index (iha ext ha).2 (ihi ext hi).2⟩
  | call fn args iha =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a2, ha, rfl⟩ := h
    exact ⟨ExprImp.call (iha ext ha).1, ExprImp.call (iha ext ha).2⟩
  | list items ihi =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨i2, hi, rfl⟩ := h
    exact ⟨ExprImp.list (ihi ext hi).1, ExprImp.list (ihi ext hi).2⟩
  | letx x r1 b1 ihr ihb =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨r2, hr, b2, hb, rfl⟩ := h
    exact ⟨ExprImp.letx (ihr ext hr).1 (fun w => (ihb ((x, w) :: ext) hb).1),
           ExprImp.letx (ihr ext hr).2 (fun w => (ihb ((x, w) :: ext) hb).2)⟩
  | each body x a1 b1 ihb iha ihhi =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨body2, hbd, a2, ha, b2, hb, rfl⟩ := h
    exact ⟨ExprImp.each (iha ext ha).1 (ihhi ext hb).1 (fun i => (ihb ((x, .int i) :: ext) hbd).1),
           ExprImp.each (iha ext ha).2 (ihhi ext hb).2 (fun i => (ihb ((x, .int i) :: ext) hbd).2)⟩
  | slice a1 lo1 hi1 iha ihlo ihhi =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a2, ha, lo2, hlo, hi2, hhi, rfl⟩ := h
    exact ⟨ExprImp.slice (iha ext ha).1 (ihlo ext hlo).1 (ihhi ext hhi).1,
           ExprImp.slice (iha ext ha).2 (ihlo ext hlo).2 (ihhi ext hhi).2⟩
  | withx a1 p1 iha ihp =>
    intro ext e' h
    simp only [substCallExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a2, ha, p2, hp, rfl⟩ := h
    exact ⟨ExprImp.withx (iha ext ha).1 (ihp ext hp).1, ExprImp.withx (iha ext ha).2 (ihp ext hp).2⟩

/-- An expression of the called function's contract that `callExprClean` lets through has one value in both runs: all it
names is quiet, or it is an expression of what the caller's own contract lets the trace depend on. The second way needs to
know the other run from its start; where the code selects, which `callExprClean` asks, there is only the first. -/
theorem callExprClean_same {ctx : Ctx} {p : Program} {s0 st ea eb : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    (B : Begins ctx s0 st c ea) (A : Alike ea eb) (E : Setting ctx p s0) (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (other : hasSelect ctx.code = false → ∃ s0' ρ' st', ctx.contract.traceAgree ctx.defs s0 s0' ∧ Holds ctx s0' ρ' s st' ∧ Begins ctx s0' st' c eb)
    {e : SExpr} (he : callExprClean ctx s c e = true) (v : Val) : Value ctx.defs (c.env ea) e v ↔ Value ctx.defs (c.env eb) e v := by
  simp only [callExprClean, Bool.or_eq_true] at he
  rcases he with h | h
  · have same : ∀ x, callArgClean ctx s c x = true → (c.env ea).lookup x = (c.env eb).lookup x := fun x hx =>
      callArgClean_same B A E M Mm H wf c.args c.argRegs x (fun _ hm => hm) hx
    exact ⟨(callAllClean_same same e [] h).1 v, (callAllClean_same (fun x hx => (same x hx).symm) e [] h).1 v⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hsel, h⟩ := h
    obtain ⟨s0', ρ', st', ta, H', B'⟩ := other hsel
    cases hs : substCallExpr ctx s c [] e with
    | none => rw [hs] at h; cases h
    | some e' =>
      rw [hs] at h
      obtain ⟨a1, a2⟩ := substCallExpr_equiv B H e [] hs
      obtain ⟨b1, b2⟩ := substCallExpr_equiv B' H' e [] hs
      have same := traceClean_same ta h v
      exact ⟨fun h => b2.1 v (same.mp (a1.1 v h)), fun h => a2.1 v (same.mpr (b1.1 v h))⟩

/-- At a call that `callQuiet` lets through, the two states in which the called function starts agree on all that its contract lets the trace depend on. -/
theorem callQuiet_same {ctx : Ctx} {p : Program} {s0 st ea eb : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    (B : Begins ctx s0 st c ea) (A : Alike ea eb) (E : Setting ctx p s0) (M : MarksOk ctx s0 s.q st) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (other : hasSelect ctx.code = false → ∃ s0' ρ' st', ctx.contract.traceAgree ctx.defs s0 s0' ∧ Holds ctx s0' ρ' s st' ∧ Begins ctx s0' st' c eb)
    (hq : callQuiet ctx s c = true) : c.traceAgree ctx.defs ea eb := by
  have Q := B.quietAt E M Mm H wf hq
  simp only [callQuiet, Bool.and_eq_true] at hq
  obtain ⟨⟨_, hrun⟩, hexpr⟩ := hq
  refine Q.agree A (fun r l hm hnh => ?_) fun e he v => callExprClean_same B A E M Mm H wf other (List.all_eq_true.mp hexpr e he) v
  cases l with
  | const _ => rfl
  | reg lr =>
    have hfound := List.all_eq_true.mp hrun (r, .reg lr) hm
    simp only [hnh, Bool.false_or] at hfound
    obtain ⟨ra, la⟩ := regions_args hm
    have q := (runClean_sound E M Mm H wf hfound (B.arg r ra).1 fun lr e => (B.arg lr (la lr e)).1).2.1 lr rfl
    exact A.reg lr (B.regq lr (M.reg lr (List.contains_iff_mem.mp q)))

/-! ## Constructing shared entry marks from `traceAgree` (`initMarks`), post-call marks, and `clear` -/

/-- Shared entry marks constructed purely from `c` and `a0`:
unmarks `cleanAtEntry`, the link register (arm64), the x86-64 return slot,
and all non-hidden read-only regions and fixed runs. -/
def initMarks (c : Contract) (a0 : State) : Marks where
  reg r := !(c.cleanAtEntry.contains r || (c.link == some r))
  low _ := true
  zf := true
  cf := true
  mem a := !((!c.arm64 && decide (a0.reg RSP ≤ a) && decide (a < a0.reg RSP + 8)) ||
    c.regions.any (fun (r, l) => !c.hiddenAt r && decide (a0.reg r ≤ a) && decide (a < a0.reg r + l.val a0)) ||
    c.fixeds.any (fun (x, r, n) => !c.hidden.contains x && decide (a0.reg r ≤ a) && decide (a < a0.reg r + n)) ||
    c.inouts.any (fun (x, r, n) => !c.hidden.contains x && decide (a0.reg r ≤ a) && decide (a < a0.reg r + n)))

theorem initMarks_alike {c : Contract} {defs : List Def} {a0 b0 : State}
    (ta : c.traceAgree defs a0 b0) :
    Alike { a0 with marks := initMarks c a0 } { b0 with marks := initMarks c a0 } := by
  obtain ⟨hrip, htr, hrsp, hback, hclean, hreg, hfix, hinout, _⟩ := ta
  refine ⟨rfl, hrip, htr, fun r hr => ?_, fun h => by simp [initMarks] at h,
    fun h => by simp [initMarks] at h, fun a ha => ?_, fun _ h => by simp [initMarks] at h⟩
  · simp only [initMarks, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with hc | hl
    · exact hclean r (List.contains_iff_mem.mp hc)
    · unfold Contract.link at hl
      cases ha : c.arm64 with
      | false => simp [ha] at hl
      | true =>
        simp only [ha, ite_true, Option.some.injEq] at hl; subst hl
        simp only [Contract.backTo, ha, ite_true] at hback
        exact hback
  · simp only [initMarks, Bool.not_eq_false', Bool.or_eq_true] at ha
    rcases ha with ((hslot | hrg) | hfx) | hio
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hslot
      obtain ⟨⟨ha, h1⟩, h2⟩ := hslot
      simp only [Contract.backTo, ha, Bool.false_eq_true, ite_false, hrsp] at hback
      have hbytes := load_eq_bytes 8 (b0.reg RSP) hback (a - b0.reg RSP) (by omega)
      have heq : b0.reg RSP + (a - b0.reg RSP) = a := by omega
      rwa [heq] at hbytes
    · obtain ⟨⟨r, l⟩, hm, hb⟩ := List.any_eq_true.mp hrg
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
      obtain ⟨⟨hnh, h1⟩, h2⟩ := hb
      have hbase : a0.reg r = b0.reg r := hclean r (region_base_clean c hm)
      have hk := (hreg r l hm hnh).2 (a - a0.reg r) (by omega)
      have heq : a0.reg r + (a - a0.reg r) = a := by omega
      rw [← hbase, heq] at hk; exact hk
    · obtain ⟨⟨x, r, n⟩, hm, hb⟩ := List.any_eq_true.mp hfx
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
      obtain ⟨⟨hnh, h1⟩, h2⟩ := hb
      have hnot : x ∉ c.hidden := fun hmem => by
        have : c.hidden.contains x = true := List.contains_iff_mem.mpr hmem
        simp_all
      have hbase : a0.reg r = b0.reg r := hclean r (List.mem_cons_of_mem _ (by
        suffices ∀ args regs, (x, r, n) ∈ fixedsIn args regs → r ∈ cleanIn c args regs from this c.args c.argRegs hm
        intro args; induction args with
        | nil => intro regs h; simp [fixedsIn] at h
        | cons ak more ih =>
          intro regs h; cases regs with | nil => simp [fixedsIn] at h | cons r0 rs =>
          obtain ⟨nm, kd⟩ := ak; cases kd with
          | fixed cnt =>
            simp only [fixedsIn] at h; rcases List.mem_cons.mp h with he | ht
            · injection he with _ he2; injection he2 with er _; subst er; exact List.mem_append_left _ (List.mem_cons_self ..)
            · exact List.mem_append_right _ (ih rs ht)
          | number | bytes _ | bytesConst _ | out _ | inout _ => simp only [fixedsIn] at h; exact List.mem_append_right _ (ih rs h)))
      have hk := hfix x r n hm hnot (a - a0.reg r) (by omega)
      have heq : a0.reg r + (a - a0.reg r) = a := by omega
      rw [← hbase, heq] at hk; exact hk
    · obtain ⟨⟨x, r, n⟩, hm, hb⟩ := List.any_eq_true.mp hio
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
      obtain ⟨⟨hnh, h1⟩, h2⟩ := hb
      have hnot : x ∉ c.hidden := fun hmem => by
        have : c.hidden.contains x = true := List.contains_iff_mem.mpr hmem
        simp_all
      have hbase : a0.reg r = b0.reg r := hclean r (inout_base_clean c hm)
      have hk := hinout x r n hm hnot (a - a0.reg r) (by omega)
      have heq : a0.reg r + (a - a0.reg r) = a := by omega
      rw [← hbase, heq] at hk; exact hk

theorem initMarks_quiet {c : Contract} {defs : List Def} {a0 b0 : State}
    (ta : c.traceAgree defs a0 b0) :
    c.quietAt { a0 with marks := initMarks c a0 } ∧
    c.quietAt { b0 with marks := initMarks c a0 } := by
  obtain ⟨_, _, hrsp, _, hclean, hreg, _, _, _⟩ := ta
  have q_a : c.quietAt { a0 with marks := initMarks c a0 } := by
    refine ⟨fun r hr => by simp [initMarks, hr], ?_, fun r l hm hnh k hk => ?_, fun x r n hm hnot k hk => ?_, fun x r n hm hnot k hk => ?_⟩
    · unfold Contract.backQuiet
      cases ha : c.arm64 with
      | true => simp [initMarks, Contract.link, ha]
      | false =>
        simp only [ha, Bool.false_eq_true, ite_false]
        intro k hk
        simp only [initMarks, ha, Bool.not_false, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true]
        left; left; left
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
    · simp only [initMarks, Bool.not_eq_false', Bool.or_eq_true]
      left; left; right
      exact List.any_eq_true.mpr ⟨(r, l), hm, by
        dsimp only
        simp only [hnh, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩⟩
    · simp only [initMarks, Bool.not_eq_false', Bool.or_eq_true]
      left; right
      have hnc : c.hidden.contains x = false := by
        cases hc : c.hidden.contains x with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hnot
      exact List.any_eq_true.mpr ⟨(x, r, n), hm, by
        dsimp only
        simp only [hnc, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩⟩
    · simp only [initMarks, Bool.not_eq_false', Bool.or_eq_true]
      right
      have hnc : c.hidden.contains x = false := by
        cases hc : c.hidden.contains x with | false => rfl | true => exact absurd (List.contains_iff_mem.mp hc) hnot
      exact List.any_eq_true.mpr ⟨(x, r, n), hm, by
        dsimp only
        simp only [hnc, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩⟩
  refine ⟨q_a, ⟨q_a.1, ?_, fun r l hm hnh k hk => ?_, fun x r n hm hnot k hk => ?_, fun x r n hm hnot k hk => ?_⟩⟩
  · have hq := q_a.2.1
    unfold Contract.backQuiet at hq ⊢
    cases ha : c.arm64 with
    | true => simpa [ha] using hq
    | false =>
      simp only [ha, Bool.false_eq_true, ite_false] at hq ⊢
      intro k hk; rw [← hrsp]; exact hq k hk
  · have hbase : a0.reg r = b0.reg r := hclean r (region_base_clean c hm)
    have hlen : l.val a0 = l.val b0 := (hreg r l hm hnh).1
    have hka : k < l.val a0 := hlen ▸ hk
    rw [← hbase]; exact q_a.2.2.1 r l hm hnh k hka
  · have hbase : a0.reg r = b0.reg r := hclean r (List.mem_cons_of_mem _ (by
      suffices ∀ args regs, (x, r, n) ∈ fixedsIn args regs → r ∈ cleanIn c args regs from this c.args c.argRegs hm
      intro args; induction args with
      | nil => intro regs h; simp [fixedsIn] at h
      | cons ak more ih =>
        intro regs h; cases regs with | nil => simp [fixedsIn] at h | cons r0 rs =>
        obtain ⟨nm, kd⟩ := ak; cases kd with
        | fixed cnt =>
          simp only [fixedsIn] at h; rcases List.mem_cons.mp h with he | ht
          · injection he with _ he2; injection he2 with er _; subst er; exact List.mem_append_left _ (List.mem_cons_self ..)
          · exact List.mem_append_right _ (ih rs ht)
        | number | bytes _ | bytesConst _ | out _ | inout _ => simp only [fixedsIn] at h; exact List.mem_append_right _ (ih rs h)))
    rw [← hbase]; exact q_a.2.2.2.1 x r n hm hnot k hk
  · have hbase : a0.reg r = b0.reg r := hclean r (inout_base_clean c hm)
    rw [← hbase]; exact q_a.2.2.2.2 x r n hm hnot k hk

/-- Post-call marks placed on both returned callee states `s2_a` and `s2_b`: identical on both runs,
unmarking `RSP`, `0` (when `cleanRet = true`), the single ensured output run (when `cleanOut = true`),
and every memory byte outside callee's frame and outs that was unmarked at call entry. -/
def postCallMarks (c : Contract) (cleanRet : Bool) (cleanOut : Bool) (call_a : State) : Marks where
  reg r := !(r == RSP || (cleanRet && r == c.retReg))
  low _ := true
  zf := true
  cf := true
  mem addr := if c.inFrame call_a addr then true else if c.inOut call_a addr then !cleanOut else call_a.marks.mem addr

/-- What the verifier holds of the marks of memory is so after a call, with the marks that `postCallMarks` has and what the called function keeps. -/
theorem CallMarkEffect.post {ctx : Ctx} {p q : Program} {s0 st s2 : State} {i : Instr} {ρ ρ' : Nat → Int} {s s' : Sym} {c : Contract} {cr co : Bool}
    (h : CallMarkEffect ctx s0 c (afterCall p q i st) ρ s ρ' s') (hco : c.writesQuiet = true → co = true) (Mm : MemMarksOk ctx s0 ρ s.mem st.marks.mem) :
    MemMarksOk ctx s0 ρ' s'.mem (backFrom c.keeps st { s2 with marks := postCallMarks c cr co (afterCall p q i st) }).marks.mem :=
  h _ _ (fun a hf ho hx => by simp [backFrom, postCallMarks, hf, ho, afterCall_marks_mem_clean hx]) (fun hc a hf ho => by simp [backFrom, postCallMarks, hf, ho, hco hc]) Mm

theorem cleanAtEntry_of_out {c : Contract} {nm : String} {r n : Nat} (hm : (nm, r, n) ∈ c.outs) :
    r ∈ c.cleanAtEntry := by
  have hcl : ∀ args regs, (nm, r, n) ∈ outsIn args regs → r ∈ cleanIn c args regs := by
    intro args; induction args with
    | nil => intro regs h; cases h
    | cons ak more ih =>
      intro regs h; cases regs with
      | nil => cases ak.2 <;> simp [outsIn] at h
      | cons r0 rs =>
        cases ak with
        | mk nm0 k0 =>
          cases k0 with
          | out _ | inout _ =>
            simp only [outsIn, List.mem_cons] at h
            simp only [cleanIn, List.mem_append, List.mem_singleton]
            rcases h with h1 | h2
            · injection h1 with _ h1; injection h1 with h1 _; exact Or.inl h1
            · exact Or.inr (ih rs h2)
          | number | bytes _ | bytesConst _ | fixed _ =>
            simp only [outsIn] at h
            simp only [cleanIn, List.mem_append]
            exact Or.inr (ih rs h)
  exact List.mem_cons_of_mem RSP (hcl c.args c.argRegs hm)

/-- What a contract says of all bytes of its one output, in names that the trace may depend on, is the same in both runs. -/
theorem output_same {c : Contract} {defs : List Def} {a b s2a s2b : State} {run : String} {r n : Nat} {e : Ensure}
    (houts : c.outs = [(run, r, n)]) (hens : c.ensures = [e]) (hres : c.result = none) (hlo : e.lo = .num 0) (hhi : e.hi = .num (n : Int))
    (htc : c.traceClean e.value = true) (ta : c.traceAgree defs a b) (pa : c.post defs a s2a) (pb : c.post defs b s2b) :
    ∀ x, c.inOut a x = true → s2a.mem x = s2b.mem x := by
  obtain ⟨ra, na, aa, ba, la, hma, hloa, hhia, hvala, _, hlena, _, hbytes_a⟩ := pa.2.2.2.2.2.2.1.1 e (by rw [hens]; exact List.mem_cons_self ..)
  obtain ⟨rb, nb, ab, bb, lb, hmb, hlob, hhib, hvalb, _, hlenb, _, hbytes_b⟩ := pb.2.2.2.2.2.2.1.1 e (by rw [hens]; exact List.mem_cons_self ..)
  rw [houts, List.mem_singleton] at hma hmb
  injection hma with _ hma'; injection hma' with hra hna
  injection hmb with _ hmb'; injection hmb' with hrb hnb
  subst ra na rb nb
  rw [hlo] at hloa hlob; rw [hhi] at hhia hhib
  have haa : aa = 0 := by have := Value.unique hloa ⟨1, rfl⟩; injection this
  have hab : ab = 0 := by have := Value.unique hlob ⟨1, rfl⟩; injection this
  have hba : ba = (n : Int) := by have := Value.unique hhia ⟨1, rfl⟩; injection this
  have hbb : bb = (n : Int) := by have := Value.unique hhib ⟨1, rfl⟩; injection this
  have hvala' : Value defs (c.env a) e.value (.bytes la) := by simpa [Contract.envAfter, hres] using hvala
  have hvalb' : Value defs (c.env b) e.value (.bytes lb) := by simpa [Contract.envAfter, hres] using hvalb
  have hl : la = lb := by
    have h := Value.unique ((traceClean_same ta htc (.bytes la)).mp hvala') hvalb'
    simp only [Val.bytes, Val.list.injEq] at h
    have go : ∀ (xs ys : List Nat), xs.map (fun b : Nat => Val.int b) = ys.map (fun b : Nat => Val.int b) → xs = ys := by
      intro xs; induction xs with
      | nil => intro ys h; cases ys <;> simp at h ⊢
      | cons x xs ih =>
        intro ys h; cases ys with
        | nil => simp at h
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq, Val.int.injEq] at h
          rw [Int.ofNat.inj h.1, ih ys h.2]
    exact go la lb h
  subst hl
  have hreq : a.reg r = b.reg r := ta.2.2.2.2.1 r (cleanAtEntry_of_out (by rw [houts]; exact List.mem_cons_self ..))
  intro x hou
  unfold Contract.inOut at hou
  simp only [houts, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hou
  have hk : x - a.reg r < la.length := by omega
  have ha' := hbytes_a _ hk
  have hb' := hbytes_b _ hk
  rw [show a.reg r + aa.toNat + (x - a.reg r) = x by omega] at ha'
  rw [show b.reg r + ab.toNat + (x - a.reg r) = x by omega] at hb'
  exact Fin.ext (ha'.trans hb'.symm)

/-- Where this function's contract says that an output of the called one depends on nothing kept out of the trace, its bytes are the same in both runs. -/
theorem writesQuiet_same {c : Contract} {defs : List Def} {a b s2a s2b : State} (h : c.writesQuiet = true)
    (ta : c.traceAgree defs a b) (pa : c.post defs a s2a) (pb : c.post defs b s2b) : ∀ x, c.inOut a x = true → s2a.mem x = s2b.mem x := by
  unfold Contract.writesQuiet at h
  split at h
  · next houts hens =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact output_same houts hens (Option.isNone_iff_eq_none.mp h.1.1.1) h.1.1.2 h.1.2 h.2 ta pa pb
  · cases h

/-- Clearing the mark on register `r` in a state. -/
def unmarkReg (st : State) (r : Nat) : State :=
  { st with marks := { st.marks with reg := fun k => if k = r then false else st.marks.reg k } }

theorem unmarkReg_plain (st : State) (r : Nat) : (unmarkReg st r).plain = st.plain := rfl

theorem unmarkReg_alike {a b : State} (A : Alike a b) {r : Nat} (heq : a.reg r = b.reg r) :
    Alike (unmarkReg a r) (unmarkReg b r) := by
  refine ⟨?_, A.rip, A.trace, fun k hk => ?_, A.zf, A.cf, A.mem, A.low⟩
  · simp only [unmarkReg, A.marks]
  · show a.reg k = b.reg k
    by_cases hkr : k = r
    · subst hkr; exact heq
    · simp only [unmarkReg, hkr, ite_false] at hk
      exact A.reg k hk

/-! ## Unmarked flags have equal operands in both runs (`FlagEq`) -/

def FlagValEq (ρa ρb : Nat → Int) : Flag → Prop
  | .unknown => True
  | .equal x y => ev ρa x = ev ρb x ∧ ev ρa y = ev ρb y
  | .below x y => ev ρa x = ev ρb x ∧ ev ρa y = ev ρb y

structure FlagEq (ρa ρb : Nat → Int) (s : Sym) : Prop where
  zf : s.q.zq = true → FlagValEq ρa ρb s.zf
  cf : s.q.cq = true → FlagValEq ρa ρb s.cf

/-- A step that gives a number, never a comparison. -/
def GivesLin (m : V (EV × Sym)) : Prop := ∀ items val s1 rest, m items = .ok ((val, s1), rest) → ∃ r, val = .lin r

theorem GivesLin.pure (r : Row) (s : Sym) : GivesLin (Pure.pure (.lin r, s)) := fun _ _ _ _ h => by
  have := V.pure_ok h; injection this with h _; injection h with h _; exact ⟨r, h⟩

theorem GivesLin.refuse (t : String) : GivesLin (Ode.refuse t) := fun _ _ _ _ h => (refuse_ok h).elim

theorem GivesLin.ite {c : Prop} [Decidable c] {a b : V (EV × Sym)} (ha : c → GivesLin a) (hb : ¬c → GivesLin b) : GivesLin (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem GivesLin.bind {α : Type} {m : V α} {f : α → V (EV × Sym)} (h : ∀ x, GivesLin (f x)) : GivesLin (m >>= f) := fun _ _ _ _ e => by
  obtain ⟨x, _, _, e⟩ := V.bind_ok e; exact h x _ _ _ _ e

theorem GivesLin.then {m : V (EV × Sym)} {f : EV × Sym → V (EV × Sym)} (hm : GivesLin m) (h : ∀ r t, GivesLin (f (.lin r, t))) : GivesLin (m >>= f) := fun _ _ _ _ e => by
  obtain ⟨⟨v, t⟩, _, e1, e⟩ := V.bind_ok e; obtain ⟨r, rfl⟩ := hm _ _ _ _ e1; exact h r t _ _ _ _ e

macro "gives_lin" : tactic => `(tactic| repeat' first
  | exact GivesLin.pure _ _ | exact GivesLin.refuse _ | (refine GivesLin.bind fun _ => ?_) | (refine GivesLin.ite (fun _ => ?_) (fun _ => ?_)) | split | dsimp only)

theorem withOverlap_lin (w : Int) (n : Nat) (x y r : Row) (s : Sym) : GivesLin (withOverlap w n x y (.lin r) s) := by
  unfold withOverlap maskOverlap; gives_lin

theorem symOr_lin (s : Sym) (x y : Row) : GivesLin (symOr s x y) := by
  unfold symOr
  exact GivesLin.then (by unfold orValue symOrKnown; gives_lin) fun r t => withOverlap_lin 1 s.nvars x y r t

theorem symXor_lin (s : Sym) (x y : Row) : GivesLin (symXor s x y) := withOverlap_lin 2 s.nvars x y (symXorKnown s x y).1 (symXorKnown s x y).2

theorem symMul64_lin (s : Sym) (x y : Row) : GivesLin (symMul64 s x y) := by unfold symMul64; gives_lin

theorem symAnd_lin (oc : Option Contract) (s : Sym) (x y : Row) : GivesLin (symAnd oc s x y) := by
  unfold symAnd symAndConst symAndVar; gives_lin

theorem symPrim1_lin (f : String) (s : Sym) (x : Row) : GivesLin (symPrim1 f s x) := by unfold symPrim1; gives_lin

theorem symOn16_lin (ctx : Ctx) (s : Sym) (x : Row) : GivesLin (symOn16 ctx s x) := by unfold symOn16; gives_lin

theorem symLoad_lin (ctx : Ctx) (s : Sym) (addr : Row) (size : Nat) : GivesLin (symLoad ctx s addr size) := by
  unfold symLoad symLoadFixed symLoadWord; gives_lin

theorem symPrim2_lin {f : String} (h1 : f ≠ "equal") (h2 : f ≠ "below") (s : Sym) (x y : Row) : GivesLin (symPrim2 f s x y) := by
  unfold symPrim2 symPrim; gives_lin
  · exact absurd (beq_iff_eq.mp ‹(f == "equal") = true›) h1
  · exact absurd (beq_iff_eq.mp ‹(f == "below") = true›) h2
  · exact symAnd_lin none s x y

theorem symValue_flag_operands {ctx : Ctx} {p : Program} {a0 b0 sta stb : State}
    (Ea : Setting ctx p a0) (Eb : Setting ctx p b0)
    (bind : Bind) {s s1 : Sym} {v : Expr} {val : EV} {items rest : Items}
    {ρa ρb : Nat → Int}
    (hsv : symValue ctx bind s v items = .ok ((val, s1), rest))
    (Ha : Holds ctx a0 ρa s sta) (Hb : Holds ctx b0 ρb s stb) (wf : WF ctx s)
    (Ma : MarksOk ctx a0 s.q sta) (Mma : MemMarksOk ctx a0 ρa s.mem sta.marks.mem) (A : Alike sta stb)
    (hm : markOf ctx bind s s1 v = some false) :
    ∀ {x y : Row}, (val = .equal x y ∨ val = .below x y) →
    ∃ ρa' ρb' xa xb,
      Carried ctx a0 ρa s ρa' s1 sta ∧ Carried ctx b0 ρb s ρb' s1 stb ∧
      value (ctx.contract.perm a0) bind sta v = some xa ∧
      value (ctx.contract.perm b0) bind stb v = some xb ∧
      EV.sem ρa' s1.nvars xa val ∧ EV.sem ρb' s1.nvars xb val ∧
      ev ρa' x = ev ρb' x ∧ ev ρa' y = ev ρb' y := by
  intro x y he
  have notLin : (∃ r, val = .lin r) → False := fun ⟨r, hr⟩ => by
    rcases he with h1 | h1 <;> rw [hr] at h1 <;> cases h1
  cases v with
  | number _ =>
    simp only [symValue] at hsv
    split at hsv
    · have := V.pure_ok hsv; injection this with h _; injection h with h _; exact (notLin ⟨_, h⟩).elim
    · exact (refuse_ok hsv).elim
  | lane _ _ => simp only [symValue] at hsv; exact (refuse_ok hsv).elim
  | name n =>
    simp only [symValue] at hsv
    split at hsv
    · cases h1 : (bind.lookup n).bind readInt with
      | none => simp only [h1] at hsv; exact (refuse_ok hsv).elim
      | some _ => simp only [h1] at hsv; have := V.pure_ok hsv; injection this with h _; injection h with h _; exact (notLin ⟨_, h⟩).elim
    · cases h1 : ctx.regOf bind n with
      | none => simp only [h1] at hsv; exact (refuse_ok hsv).elim
      | some _ => simp only [h1] at hsv; have := V.pure_ok hsv; injection this with h _; injection h with h _; exact (notLin ⟨_, h⟩).elim
  | call f args =>
    cases args with
    | nil => simp only [symValue] at hsv; exact (refuse_ok hsv).elim
    | cons e1 rest1 =>
      cases rest1 with
      | nil =>
        simp only [symValue] at hsv
        obtain ⟨⟨ev1, sa⟩, _, _, h2⟩ := V.bind_ok hsv
        cases ev1 with
        | equal _ _ | below _ _ => exact (refuse_ok h2).elim
        | lin _ =>
          by_cases ho : (f == "on16") = true
          · simp only [ho, ite_true] at h2; exact (notLin (symOn16_lin _ _ _ _ _ _ _ h2)).elim
          · simp only [ho, ite_false] at h2; exact (notLin (symPrim1_lin _ _ _ _ _ _ _ h2)).elim
      | cons e2 rest2 =>
        cases rest2 with
        | cons e3 rest3 =>
          cases rest3 with
          | cons _ _ => simp only [symValue] at hsv; exact (refuse_ok hsv).elim
          | nil =>
            simp only [symValue] at hsv
            obtain ⟨⟨ev1, _⟩, _, _, hsv1⟩ := V.bind_ok hsv
            obtain ⟨⟨ev2, _⟩, _, _, hsv2⟩ := V.bind_ok hsv1
            obtain ⟨⟨ev3, _⟩, _, _, hsv3⟩ := V.bind_ok hsv2
            cases ev1 with
            | equal _ _ | below _ _ => exact (refuse_ok hsv3).elim
            | lin rx =>
              cases ev2 with
              | equal _ _ | below _ _ => exact (refuse_ok hsv3).elim
              | lin ry =>
                cases ev3 with
                | equal _ _ | below _ _ => exact (refuse_ok hsv3).elim
                | lin rz =>
                  simp only at hsv3
                  split at hsv3
                  · cases hcx : Lin.isConst rx with
                    | none => simp only [hcx] at hsv3; exact (refuse_ok hsv3).elim
                    | some cx =>
                      cases hcy : Lin.isConst ry with
                      | none => simp only [hcx, hcy] at hsv3; exact (refuse_ok hsv3).elim
                      | some cy =>
                        cases hcz : Lin.isConst rz with
                        | none => simp only [hcx, hcy, hcz] at hsv3; exact (refuse_ok hsv3).elim
                        | some cz =>
                          simp only [hcx, hcy, hcz] at hsv3
                          split at hsv3
                          · have := V.pure_ok hsv3; injection this with hp _; injection hp with hv _; exact (notLin ⟨_, hv⟩).elim
                          · exact (refuse_ok hsv3).elim
                  · exact (refuse_ok hsv3).elim
        | nil =>
          simp only [symValue] at hsv
          obtain ⟨⟨ev1, sa1⟩, r1, hsv1, hsv⟩ := V.bind_ok hsv
          obtain ⟨⟨ev2, sa2⟩, r2, hsv2, hsv⟩ := V.bind_ok hsv
          cases ev1 with
          | equal _ _ | below _ _ => exact (refuse_ok hsv).elim
          | lin x1 =>
            cases ev2 with
            | equal _ _ | below _ _ => exact (refuse_ok hsv).elim
            | lin x2 =>
              have hfb : ((f = "equal" ∧ val = .equal x1 x2) ∨ (f = "below" ∧ val = .below x1 x2)) ∧ x = x1 ∧ y = x2 ∧ s1 = sa2 := by
                cases hms : memSize f with
                | some sz => simp only [hms] at hsv; exact (notLin (symLoad_lin _ _ _ _ _ _ _ _ hsv)).elim
                | none =>
                  simp only [hms] at hsv
                  by_cases hor : (f == "or64") = true
                  · simp only [hor, ite_true] at hsv; exact (notLin (symOr_lin _ _ _ _ _ _ _ hsv)).elim
                  · simp only [hor, ite_false] at hsv
                    by_cases hand : (f == "and64") = true
                    · simp only [hand, ite_true] at hsv; exact (notLin (symAnd_lin _ _ _ _ _ _ _ _ hsv)).elim
                    · simp only [hand, ite_false] at hsv
                      by_cases hxor : (f == "xor64") = true
                      · simp only [hxor, ite_true] at hsv; exact (notLin (symXor_lin _ _ _ _ _ _ _ hsv)).elim
                      · simp only [hxor, ite_false] at hsv
                        by_cases hmul : (f == "mul64") = true
                        · simp only [hmul, ite_true] at hsv; exact (notLin (symMul64_lin _ _ _ _ _ _ _ hsv)).elim
                        · simp only [hmul, ite_false] at hsv
                          by_cases h1 : f = "equal"
                          · subst h1
                            have := V.pure_ok (show (pure (EV.equal x1 x2, sa2) : V (EV × Sym)) _ = _ from hsv)
                            injection this with hp _; injection hp with hv hs
                            rcases he with h3 | h3 <;> rw [hv] at h3 <;> cases h3
                            exact ⟨Or.inl ⟨rfl, hv⟩, rfl, rfl, hs⟩
                          · by_cases h2 : f = "below"
                            · subst h2
                              have := V.pure_ok (show (pure (EV.below x1 x2, sa2) : V (EV × Sym)) _ = _ from hsv)
                              injection this with hp _; injection hp with hv hs
                              rcases he with h3 | h3 <;> rw [hv] at h3 <;> cases h3
                              exact ⟨Or.inr ⟨rfl, hv⟩, rfl, rfl, hs⟩
                            · exact (notLin (symPrim2_lin h1 h2 _ _ _ _ _ _ _ hsv)).elim
              obtain ⟨hfeb, rfl, rfl, es1⟩ := hfb
              subst s1
              have hlo : lowOnly bind f [e1, e2] = none := by
                rcases hfeb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [lowOnly]
              have hmw : (memWidth f).isSome = false := by
                rcases hfeb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
              simp only [markOf, hlo, hmw, Bool.false_eq_true, ite_false, marksOf] at hm
              cases hm1 : markOf ctx bind s sa2 e1 with
              | none => simp [hm1] at hm
              | some b1 =>
                cases hm2 : markOf ctx bind s sa2 e2 with
                | none => simp [hm1, hm2] at hm
                | some b2 =>
                  simp only [hm1, hm2, Option.some.injEq, Bool.or_eq_false_iff] at hm
                  obtain ⟨rfl, rfl, _⟩ := hm
                  obtain ⟨ρa1, va1, ca1, hve1a, va1lt, eva1, bda1⟩ := symValue_sound Ea (symLoad_sound Ea) bind e1 hsv1 Ha wf
                  obtain ⟨ρa2, va2, ca2, hve2a, va2lt, eva2, bda2⟩ := symValue_sound Ea (symLoad_sound Ea) bind e2 hsv2 ca1.holds ca1.wf
                  obtain ⟨ρb1, vb1, cb1, hve1b, vb1lt, evb1, bdb1⟩ := symValue_sound Eb (symLoad_sound Eb) bind e1 hsv1 Hb wf
                  obtain ⟨ρb2, vb2, cb2, hve2b, vb2lt, evb2, bdb2⟩ := symValue_sound Eb (symLoad_sound Eb) bind e2 hsv2 cb1.holds cb1.wf
                  have ca := ca1.then ca2
                  have cb := cb1.then cb2
                  obtain ⟨aq1, em1⟩ := markOf_sound Ea Ma Mma Ha wf ca e1 hm1
                  obtain ⟨aq2, em2⟩ := markOf_sound Ea Ma Mma Ha wf ca e2 hm2
                  have hv1eq := (expr_alike A e1 aq1).2.2.2 (em1 rfl)
                  have hv2eq := (expr_alike A e2 aq2).2.2.2 (em2 rfl)
                  have h1 : va1 = vb1 := by
                    have h1a := value_all e1 hve1a
                    have h1b := value_all e1 hve1b
                    rw [hv1eq, h1b] at h1a
                    exact (Option.some.inj h1a).symm
                  have h2 : va2 = vb2 := by
                    have h2a := value_all e2 hve2a
                    have h2b := value_all e2 hve2b
                    rw [hv2eq, h2b] at h2a
                    exact (Option.some.inj h2a).symm
                  have eva1' : (va1 : Int) = ev ρa2 x := by rw [← ev_agree bda1 ca2.agree]; exact eva1
                  have evb1' : (vb1 : Int) = ev ρb2 x := by rw [← ev_agree bdb1 cb2.agree]; exact evb1
                  have bda1' : bounded sa2.nvars x := bounded_mono ca2.mono bda1
                  have eqx : ev ρa2 x = ev ρb2 x := by rw [← eva1', ← evb1', h1]
                  have eqy : ev ρa2 y = ev ρb2 y := by rw [← eva2, ← evb2, h2]
                  rcases hfeb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · refine ⟨ρa2, ρb2, if va1 = va2 then 1 else 0, if vb1 = vb2 then 1 else 0, ca, cb, ?_, ?_, ?_, ?_, eqx, eqy⟩
                    · simp only [value, values, hve1a, hve2a, memSize, prim, Nat.mod_eq_of_lt va1lt, Nat.mod_eq_of_lt va2lt]; by_cases h : va1 = va2 <;> simp [h]
                    · simp only [value, values, hve1b, hve2b, memSize, prim, Nat.mod_eq_of_lt vb1lt, Nat.mod_eq_of_lt vb2lt]; by_cases h : vb1 = vb2 <;> simp [h]
                    · exact ⟨by by_cases h : va1 = va2 <;> simp [h, ← eva1', ← eva2]; omega, bda1', bda2⟩
                    · exact ⟨by by_cases h : vb1 = vb2 <;> simp [h, ← evb1', ← evb2]; omega, bda1', bda2⟩
                  · refine ⟨ρa2, ρb2, if va1 < va2 then 1 else 0, if vb1 < vb2 then 1 else 0, ca, cb, ?_, ?_, ?_, ?_, eqx, eqy⟩
                    · simp only [value, values, hve1a, hve2a, memSize, prim, Nat.mod_eq_of_lt va1lt, Nat.mod_eq_of_lt va2lt]; by_cases h : va1 < va2 <;> simp [h]
                    · simp only [value, values, hve1b, hve2b, memSize, prim, Nat.mod_eq_of_lt vb1lt, Nat.mod_eq_of_lt vb2lt]; by_cases h : vb1 < vb2 <;> simp [h]
                    · exact ⟨by by_cases h : va1 < va2 <;> simp [h, ← eva1', ← eva2], bda1', bda2⟩
                    · exact ⟨by by_cases h : vb1 < vb2 <;> simp [h, ← evb1', ← evb2], bda1', bda2⟩

/-! ## Flag preservation across non-flag statements and `settle` -/

theorem symValue_flags {ctx : Ctx} (bind : Bind) (e : Expr) {s s' : Sym} {ev : EV} {items rest : Items}
    (h : symValue ctx bind s e items = .ok ((ev, s'), rest)) : s'.zf = s.zf ∧ s'.cf = s.cf := Sym.flags_of_shape (symValue_shape e h)

theorem symLanes_flags {ctx : Ctx} {bind : Bind} {s s1 : Sym} {v : Expr} {l : List Nat} {items rest : Items}
    (h : symLanes ctx bind s v items = .ok ((l, s1), rest)) : s1.zf = s.zf ∧ s1.cf = s.cf := Sym.flags_of_shape (symLanes_shape h)

theorem symLanes512_flags {ctx : Ctx} {bind : Bind} {s s1 : Sym} {v : Expr} {l : List Nat} {items rest : Items}
    (h : symLanes512 ctx bind s v items = .ok ((l, s1), rest)) : s1.zf = s.zf ∧ s1.cf = s.cf := Sym.flags_of_shape (symLanes512_shape h)

theorem symStoreWords_flags {ctx : Ctx} {s s1 : Sym} {addr : Row} {l : List Nat} {w : Nat} {items rest : Items}
    (h : symStoreWords ctx s addr l w items = .ok (s1, rest)) : s1.zf = s.zf ∧ s1.cf = s.cf := by
  unfold symStoreWords at h
  vsplit at h
  · split at h
    · exact (refuse_ok h).elim
    · obtain ⟨t, _, e, h⟩ := V.bind_ok h
      have ft := Sym.flags_of_shape (inArea_shape e)
      have := V.pure_ok h; injection this with h _; subst h
      exact ft
  · exact (refuse_ok h).elim

theorem writeBytes_flags (a : Area) (quiet : Bool) : ∀ (n : Nat) (s : Sym) (o x : Row),
    (writeBytes s a o x quiet n).zf = s.zf ∧ (writeBytes s a o x quiet n).cf = s.cf
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, s, o, x => by
    have first := Sym.flags_of_shape (symDivByte_shape s x)
    unfold writeBytes; dsimp only
    split
    · exact first
    · obtain ⟨h1, h2⟩ := writeBytes_flags a quiet n ((symDivByte s x).2.2.write ⟨a, o, Lin.const 1, [.num (symDivByte s x).2.1], [], quiet⟩) (Lin.add o (Lin.const 1)) (symDivByte s x).1
      exact ⟨h1.trans first.1, h2.trans first.2⟩

theorem symMemStore_flags {ctx : Ctx} {s s1 : Sym} {f : String} {addr x : Row} {clean : Bool} {items rest : Items}
    (h : symMemStore ctx s f addr x clean items = .ok (s1, rest)) : s1.zf = s.zf ∧ s1.cf = s.cf := by
  unfold symMemStore at h
  vsplit at h
  · obtain ⟨t, _, e, h⟩ := V.bind_ok h
    have ft := Sym.flags_of_shape (inArea_shape e)
    dsimp only at h
    have := V.pure_ok h; injection this with h _; subst h
    have both : ∀ (b : Bool) (a : Area) (o : Row) (n : Nat), (if b then writeBytes t a o x clean n else t.write ⟨a, o, Lin.const (n : Int), [.num x], [], clean⟩).zf = s.zf ∧
        (if b then writeBytes t a o x clean n else t.write ⟨a, o, Lin.const (n : Int), [.num x], [], clean⟩).cf = s.cf := fun b a o n => by
      cases b with
      | false => exact ft
      | true => have fw := writeBytes_flags a clean n t o x; exact ⟨fw.1.trans ft.1, fw.2.trans ft.2⟩
    exact both _ _ _ _
  · exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

theorem Sym.forgetBelow_flags (s : Sym) (sp : Int) : (s.forgetBelow sp).zf = s.zf ∧ (s.forgetBelow sp).cf = s.cf := by
  unfold Sym.forgetBelow; split <;> exact ⟨rfl, rfl⟩

theorem settle_flags {ctx : Ctx} {s s1 : Sym} {items rest : Items}
    (h : settle ctx s items = .ok (s1, rest)) : s1.zf = s.zf ∧ s1.cf = s.cf := by
  unfold settle at h
  vsplit at h
  · have := V.pure_ok h; injection this with h _; subst h; exact Sym.forgetBelow_flags ..
  · exact (refuse_ok h).elim

end Ode

