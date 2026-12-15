import ExecVerify
import ExecRead
import SoundExecFold
/-!
# Soundness of Direct Executable Verification (Grade A)

Proves `verifyExec_sound` and `verifyExecBytes_sound`: if `ExecRead.parseExecOcl` reads Carol's raw
canonical `.ocl` bytes into `(defs, spec)`, the executable embeds byte-identical `.ode.ocl`, every pure
callee meets its contract under `defs`, and `ExecVerify.verifyExec` returns `.ok ()`, then the
executable entry function `p` satisfies `MeetsExec world pieces spec defs p`.

Uses only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`), no open obligations, and no
raised heartbeat limits.
-/
namespace Ode

open Arithmetic ExecVerify

namespace SoundExec

/-! ## 1. Linear Row and Arithmetic Refutation Lemmas -/

theorem dot_replicate_zero (ρ : Nat → Int) : ∀ j, dot (List.replicate j 0 ++ [1]) ρ = ρ j
  | 0 => by simp [dot]
  | j + 1 => by
    simp only [List.replicate_succ, List.cons_append, dot, Int.zero_mul, Int.zero_add]
    exact dot_replicate_zero (fun n => ρ (n + 1)) j

theorem rowEval_const (ρ : Nat → Int) (k : Int) : rowEval ρ (rowConst k) = k := by
  simp [rowEval, rowConst, dot]

theorem rowEval_var (ρ : Nat → Int) (j : Nat) : rowEval ρ (rowVar j) = ρ j := by
  simp [rowEval, rowVar, dot_replicate_zero]

theorem rowEval_combine (ρ : Nat → Int) (a b : Int) (p q : Row) :
    rowEval ρ (combine a p b q) = a * rowEval ρ p + b * rowEval ρ q := by
  unfold rowEval combine
  rw [dot_sum]
  have ha : dot (if a == 1 then p.coeff else scale a p.coeff) ρ = a * dot p.coeff ρ := by
    split
    · next h => rw [beq_iff_eq.mp h]; omega
    · exact dot_scale a p.coeff ρ
  have hb : dot (if b == 1 then q.coeff else scale b q.coeff) ρ = b * dot q.coeff ρ := by
    split
    · next h => rw [beq_iff_eq.mp h]; omega
    · exact dot_scale b q.coeff ρ
  have hm1 : a * (dot p.coeff ρ + p.constant) = a * dot p.coeff ρ + a * p.constant := Int.mul_add _ _ _
  have hm2 : b * (dot q.coeff ρ + q.constant) = b * dot q.coeff ρ + b * q.constant := Int.mul_add _ _ _
  dsimp only; rw [ha, hb, hm1, hm2]; omega

theorem rowEval_add (ρ : Nat → Int) (a b : Row) : rowEval ρ (rowAdd a b) = rowEval ρ a + rowEval ρ b := by
  simp [rowAdd, rowEval_combine]

theorem rowEval_sub (ρ : Nat → Int) (a b : Row) : rowEval ρ (rowSub a b) = rowEval ρ a - rowEval ρ b := by
  unfold rowSub
  have hc := rowEval_combine ρ 1 (-1) a b
  rw [Int.one_mul, Int.neg_one_mul] at hc
  rw [hc]; omega

theorem rowEval_negStrict (ρ : Nat → Int) (r : Row) : rowEval ρ (rowNegStrict r) = -rowEval ρ r - 1 := by
  unfold rowEval rowNegStrict
  have hd := dot_scale (-1) r.coeff ρ
  rw [Int.neg_one_mul] at hd
  dsimp only; rw [hd]; omega

theorem rowSame_eq {ρ : Nat → Int} {a b : Row} (h : rowSame a b = true) : rowEval ρ a = rowEval ρ b := by
  unfold rowSame at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hsub := rowEval_sub ρ a b
  have hz : rowEval ρ (rowSub a b) = 0 := by
    unfold rowEval; rw [dot_allZero _ ρ h.1, h.2]; rfl
  omega

theorem rowAsConst_eq {ρ : Nat → Int} {r : Row} {k : Int} (h : rowAsConst r = some k) : rowEval ρ r = k := by
  unfold rowAsConst at h
  split at h
  · next hz =>
    injection h with h; subst h
    unfold rowEval; rw [dot_allZero _ ρ hz]; omega
  · cases h

theorem rowSpOff_eq {ρ : Nat → Int} {r : Row} {off : Int} (h : rowSpOff r = some off) :
    rowEval ρ r = ρ 0 + off := by
  have hc := rowAsConst_eq (ρ := ρ) h
  rw [rowEval_sub, rowEval_var] at hc
  omega

theorem rowSpBase_eq {ρ : Nat → Int} {r rel : Row} (h : rowSpBase r = some rel) :
    rowEval ρ r = ρ 0 + rowEval ρ rel := by
  unfold rowSpBase at h
  dsimp only at h
  cases hc : (rowSub r (rowVar 0)).coeff with
  | nil =>
    rw [hc] at h; injection h with h; subst h
    have := rowEval_sub ρ r (rowVar 0); rw [rowEval_var] at this; omega
  | cons c cs =>
    rw [hc] at h
    by_cases hc0 : c == 0
    · simp only [hc0, ↓reduceIte, Option.some.injEq] at h; subst h
      have := rowEval_sub ρ r (rowVar 0); rw [rowEval_var] at this; omega
    · simp [hc0] at h

theorem dot_agree : ∀ (cs : List Int) (ρ1 ρ2 : Nat → Int),
    (∀ j, j < cs.length → ρ1 j = ρ2 j) → dot cs ρ1 = dot cs ρ2
  | [], _, _, _ => rfl
  | c :: cs, ρ1, ρ2, hag => by
    simp only [dot]
    rw [hag 0 (by simp), dot_agree cs (fun n => ρ1 (n + 1)) (fun n => ρ2 (n + 1))
      (fun j hj => hag (j + 1) (by simp; omega))]

theorem rowEval_agree {n : Nat} {r : Row} {ρ1 ρ2 : Nat → Int}
    (hb : rowBounded n r = true) (hag : ∀ j, j < n → ρ1 j = ρ2 j) :
    rowEval ρ1 r = rowEval ρ2 r := by
  simp only [rowBounded, decide_eq_true_eq] at hb
  unfold rowEval
  rw [dot_agree r.coeff ρ1 ρ2 (fun j hj => hag j (Nat.lt_of_lt_of_le hj hb))]

theorem substRowGo_eval (vals : List (Nat × Row)) (ρ ρ' : Nat → Int) (k : Int)
    (hv : ∀ j, ρ' j = match vals.lookup j with | some rv => rowEval ρ rv | none => ρ j) :
    ∀ (j : Nat) (cs : List Int),
      rowEval ρ (substRowGo vals k j cs) = dot cs (fun m => ρ' (j + m)) + k
  | _, [] => by simp [substRowGo, rowEval_const, dot]
  | j, c :: cs => by
    simp only [substRowGo, dot]
    have ih := substRowGo_eval vals ρ ρ' k hv (j + 1) cs
    have hshift : (fun m => ρ' (j + 1 + m)) = (fun m => ρ' (j + (m + 1))) := by
      funext m; congr 1; omega
    rw [hshift] at ih
    split
    · next hc =>
      have hc0 : c = 0 := by simpa using hc
      rw [hc0, Int.zero_mul, Int.zero_add]; exact ih
    · rw [rowEval_combine, ih, Nat.add_zero, Int.one_mul]
      have hj := hv j
      cases hl : vals.lookup j with
      | none =>
        rw [hl] at hj
        simp only [hl, rowEval_var, ← hj]; omega
      | some rv =>
        rw [hl] at hj
        simp only [hl, ← hj]; omega

theorem substRow_eval (vals : List (Nat × Row)) (ρ ρ' : Nat → Int) (r : Row)
    (hv : ∀ j, ρ' j = match vals.lookup j with | some rv => rowEval ρ rv | none => ρ j) :
    rowEval ρ (substRow vals r) = rowEval ρ' r := by
  unfold substRow
  have h := substRowGo_eval vals ρ ρ' r.constant hv 0 r.coeff
  simpa [rowEval] using h

theorem evPure_ok {a x : α} {arr : Array EItem} {idx idx' : Nat}
    (h : (pure a : EV α) arr idx = .ok (x, idx')) : x = a ∧ idx' = idx := by
  injection h with h; injection h with h1 h2; exact ⟨h1.symm, h2.symm⟩

theorem evErr_ok {msg : String} {x : α} {arr : Array EItem} {idx idx' : Nat}
    (h : evErr msg arr idx = .ok (x, idx')) : False := by
  cases h

theorem evBind_ok {m : EV α} {f : α → EV β} {arr : Array EItem} {idx idx' : Nat} {b : β}
    (h : (m >>= f) arr idx = .ok (b, idx')) :
    ∃ a im, m arr idx = .ok (a, im) ∧ f a arr im = .ok (b, idx') := by
  change evBind m f arr idx = .ok (b, idx') at h
  unfold evBind at h
  cases hm : m arr idx with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem rowHolds_iff (ρ : Nat → Int) (r : Row) : r.holds ρ ↔ 0 ≤ rowEval ρ r := Iff.rfl

theorem entail_sound {facts : List Row} {goal : Row} {arr : Array EItem} {idx idx' : Nat} {ρ : Nat → Int}
    (h : entail facts goal arr idx = .ok ((), idx')) (hf : ∀ f ∈ facts, f.holds ρ) :
    goal.holds ρ := by
  unfold entail at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold Row.holds; rw [dot_allZero _ ρ hc.1]; omega
  · split at h
    · next hm =>
      obtain ⟨f, hfm, hsame⟩ := List.any_eq_true.mp hm
      rw [rowHolds_iff, ← rowSame_eq hsame]
      exact hf f hfm
    · obtain ⟨it, im, _, h2⟩ := evBind_ok h
      cases it with
      | live | dead _ _ | split _ | fold _ _ _ _ _ _ => exact (evErr_ok h2).elim
      | refute starts steps =>
        dsimp only at h2
        split at h2
        · next href =>
          exact Classical.byContradiction fun hng => by
            have hns : (rowNegStrict goal).holds ρ := by
              rw [rowHolds_iff, rowEval_negStrict]
              rw [rowHolds_iff] at hng; omega
            have hall : ∀ r ∈ rowNegStrict goal :: facts, r.holds ρ := by
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact hns
              · exact hf r hr
            exact refutes_sound _ _ _ href ρ hall
        · exact (evErr_ok h2).elim

theorem entailEq_sound {facts : List Row} {a b : Row} {arr : Array EItem} {idx idx' : Nat} {ρ : Nat → Int}
    (h : entailEq facts a b arr idx = .ok ((), idx')) (hf : ∀ f ∈ facts, f.holds ρ) :
    rowEval ρ a = rowEval ρ b := by
  unfold entailEq at h
  obtain ⟨⟨⟩, _, h1, h2⟩ := evBind_ok h
  have g1 := entail_sound h1 hf
  have g2 := entail_sound h2 hf
  rw [rowHolds_iff, rowEval_sub] at g1 g2
  omega

/-! ## 2. Specification Evaluation Monotonicity & Substitution -/

theorem evalList_mono {ev1 ev2 : SExpr → Option Val} (h : ∀ e v, ev1 e = some v → ev2 e = some v) :
    ∀ {e : SExpr} {vs : List Val}, evalList ev1 e = some vs → evalList ev2 e = some vs
  | .nil, _, hl => hl
  | .cons a rest, _, hl => by
    simp only [evalList] at hl ⊢
    cases ha : ev1 a with
    | none => rw [ha] at hl; cases hl
    | some va =>
      rw [ha] at hl
      cases hr : evalList ev1 rest with
      | none => rw [hr] at hl; cases hl
      | some vr =>
        rw [hr] at hl; rw [h a va ha, evalList_mono h hr]; exact hl
  | .num _, _, hl => by cases hl
  | .name _, _, hl => by cases hl
  | .bin _ _ _, _, hl => by cases hl
  | .ifx _ _ _, _, hl => by cases hl
  | .index _ _, _, hl => by cases hl
  | .call _ _, _, hl => by cases hl
  | .list _, _, hl => by cases hl
  | .letx _ _ _, _, hl => by cases hl
  | .each _ _ _ _, _, hl => by cases hl
  | .slice _ _ _, _, hl => by cases hl
  | .withx _ _, _, hl => by cases hl
  | .record _ _, _, hl => by cases hl
  | .field _ _, _, hl => by cases hl
  | .theNumber _ _ _ _ _, _, hl => by cases hl
  | .thePower _ _ _, _, hl => by cases hl

theorem evalEach_mono {ev1 ev2 : Int → Option Val} (h : ∀ i v, ev1 i = some v → ev2 i = some v) :
    ∀ {cnt : Nat} {i : Int} {vs : List Val}, evalEach ev1 cnt i = some vs → evalEach ev2 cnt i = some vs
  | 0, _, _, hl => hl
  | cnt + 1, i, _, hl => by
    simp only [evalEach] at hl ⊢
    cases ha : ev1 i with
    | none => rw [ha] at hl; cases hl
    | some va =>
      rw [ha] at hl
      cases hr : evalEach ev1 cnt (i + 1) with
      | none => rw [hr] at hl; cases hl
      | some vr =>
        rw [hr] at hl; rw [h i va ha, evalEach_mono h hr]; exact hl

theorem firstWith_mono {ev1 ev2 : Int → Option Val} (h : ∀ i v, ev1 i = some v → ev2 i = some v) :
    ∀ {l : List Int} {v : Val}, firstWith ev1 l = some v → firstWith ev2 l = some v
  | [], _, hl => by cases hl
  | n :: rest, _, hl => by
    simp only [firstWith] at hl ⊢
    cases hn : ev1 n with
    | none => rw [hn] at hl; cases hl
    | some vn =>
      rw [hn] at hl; rw [h n vn hn]
      cases vn with
      | bool b =>
        cases b
        · exact firstWith_mono h hl
        · exact hl
      | _ => cases hl

theorem evalSpec_mono (defs : List Def) :
    ∀ {f1 f2 : Nat} {env : List (String × Val)} {e : SExpr} {v : Val},
      f1 ≤ f2 → evalSpec defs f1 env e = some v → evalSpec defs f2 env e = some v
  | 0, _, _, _, _, _, h => by cases h
  | f1 + 1, f2 + 1, env, e, v, hle, h => by
    have hle' : f1 ≤ f2 := by omega
    have ih : ∀ env' e' v', evalSpec defs f1 env' e' = some v' → evalSpec defs f2 env' e' = some v' :=
      fun _ _ _ hx => evalSpec_mono defs hle' hx
    cases e with
    | num _ | name _ | nil | cons _ _ => exact h
    | bin op a b =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h
        cases hb : evalSpec defs f1 env b with
        | none => rw [hb] at h; cases h
        | some vb => rw [hb] at h; rw [ih _ _ _ ha, ih _ _ _ hb]; exact h
    | ifx c a b =>
      simp only [evalSpec] at h ⊢
      cases hc : evalSpec defs f1 env c with
      | none => rw [hc] at h; cases h
      | some vc =>
        rw [hc] at h; rw [ih _ _ _ hc]
        cases vc with
        | bool bl => cases bl <;> exact ih _ _ _ h
        | _ => cases h
    | index a i =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => simp [ha] at h
      | some va =>
        cases hi : evalSpec defs f1 env i with
        | none => simp [ha, hi] at h
        | some vi => simp only [ha, hi, ih _ _ _ ha, ih _ _ _ hi] at h ⊢; exact h
    | call fn args =>
      simp only [evalSpec] at h ⊢
      cases hl : evalList (evalSpec defs f1 env) args with
      | none => simp [hl] at h
      | some vs =>
        rw [hl] at h; rw [evalList_mono (fun e' v' hx => ih _ e' v' hx) hl]
        dsimp only at h ⊢
        split at h
        · next hlen => simp only [hlen, ↓reduceIte]; exact h
        · next hlen =>
          simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          split at h
          · next ho => simp only [ho, ↓reduceIte]; exact h
          · next ho =>
            simp only [ho, Bool.false_eq_true, ↓reduceIte]
            cases hd : findDef defs fn with
            | none => simp [hd] at h
            | some d =>
              rw [hd] at h; dsimp only at h ⊢
              split at h
              · next heq => simp only [heq, ↓reduceIte]; exact ih _ _ _ h
              · cases h
    | list items =>
      simp only [evalSpec] at h ⊢
      cases hl : evalList (evalSpec defs f1 env) items with
      | none => simp [hl] at h
      | some vs => rw [hl] at h; rw [evalList_mono (fun e' v' hx => ih _ e' v' hx) hl]; exact h
    | letx x rhs body =>
      simp only [evalSpec] at h ⊢
      cases hr : evalSpec defs f1 env rhs with
      | none => simp [hr] at h
      | some vr => rw [hr] at h; rw [ih _ _ _ hr]; exact ih _ _ _ h
    | each body x a b =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => simp [ha] at h
      | some va =>
        cases hb : evalSpec defs f1 env b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb, ih _ _ _ ha, ih _ _ _ hb] at h ⊢
          cases va <;> cases vb <;> try cases h
          rename_i lo hi
          cases he : evalEach (fun i => evalSpec defs f1 ((x, .int i) :: env) body) (hi - lo).toNat lo with
          | none => simp [he] at h
          | some vs =>
            have he2 := evalEach_mono (fun i v' hx => ih _ _ _ hx) he
            simp [he, he2] at h ⊢; exact h
    | slice a lo hi =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => simp [ha] at h
      | some va =>
        cases hlo : evalSpec defs f1 env lo with
        | none => simp [ha, hlo] at h
        | some vlo =>
          cases hhi : evalSpec defs f1 env hi with
          | none => simp [ha, hlo, hhi] at h
          | some vhi => simp only [ha, hlo, hhi, ih _ _ _ ha, ih _ _ _ hlo, ih _ _ _ hhi] at h ⊢; exact h
    | withx a puts =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => simp [ha] at h
      | some va =>
        cases hp : evalList (evalSpec defs f1 env) puts with
        | none => simp [ha, hp] at h
        | some vp =>
          simp only [ha, hp, ih _ _ _ ha, evalList_mono (fun e' v' hx => ih _ e' v' hx) hp] at h ⊢; exact h
    | record nms items =>
      simp only [evalSpec] at h ⊢
      cases hl : evalList (evalSpec defs f1 env) items with
      | none => simp [hl] at h
      | some vs => rw [hl] at h; rw [evalList_mono (fun e' v' hx => ih _ e' v' hx) hl]; exact h
    | field a fld =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => simp [ha] at h
      | some va => rw [ha] at h; rw [ih _ _ _ ha]; exact h
    | theNumber gr x a b cond =>
      simp only [evalSpec] at h ⊢
      cases ha : evalSpec defs f1 env a with
      | none => simp [ha] at h
      | some va =>
        cases hb : evalSpec defs f1 env b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb, ih _ _ _ ha, ih _ _ _ hb] at h ⊢
          cases va <;> cases vb <;> try cases h
          exact firstWith_mono (fun i v' hx => ih _ _ _ hx) h
    | thePower gr x cond =>
      simp only [evalSpec] at h ⊢
      exact firstWith_mono (fun i v' hx => ih _ _ _ hx) h

mutual
theorem substSimple_sound {defs : List Def} {env env2 : List (String × Val)} {sub : List (String × SExpr)}
    (hsub : ∀ x ex, sub.lookup x = some ex → ∀ v, env.lookup x = some v → Value defs env2 ex v) :
    ∀ {e e' : SExpr} {v : Val}, substSimple sub e = some e' → Value defs env e v → Value defs env2 e' v
  | .num k, e', v, hs, hv => by
    simp only [substSimple] at hs
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hs; subst hs
      obtain ⟨f, hf⟩ := hv
      cases f with
      | zero => cases hf
      | succ f' => exact ⟨f' + 1, hf⟩
    · simp only [hk, ↓reduceIte] at hs; cases hs
  | .name x, e', v, hs, hv => by
    simp only [substSimple] at hs
    obtain ⟨f, hf⟩ := hv
    cases f with
    | zero => cases hf
    | succ f' => exact hsub x e' hs v hf
  | .call fn args, e', v, hs, hv => by
    simp only [substSimple] at hs
    cases hargs : substSimpleArgs sub args with
    | none => rw [hargs] at hs; cases hs
    | some args' =>
      rw [hargs] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      obtain ⟨f, hf⟩ := hv
      cases f with
      | zero => cases hf
      | succ f' =>
        simp only [evalSpec] at hf
        cases hl : evalList (evalSpec defs f' env) args with
        | none => rw [hl] at hf; cases hf
        | some vs =>
          rw [hl] at hf
          obtain ⟨fa, hfa⟩ := substSimpleArgs_sound hsub hargs hl
          let fmax := max f' fa
          have hfa' := evalList_mono (fun a va ha => evalSpec_mono defs (Nat.le_max_right f' fa) ha) hfa
          refine ⟨fmax + 1, ?_⟩
          simp only [evalSpec]
          rw [hfa']
          dsimp only at hf ⊢
          split at hf
          · next hlen => simp only [hlen, ↓reduceIte]; exact hf
          · next hlen =>
            simp only [hlen, Bool.false_eq_true, ↓reduceIte]
            split at hf
            · next ho => simp only [ho, ↓reduceIte]; exact hf
            · next ho =>
              simp only [ho, Bool.false_eq_true, ↓reduceIte]
              cases hd : findDef defs fn with
              | none => simp [hd] at hf
              | some d =>
                rw [hd] at hf; dsimp only at hf ⊢
                split at hf
                · next heq => simp only [heq, ↓reduceIte]; exact evalSpec_mono defs (Nat.le_max_left f' fa) hf
                · cases hf
  | .bin _ _ _, _, _, hs, _ => by cases hs
  | .ifx _ _ _, _, _, hs, _ => by cases hs
  | .index _ _, _, _, hs, _ => by cases hs
  | .list _, _, _, hs, _ => by cases hs
  | .nil, _, _, hs, _ => by cases hs
  | .cons _ _, _, _, hs, _ => by cases hs
  | .letx _ _ _, _, _, hs, _ => by cases hs
  | .each _ _ _ _, _, _, hs, _ => by cases hs
  | .slice _ _ _, _, _, hs, _ => by cases hs
  | .withx _ _, _, _, hs, _ => by cases hs
  | .record _ _, _, _, hs, _ => by cases hs
  | .field _ _, _, _, hs, _ => by cases hs
  | .theNumber _ _ _ _ _, _, _, hs, _ => by cases hs
  | .thePower _ _ _, _, _, hs, _ => by cases hs

theorem substSimpleArgs_sound {defs : List Def} {env env2 : List (String × Val)} {sub : List (String × SExpr)}
    (hsub : ∀ x ex, sub.lookup x = some ex → ∀ v, env.lookup x = some v → Value defs env2 ex v) :
    ∀ {args args' : SExpr} {f : Nat} {vs : List Val},
      substSimpleArgs sub args = some args' →
      evalList (evalSpec defs f env) args = some vs →
      ∃ f2, evalList (evalSpec defs f2 env2) args' = some vs
  | .nil, args', _, vs, hs, hl => by
    simp only [substSimpleArgs, Option.some.injEq] at hs; subst hs
    simp only [evalList, Option.some.injEq] at hl; subst hl
    exact ⟨1, rfl⟩
  | .cons a rest, args', f, vs, hs, hl => by
    simp only [substSimpleArgs] at hs
    cases ha : substSimple sub a with
    | none => rw [ha] at hs; cases hs
    | some a' =>
      rw [ha] at hs
      cases hr : substSimpleArgs sub rest with
      | none => rw [hr] at hs; cases hs
      | some rest' =>
        rw [hr] at hs; simp only [Option.some.injEq] at hs; subst hs
        simp only [evalList] at hl
        cases eva : evalSpec defs f env a with
        | none => rw [eva] at hl; cases hl
        | some va =>
          rw [eva] at hl
          cases evr : evalList (evalSpec defs f env) rest with
          | none => rw [evr] at hl; cases hl
          | some vr =>
            rw [evr] at hl; simp only [Option.some.injEq] at hl; subst hl
            obtain ⟨f1, hf1⟩ := substSimple_sound hsub ha ⟨f, eva⟩
            obtain ⟨f2, hf2⟩ := substSimpleArgs_sound hsub hr evr
            refine ⟨max f1 f2, ?_⟩
            simp only [evalList, evalSpec_mono defs (Nat.le_max_left f1 f2) hf1,
              evalList_mono (fun e' v' hx => evalSpec_mono defs (Nat.le_max_right f1 f2) hx) hf2]
  | .num _, _, _, _, hs, _ => by cases hs
  | .name _, _, _, _, hs, _ => by cases hs
  | .bin _ _ _, _, _, _, hs, _ => by cases hs
  | .ifx _ _ _, _, _, _, hs, _ => by cases hs
  | .index _ _, _, _, _, hs, _ => by cases hs
  | .call _ _, _, _, _, hs, _ => by cases hs
  | .list _, _, _, _, hs, _ => by cases hs
  | .letx _ _ _, _, _, _, hs, _ => by cases hs
  | .each _ _ _ _, _, _, _, hs, _ => by cases hs
  | .slice _ _ _, _, _, _, hs, _ => by cases hs
  | .withx _ _, _, _, _, hs, _ => by cases hs
  | .record _ _, _, _, _, hs, _ => by cases hs
  | .field _ _, _, _, _, hs, _ => by cases hs
  | .theNumber _ _ _ _ _, _, _, _, hs, _ => by cases hs
  | .thePower _ _ _, _, _, _, hs, _ => by cases hs
end

mutual
theorem substSimple_bounded {n : Nat} {sub : List (String × SExpr)}
    (hsub : ∀ p ∈ sub, sexprBounded n [] p.2 = true ∧ noSymBinders p.2 = true) :
    ∀ {e e' : SExpr}, substSimple sub e = some e' → sexprBounded n [] e' = true ∧ noSymBinders e' = true
  | .num k, e', hs => by
    simp only [substSimple] at hs
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hs; subst hs; simp [sexprBounded, noSymBinders, hk]
    · simp only [hk, ↓reduceIte] at hs; cases hs
  | .name x, e', hs => by
    simp only [substSimple] at hs
    exact hsub (x, e') (SoundExecFold.lookup_mem_pair hs)
  | .call fn args, e', hs => by
    simp only [substSimple] at hs
    cases hargs : substSimpleArgs sub args with
    | none => rw [hargs] at hs; cases hs
    | some args' =>
      rw [hargs] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
      simp only [sexprBounded, noSymBinders]
      exact substSimpleArgs_bounded hsub hargs
  | .bin _ _ _, _, hs | .ifx _ _ _, _, hs | .index _ _, _, hs | .list _, _, hs | .nil, _, hs
  | .cons _ _, _, hs | .letx _ _ _, _, hs | .each _ _ _ _, _, hs | .slice _ _ _, _, hs
  | .withx _ _, _, hs | .record _ _, _, hs | .field _ _, _, hs | .theNumber _ _ _ _ _, _, hs
  | .thePower _ _ _, _, hs => by cases hs

theorem substSimpleArgs_bounded {n : Nat} {sub : List (String × SExpr)}
    (hsub : ∀ p ∈ sub, sexprBounded n [] p.2 = true ∧ noSymBinders p.2 = true) :
    ∀ {args args' : SExpr}, substSimpleArgs sub args = some args' →
      sexprBounded n [] args' = true ∧ noSymBinders args' = true
  | .nil, args', hs => by simp only [substSimpleArgs, Option.some.injEq] at hs; subst hs; exact ⟨rfl, rfl⟩
  | .cons a rest, args', hs => by
    simp only [substSimpleArgs] at hs
    cases ha : substSimple sub a with
    | none => rw [ha] at hs; cases hs
    | some a' =>
      rw [ha] at hs
      cases hr : substSimpleArgs sub rest with
      | none => rw [hr] at hs; cases hs
      | some rest' =>
        rw [hr] at hs; simp only [Option.some.injEq] at hs; subst hs
        obtain ⟨hb1, hn1⟩ := substSimple_bounded hsub ha
        obtain ⟨hb2, hn2⟩ := substSimpleArgs_bounded hsub hr
        simp [sexprBounded, noSymBinders, hb1, hb2, hn1, hn2]
  | .num _, _, hs | .name _, _, hs | .bin _ _ _, _, hs | .ifx _ _ _, _, hs | .index _ _, _, hs
  | .call _ _, _, hs | .list _, _, hs | .letx _ _ _, _, hs | .each _ _ _ _, _, hs | .slice _ _ _, _, hs
  | .withx _ _, _, hs | .record _ _, _, hs | .field _ _, _, hs | .theNumber _ _ _ _ _, _, hs
  | .thePower _ _ _, _, hs => by cases hs
end

/-! ## 3. Concrete Invariant `EHolds` -/

def flagHolds (ρ : Nat → Int) : EFlag → Bool → Prop
  | .unknown, _ => True
  | .eq a b, fl => fl = decide (rowEval ρ a = rowEval ρ b)
  | .below a b, fl => fl = decide (rowEval ρ a < rowEval ρ b)

def stdoutHolds (defs : List Def) (input : List Byte) (ρ : Nat → Int)
    (run : Option (SExpr × Nat × Row)) (out : List Byte) : Prop :=
  match run with
  | none => out = []
  | some (ex, sz, sent) =>
    ∃ bs : List Nat,
      Value defs [("stdin", .bytes (input.map (·.val)))] ex (.bytes bs) ∧
      bs.length = sz ∧
      0 ≤ rowEval ρ sent ∧ (rowEval ρ sent).toNat ≤ sz ∧
      out.map (·.val) = bs.take (rowEval ρ sent).toNat

def SpanHolds (defs : List Def) (input : List Byte) (s0 s : State) (ρ : Nat → Int) (n : Nat) : FrameSpan → Prop
  | .stdinSlice off st ln =>
    -(s0.reg RSP : Int) ≤ off ∧ off ≤ 0 ∧
    0 ≤ rowEval ρ st ∧ 0 ≤ rowEval ρ ln ∧
    (rowEval ρ st).toNat + (rowEval ρ ln).toNat ≤ input.length ∧
    off + rowEval ρ ln ≤ 0 ∧
    ∀ j, j < (rowEval ρ ln).toNat →
      s.mem ((s0.reg RSP : Int) + off + (j : Int)).toNat = input.getD ((rowEval ρ st).toNat + j) 0
  | .specBytes off sz ex =>
    -(s0.reg RSP : Int) ≤ off ∧ off + (sz : Int) ≤ 0 ∧
    ∃ bs : List Nat,
      Value defs (SoundExecFold.symEnv input ρ n) ex (.bytes bs) ∧
      bs.length = sz ∧
      ∀ j, j < sz → (s.mem ((s0.reg RSP : Int) + off + (j : Int)).toNat).val = bs.getD j 0

structure EHolds (spec : ExecSpec) (defs : List Def) (input : List Byte) (s0 : State)
    (ρ : Nat → Int) (sym : ESym) (s : State) (io : IoState) : Prop where
  v0 : ρ 0 = (s0.reg RSP : Int)
  v1 : ρ 1 = (input.length : Int)
  spFit : spec.stack ≤ s0.reg RSP ∧ s0.reg RSP < M64
  small : ∀ r, s.reg r < M64
  data : s.data = s0.data
  outFrame : ∀ a, inExecFrame spec.stack s0 a = false → s.mem a = s0.mem a
  spBounds : -(spec.stack : Int) ≤ sym.spOff ∧ sym.spOff ≤ 0
  spEq : (s.reg RSP : Int) = (s0.reg RSP : Int) + sym.spOff
  regs : ∀ r rv, sym.reg.lookup r = some rv → (s.reg r : Int) = rowEval ρ rv
  byteRegs : ∀ r idxR, sym.byteReg.lookup r = some idxR →
    0 ≤ rowEval ρ idxR ∧ (rowEval ρ idxR).toNat < input.length ∧
    s.reg r % 256 = (input.getD (rowEval ρ idxR).toNat 0).val
  facts : ∀ f ∈ sym.facts, f.holds ρ
  zf : flagHolds ρ sym.zf s.zf
  cf : flagHolds ρ sym.cf s.cf
  failed : io.failed = sym.failed
  stdinPos : 0 ≤ rowEval ρ sym.stdinPos ∧ (rowEval ρ sym.stdinPos).toNat ≤ input.length ∧
             io.stdin = input.drop (rowEval ρ sym.stdinPos).toNat
  stdinEof : sym.stdinEof = true → rowEval ρ sym.stdinPos = (input.length : Int)
  stdout : stdoutHolds defs input ρ sym.stdoutRun io.stdout
  spans : ∀ sp ∈ sym.spans, SpanHolds defs input s0 s ρ sym.nvars sp

/-! ## 4. Helper Lemmas on `allowed`, `Loaded`, `inExecFrame`, `readBytes`, `storeBytes` -/

theorem allowed_of_forall {p : Nat → Bool} {a : Nat} :
    ∀ n, (∀ k, k < n → p (a + k) = true) → allowed p a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [allowed, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allowed_of_forall n fun k hk => ?_⟩
    rw [show a + 1 + k = a + (k + 1) by omega]
    exact h (k + 1) (by omega)

theorem allowed_execWrite {stack : Nat} {pieces : List Piece} {s0 : State} {a n : Nat}
    (hlo : s0.reg RSP - stack ≤ a) (hhi : a + n ≤ s0.reg RSP) :
    allowed (execPerm stack pieces s0).write a n = true :=
  allowed_of_forall n fun k hk => by
    simp only [execPerm, inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem allowed_execRead {stack : Nat} {pieces : List Piece} {s0 : State} {a n : Nat}
    (hlo : s0.reg RSP - stack ≤ a) (hhi : a + n ≤ s0.reg RSP) :
    allowed (execPerm stack pieces s0).read a n = true :=
  allowed_of_forall n fun k hk => by
    simp only [execPerm, inExecFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; omega

theorem loaded_of_outFrame {world : List Program} {pieces : List Piece} {stack : Nat} {s0 s : State}
    (hload : Loaded pieces s0) (hclr : ExecClear world pieces stack s0)
    (hdata : s.data = s0.data) (hmem : ∀ a, inExecFrame stack s0 a = false → s.mem a = s0.mem a) :
    Loaded pieces s := by
  intro k pc hpc
  obtain ⟨hfit, hal, hbytes⟩ := hload k pc hpc
  rw [hdata]
  refine ⟨hfit, hal, fun j hj => ?_⟩
  have hfix : Fixed world pieces s0 (s0.data k + j) := by
    left
    unfold inPieces
    rw [List.any_eq_true]
    refine ⟨(pc, k), ?_, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
    have hlt : k < pieces.length := by
      cases hk : (decide (k < pieces.length)) with
      | true => exact of_decide_eq_true hk
      | false =>
        have hge : pieces.length ≤ k := by have := of_decide_eq_false hk; omega
        rw [List.getElem?_eq_none hge] at hpc; cases hpc
    have hget : (pieces.zipIdx)[k]? = some (pc, k) := by
      simp [List.getElem?_zipIdx, hpc]
    exact List.mem_of_getElem? hget
  rw [hmem _ (hclr _ hfix)]
  exact hbytes j hj

theorem lookup_filter_ne {α : Type} {l : List (Nat × α)} {r k : Nat} (hne : k ≠ r) :
    (l.filter fun p => p.1 != r).lookup k = l.lookup k := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filter, List.lookup]
    by_cases hp : p.1 = r
    · subst hp
      have hbf : (p.1 != p.1) = false := by simp
      have hkf : (k == p.1) = false := beq_false_of_ne hne
      simp [hbf, hkf, ih]
    · have hbt : (p.1 != r) = true := bne_iff_ne.mpr hp
      simp only [hbt, List.lookup]
      split
      · rfl
      · exact ih

theorem lookup_setReg {l : List (Nat × Row)} {r k : Nat} {v : Row} :
    ((r, v) :: l.filter fun p => p.1 != r).lookup k = if k == r then some v else l.lookup k := by
  by_cases h : k = r
  · subst h; simp [List.lookup]
  · simp [List.lookup, beq_false_of_ne h, lookup_filter_ne h]

/-! ## 5. Pure Instruction Step Soundness -/

theorem flagVal_regOf_none {bind : Bind} {s : State} {n : String} {r : Nat}
    (hr : regOf bind n = some r) : flagVal s n = none := by
  unfold regOf at hr
  split at hr
  · next hreg =>
    unfold isRegisterLetter at hreg
    simp only [Bool.or_eq_true, beq_iff_eq] at hreg
    rcases hreg with ((rfl | rfl) | rfl) | rfl <;> rfl
  · unfold flagVal
    by_cases h1 : n == "zf"
    · rw [beq_iff_eq.mp h1] at hr; simp [regIndex, indexOf, regNames, regNamesArm] at hr
    · by_cases h2 : n == "nzf"
      · rw [beq_iff_eq.mp h2] at hr; simp [regIndex, indexOf, regNames, regNamesArm] at hr
      · by_cases h3 : n == "cf"
        · rw [beq_iff_eq.mp h3] at hr; simp [regIndex, indexOf, regNames, regNamesArm] at hr
        · by_cases h4 : n == "ncf"
          · rw [beq_iff_eq.mp h4] at hr; simp [regIndex, indexOf, regNames, regNamesArm] at hr
          · by_cases h5 : n == "hi"
            · rw [beq_iff_eq.mp h5] at hr; simp [regIndex, indexOf, regNames, regNamesArm] at hr
            · by_cases h6 : n == "nhi"
              · rw [beq_iff_eq.mp h6] at hr; simp [regIndex, indexOf, regNames, regNamesArm] at hr
              · simp [h1, h2, h3, h4, h5, h6]

theorem evalNum_eq {perm : Perm} {bind : Bind} {s : State} {e : Expr} {k : Nat}
    (h : evalNum bind e = some k) : value perm bind s e = some k ∧ k < M64 := by
  cases e with
  | number n =>
    simp only [evalNum] at h
    split at h
    · next hlt => injection h with h; subst h; exact ⟨rfl, hlt⟩
    · cases h
  | name n =>
    simp only [evalNum] at h
    split at h
    · next hnl =>
      cases hl : bind.lookup n with
      | none => simp [hl] at h
      | some t =>
        cases hr : readInt t with
        | none => simp [hl, hr] at h
        | some ki =>
          simp only [hl, hr, Option.map_some, Option.some.injEq] at h; subst h
          refine ⟨by simp [value, hnl, hl, hr], ?_⟩
          have hm : 0 ≤ ki % (M64 : Int) ∧ ki % (M64 : Int) < (M64 : Int) :=
            ⟨Int.emod_nonneg ki (by decide), Int.emod_lt_of_pos ki (by decide)⟩
          omega
    · cases h
  | _ => cases h

theorem value_prim1 {perm : Perm} {bind : Bind} {s : State} {f : String} {a : Expr} {xa : Nat}
    (hm : memSize f = none) (hd : (f == "data") = false) (ha : value perm bind s a = some xa) :
    value perm bind s (.call f [a]) = prim f [xa] := by
  simp [value, values, ha, hm, hd]

theorem value_prim2 {perm : Perm} {bind : Bind} {s : State} {f : String} {a b : Expr} {xa xb : Nat}
    (hm : memSize f = none) (hd : (f == "data") = false)
    (ha : value perm bind s a = some xa) (hb : value perm bind s b = some xb) :
    value perm bind s (.call f [a, b]) = prim f [xa, xb] := by
  simp [value, values, ha, hb, hm, hd]

theorem stepValue_sound {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 s : State}
    {io : IoState} {ρ : Nat → Int} {sym : ESym} {perm : Perm} {bind : Bind}
    (H : EHolds spec defs input s0 ρ sym s io) :
    ∀ {e : Expr} {arr : Array EItem} {idx idx' : Nat} {vr : Option Row} {vf : EFlag},
      stepValue bind sym e arr idx = .ok ((vr, vf), idx') →
      ∃ x, value perm bind s e = some x ∧ x < M64 ∧
        (∀ r, vr = some r → (x : Int) = rowEval ρ r) ∧
        flagHolds ρ vf (x != 0)
  | .number n, arr, idx, idx', vr, vf, h => by
    simp only [stepValue] at h
    split at h
    · next hlt =>
      obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
      refine ⟨n, rfl, hlt, ?_, trivial⟩
      intro r hr; injection hr with hr; subst hr; simp [rowEval_const]
    · exact (evErr_ok h).elim
  | .name n, arr, idx, idx', vr, vf, h => by
    simp only [stepValue] at h
    split at h
    · exact (evErr_ok h).elim
    · split at h
      · next hnl =>
        cases hl : bind.lookup n with
        | none => simp only [hl] at h; exact (evErr_ok h).elim
        | some t =>
          cases hr : readInt t with
          | none => simp only [hl, hr] at h; exact (evErr_ok h).elim
          | some ki =>
            simp only [hl, hr] at h
            obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hvr hvf; subst hvr hvf
            have hm : 0 ≤ ki % (M64 : Int) ∧ ki % (M64 : Int) < (M64 : Int) :=
              ⟨Int.emod_nonneg ki (by decide), Int.emod_lt_of_pos ki (by decide)⟩
            refine ⟨(ki % (M64 : Int)).toNat, by simp [value, hnl, hl, hr], by omega, ?_, trivial⟩
            intro r hr'; injection hr' with hr'; subst hr'
            rw [rowEval_const]; omega
      · next hnnl =>
        cases hro : regOf bind n with
        | none => simp only [hro] at h; exact (evErr_ok h).elim
        | some r =>
          simp only [hro] at h
          obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hvr hvf; subst hvr hvf
          refine ⟨s.reg r, by simp [value, hnnl, flagVal_regOf_none hro, hro], H.small r, ?_, trivial⟩
          intro row hrow
          exact H.regs r row hrow
  | .lane _ _, _, _, _, _, _, h => by unfold stepValue at h; exact (evErr_ok h).elim
  | .call f args, arr, idx, idx', vr, vf, h => by
    unfold stepValue at h
    by_cases hf1 : f == "low32"
    · simp only [hf1, ↓reduceIte] at h
      have hfn : f = "low32" := beq_iff_eq.mp hf1; subst hfn
      match args with
      | [a] =>
        obtain ⟨⟨vra, _⟩, ia, ha, h⟩ := evBind_ok h
        obtain ⟨xa, hva, _, hreq, _⟩ := stepValue_sound H ha
        have hlt32 : xa % 2 ^ 32 < M64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        have hv32 : value perm bind s (.call "low32" [a]) = some (xa % 2 ^ 32) := by
          rw [value_prim1 (by decide) (by decide) hva]; rfl
        cases vra with
        | none =>
          obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
          exact ⟨xa % 2 ^ 32, hv32, hlt32, (fun _ hc => nomatch hc), trivial⟩
        | some ra =>
          obtain ⟨⟨⟩, i1, he1, h⟩ := evBind_ok h
          obtain ⟨⟨⟩, i2, he2, h⟩ := evBind_ok h
          obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
          have g1 := entail_sound he1 H.facts
          have g2 := entail_sound he2 H.facts
          rw [rowHolds_iff] at g1
          rw [rowHolds_iff, rowEval_sub, rowEval_const] at g2
          have hxa_eq := hreq ra rfl
          refine ⟨xa % 2 ^ 32, hv32, hlt32, ?_, trivial⟩
          intro r hr'; injection hr' with hr'; subst hr'
          have hmod : xa % 2 ^ 32 = xa := Nat.mod_eq_of_lt (by omega)
          omega
      | [] | _ :: _ :: _ => exact (evErr_ok h).elim
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hf2 : f == "add64"
      · simp only [hf2, ↓reduceIte] at h
        have hfn : f = "add64" := beq_iff_eq.mp hf2; subst hfn
        match args with
        | [a, b] =>
          obtain ⟨⟨vra, _⟩, ia, ha, h⟩ := evBind_ok h
          obtain ⟨⟨vrb, _⟩, ib, hb, h⟩ := evBind_ok h
          obtain ⟨xa, hva, _, hreqa, _⟩ := stepValue_sound H ha
          obtain ⟨xb, hvb, _, hreqb, _⟩ := stepValue_sound H hb
          have hvadd : value perm bind s (.call "add64" [a, b]) = some ((xa + xb) % M64) := by
            rw [value_prim2 (by decide) (by decide) hva hvb]; rfl
          cases vra with
          | none =>
            obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
            exact ⟨(xa + xb) % M64, hvadd, Nat.mod_lt _ (by decide), (fun _ hc => nomatch hc), trivial⟩
          | some ra =>
            cases vrb with
            | none =>
              obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
              exact ⟨(xa + xb) % M64, hvadd, Nat.mod_lt _ (by decide), (fun _ hc => nomatch hc), trivial⟩
            | some rb =>
              obtain ⟨⟨⟩, i1, he1, h⟩ := evBind_ok h
              obtain ⟨⟨⟩, i2, he2, h⟩ := evBind_ok h
              obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
              have g1 := entail_sound he1 H.facts
              have g2 := entail_sound he2 H.facts
              rw [rowHolds_iff, rowEval_add] at g1
              rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_add] at g2
              have hae := hreqa ra rfl; have hbe := hreqb rb rfl
              refine ⟨(xa + xb) % M64, hvadd, Nat.mod_lt _ (by decide), ?_, trivial⟩
              intro r hr'; injection hr' with hr'; subst hr'
              rw [rowEval_add, Nat.mod_eq_of_lt (by omega)]; omega
        | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
      · simp only [hf2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf3 : f == "sub64"
        · simp only [hf3, ↓reduceIte] at h
          have hfn : f = "sub64" := beq_iff_eq.mp hf3; subst hfn
          match args with
          | [a, b] =>
            obtain ⟨⟨vra, _⟩, ia, ha, h⟩ := evBind_ok h
            obtain ⟨⟨vrb, _⟩, ib, hb, h⟩ := evBind_ok h
            obtain ⟨xa, hva, _, hreqa, _⟩ := stepValue_sound H ha
            obtain ⟨xb, hvb, hxb, hreqb, _⟩ := stepValue_sound H hb
            have hvsub : value perm bind s (.call "sub64" [a, b]) = some ((xa + (M64 - xb % M64)) % M64) := by
              rw [value_prim2 (by decide) (by decide) hva hvb]; rfl
            cases vra with
            | none =>
              obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
              exact ⟨_, hvsub, Nat.mod_lt _ (by decide), (fun _ hc => nomatch hc), trivial⟩
            | some ra =>
              cases vrb with
              | none =>
                obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                exact ⟨_, hvsub, Nat.mod_lt _ (by decide), (fun _ hc => nomatch hc), trivial⟩
              | some rb =>
                obtain ⟨⟨⟩, i1, he1, h⟩ := evBind_ok h
                obtain ⟨⟨⟩, i2, he2, h⟩ := evBind_ok h
                obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                have g1 := entail_sound he1 H.facts
                have g2 := entail_sound he2 H.facts
                rw [rowHolds_iff, rowEval_sub] at g1
                rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_sub] at g2
                have hae := hreqa ra rfl; have hbe := hreqb rb rfl
                refine ⟨_, hvsub, Nat.mod_lt _ (by decide), ?_, trivial⟩
                intro r hr'; injection hr' with hr'; subst hr'
                have hbm : xb % M64 = xb := Nat.mod_eq_of_lt hxb
                rw [hbm, rowEval_sub]
                have hwrap : (xa + (M64 - xb)) % M64 = xa - xb := by
                  have hge : xb ≤ xa := by omega
                  rw [show xa + (M64 - xb) = (xa - xb) + M64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hwrap]; omega
          | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
        · simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hf4 : f == "at"
          · simp only [hf4, ↓reduceIte] at h
            have hfn : f = "at" := beq_iff_eq.mp hf4; subst hfn
            match args with
            | [b, n] =>
              obtain ⟨⟨vrb, _⟩, ib, hb, h⟩ := evBind_ok h
              obtain ⟨xb, hvb, hxb, hreqb, _⟩ := stepValue_sound H hb
              cases hn : evalNum bind n with
              | none =>
                rw [hn] at h; cases vrb <;> exact (evErr_ok h).elim
              | some k =>
                rw [hn] at h
                obtain ⟨hvn, hkl⟩ := evalNum_eq (perm := perm) (s := s) hn
                have hvat : value perm bind s (.call "at" [b, n]) = some ((xb + k) % M64) := by
                  rw [value_prim2 (by decide) (by decide) hvb hvn]; rfl
                cases vrb with
                | none =>
                  obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                  exact ⟨(xb + k) % M64, hvat, Nat.mod_lt _ (by decide), (fun _ hc => nomatch hc), trivial⟩
                | some rb =>
                  obtain ⟨⟨⟩, i1, he1, h⟩ := evBind_ok h
                  obtain ⟨⟨⟩, i2, he2, h⟩ := evBind_ok h
                  obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                  have g1 := entail_sound he1 H.facts
                  have g2 := entail_sound he2 H.facts
                  rw [rowHolds_iff, rowEval_add, rowEval_const] at g1
                  rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_add, rowEval_const] at g2
                  have hbe := hreqb rb rfl
                  refine ⟨(xb + k) % M64, hvat, Nat.mod_lt _ (by decide), ?_, trivial⟩
                  intro r hr'; injection hr' with hr'; subst hr'
                  rw [rowEval_add, rowEval_const]
                  by_cases hks : k < 2 ^ 63
                  · simp only [hks, ↓reduceIte] at g1 g2 ⊢
                    have hlt64 : xb + k < M64 := by omega
                    rw [Nat.mod_eq_of_lt hlt64]; omega
                  · simp only [hks, ↓reduceIte] at g1 g2 ⊢
                    have hwrap : (xb + k) % M64 = xb + k - M64 := by
                      have hge : M64 ≤ xb + k := by omega
                      have hlt64 : xb + k - M64 < M64 := by omega
                      have hm := Nat.add_mod_right (xb + k - M64) M64
                      rw [show (xb + k - M64) + M64 = xb + k by omega] at hm
                      rw [hm, Nat.mod_eq_of_lt hlt64]
                    rw [hwrap]; omega
            | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
          · simp only [hf4, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hf5 : f == "equal"
            · simp only [hf5, ↓reduceIte] at h
              have hfn : f = "equal" := beq_iff_eq.mp hf5; subst hfn
              match args with
              | [a, b] =>
                obtain ⟨⟨vra, _⟩, ia, ha, h⟩ := evBind_ok h
                obtain ⟨⟨vrb, _⟩, ib, hb, h⟩ := evBind_ok h
                obtain ⟨xa, hva, hxa, hreqa, _⟩ := stepValue_sound H ha
                obtain ⟨xb, hvb, hxb, hreqb, _⟩ := stepValue_sound H hb
                have hres : value perm bind s (.call "equal" [a, b]) = some (if xa % M64 = xb % M64 then 1 else 0) := by
                  rw [value_prim2 (by decide) (by decide) hva hvb]; rfl
                have hlt : (if xa % M64 = xb % M64 then 1 else 0) < M64 := by split <;> decide
                cases vra with
                | none =>
                  obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                  exact ⟨_, hres, hlt, (fun _ hc => nomatch hc), trivial⟩
                | some ra =>
                  cases vrb with
                  | none =>
                    obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                    exact ⟨_, hres, hlt, (fun _ hc => nomatch hc), trivial⟩
                  | some rb =>
                    obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                    refine ⟨_, hres, hlt, (fun _ hc => nomatch hc), ?_⟩
                    simp only [flagHolds, Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hxb]
                    have hae := hreqa ra rfl; have hbe := hreqb rb rfl
                    by_cases heq : xa = xb <;> simp [heq] <;> omega
              | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
            · simp only [hf5, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hf6 : f == "below"
              · simp only [hf6, ↓reduceIte] at h
                have hfn : f = "below" := beq_iff_eq.mp hf6; subst hfn
                match args with
                | [a, b] =>
                  obtain ⟨⟨vra, _⟩, ia, ha, h⟩ := evBind_ok h
                  obtain ⟨⟨vrb, _⟩, ib, hb, h⟩ := evBind_ok h
                  obtain ⟨xa, hva, hxa, hreqa, _⟩ := stepValue_sound H ha
                  obtain ⟨xb, hvb, hxb, hreqb, _⟩ := stepValue_sound H hb
                  have hres : value perm bind s (.call "below" [a, b]) = some (if xa % M64 < xb % M64 then 1 else 0) := by
                    rw [value_prim2 (by decide) (by decide) hva hvb]; rfl
                  have hlt : (if xa % M64 < xb % M64 then 1 else 0) < M64 := by split <;> decide
                  cases vra with
                  | none =>
                    obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                    exact ⟨_, hres, hlt, (fun _ hc => nomatch hc), trivial⟩
                  | some ra =>
                    cases vrb with
                    | none =>
                      obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                      exact ⟨_, hres, hlt, (fun _ hc => nomatch hc), trivial⟩
                    | some rb =>
                      obtain ⟨hpair, _⟩ := evPure_ok h; injection hpair with hr hf; subst hr hf
                      refine ⟨_, hres, hlt, (fun _ hc => nomatch hc), ?_⟩
                      simp only [flagHolds, Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hxb]
                      have hae := hreqa ra rfl; have hbe := hreqb rb rfl
                      by_cases hlt' : xa < xb <;> simp [hlt'] <;> omega
                | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
              · simp only [hf6, Bool.false_eq_true, ↓reduceIte] at h
                exact (evErr_ok h).elim

private theorem lookup_filter_eq_none {α : Type} (l : List (Nat × α)) (k : Nat) :
    (l.filter fun p => p.1 != k).lookup k = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filter]
    by_cases hp : p.1 = k
    · subst hp; simp [ih]
    · have hbt : (p.1 != k) = true := bne_iff_ne.mpr hp
      simp [hbt, List.lookup, beq_false_of_ne (Ne.symm hp), ih]

private theorem byteRegs_after_setReg {input : List Byte} {ρ : Nat → Int} {s : State}
    {br : List (Nat × Row)} {r x : Nat}
    (hbr : ∀ k idxR, br.lookup k = some idxR →
      0 ≤ rowEval ρ idxR ∧ (rowEval ρ idxR).toNat < input.length ∧
      s.reg k % 256 = (input.getD (rowEval ρ idxR).toNat 0).val) :
    ∀ k idxR, (br.filter fun p => p.1 != r).lookup k = some idxR →
      0 ≤ rowEval ρ idxR ∧ (rowEval ρ idxR).toNat < input.length ∧
      (setReg s r x).reg k % 256 = (input.getD (rowEval ρ idxR).toNat 0).val := by
  intro k idxR hlk
  by_cases hkr : k = r
  · subst hkr; rw [lookup_filter_eq_none] at hlk; cases hlk
  · rw [lookup_filter_ne hkr] at hlk
    simp only [setReg, if_neg hkr]; exact hbr k idxR hlk

private theorem findStdinCovering_mem {s : ESym} {off sOff : Int} {st ln : Row}
    (h : findStdinCovering s off = some (sOff, st, ln)) :
    FrameSpan.stdinSlice sOff st ln ∈ s.spans ∧ sOff ≤ off := by
  unfold findStdinCovering at h
  obtain ⟨l1, sp, l2, hspEq, hspf, _⟩ := List.findSome?_eq_some_iff.mp h
  cases sp with
  | specBytes _ _ _ => simp at hspf
  | stdinSlice o' s' l' =>
    simp only at hspf
    by_cases hle : o' ≤ off
    · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspf
      obtain ⟨rfl, rfl, rfl⟩ := hspf
      exact ⟨by rw [hspEq]; simp, hle⟩
    · simp only [hle, ↓reduceIte] at hspf; cases hspf

theorem stepStmt_sound {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 s : State}
    {io : IoState} {ρ : Nat → Int} {sym sym' : ESym} {perm : Perm} {bind : Bind} {base u : Nat}
    {st : Stmt} {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io)
    (hpermR : ∀ a, inExecFrame spec.stack s0 a = true → perm.read a = true)
    (hpermW : ∀ a, inExecFrame spec.stack s0 a = true → perm.write a = true)
    (h : stepStmt spec bind sym st arr idx = .ok (sym', idx')) :
    st ≠ .ret ∧ (∀ r, st ≠ .retLink r) ∧
    ∃ s', execStmt perm bind base u s st = some s' ∧
      s'.rip = s.rip ∧
      EHolds spec defs input s0 ρ sym' (noted bind s st s') io := by
  cases st with
  | nothing =>
    obtain ⟨hs, _⟩ := evPure_ok h; subst hs
    refine ⟨(fun x => nomatch x), (fun _ x => nomatch x), s, rfl, rfl, ?_⟩
    exact ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
           H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
  | set place v =>
    have hsetNameGeneral : ∀ (dst : String),
        (do
          let (vr, vf) ← stepValueOrUnk bind sym v
          if dst == "zf" then pure { sym with zf := vf }
          else if dst == "cf" then pure { sym with cf := vf }
          else
            match regOf bind dst with
            | some r =>
              if r == RSP then
                match vr with
                | some row =>
                  match rowSpOff row with
                  | some off =>
                    if -(spec.stack : Int) ≤ off && off ≤ 0 then
                      pure { (sym.setReg RSP row) with spOff := off }
                    else evErr s!"exec-verify: stack pointer offset {off} outside [-{spec.stack}, 0]"
                  | none => evErr "exec-verify: stack pointer must remain at a constant offset from entry sp"
                | none => evErr "exec-verify: stack pointer set to unknown value"
              else
                match vr with
                | some row => pure (sym.setReg r row)
                | none => pure (sym.clearReg r)
            | none => evErr s!"exec-verify: unknown destination register `{dst}`") arr idx = .ok (sym', idx') →
        ∃ s', execStmt perm bind base u s (.set (.name dst) v) = some s' ∧
          s'.rip = s.rip ∧ EHolds spec defs input s0 ρ sym' (noted bind s (.set (.name dst) v) s') io := by
      intro dst h'
      obtain ⟨⟨vr, vf⟩, i1, hv, h'⟩ := evBind_ok h'
      have hval : ∃ x, (if isUnknown v = true then some u else value perm bind s v) = some x ∧
          (∀ r, vr = some r → (x : Int) = rowEval ρ r) ∧
          flagHolds ρ vf (x != 0) ∧
          (∀ r, vr = some r → x < M64) := by
        unfold stepValueOrUnk at hv
        by_cases hu : isUnknown v = true
        · simp only [hu, ↓reduceIte] at hv ⊢
          obtain ⟨hp, _⟩ := evPure_ok hv; injection hp with h1 h2; subst h1 h2
          exact ⟨u, rfl, (fun _ hc => nomatch hc), trivial, (fun _ hc => nomatch hc)⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          obtain ⟨x, hx, hlt, hreq, hfl⟩ := stepValue_sound (perm := perm) H hv
          exact ⟨x, hx, hreq, hfl, (fun _ _ => hlt)⟩
      obtain ⟨x, hx, hreq, hfl, hltv⟩ := hval
      by_cases hzf : dst == "zf"
      · simp only [hzf, ↓reduceIte] at h'
        obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
        refine ⟨{ s with zf := x != 0 }, by simp [execStmt, hx, hzf], rfl, ?_⟩
        exact ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
               H.facts, hfl, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
      · simp only [hzf, Bool.false_eq_true, ↓reduceIte] at h'
        by_cases hcf : dst == "cf"
        · simp only [hcf, ↓reduceIte] at h'
          obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
          refine ⟨{ s with cf := x != 0 }, by simp [execStmt, hx, hzf, hcf], rfl, ?_⟩
          exact ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
                 H.facts, H.zf, hfl, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
        · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h'
          cases hro : regOf bind dst with
          | none => rw [hro] at h'; exact (evErr_ok h').elim
          | some r =>
            rw [hro] at h'
            have hex : execStmt perm bind base u s (.set (.name dst) v) = some (setReg s r x) := by
              simp [execStmt, hx, hzf, hcf, hro]
            have hsmall' : ∀ k, (setReg s r x).reg k < M64 := fun k => by
              simp only [setReg]; split
              · exact Nat.mod_lt _ (by decide)
              · exact H.small k
            have hxm : ∀ row, vr = some row → ((x % M64 : Nat) : Int) = rowEval ρ row := by
              intro row hrow
              rw [Nat.mod_eq_of_lt (hltv row hrow)]; exact hreq row hrow
            by_cases hrsp : r == RSP
            · simp only [hrsp, ↓reduceIte] at h'
              have hrsp' : r = RSP := beq_iff_eq.mp hrsp; subst hrsp'
              cases vr with
              | none => exact (evErr_ok h').elim
              | some row =>
                cases hoff : rowSpOff row with
                | none => simp only [hoff] at h'; exact (evErr_ok h').elim
                | some off =>
                  simp only [hoff] at h'
                  by_cases hbd : -(spec.stack : Int) ≤ off ∧ off ≤ 0
                  · have hbd' : (decide (-(spec.stack : Int) ≤ off) && decide (off ≤ 0)) = true := by
                      simp [hbd.1, hbd.2]
                    simp only [hbd', ↓reduceIte] at h'
                    obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
                    refine ⟨setReg s RSP x, hex, rfl, ?_⟩
                    refine ⟨H.v0, H.v1, H.spFit, hsmall', H.data, H.outFrame, hbd, ?_, ?_,
                            byteRegs_after_setReg H.byteRegs, H.facts, H.zf, H.cf,
                            H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                    · simp only [noted, setReg, ↓reduceIte]
                      rw [hxm row rfl, rowSpOff_eq hoff, H.v0]
                    · intro k rv hlk
                      simp only [ESym.setReg, lookup_setReg] at hlk
                      by_cases hkr : k = RSP
                      · subst hkr; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
                        simp only [noted, setReg, ↓reduceIte]; exact hxm row rfl
                      · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte] at hlk
                        simp only [noted, setReg, if_neg hkr]; exact H.regs k rv hlk
                  · have hbd' : (decide (-(spec.stack : Int) ≤ off) && decide (off ≤ 0)) = false := by
                      cases h1 : decide (-(spec.stack : Int) ≤ off)
                      · rfl
                      · cases h2 : decide (off ≤ 0)
                        · rfl
                        · exact (hbd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩).elim
                    simp only [hbd', Bool.false_eq_true, ↓reduceIte] at h'
                    exact (evErr_ok h').elim
            · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at h'
              have hrne : r ≠ RSP := fun e => by subst e; simp at hrsp
              cases vr with
              | none =>
                obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
                refine ⟨setReg s r x, hex, rfl, ?_⟩
                refine ⟨H.v0, H.v1, H.spFit, hsmall', H.data, H.outFrame, H.spBounds, ?_, ?_,
                        byteRegs_after_setReg H.byteRegs, H.facts, H.zf, H.cf,
                        H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                · simp only [noted, setReg, if_neg hrne.symm]; exact H.spEq
                · intro k rv hlk
                  simp only [ESym.clearReg] at hlk
                  by_cases hkr : k = r
                  · subst hkr; rw [lookup_filter_eq_none] at hlk; cases hlk
                  · rw [lookup_filter_ne hkr] at hlk
                    simp only [noted, setReg, if_neg hkr]; exact H.regs k rv hlk
              | some row =>
                obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
                refine ⟨setReg s r x, hex, rfl, ?_⟩
                refine ⟨H.v0, H.v1, H.spFit, hsmall', H.data, H.outFrame, H.spBounds, ?_, ?_,
                        byteRegs_after_setReg H.byteRegs, H.facts, H.zf, H.cf,
                        H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                · simp only [noted, setReg, if_neg hrne.symm]; exact H.spEq
                · intro k rv hlk
                  simp only [ESym.setReg, lookup_setReg] at hlk
                  by_cases hkr : k = r
                  · subst hkr; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
                    simp only [noted, setReg, ↓reduceIte]; exact hxm row rfl
                  · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte] at hlk
                    simp only [noted, setReg, if_neg hkr]; exact H.regs k rv hlk
    cases place with
    | name dst =>
      refine ⟨(fun c => nomatch c), (fun _ c => nomatch c), ?_⟩
      cases v with
      | call fn vargs =>
        by_cases hmem8 : fn = "mem8"
        · subst hmem8
          cases vargs with
          | cons baseE rest1 =>
            cases rest1 with
            | cons dispE rest2 =>
              cases rest2 with
              | nil =>
                simp only [stepStmt] at h
                cases hro : regOf bind dst with
                | none => simp only [hro] at h; exact (evErr_ok h).elim
                | some dstR =>
                  simp only [hro] at h
                  cases hrsp : (dstR == RSP) with
                  | true => simp only [hrsp, ↓reduceIte] at h; exact (evErr_ok h).elim
                  | false =>
                    simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at h
                    have hrne : dstR ≠ RSP := fun e => by subst e; simp at hrsp
                    obtain ⟨⟨bv, _⟩, _, hbv, h⟩ := evBind_ok h
                    cases hbo : (bv >>= rowSpOff) with
                    | none => simp only [hbo] at h; exact (evErr_ok h).elim
                    | some baseOff =>
                      cases hd : evalNum bind dispE with
                      | none => simp only [hbo, hd] at h; exact (evErr_ok h).elim
                      | some k =>
                        simp only [hbo, hd] at h
                        by_cases hkLt : k < 2 ^ 63
                        · simp only [hkLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                          cases hbd : (sym.spOff ≤ baseOff + (k : Int) && baseOff + (k : Int) < 0) with
                          | false => simp only [hbd, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
                          | true =>
                            simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
                            cases hcov : findStdinCovering sym (baseOff + (k : Int)) with
                            | none => simp only [hcov] at h; exact (evErr_ok h).elim
                            | some cov =>
                              rcases cov with ⟨sOff, st, ln⟩; simp only [hcov] at h
                              let off : Int := baseOff + (k : Int)
                              obtain ⟨_, _, hlnOk, h⟩ := evBind_ok h
                              obtain ⟨hs, _⟩ := evPure_ok h; subst hs
                              obtain ⟨hmemCov, hsOffLe⟩ := findStdinCovering_mem hcov
                              have hSH := H.spans _ hmemCov
                              have gLn := entail_sound hlnOk H.facts
                              rw [rowHolds_iff, rowEval_sub, rowEval_const] at gLn
                              cases bv with
                              | none => simp at hbo
                              | some bRow =>
                                have hnotUnk : isUnknown baseE = false := by
                                  unfold stepValueOrUnk at hbv
                                  cases hu : isUnknown baseE with
                                  | false => rfl
                                  | true => simp only [hu, ↓reduceIte] at hbv; obtain ⟨hp, _⟩ := evPure_ok hbv; cases hp
                                unfold stepValueOrUnk at hbv; simp only [hnotUnk, Bool.false_eq_true, ↓reduceIte] at hbv
                                obtain ⟨xb, hvBase, _, hreqB, _⟩ := stepValue_sound (perm := perm) H hbv
                                obtain ⟨hvDisp, _⟩ := evalNum_eq (perm := perm) (s := s) hd
                                have hxbEq : (xb : Int) = (s0.reg RSP : Int) + baseOff := by
                                  rw [hreqB bRow rfl, rowSpOff_eq hbo, H.v0]
                                have hspFit := H.spFit; have hspBds := H.spBounds
                                let addr : Nat := ((s0.reg RSP : Int) + off).toNat
                                have haddrEq : (xb + k) % M64 = addr := by
                                  have hlt64 : xb + k < M64 := by omega
                                  rw [Nat.mod_eq_of_lt hlt64]; omega
                                have hinF : inExecFrame spec.stack s0 addr = true := by
                                  simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
                                have hallR : allowed perm.read addr 1 = true := by
                                  simp [allowed, hpermR addr hinF]
                                have hvMem : value perm bind s (.call "mem8" [baseE, dispE]) = some (s.mem addr).val := by
                                  simp [value, values, hvBase, hvDisp, memSize, sumList, haddrEq, hallR, load]
                                have hnotZf : (dst == "zf") = false := by
                                  cases hz : (dst == "zf") with
                                  | false => rfl
                                  | true =>
                                    have hdz := beq_iff_eq.mp hz; subst hdz
                                    have := flagVal_regOf_none (bind := bind) (s := s) (n := "zf") (r := dstR) hro
                                    simp [flagVal] at this
                                have hnotCf : (dst == "cf") = false := by
                                  cases hc : (dst == "cf") with
                                  | false => rfl
                                  | true =>
                                    have hdc := beq_iff_eq.mp hc; subst hdc
                                    have := flagVal_regOf_none (bind := bind) (s := s) (n := "cf") (r := dstR) hro
                                    simp [flagVal] at this
                                have hex : execStmt perm bind base u s (.set (.name dst) (.call "mem8" [baseE, dispE])) =
                                    some (setReg s dstR (s.mem addr).val) := by
                                  simp [execStmt, isUnknown, hvMem, hnotZf, hnotCf, hro]
                                have hsmall' : ∀ r', (setReg s dstR (s.mem addr).val).reg r' < M64 := fun r' => by
                                  simp only [setReg]; split
                                  · exact Nat.mod_lt _ (by decide)
                                  · exact H.small r'
                                refine ⟨setReg s dstR (s.mem addr).val, hex, rfl, ?_⟩
                                refine ⟨H.v0, H.v1, H.spFit, hsmall', H.data, H.outFrame, H.spBounds, ?_, ?_, ?_,
                                        H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                                · simp only [noted, setReg, if_neg hrne.symm]; exact H.spEq
                                · intro r' rv hlk
                                  simp only [ESym.setByteReg] at hlk
                                  by_cases hkr : r' = dstR
                                  · subst hkr; rw [lookup_filter_eq_none] at hlk; cases hlk
                                  · rw [lookup_filter_ne hkr] at hlk
                                    simp only [noted, setReg, if_neg hkr]; exact H.regs r' rv hlk
                                · intro r' idxR hlk
                                  simp only [ESym.setByteReg, lookup_setReg] at hlk
                                  by_cases hkr : r' = dstR
                                  · subst hkr; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk; subst hlk
                                    rw [rowEval_add, rowEval_const]
                                    obtain ⟨hsh1, hsh2, hsh3, hsh4, hsh5, hsh6, hshMem⟩ := hSH
                                    have hj : (baseOff + (k : Int) - sOff).toNat < (rowEval ρ ln).toNat := by omega
                                    have hmb := hshMem (baseOff + (k : Int) - sOff).toNat hj
                                    have haddr2 : ((s0.reg RSP : Int) + sOff + ((baseOff + (k : Int) - sOff).toNat : Int)).toNat = addr := by omega
                                    rw [haddr2] at hmb
                                    have hidxEq : (rowEval ρ st + (baseOff + (k : Int) - sOff)).toNat = (rowEval ρ st).toNat + (baseOff + (k : Int) - sOff).toNat := by omega
                                    have hblt : (s.mem addr).val < 256 := (s.mem addr).isLt
                                    have hblt64 : (s.mem addr).val < M64 := Nat.lt_trans hblt (by decide)
                                    refine ⟨by omega, by omega, ?_⟩
                                    simp only [noted, setReg, ↓reduceIte, hmb, hidxEq]
                                    rw [Nat.mod_eq_of_lt (Nat.lt_trans (input.getD _ 0).isLt (by decide)),
                                        Nat.mod_eq_of_lt (input.getD _ 0).isLt]
                                  · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte] at hlk
                                    simp only [noted, setReg, if_neg hkr]; exact H.byteRegs r' idxR hlk
                        · simp only [hkLt, decide_false, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
              | cons _ _ => exact hsetNameGeneral dst h
            | nil => exact hsetNameGeneral dst h
          | nil => exact hsetNameGeneral dst h
        · rw [stepStmt.eq_5] at h
          · exact hsetNameGeneral dst h
          · intro _ _ heq; injection heq with hfn _; exact hmem8 hfn
      | number _ | name _ | lane _ _ => exact hsetNameGeneral dst h
    | call pf pargs =>
      refine ⟨(fun c => nomatch c), (fun _ c => nomatch c), ?_⟩
      by_cases hpf : pf = "mem8"
      · subst hpf
        cases pargs with
        | cons baseE rest1 =>
          cases rest1 with
          | cons dispE rest2 =>
            cases rest2 with
            | nil =>
              cases v with
              | call vf vargs =>
                by_cases hvf : vf = "low8"
                · subst hvf
                  cases vargs with
                  | cons srcE vrest =>
                    cases vrest with
                    | nil =>
                      cases srcE with
                      | name srcNm =>
                        simp only [stepStmt] at h
                        cases hnl : isNumberLetter srcNm with
                        | true => simp only [hnl, ↓reduceIte] at h; exact (evErr_ok h).elim
                        | false =>
                          simp only [hnl, Bool.false_eq_true, ↓reduceIte] at h
                          cases hro : regOf bind srcNm with
                          | none => simp only [hro] at h; exact (evErr_ok h).elim
                          | some srcR =>
                            simp only [hro] at h
                            cases hbr : sym.byteReg.lookup srcR with
                            | none => simp only [hbr] at h; exact (evErr_ok h).elim
                            | some idxR =>
                              simp only [hbr] at h
                              obtain ⟨⟨bv, _⟩, _, hbv, h⟩ := evBind_ok h
                              cases hbo : (bv >>= rowSpOff) with
                              | none => simp only [hbo] at h; exact (evErr_ok h).elim
                              | some baseOff =>
                                cases hd : evalNum bind dispE with
                                | none => simp only [hbo, hd] at h; exact (evErr_ok h).elim
                                | some k =>
                                  simp only [hbo, hd] at h
                                  by_cases hkLt : k < 2 ^ 63
                                  · simp only [hkLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                    cases hbd : (sym.spOff ≤ baseOff + (k : Int) && baseOff + (k : Int) < 0) with
                                    | false => simp only [hbd, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
                                    | true =>
                                      simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
                                      let off : Int := baseOff + (k : Int)
                                      obtain ⟨hs, _⟩ := evPure_ok h; subst hs
                                      cases bv with
                                      | none => simp at hbo
                                      | some bRow =>
                                        have hnotUnk : isUnknown baseE = false := by
                                          unfold stepValueOrUnk at hbv
                                          cases hu : isUnknown baseE with
                                          | false => rfl
                                          | true => simp only [hu, ↓reduceIte] at hbv; obtain ⟨hp, _⟩ := evPure_ok hbv; cases hp
                                        unfold stepValueOrUnk at hbv; simp only [hnotUnk, Bool.false_eq_true, ↓reduceIte] at hbv
                                        obtain ⟨xb, hvBase, _, hreqB, _⟩ := stepValue_sound (perm := perm) H hbv
                                        obtain ⟨hvDisp, _⟩ := evalNum_eq (perm := perm) (s := s) hd
                                        have hxbEq : (xb : Int) = (s0.reg RSP : Int) + baseOff := by
                                          rw [hreqB bRow rfl, rowSpOff_eq hbo, H.v0]
                                        have hspFit := H.spFit; have hspBds := H.spBounds
                                        let addr : Nat := ((s0.reg RSP : Int) + off).toNat
                                        have haddrEq : (xb + k) % M64 = addr := by
                                          have hlt64 : xb + k < M64 := by omega
                                          rw [Nat.mod_eq_of_lt hlt64]; omega
                                        have hinF : inExecFrame spec.stack s0 addr = true := by
                                          simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
                                        have hallW : allowed perm.write addr 1 = true := by
                                          simp [allowed, hpermW addr hinF]
                                        have hflSrc : flagVal s srcNm = none := flagVal_regOf_none hro
                                        have hvSrc : value perm bind s (.name srcNm) = some (s.reg srcR) := by
                                          simp [value, hnl, hflSrc, hro]
                                        have hvLow8 : value perm bind s (.call "low8" [.name srcNm]) = some (s.reg srcR % 256) := by
                                          rw [value_prim1 (by decide) (by decide) hvSrc]; rfl
                                        let mem' : Nat → Byte := store s.mem addr (s.reg srcR % 256) 1
                                        have hex : execStmt perm bind base u s (.set (.call "mem8" [baseE, dispE]) (.call "low8" [.name srcNm])) =
                                            some { s with mem := mem' } := by
                                          simp [execStmt, isUnknown, hvLow8, memSize, values, hvBase, hvDisp, sumList, haddrEq, hallW, mem']
                                        obtain ⟨hidx0, hidxLt, hregByte⟩ := H.byteRegs srcR idxR hbr
                                        refine ⟨{ s with mem := mem' }, hex, rfl, ?_⟩
                                        refine ⟨H.v0, H.v1, H.spFit, H.small, H.data, ?_, H.spBounds, H.spEq, H.regs, H.byteRegs,
                                                H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, ?_⟩
                                        · intro a ha
                                          have hne : a ≠ addr := fun heq => by subst heq; rw [hinF] at ha; cases ha
                                          simp only [noted, mem', store, if_neg hne]; exact H.outFrame a ha
                                        · intro sp hsp
                                          simp only [List.mem_cons, List.mem_filter] at hsp
                                          rcases hsp with rfl | ⟨hspMem, hspKeep⟩
                                          · simp only [SpanHolds, rowEval_const]
                                            refine ⟨by omega, by omega, hidx0, by omega, by omega, by omega, fun j hj => ?_⟩
                                            have hj0 : j = 0 := by omega
                                            subst hj0
                                            have haEq : ((s0.reg RSP : Int) + (baseOff + (k : Int)) + ((0 : Nat) : Int)).toNat = addr := by omega
                                            simp only [noted, mem', store, haEq, ↓reduceIte, Nat.add_zero]
                                            apply Fin.ext
                                            simp [hregByte]
                                          · cases sp with
                                            | stdinSlice _ _ _ => simp at hspKeep
                                            | specBytes o sz ex =>
                                              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hspKeep
                                              obtain ⟨hloO, hhiO, bs, hbsVal, hbsLen, hbsMem⟩ := H.spans _ hspMem
                                              refine ⟨hloO, hhiO, bs, hbsVal, hbsLen, fun j hj => ?_⟩
                                              have hne : ((s0.reg RSP : Int) + o + (j : Int)).toNat ≠ addr := by omega
                                              simp only [noted, mem', store, if_neg hne]; exact hbsMem j hj
                                  · simp only [hkLt, decide_false, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
                      | number _ | lane _ _ | call _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
                    | cons _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
                  | nil => unfold stepStmt at h; exact (evErr_ok h).elim
                · unfold stepStmt at h; simp [hvf] at h; exact (evErr_ok h).elim
              | number _ | name _ | lane _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
            | cons _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
          | nil => unfold stepStmt at h; exact (evErr_ok h).elim
        | nil => unfold stepStmt at h; exact (evErr_ok h).elim
      · unfold stepStmt at h; simp [hpf] at h; exact (evErr_ok h).elim
    | number _ | lane _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
  | vset _ _ | vset512 _ _ | jump _ _ | call _ | ret | touch _ | callLink _ _ | retLink _ | syscall =>
    unfold stepStmt at h; exact (evErr_ok h).elim

theorem stepStmts_sound {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 : State}
    {io : IoState} {ρ : Nat → Int} {perm : Perm} {bind : Bind} {base : Nat} (u : Nat → Nat)
    (hpermR : ∀ a, inExecFrame spec.stack s0 a = true → perm.read a = true)
    (hpermW : ∀ a, inExecFrame spec.stack s0 a = true → perm.write a = true) :
    ∀ {stmts : List Stmt} {k : Nat} {sym sym' : ESym} {s : State} {arr : Array EItem} {idx idx' : Nat},
      EHolds spec defs input s0 ρ sym s io →
      stepStmts spec bind sym stmts arr idx = .ok (sym', idx') →
      ∃ s', execAll perm bind base u k s stmts = some (.next s') ∧
        s'.rip = s.rip ∧ EHolds spec defs input s0 ρ sym' s' io
  | [], _, sym, sym', s, _, _, _, H, h => by
    obtain ⟨hs, _⟩ := evPure_ok h; subst hs
    exact ⟨s, rfl, rfl, H⟩
  | st :: more, k, sym, sym', s, arr, idx, idx', H, h => by
    unfold stepStmts at h
    obtain ⟨sym1, i1, h1, h2⟩ := evBind_ok h
    obtain ⟨hneq1, hneq2, s1, hx1, hrip1, H1⟩ := stepStmt_sound (perm := perm) (base := base) (u := u k) H hpermR hpermW h1
    obtain ⟨s2, hx2, hrip2, H2⟩ := stepStmts_sound u hpermR hpermW H1 h2
    refine ⟨s2, ?_, hrip2.trans hrip1, H2⟩
    cases st with
    | ret => exact (hneq1 rfl).elim
    | retLink r => exact (hneq2 r rfl).elim
    | nothing | set _ _ | vset _ _ | vset512 _ _ | jump _ _ | call _ | touch _ | callLink _ _ | syscall =>
      simp only [execAll, hx1]; exact hx2

/-! ## 6. Conditional Jump Soundness -/

theorem jumpTarget_eq {perm : Perm} {bind : Bind} {s : State} {e : Expr} {tpc : Nat}
    (h : jumpTarget bind e = some tpc) : value perm bind s e = some tpc := by
  cases e with
  | number n =>
    simp only [jumpTarget] at h
    split at h
    · injection h with h; subst h; rfl
    · cases h
  | name n =>
    simp only [jumpTarget] at h
    split at h
    · next hnl =>
      cases hl : bind.lookup n with
      | none => simp [hl] at h
      | some t =>
        cases hr : readInt t with
        | none => simp [hl, hr] at h
        | some k =>
          simp only [hl, hr, Option.bind] at h
          split at h
          · next hbd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            injection h with h; subst h
            simp only [value, hnl, ↓reduceIte, hl, Option.bind, hr, Option.map_some, Option.some.injEq]
            rw [Int.emod_eq_of_lt hbd.1 hbd.2]
          · cases h
    · cases h
  | _ => cases h

theorem condCases_sound {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 s : State}
    {io : IoState} {ρ : Nat → Int} {sym : ESym} {flag : String} {want : Bool}
    {tCases fCases : List (List Row)}
    (H : EHolds spec defs input s0 ρ sym s io)
    (h : condCases sym flag want = some (tCases, fCases)) :
    (condFlag s flag = want → ∃ rs ∈ tCases, ∀ r ∈ rs, r.holds ρ) ∧
    (condFlag s flag ≠ want → ∃ rs ∈ fCases, ∀ r ∈ rs, r.holds ρ) := by
  unfold condCases at h
  have hbase : ∀ (bt bf : List (List Row)),
      (condFlag s flag = true → ∃ rs ∈ bt, ∀ r ∈ rs, r.holds ρ) →
      (condFlag s flag = false → ∃ rs ∈ bf, ∀ r ∈ rs, r.holds ρ) →
      Option.map (fun p => if want then p else (p.2, p.1)) (some (bt, bf)) = some (tCases, fCases) →
      (condFlag s flag = want → ∃ rs ∈ tCases, ∀ r ∈ rs, r.holds ρ) ∧
      (condFlag s flag ≠ want → ∃ rs ∈ fCases, ∀ r ∈ rs, r.holds ρ) := by
    intro bt bf ht hf hm
    simp only [Option.map_some, Option.some.injEq] at hm
    cases want
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨fun h1 => hf h1, fun h2 => ht (by cases hc : condFlag s flag <;> simp_all)⟩
    · simp only [↓reduceIte, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨fun h1 => ht h1, fun h2 => hf (by cases hc : condFlag s flag <;> simp_all)⟩
  by_cases h1 : flag == "zf"
  · simp only [h1, ↓reduceIte] at h
    have hfe : flag = "zf" := beq_iff_eq.mp h1; subst hfe
    cases hzf : sym.zf with
    | unknown | below _ _ => rw [hzf] at h; cases h
    | eq a b =>
      rw [hzf] at h
      have hz := H.zf; rw [hzf] at hz; simp only [flagHolds] at hz
      apply hbase _ _ _ _ h
      · intro hct
        have hsz : s.zf = true := by simpa [condFlag] using hct
        rw [hsz] at hz
        have heq : rowEval ρ a = rowEval ρ b := of_decide_eq_true hz.symm
        refine ⟨[rowSub a b, rowSub b a], List.mem_cons_self, fun r hr => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rw [rowHolds_iff, rowEval_sub] <;> omega
      · intro hcf
        have hsz : s.zf = false := by simpa [condFlag] using hcf
        rw [hsz] at hz
        have hne : rowEval ρ a ≠ rowEval ρ b := of_decide_eq_false hz.symm
        by_cases hlt : rowEval ρ a < rowEval ρ b
        · refine ⟨[rowSub (rowSub b a) (rowConst 1)], List.mem_cons_self, fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          rw [rowHolds_iff, rowEval_sub, rowEval_sub, rowEval_const]; omega
        · refine ⟨[rowSub (rowSub a b) (rowConst 1)], List.mem_cons_of_mem _ List.mem_cons_self, fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          rw [rowHolds_iff, rowEval_sub, rowEval_sub, rowEval_const]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : flag == "cf"
    · simp only [h2, ↓reduceIte] at h
      have hfe : flag = "cf" := beq_iff_eq.mp h2; subst hfe
      cases hcf : sym.cf with
      | unknown | eq _ _ => rw [hcf] at h; cases h
      | below a b =>
        rw [hcf] at h
        have hc := H.cf; rw [hcf] at hc; simp only [flagHolds] at hc
        apply hbase _ _ _ _ h
        · intro hct
          have hsc : s.cf = true := by simpa [condFlag] using hct
          rw [hsc] at hc
          have hlt : rowEval ρ a < rowEval ρ b := of_decide_eq_true hc.symm
          refine ⟨[rowSub (rowSub b a) (rowConst 1)], List.mem_cons_self, fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          rw [rowHolds_iff, rowEval_sub, rowEval_sub, rowEval_const]; omega
        · intro hcf'
          have hsc : s.cf = false := by simpa [condFlag] using hcf'
          rw [hsc] at hc
          have hge : ¬(rowEval ρ a < rowEval ρ b) := of_decide_eq_false hc.symm
          refine ⟨[rowSub a b], List.mem_cons_self, fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          rw [rowHolds_iff, rowEval_sub]; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : flag == "hi"
      · simp only [h3, ↓reduceIte] at h
        have hfe : flag = "hi" := beq_iff_eq.mp h3; subst hfe
        cases hzf : sym.zf with
        | unknown | below _ _ => rw [hzf] at h; cases h
        | eq a b =>
          cases hcf : sym.cf with
          | unknown | eq _ _ => rw [hzf, hcf] at h; cases h
          | below a' b' =>
            rw [hzf, hcf] at h
            by_cases hsame : (rowSame a a' && rowSame b b') = true
            · simp only [hsame, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hsame
              have hea := rowSame_eq (ρ := ρ) hsame.1
              have heb := rowSame_eq (ρ := ρ) hsame.2
              have hz := H.zf; rw [hzf] at hz; simp only [flagHolds] at hz
              have hc := H.cf; rw [hcf] at hc; simp only [flagHolds, ← hea, ← heb] at hc
              apply hbase _ _ _ _ h
              · intro hct
                have hhi : (!s.cf && !s.zf) = true := by simpa [condFlag] using hct
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhi
                rw [hhi.1] at hc; rw [hhi.2] at hz
                have h1' : ¬(rowEval ρ a < rowEval ρ b) := of_decide_eq_false hc.symm
                have h2' : rowEval ρ a ≠ rowEval ρ b := of_decide_eq_false hz.symm
                refine ⟨[rowSub (rowSub a b) (rowConst 1)], List.mem_cons_self, fun r hr => ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                rw [rowHolds_iff, rowEval_sub, rowEval_sub, rowEval_const]; omega
              · intro hcf'
                have hhi : (!s.cf && !s.zf) = false := by simpa [condFlag] using hcf'
                have hle : rowEval ρ a ≤ rowEval ρ b := by
                  cases hs1 : s.cf <;> cases hs2 : s.zf
                  · simp [hs1, hs2] at hhi
                  · rw [hs2] at hz; have := of_decide_eq_true hz.symm; omega
                  · rw [hs1] at hc; have := of_decide_eq_true hc.symm; omega
                  · rw [hs2] at hz; have := of_decide_eq_true hz.symm; omega
                refine ⟨[rowSub b a], List.mem_cons_self, fun r hr => ?_⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                rw [rowHolds_iff, rowEval_sub]; omega
            · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## 7. Well-Formedness (`EWF`) -/

theorem sum_length_le : ∀ (xs ys : List Int), (sum xs ys).length ≤ max xs.length ys.length
  | [], ys => by simp [sum]
  | x :: xs, [] => by simp [sum]
  | x :: xs, y :: ys => by
    simp only [sum, List.length_cons]
    have := sum_length_le xs ys; omega

theorem scale_length (n : Int) : ∀ (xs : List Int), (scale n xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [scale, scale_length n xs]

theorem combine_bounded {n : Nat} {a b : Int} {p q : Row}
    (hp : rowBounded n p = true) (hq : rowBounded n q = true) :
    rowBounded n (combine a p b q) = true := by
  simp only [rowBounded, decide_eq_true_eq] at hp hq ⊢
  unfold combine
  have h1 : (if a == 1 then p.coeff else scale a p.coeff).length ≤ n := by
    split <;> simp [scale_length, hp]
  have h2 : (if b == 1 then q.coeff else scale b q.coeff).length ≤ n := by
    split <;> simp [scale_length, hq]
  have hs := sum_length_le (if a == 1 then p.coeff else scale a p.coeff) (if b == 1 then q.coeff else scale b q.coeff)
  dsimp only; omega

theorem rowBounded_mono {n m : Nat} {r : Row} (hle : n ≤ m) (h : rowBounded n r = true) :
    rowBounded m r = true := by
  simp only [rowBounded, decide_eq_true_eq] at h ⊢; omega

theorem rowConst_bounded (n : Nat) (k : Int) : rowBounded n (rowConst k) = true := by
  simp [rowBounded, rowConst]

theorem rowVar_bounded {n j : Nat} (hj : j < n) : rowBounded n (rowVar j) = true := by
  simp [rowBounded, rowVar]; omega

def flagBounded (n : Nat) : EFlag → Bool
  | .unknown => true
  | .eq a b | .below a b => rowBounded n a && rowBounded n b

structure EWF (s : ESym) : Prop where
  ge2 : 2 ≤ s.nvars
  regs : ∀ p ∈ s.reg, rowBounded s.nvars p.2 = true
  byteRegs : ∀ p ∈ s.byteReg, rowBounded s.nvars p.2 = true
  facts : ∀ f ∈ s.facts, rowBounded s.nvars f = true
  zf : flagBounded s.nvars s.zf = true
  cf : flagBounded s.nvars s.cf = true
  stdinPos : rowBounded s.nvars s.stdinPos = true
  stdoutRun : ∀ ex sz r, s.stdoutRun = some (ex, sz, r) → sexprNoSymVars [] ex = true ∧ rowBounded s.nvars r = true
  spans : ∀ sp ∈ s.spans, sp.bounded s.nvars = true

theorem lookup_mem {κ α : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × α)} {k : κ} {v : α}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    simp only [List.lookup] at h
    cases hk : (k == p.1)
    · simp only [hk] at h; exact List.mem_cons_of_mem _ (ih h)
    · simp only [hk, Option.some.injEq] at h
      have h1 : k = p.1 := beq_iff_eq.mp hk
      cases p; simp only at h1 h; subst h1 h; exact List.mem_cons_self

theorem stepValue_wf {bind : Bind} {sym : ESym} (W : EWF sym) :
    ∀ {e : Expr} {arr : Array EItem} {idx idx' : Nat} {vr : Option Row} {vf : EFlag},
      stepValue bind sym e arr idx = .ok ((vr, vf), idx') →
      (∀ r, vr = some r → rowBounded sym.nvars r = true) ∧ flagBounded sym.nvars vf = true
  | .number n, arr, idx, idx', vr, vf, h => by
    simp only [stepValue] at h; split at h
    · obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
      exact ⟨fun r hr => by injection hr with hr; subst hr; exact rowConst_bounded _ _, rfl⟩
    · exact (evErr_ok h).elim
  | .name n, arr, idx, idx', vr, vf, h => by
    simp only [stepValue] at h; split at h
    · exact (evErr_ok h).elim
    · split at h
      · cases hl : bind.lookup n with
        | none => simp only [hl] at h; exact (evErr_ok h).elim
        | some t =>
          cases hr : readInt t with
          | none => simp only [hl, hr] at h; exact (evErr_ok h).elim
          | some ki =>
            simp only [hl, hr] at h; obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
            exact ⟨fun r hr' => by injection hr' with hr'; subst hr'; exact rowConst_bounded _ _, rfl⟩
      · cases hro : regOf bind n with
        | none => simp only [hro] at h; exact (evErr_ok h).elim
        | some r =>
          simp only [hro] at h; obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
          exact ⟨fun row hrow => W.regs (r, row) (lookup_mem hrow), rfl⟩
  | .lane _ _, _, _, _, _, _, h => by unfold stepValue at h; exact (evErr_ok h).elim
  | .call f args, arr, idx, idx', vr, vf, h => by
    unfold stepValue at h
    by_cases hf1 : f == "low32"
    · simp only [hf1, ↓reduceIte] at h
      match args with
      | [a] =>
        obtain ⟨⟨vra, _⟩, _, ha, h⟩ := evBind_ok h
        have wa := (stepValue_wf W ha).1
        cases vra with
        | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
        | some ra =>
          obtain ⟨_, _, _, h⟩ := evBind_ok h; obtain ⟨_, _, _, h⟩ := evBind_ok h
          obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
          exact ⟨fun r hr => by injection hr with hr; subst hr; exact wa ra rfl, rfl⟩
      | [] | _ :: _ :: _ => exact (evErr_ok h).elim
    · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hf2 : f == "add64"
      · simp only [hf2, ↓reduceIte] at h
        match args with
        | [a, b] =>
          obtain ⟨⟨vra, _⟩, _, ha, h⟩ := evBind_ok h; obtain ⟨⟨vrb, _⟩, _, hb, h⟩ := evBind_ok h
          have wa := (stepValue_wf W ha).1; have wb := (stepValue_wf W hb).1
          cases vra with
          | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
          | some ra =>
            cases vrb with
            | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
            | some rb =>
              obtain ⟨_, _, _, h⟩ := evBind_ok h; obtain ⟨_, _, _, h⟩ := evBind_ok h
              obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
              exact ⟨fun r hr => by injection hr with hr; subst hr; exact combine_bounded (wa ra rfl) (wb rb rfl), rfl⟩
        | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
      · simp only [hf2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hf3 : f == "sub64"
        · simp only [hf3, ↓reduceIte] at h
          match args with
          | [a, b] =>
            obtain ⟨⟨vra, _⟩, _, ha, h⟩ := evBind_ok h; obtain ⟨⟨vrb, _⟩, _, hb, h⟩ := evBind_ok h
            have wa := (stepValue_wf W ha).1; have wb := (stepValue_wf W hb).1
            cases vra with
            | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
            | some ra =>
              cases vrb with
              | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
              | some rb =>
                obtain ⟨_, _, _, h⟩ := evBind_ok h; obtain ⟨_, _, _, h⟩ := evBind_ok h
                obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
                exact ⟨fun r hr => by injection hr with hr; subst hr; exact combine_bounded (wa ra rfl) (wb rb rfl), rfl⟩
          | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
        · simp only [hf3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hf4 : f == "at"
          · simp only [hf4, ↓reduceIte] at h
            match args with
            | [b, n] =>
              obtain ⟨⟨vrb, _⟩, _, hb, h⟩ := evBind_ok h
              have wb := (stepValue_wf W hb).1
              cases hn : evalNum bind n with
              | none => rw [hn] at h; cases vrb <;> exact (evErr_ok h).elim
              | some k =>
                rw [hn] at h
                cases vrb with
                | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
                | some rb =>
                  obtain ⟨_, _, _, h⟩ := evBind_ok h; obtain ⟨_, _, _, h⟩ := evBind_ok h
                  obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
                  exact ⟨fun r hr => by injection hr with hr; subst hr; exact combine_bounded (wb rb rfl) (rowConst_bounded _ _), rfl⟩
            | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
          · simp only [hf4, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hf5 : f == "equal"
            · simp only [hf5, ↓reduceIte] at h
              match args with
              | [a, b] =>
                obtain ⟨⟨vra, _⟩, _, ha, h⟩ := evBind_ok h; obtain ⟨⟨vrb, _⟩, _, hb, h⟩ := evBind_ok h
                have wa := (stepValue_wf W ha).1; have wb := (stepValue_wf W hb).1
                cases vra with
                | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
                | some ra =>
                  cases vrb with
                  | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
                  | some rb =>
                    obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
                    exact ⟨(fun _ hc => nomatch hc), by simp [flagBounded, wa ra rfl, wb rb rfl]⟩
              | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
            · simp only [hf5, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hf6 : f == "below"
              · simp only [hf6, ↓reduceIte] at h
                match args with
                | [a, b] =>
                  obtain ⟨⟨vra, _⟩, _, ha, h⟩ := evBind_ok h; obtain ⟨⟨vrb, _⟩, _, hb, h⟩ := evBind_ok h
                  have wa := (stepValue_wf W ha).1; have wb := (stepValue_wf W hb).1
                  cases vra with
                  | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
                  | some ra =>
                    cases vrb with
                    | none => obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2; exact ⟨(fun _ hc => nomatch hc), rfl⟩
                    | some rb =>
                      obtain ⟨hp, _⟩ := evPure_ok h; injection hp with h1 h2; subst h1 h2
                      exact ⟨(fun _ hc => nomatch hc), by simp [flagBounded, wa ra rfl, wb rb rfl]⟩
                | [] | [_] | _ :: _ :: _ :: _ => exact (evErr_ok h).elim
              · simp only [hf6, Bool.false_eq_true, ↓reduceIte] at h; exact (evErr_ok h).elim

theorem stepStmt_wf {spec : ExecSpec} {bind : Bind} {sym sym' : ESym} {st : Stmt}
    {arr : Array EItem} {idx idx' : Nat} (W : EWF sym)
    (h : stepStmt spec bind sym st arr idx = .ok (sym', idx')) : EWF sym' ∧ sym'.nvars = sym.nvars := by
  cases st with
  | nothing => obtain ⟨hs, _⟩ := evPure_ok h; subst hs; exact ⟨W, rfl⟩
  | set place v =>
    have hwfName : ∀ (dst : String),
        (do
          let (vr, vf) ← stepValueOrUnk bind sym v
          if dst == "zf" then pure { sym with zf := vf }
          else if dst == "cf" then pure { sym with cf := vf }
          else
            match regOf bind dst with
            | some r =>
              if r == RSP then
                match vr with
                | some row =>
                  match rowSpOff row with
                  | some off =>
                    if -(spec.stack : Int) ≤ off && off ≤ 0 then
                      pure { (sym.setReg RSP row) with spOff := off }
                    else evErr s!"exec-verify: stack pointer offset {off} outside [-{spec.stack}, 0]"
                  | none => evErr "exec-verify: stack pointer must remain at a constant offset from entry sp"
                | none => evErr "exec-verify: stack pointer set to unknown value"
              else
                match vr with
                | some row => pure (sym.setReg r row)
                | none => pure (sym.clearReg r)
            | none => evErr s!"exec-verify: unknown destination register `{dst}`") arr idx = .ok (sym', idx') →
        EWF sym' ∧ sym'.nvars = sym.nvars := by
      intro dst h'
      obtain ⟨⟨vr, vf⟩, _, hv, h'⟩ := evBind_ok h'
      have hvw : (∀ r, vr = some r → rowBounded sym.nvars r = true) ∧ flagBounded sym.nvars vf = true := by
        unfold stepValueOrUnk at hv
        by_cases hu : isUnknown v = true
        · simp only [hu, ↓reduceIte] at hv; obtain ⟨hp, _⟩ := evPure_ok hv; injection hp with h1 h2; subst h1 h2
          exact ⟨(fun _ hc => nomatch hc), rfl⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hv; exact stepValue_wf W hv
      by_cases hzf : dst == "zf"
      · simp only [hzf, ↓reduceIte] at h'; obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
        exact ⟨⟨W.ge2, W.regs, W.byteRegs, W.facts, hvw.2, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩, rfl⟩
      · simp only [hzf, Bool.false_eq_true, ↓reduceIte] at h'
        by_cases hcf : dst == "cf"
        · simp only [hcf, ↓reduceIte] at h'; obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
          exact ⟨⟨W.ge2, W.regs, W.byteRegs, W.facts, W.zf, hvw.2, W.stdinPos, W.stdoutRun, W.spans⟩, rfl⟩
        · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h'
          cases hro : regOf bind dst with
          | none => simp only [hro] at h'; exact (evErr_ok h').elim
          | some r =>
            simp only [hro] at h'
            by_cases hrsp : r == RSP
            · simp only [hrsp, ↓reduceIte] at h'
              cases vr with
              | none => exact (evErr_ok h').elim
              | some row =>
                cases hoff : rowSpOff row with
                | none => simp only [hoff] at h'; exact (evErr_ok h').elim
                | some off =>
                  simp only [hoff] at h'; split at h'
                  · obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
                    refine ⟨⟨W.ge2, ?_, ?_, W.facts, W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩, rfl⟩
                    · intro p hp; simp only [ESym.setReg, List.mem_cons, List.mem_filter] at hp
                      rcases hp with rfl | ⟨hpm, _⟩
                      · exact hvw.1 row rfl
                      · exact W.regs p hpm
                    · intro p hp; simp only [ESym.setReg, List.mem_filter] at hp; exact W.byteRegs p hp.1
                  · exact (evErr_ok h').elim
            · simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at h'
              cases vr with
              | none =>
                obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
                refine ⟨⟨W.ge2, ?_, ?_, W.facts, W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩, rfl⟩
                · intro p hp; simp only [ESym.clearReg, List.mem_filter] at hp; exact W.regs p hp.1
                · intro p hp; simp only [ESym.clearReg, List.mem_filter] at hp; exact W.byteRegs p hp.1
              | some row =>
                obtain ⟨hs, _⟩ := evPure_ok h'; subst hs
                refine ⟨⟨W.ge2, ?_, ?_, W.facts, W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩, rfl⟩
                · intro p hp; simp only [ESym.setReg, List.mem_cons, List.mem_filter] at hp
                  rcases hp with rfl | ⟨hpm, _⟩
                  · exact hvw.1 row rfl
                  · exact W.regs p hpm
                · intro p hp; simp only [ESym.setReg, List.mem_filter] at hp; exact W.byteRegs p hp.1
    cases place with
    | name dst =>
      cases v with
      | call fn vargs =>
        by_cases hmem8 : fn = "mem8"
        · subst hmem8
          cases vargs with
          | cons baseE rest1 =>
            cases rest1 with
            | cons dispE rest2 =>
              cases rest2 with
              | nil =>
                simp only [stepStmt] at h
                cases hro : regOf bind dst with
                | none => simp only [hro] at h; exact (evErr_ok h).elim
                | some dstR =>
                  simp only [hro] at h
                  cases hrsp : (dstR == RSP) with
                  | true => simp only [hrsp, ↓reduceIte] at h; exact (evErr_ok h).elim
                  | false =>
                    simp only [hrsp, Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨⟨bv, _⟩, _, _, h⟩ := evBind_ok h
                    cases hbo : (bv >>= rowSpOff) with
                    | none => simp only [hbo] at h; exact (evErr_ok h).elim
                    | some baseOff =>
                      cases hd : evalNum bind dispE with
                      | none => simp only [hbo, hd] at h; exact (evErr_ok h).elim
                      | some k =>
                        simp only [hbo, hd] at h
                        by_cases hk : k < 2 ^ 63
                        · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                          cases hbd : (sym.spOff ≤ baseOff + (k : Int) && baseOff + (k : Int) < 0) with
                          | false => simp only [hbd, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
                          | true =>
                            simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                            cases hcov : findStdinCovering sym (baseOff + (k : Int)) with
                            | none => simp only [hcov] at h; exact (evErr_ok h).elim
                            | some cov =>
                              rcases cov with ⟨sOff, st, ln⟩; simp only [hcov] at h
                              obtain ⟨_, _, _, h⟩ := evBind_ok h
                              obtain ⟨hs, _⟩ := evPure_ok h; subst hs
                              obtain ⟨hmemCov, _⟩ := findStdinCovering_mem hcov
                              have wCov := W.spans _ hmemCov; simp only [FrameSpan.bounded, Bool.and_eq_true] at wCov
                              refine ⟨⟨W.ge2, ?_, ?_, W.facts, W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩, rfl⟩
                              · intro p hp; simp only [ESym.setByteReg, List.mem_filter] at hp; exact W.regs p hp.1
                              · intro p hp; simp only [ESym.setByteReg, List.mem_cons, List.mem_filter] at hp
                                rcases hp with rfl | ⟨hpm, _⟩
                                · exact combine_bounded wCov.1 (rowConst_bounded _ _)
                                · exact W.byteRegs p hpm
                        · simp only [hk, decide_false, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
              | cons _ _ => exact hwfName dst h
            | nil => exact hwfName dst h
          | nil => exact hwfName dst h
        · rw [stepStmt.eq_5] at h
          · exact hwfName dst h
          · intro _ _ heq; injection heq with hfn _; exact hmem8 hfn
      | number _ | name _ | lane _ _ => exact hwfName dst h
    | call pf pargs =>
      by_cases hpf : pf = "mem8"
      · subst hpf
        cases pargs with
        | cons baseE rest1 =>
          cases rest1 with
          | cons dispE rest2 =>
            cases rest2 with
            | nil =>
              cases v with
              | call vf vargs =>
                by_cases hvf : vf = "low8"
                · subst hvf
                  cases vargs with
                  | cons srcE vrest =>
                    cases vrest with
                    | nil =>
                      cases srcE with
                      | name srcNm =>
                        simp only [stepStmt] at h
                        cases hnl : isNumberLetter srcNm with
                        | true => simp only [hnl, ↓reduceIte] at h; exact (evErr_ok h).elim
                        | false =>
                          simp only [hnl, Bool.false_eq_true, ↓reduceIte] at h
                          cases hro : regOf bind srcNm with
                          | none => simp only [hro] at h; exact (evErr_ok h).elim
                          | some srcR =>
                            simp only [hro] at h
                            cases hbr : sym.byteReg.lookup srcR with
                            | none => simp only [hbr] at h; exact (evErr_ok h).elim
                            | some idxR =>
                              simp only [hbr] at h
                              obtain ⟨⟨bv, _⟩, _, _, h⟩ := evBind_ok h
                              cases hbo : (bv >>= rowSpOff) with
                              | none => simp only [hbo] at h; exact (evErr_ok h).elim
                              | some baseOff =>
                                cases hd : evalNum bind dispE with
                                | none => simp only [hbo, hd] at h; exact (evErr_ok h).elim
                                | some k =>
                                  simp only [hbo, hd] at h
                                  by_cases hk : k < 2 ^ 63
                                  · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                    cases hbd : (sym.spOff ≤ baseOff + (k : Int) && baseOff + (k : Int) < 0) with
                                    | false => simp only [hbd, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
                                    | true =>
                                      simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                      obtain ⟨hs, _⟩ := evPure_ok h; subst hs
                                      refine ⟨⟨W.ge2, W.regs, W.byteRegs, W.facts, W.zf, W.cf, W.stdinPos, W.stdoutRun, ?_⟩, rfl⟩
                                      intro sp hsp; simp only [List.mem_cons, List.mem_filter] at hsp
                                      rcases hsp with rfl | ⟨hpm, _⟩
                                      · simp only [FrameSpan.bounded, Bool.and_eq_true]
                                        exact ⟨W.byteRegs (srcR, idxR) (lookup_mem hbr), rowConst_bounded _ _⟩
                                      · exact W.spans sp hpm
                                  · simp only [hk, decide_false, Bool.not_false, ↓reduceIte] at h; exact (evErr_ok h).elim
                      | number _ | lane _ _ | call _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
                    | cons _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
                  | nil => unfold stepStmt at h; exact (evErr_ok h).elim
                · unfold stepStmt at h; simp [hvf] at h; exact (evErr_ok h).elim
              | number _ | name _ | lane _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
            | cons _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
          | nil => unfold stepStmt at h; exact (evErr_ok h).elim
        | nil => unfold stepStmt at h; exact (evErr_ok h).elim
      · unfold stepStmt at h; simp [hpf] at h; exact (evErr_ok h).elim
    | number _ | lane _ _ => unfold stepStmt at h; exact (evErr_ok h).elim
  | vset _ _ | vset512 _ _ | jump _ _ | call _ | ret | touch _ | callLink _ _ | retLink _ | syscall =>
    unfold stepStmt at h; exact (evErr_ok h).elim

theorem stepStmts_wf {spec : ExecSpec} {bind : Bind} :
    ∀ {stmts : List Stmt} {sym sym' : ESym} {arr : Array EItem} {idx idx' : Nat},
      EWF sym → stepStmts spec bind sym stmts arr idx = .ok (sym', idx') → EWF sym' ∧ sym'.nvars = sym.nvars
  | [], _, _, _, _, _, W, h => by obtain ⟨hs, _⟩ := evPure_ok h; subst hs; exact ⟨W, rfl⟩
  | st :: more, _, _, _, _, _, W, h => by
    unfold stepStmts at h; obtain ⟨s1, _, h1, h2⟩ := evBind_ok h
    obtain ⟨W1, hn1⟩ := stepStmt_wf W h1
    obtain ⟨W2, hn2⟩ := stepStmts_wf W1 h2
    exact ⟨W2, hn2.trans hn1⟩

theorem condCases_wf {sym : ESym} {flag : String} {want : Bool} {tCases fCases : List (List Row)}
    (W : EWF sym) (h : condCases sym flag want = some (tCases, fCases)) :
    (∀ rs ∈ tCases, ∀ r ∈ rs, rowBounded sym.nvars r = true) ∧
    (∀ rs ∈ fCases, ∀ r ∈ rs, rowBounded sym.nvars r = true) := by
  unfold condCases at h
  have hflip : ∀ (bt bf : List (List Row)),
      (∀ rs ∈ bt, ∀ r ∈ rs, rowBounded sym.nvars r = true) →
      (∀ rs ∈ bf, ∀ r ∈ rs, rowBounded sym.nvars r = true) →
      Option.map (fun p => if want then p else (p.2, p.1)) (some (bt, bf)) = some (tCases, fCases) →
      (∀ rs ∈ tCases, ∀ r ∈ rs, rowBounded sym.nvars r = true) ∧
      (∀ rs ∈ fCases, ∀ r ∈ rs, rowBounded sym.nvars r = true) := by
    intro bt bf ht hf hm
    simp only [Option.map_some, Option.some.injEq] at hm
    cases want <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hm <;> obtain ⟨rfl, rfl⟩ := hm
    · exact ⟨hf, ht⟩
    · exact ⟨ht, hf⟩
  by_cases h1 : flag == "zf"
  · simp only [h1, ↓reduceIte] at h
    cases hzf : sym.zf with
    | unknown | below _ _ => rw [hzf] at h; cases h
    | eq a b =>
      rw [hzf] at h
      have hw := W.zf; rw [hzf] at hw; simp only [flagBounded, Bool.and_eq_true] at hw
      apply hflip _ _ _ _ h
      · intro rs hrs r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs; subst hrs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact combine_bounded (by first | exact hw.1 | exact hw.2) (by first | exact hw.1 | exact hw.2)
      · intro rs hrs r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
        rcases hrs with rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr)
        · exact combine_bounded (combine_bounded hw.2 hw.1) (rowConst_bounded _ _)
        · exact combine_bounded (combine_bounded hw.1 hw.2) (rowConst_bounded _ _)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : flag == "cf"
    · simp only [h2, ↓reduceIte] at h
      cases hcf : sym.cf with
      | unknown | eq _ _ => rw [hcf] at h; cases h
      | below a b =>
        rw [hcf] at h
        have hw := W.cf; rw [hcf] at hw; simp only [flagBounded, Bool.and_eq_true] at hw
        apply hflip _ _ _ _ h
        · intro rs hrs r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs; subst hrs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact combine_bounded (combine_bounded hw.2 hw.1) (rowConst_bounded _ _)
        · intro rs hrs r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs; subst hrs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          exact combine_bounded hw.1 hw.2
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : flag == "hi"
      · simp only [h3, ↓reduceIte] at h
        cases hzf : sym.zf with
        | unknown | below _ _ => rw [hzf] at h; cases h
        | eq a b =>
          cases hcf : sym.cf with
          | unknown | eq _ _ => rw [hzf, hcf] at h; cases h
          | below a' b' =>
            rw [hzf, hcf] at h
            by_cases hsame : (rowSame a a' && rowSame b b') = true
            · simp only [hsame, ↓reduceIte] at h
              have hw := W.zf; rw [hzf] at hw; simp only [flagBounded, Bool.and_eq_true] at hw
              apply hflip _ _ _ _ h
              · intro rs hrs r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs; subst hrs
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                exact combine_bounded (combine_bounded hw.1 hw.2) (rowConst_bounded _ _)
              · intro rs hrs r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs; subst hrs
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
                exact combine_bounded hw.2 hw.1
            · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem afterSysSym_regs {arm : Bool} {p : Program} {i : Instr} {s : State} {mem' : Nat → Byte}
    {ret : Nat} {u : Nat → Nat} {sym : ESym} {retRow : Row} {ρ' : Nat → Int}
    (hret : ret < M64) (hreteq : (ret : Int) = rowEval ρ' retRow)
    (hregs : ∀ r rv, sym.reg.lookup r = some rv → (s.reg r : Int) = rowEval ρ' rv) :
    ∀ r rv, (afterSysSym arm sym retRow).reg.lookup r = some rv →
      ((afterSyscall arm p i s mem' ret u).reg r : Int) = rowEval ρ' rv := by
  intro r rv hlk
  unfold afterSysSym at hlk; dsimp only at hlk
  by_cases h0 : r = sysRetReg arm
  · subst h0
    have hne1 : sysRetReg arm ≠ 1 := by unfold sysRetReg; decide
    have hne11 : sysRetReg arm ≠ 11 := by unfold sysRetReg; decide
    have hlk' : (sym.setReg (sysRetReg arm) retRow).reg.lookup (sysRetReg arm) = some rv := by
      cases arm
      · simp only [Bool.false_eq_true, ↓reduceIte, ESym.clearReg] at hlk
        rw [lookup_filter_ne hne11, lookup_filter_ne hne1] at hlk; exact hlk
      · simp only [↓reduceIte] at hlk; exact hlk
    simp only [ESym.setReg, lookup_setReg, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk'
    subst hlk'
    simp only [afterSyscall, ↓reduceIte, Nat.mod_eq_of_lt hret]; exact hreteq
  · cases arm
    · simp only [Bool.false_eq_true, ↓reduceIte, ESym.clearReg] at hlk
      by_cases h11 : r = 11
      · subst h11
        have hnone : ∀ l : List (Nat × Row), (l.filter fun p => p.1 != 11).lookup 11 = none := by
          intro l; induction l with
          | nil => rfl
          | cons q qs ih =>
            simp only [List.filter]; by_cases hq : q.1 = 11
            · simp [hq, ih]
            · simp [bne_iff_ne.mpr hq, List.lookup, beq_false_of_ne (Ne.symm hq), ih]
        rw [hnone] at hlk; cases hlk
      · rw [lookup_filter_ne h11] at hlk
        by_cases h1 : r = 1
        · subst h1
          have hnone : ∀ l : List (Nat × Row), (l.filter fun p => p.1 != 1).lookup 1 = none := by
            intro l; induction l with
            | nil => rfl
            | cons q qs ih =>
              simp only [List.filter]; by_cases hq : q.1 = 1
              · simp [hq, ih]
              · simp [bne_iff_ne.mpr hq, List.lookup, beq_false_of_ne (Ne.symm hq), ih]
          rw [hnone] at hlk; cases hlk
        · rw [lookup_filter_ne h1] at hlk
          simp only [ESym.setReg, lookup_setReg, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hlk
          simp only [afterSyscall, h0, h1, h11, Bool.not_false, Bool.true_and, decide_false, ↓reduceIte]
          exact hregs r rv hlk
    · simp only [↓reduceIte, ESym.setReg, lookup_setReg, beq_false_of_ne h0, Bool.false_eq_true] at hlk
      simp only [afterSyscall, if_neg h0, Bool.not_true, Bool.false_and, ↓reduceIte]
      exact hregs r rv hlk

theorem afterSyscall_small {arm : Bool} {p : Program} {i : Instr} {s : State} {mem' : Nat → Byte}
    {ret : Nat} {u : Nat → Nat} (hs : ∀ r, s.reg r < M64) :
    ∀ r, (afterSyscall arm p i s mem' ret u).reg r < M64 := fun r => by
  unfold afterSyscall; dsimp only
  split
  · exact Nat.mod_lt _ (by decide)
  · split
    · exact Nat.mod_lt _ (by decide)
    · split
      · exact Nat.mod_lt _ (by decide)
      · exact hs r

theorem afterSyscall_rsp {arm : Bool} {p : Program} {i : Instr} {s : State} {mem' : Nat → Byte}
    {ret : Nat} {u : Nat → Nat} : (afterSyscall arm p i s mem' ret u).reg RSP = s.reg RSP := by
  unfold afterSyscall sysRetReg RSP; dsimp only; cases arm <;> rfl

theorem map_append_take {out more : List Byte} {bs : List Nat} {n k : Nat}
    (h1 : out.map (·.val) = bs.take n) (hlen : more.length = k) (hle : n + k ≤ bs.length)
    (heq : ∀ j (hj : j < k), (more[j]'(by omega)).val = bs.getD (n + j) 0) :
    (out ++ more).map (·.val) = bs.take (n + k) := by
  rw [List.map_append, h1]
  apply List.ext_getElem
  · rw [List.length_append, List.length_take, List.length_map, hlen, List.length_take]; omega
  · intro i h1' h2'
    rw [List.length_take] at h2'
    have hilt : i < n + k := by omega
    rw [List.getElem_take]
    by_cases hin : i < n
    · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · have hlenT : (bs.take n).length = n := by rw [List.length_take]; omega
      rw [List.getElem_append_right (by omega), List.getElem_map]
      have hji : i - n < k := by omega
      have hj := heq (i - n) hji
      rw [show n + (i - n) = i by omega] at hj
      have hget : bs.getD i 0 = bs[i]'(by omega) := by
        simp [List.getD, List.getElem?_eq_getElem (by omega : i < bs.length)]
      rw [hget] at hj
      simpa [hlenT] using hj

@[simp] theorem afterSysSym_nvars (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).nvars = s.nvars := by cases arm <;> rfl
@[simp] theorem afterSysSym_byteReg (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).byteReg = [] := by cases arm <;> rfl
@[simp] theorem afterSysSym_facts (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).facts = s.facts := by cases arm <;> rfl
@[simp] theorem afterSysSym_zf (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).zf = .unknown := by cases arm <;> rfl
@[simp] theorem afterSysSym_cf (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).cf = .unknown := by cases arm <;> rfl
@[simp] theorem afterSysSym_spOff (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).spOff = s.spOff := by cases arm <;> rfl
@[simp] theorem afterSysSym_failed (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).failed = s.failed := by cases arm <;> rfl
@[simp] theorem afterSysSym_stdinPos (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).stdinPos = s.stdinPos := by cases arm <;> rfl
@[simp] theorem afterSysSym_stdinEof (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).stdinEof = s.stdinEof := by cases arm <;> rfl
@[simp] theorem afterSysSym_stdoutRun (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).stdoutRun = s.stdoutRun := by cases arm <;> rfl
@[simp] theorem afterSysSym_spans (arm : Bool) (s : ESym) (r : Row) : (afterSysSym arm s r).spans = s.spans := by cases arm <;> rfl

@[simp] theorem addFact_nvars (s : ESym) (r : Row) : (s.addFact r).nvars = s.nvars := rfl
@[simp] theorem addFact_reg (s : ESym) (r : Row) : (s.addFact r).reg = s.reg := rfl
@[simp] theorem addFact_byteReg (s : ESym) (r : Row) : (s.addFact r).byteReg = s.byteReg := rfl
@[simp] theorem addFact_spOff (s : ESym) (r : Row) : (s.addFact r).spOff = s.spOff := rfl
@[simp] theorem addFact_failed (s : ESym) (r : Row) : (s.addFact r).failed = s.failed := rfl
@[simp] theorem addFact_stdinPos (s : ESym) (r : Row) : (s.addFact r).stdinPos = s.stdinPos := rfl
@[simp] theorem addFact_stdinEof (s : ESym) (r : Row) : (s.addFact r).stdinEof = s.stdinEof := rfl
@[simp] theorem addFact_stdoutRun (s : ESym) (r : Row) : (s.addFact r).stdoutRun = s.stdoutRun := rfl
@[simp] theorem addFact_spans (s : ESym) (r : Row) : (s.addFact r).spans = s.spans := rfl

theorem val_bytes_inj : ∀ {l1 l2 : List Nat}, Val.bytes l1 = Val.bytes l2 → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [Val.bytes, List.map, Val.list.injEq, List.cons.injEq, Val.int.injEq] at h
    have hab : a = b := by omega
    have htl : as = bs := val_bytes_inj (by simp [Val.bytes, h.2])
    rw [hab, htl]
  | [], _ :: _, h => by simp [Val.bytes] at h
  | _ :: _, [], h => by simp [Val.bytes] at h

def extEnv (ρ : Nat → Int) (n : Nat) (v : Int) : Nat → Int :=
  fun j => if j = n then v else ρ j

theorem afterSysSym_regs_wf {arm : Bool} {sym : ESym} {retRow : Row} {n : Nat}
    (hregs : ∀ p ∈ sym.reg, rowBounded n p.2 = true) (hret : rowBounded n retRow = true) :
    ∀ p ∈ (afterSysSym arm sym retRow).reg, rowBounded n p.2 = true := by
  intro p hp; unfold afterSysSym at hp; dsimp only at hp
  have hset : ∀ q ∈ (sym.setReg (sysRetReg arm) retRow).reg, rowBounded n q.2 = true := by
    intro q hq; simp only [ESym.setReg, List.mem_cons, List.mem_filter] at hq
    rcases hq with rfl | ⟨hqm, _⟩
    · exact hret
    · exact hregs q hqm
  cases arm
  · simp only [Bool.false_eq_true, ↓reduceIte, ESym.clearReg, List.mem_filter] at hp; exact hset p hp.1.1
  · simp only [↓reduceIte] at hp; exact hset p hp

theorem eholds_extend_var {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 s : State}
    {io : IoState} {ρ : Nat → Int} {sym : ESym} {v : Int}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym) :
    (∀ j, j < sym.nvars → extEnv ρ sym.nvars v j = ρ j) ∧
    rowEval (extEnv ρ sym.nvars v) (rowVar sym.nvars) = v ∧
    extEnv ρ sym.nvars v 0 = (s0.reg RSP : Int) ∧
    extEnv ρ sym.nvars v 1 = (input.length : Int) ∧
    (∀ r rv, sym.reg.lookup r = some rv → (s.reg r : Int) = rowEval (extEnv ρ sym.nvars v) rv) ∧
    (∀ f ∈ sym.facts, f.holds (extEnv ρ sym.nvars v)) ∧
    (0 ≤ rowEval (extEnv ρ sym.nvars v) sym.stdinPos ∧ (rowEval (extEnv ρ sym.nvars v) sym.stdinPos).toNat ≤ input.length ∧
      io.stdin = input.drop (rowEval (extEnv ρ sym.nvars v) sym.stdinPos).toNat) ∧
    (sym.stdinEof = true → rowEval (extEnv ρ sym.nvars v) sym.stdinPos = (input.length : Int)) ∧
    stdoutHolds defs input (extEnv ρ sym.nvars v) sym.stdoutRun io.stdout ∧
    (∀ sp ∈ sym.spans, SpanHolds defs input s0 s (extEnv ρ sym.nvars v) (sym.nvars + 1) sp) := by
  have hag : ∀ j, j < sym.nvars → extEnv ρ sym.nvars v j = ρ j := fun j hj => by simp [extEnv, Nat.ne_of_lt hj]
  refine ⟨hag, by simp [rowEval_var, extEnv],
    by rw [hag 0 (by have := W.ge2; omega)]; exact H.v0,
    by rw [hag 1 (by have := W.ge2; omega)]; exact H.v1,
    fun r rv hlk => by rw [H.regs r rv hlk, rowEval_agree (W.regs (r, rv) (lookup_mem hlk)) (fun j hj => (hag j hj).symm)],
    fun f hf => by rw [rowHolds_iff, rowEval_agree (W.facts f hf) hag]; exact H.facts f hf,
    by rw [rowEval_agree W.stdinPos hag]; exact H.stdinPos,
    fun he => by rw [rowEval_agree W.stdinPos hag]; exact H.stdinEof he, ?_, ?_⟩
  · cases hso : sym.stdoutRun with
    | none => have hs' := H.stdout; rw [hso] at hs'; exact hs'
    | some tr =>
      rcases tr with ⟨e0, sz0, r0⟩; have hs' := H.stdout; rw [hso] at hs'
      obtain ⟨bs0, hv0, hbl0, h0, hle0, hm0⟩ := hs'; have ws := (W.stdoutRun e0 sz0 r0 hso).2
      refine ⟨bs0, hv0, hbl0, ?_, ?_, ?_⟩ <;> rw [rowEval_agree ws hag] <;> assumption
  · intro sp hsp; have hs := H.spans sp hsp; have ws := W.spans sp hsp
    cases sp with
    | specBytes o sz ex =>
      simp only [FrameSpan.bounded, Bool.and_eq_true] at ws
      obtain ⟨hlo, hhi, bs, hbsVal, hbsLen, hbsMem⟩ := hs
      exact ⟨hlo, hhi, bs, SoundExecFold.evalSpec_symEnv_ext ws.1 (Nat.le_succ _) hag hbsVal, hbsLen, hbsMem⟩
    | stdinSlice _ _ _ =>
      simp only [FrameSpan.bounded, Bool.and_eq_true] at ws
      simp only [SpanHolds, rowEval_agree ws.1 hag, rowEval_agree ws.2 hag]; exact hs

private theorem sexprBounded_mono_n {n m : Nat} (hle : n ≤ m) :
    ∀ {bound : List String} (e : SExpr), sexprBounded n bound e = true → sexprBounded m bound e = true := by
  intro bound e
  induction e generalizing bound with
  | num _ | nil => intro h; exact h
  | name x =>
    intro h
    simp only [sexprBounded, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; cases hp : parseSymVar x with
      | none => simp [hp] at h3
      | some j => simp only [hp, decide_eq_true_eq] at h3 ⊢; omega
  | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihc h.1.1, iha h.1.2⟩, ihb h.2⟩
  | call _ a iha | list a iha | record _ a iha | field a _ iha => intro h; exact iha h
  | letx _ a b iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | each bd _ a b ihbd iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihbd h.1.1, iha h.1.2⟩, ihb h.2⟩
  | theNumber _ _ a b c iha ihb ihc =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihc h.2⟩
  | thePower _ _ c ihc => intro h; exact ihc h

theorem keepDisjointReadSpecs_sound {facts : List Row} {relBuf lenRow : Row} {ρ : Nat → Int}
    {arr : Array EItem} {idx idx' : Nat} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {sps kept : List FrameSpan},
      keepDisjointReadSpecs facts relBuf lenRow sps arr idx = .ok (kept, idx') →
      ∀ sp ∈ kept, sp ∈ sps ∧ ∃ o sz ex, sp = .specBytes o sz ex ∧ o + (sz : Int) ≤ rowEval ρ relBuf
  | [], kept, h => by
    simp only [keepDisjointReadSpecs] at h; obtain ⟨rfl, _⟩ := evPure_ok h; intro _ hm; cases hm
  | .specBytes o sz ex :: rest, kept, h => by
    simp only [keepDisjointReadSpecs] at h
    obtain ⟨_, _, he, h⟩ := evBind_ok h
    obtain ⟨r', _, hr, h⟩ := evBind_ok h
    obtain ⟨rfl, _⟩ := evPure_ok h
    have g := entail_sound he hf; rw [rowHolds_iff, rowEval_sub, rowEval_const] at g
    intro sp hsp; rcases List.mem_cons.mp hsp with rfl | hsp'
    · exact ⟨List.mem_cons_self, o, sz, ex, rfl, by omega⟩
    · obtain ⟨hm, o', sz', ex', heq, hle⟩ := keepDisjointReadSpecs_sound hf hr sp hsp'
      exact ⟨List.mem_cons_of_mem _ hm, o', sz', ex', heq, hle⟩
  | .stdinSlice _ _ _ :: rest, kept, h => by
    simp only [keepDisjointReadSpecs] at h
    intro sp hsp
    obtain ⟨hm, o', sz', ex', heq, hle⟩ := keepDisjointReadSpecs_sound hf h sp hsp
    exact ⟨List.mem_cons_of_mem _ hm, o', sz', ex', heq, hle⟩

theorem stepSyscall_exit_sound {world : List Program} {pieces : List Piece} {spec : ExecSpec} {defs : List Def}
    {input : List Byte} {s0 s : State} {io : IoState} {ρ : Nat → Int} {sym : ESym} {p : Program}
    {i : Instr} {branches : List ESym} {arr : Array EItem} {idx idx' : Nat} {codeRow : Row}
    (H : EHolds spec defs input s0 ρ sym s io)
    (hfetch : p.fetch s.rip = some i) (heff : i.effect = [.syscall])
    (hnrEq : s.reg (sysNrReg spec.arm64) = sysExitGroupNr spec.arm64)
    (hcode : sym.getReg (sysArg0 spec.arm64) = some codeRow)
    (hstep : (if sym.failed then do
        entail sym.facts (rowSub codeRow (rowConst 1))
        entail sym.facts (rowSub (rowConst 255) codeRow)
        pure []
      else do
        entailEq sym.facts codeRow (rowConst 0)
        entailEq sym.facts sym.stdinPos (rowVar 1)
        match sym.stdoutRun with
        | some (ex, sz, sent) =>
          if ex == spec.outExpr then do entailEq sym.facts sent (rowConst (sz : Int)); pure []
          else evErr "exec-verify: stdout expression at exit_group(0) does not match Carol's contract"
        | none => evErr "exec-verify: stdout is empty at exit_group(0)") arr idx = .ok (branches, idx')) :
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  have hcVal : (s.reg (sysArg0 spec.arm64) : Int) = rowEval ρ codeRow := H.regs _ _ hcode
  apply RunsExec.sysExit _ _ _ s io i hfetch heff hnrEq
  unfold ExecPost; rw [H.failed]
  cases hfl : sym.failed with
  | true =>
    simp only [hfl, ↓reduceIte] at hstep ⊢
    obtain ⟨_, _, h1, hstep⟩ := evBind_ok hstep
    obtain ⟨_, _, h2, _⟩ := evBind_ok hstep
    have g1 := entail_sound h1 H.facts; have g2 := entail_sound h2 H.facts
    rw [rowHolds_iff, rowEval_sub, rowEval_const] at g1 g2
    have hlt : s.reg (sysArg0 spec.arm64) < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    obtain ⟨_, _, hc0, hstep⟩ := evBind_ok hstep
    obtain ⟨_, _, hpos, hstep⟩ := evBind_ok hstep
    have hc0' := entailEq_sound hc0 H.facts; rw [rowEval_const] at hc0'
    have hpos' := entailEq_sound hpos H.facts; rw [rowEval_var, H.v1] at hpos'
    cases hout : sym.stdoutRun with
    | none => rw [hout] at hstep; exact (evErr_ok hstep).elim
    | some triple =>
      rcases triple with ⟨ex, sz, sent⟩; rw [hout] at hstep
      by_cases hexEq : ex == spec.outExpr
      · simp only [hexEq, ↓reduceIte] at hstep
        obtain ⟨_, _, hsent, _⟩ := evBind_ok hstep
        have hsent' := entailEq_sound hsent H.facts; rw [rowEval_const] at hsent'
        have hso := H.stdout; rw [hout] at hso
        obtain ⟨bs, hval, hblen, _, _, hmap⟩ := hso
        have hcode0 : s.reg (sysArg0 spec.arm64) % 256 = 0 := by
          have : s.reg (sysArg0 spec.arm64) = 0 := by omega
          simp [this]
        have hstdin0 : io.stdin = [] := by
          rw [H.stdinPos.2.2, show (rowEval ρ sym.stdinPos).toNat = input.length by omega, List.drop_length]
        have hexEq' : ex = spec.outExpr := beq_iff_eq.mp hexEq; subst hexEq'
        refine ⟨hcode0, hstdin0, bs, hval, ?_⟩
        rw [hmap, show (rowEval ρ sent).toNat = bs.length by omega, List.take_length]
      · simp only [hexEq, Bool.false_eq_true, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim

theorem stepSyscall_read_sound {world : List Program} {pieces : List Piece} {spec : ExecSpec} {defs : List Def}
    {input : List Byte} {s0 s : State} {io : IoState} {ρ : Nat → Int} {sym : ESym} {p : Program}
    {i : Instr} {branches : List ESym} {keptSpecs : List FrameSpan} {arr : Array EItem} {idx i1 i2 i3 idx' : Nat}
    {bufRow lenRow relBuf : Row}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hfetch : p.fetch s.rip = some i) (heff : i.effect = [.syscall])
    (hnrEq : s.reg (sysNrReg spec.arm64) = sysReadNr spec.arm64)
    (ha0 : s.reg (sysArg0 spec.arm64) = 0)
    (hbuf : sym.getReg (sysArg1 spec.arm64) = some bufRow)
    (hlen : sym.getReg (sysArg2 spec.arm64) = some lenRow)
    (hrel : rowSpBase bufRow = some relBuf)
    (he1 : entail sym.facts (rowAdd relBuf (rowConst (spec.stack : Int))) arr idx = .ok ((), i1))
    (he2 : entail sym.facts (rowSub lenRow (rowConst 1)) arr i1 = .ok ((), i2))
    (he3 : entail sym.facts (rowSub (rowConst 0) (rowAdd relBuf lenRow)) arr i2 = .ok ((), i3))
    (hkept : keepDisjointReadSpecs sym.facts relBuf lenRow sym.spans arr i3 = .ok (keptSpecs, idx'))
    (hbr : branches =
      let arm := spec.arm64
      let prevSlice := matchPrevSlice sym relBuf
      let sEof := afterSysSym arm
        { (sym.addFact (rowSub sym.stdinPos (rowVar 1))).addFact (rowSub (rowVar 1) sym.stdinPos) with stdinEof := true }
        (rowConst 0)
      let kVar := rowVar sym.nvars
      let newSpans := match prevSlice with
        | some (off, st, ln) => .stdinSlice off st (rowAdd ln kVar) :: keptSpecs
        | none => match rowAsConst relBuf with | some off => .stdinSlice off sym.stdinPos kVar :: keptSpecs | none => keptSpecs
      let sRead := afterSysSym arm
        { sym with
          nvars := sym.nvars + 1
          facts := rowSub kVar (rowConst 1) :: rowSub lenRow kVar :: rowSub (rowSub (rowVar 1) sym.stdinPos) kVar :: sym.facts
          stdinPos := rowAdd sym.stdinPos kVar
          spans := newSpans }
        kVar
      let eVar := rowVar sym.nvars
      let sErr := afterSysSym arm
        { sym with
          nvars := sym.nvars + 1
          facts := rowSub eVar (rowConst (M64 - 4095 : Int)) :: rowSub (rowConst (M64 - 1 : Int)) eVar :: sym.facts
          failed := true
          spans := [] }
        eVar
      [sEof, sRead, sErr])
    (hcont : ∀ b ∈ branches, ∀ ρ' s' io',
      s'.rip = p.base + i.next →
      (∀ j, j < sym.nvars → ρ' j = ρ j) →
      EHolds spec defs input s0 ρ' b s' io' → EWF b →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s' io') :
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  have g1 := entail_sound he1 H.facts; have g2 := entail_sound he2 H.facts; have g3 := entail_sound he3 H.facts
  rw [rowHolds_iff, rowEval_add, rowEval_const] at g1
  rw [rowHolds_iff, rowEval_sub, rowEval_const] at g2
  rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_add] at g3
  have hbufEq : (s.reg (sysArg1 spec.arm64) : Int) = (s0.reg RSP : Int) + rowEval ρ relBuf := by
    rw [H.regs _ _ hbuf, rowSpBase_eq hrel, H.v0]
  have hlenEq : (s.reg (sysArg2 spec.arm64) : Int) = rowEval ρ lenRow := H.regs _ _ hlen
  have hspFit : (spec.stack : Int) ≤ (s0.reg RSP : Int) ∧ (s0.reg RSP : Int) < (M64 : Int) := by
    have := H.spFit; omega
  have hlo : s0.reg RSP - spec.stack ≤ s.reg (sysArg1 spec.arm64) := by omega
  have hhi : s.reg (sysArg1 spec.arm64) + s.reg (sysArg2 spec.arm64) ≤ s0.reg RSP := by omega
  have hfit : s.reg (sysArg1 spec.arm64) + s.reg (sysArg2 spec.arm64) ≤ M64 := by omega
  have hal := allowed_execWrite (pieces := pieces) hlo hhi
  have wLen : rowBounded sym.nvars lenRow = true := W.regs _ (lookup_mem hlen)
  apply RunsExec.sysRead _ _ _ s io i hfetch heff hnrEq ha0 hfit hal
  · intro h0 u
    have hinEmpty : io.stdin = [] := h0.elim id (fun hz => absurd hz (by omega))
    have hposEnd : rowEval ρ sym.stdinPos = (input.length : Int) := by
      have hd := H.stdinPos.2.2; rw [hinEmpty] at hd
      have := congrArg List.length hd; simp at this
      have := H.stdinPos.1; have := H.stdinPos.2.1; omega
    refine hcont _ (by rw [hbr]; exact List.mem_cons_self) ρ _ io rfl (fun _ _ => rfl) ?_ ?_
    · refine ⟨H.v0, H.v1, H.spFit, afterSyscall_small H.small, H.data, H.outFrame,
              by simp [H.spBounds], by rw [afterSyscall_rsp]; simp [H.spEq],
              afterSysSym_regs (by decide) (by simp [rowEval_const]) (by simpa using H.regs),
              (fun _ _ hc => by simp at hc), ?_,
              by simp [flagHolds], by simp [flagHolds], by simp [H.failed],
              by simp [H.stdinPos], (fun _ => by simp [hposEnd]), by simp [H.stdout],
              (fun sp hsp => by simp only [afterSysSym_spans, addFact_spans, afterSysSym_nvars, addFact_nvars] at hsp ⊢; exact H.spans sp hsp)⟩
      intro f hf; simp only [afterSysSym_facts, ESym.addFact, List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · rw [rowHolds_iff, rowEval_sub, rowEval_var, H.v1]; omega
      · rw [rowHolds_iff, rowEval_sub, rowEval_var, H.v1]; omega
      · exact H.facts f hf
    · refine ⟨by simp [W.ge2],
              by simp only [afterSysSym_nvars, addFact_nvars]; exact afterSysSym_regs_wf (by simpa using W.regs) (rowConst_bounded _ _),
              (fun _ hp => by simp at hp),
              ?_, by simp [flagBounded], by simp [flagBounded], by simp [W.stdinPos],
              (fun ex sz r hr => by simp only [afterSysSym_stdoutRun, addFact_stdoutRun, afterSysSym_nvars, addFact_nvars] at hr ⊢; exact W.stdoutRun ex sz r hr),
              (fun sp hsp => by simp only [afterSysSym_spans, addFact_spans, afterSysSym_nvars, addFact_nvars] at hsp ⊢; exact W.spans sp hsp)⟩
      intro f hf; simp only [afterSysSym_facts, afterSysSym_nvars, ESym.addFact, List.mem_cons] at hf ⊢
      rcases hf with rfl | rfl | hf
      · exact combine_bounded (rowVar_bounded (by have := W.ge2; omega)) W.stdinPos
      · exact combine_bounded W.stdinPos (rowVar_bounded (by have := W.ge2; omega))
      · exact W.facts f hf
  · intro _ _ k hk1 hkm u
    obtain ⟨hag, hkv, hv0', hv1', hregs', hfacts', hpos', heof', hout', hspans'⟩ := eholds_extend_var (v := (k : Int)) H W
    have hklt : k < M64 := by omega
    have hposNat := H.stdinPos.1; have hposLe := H.stdinPos.2.1; have hdrop := H.stdinPos.2.2
    have hkin : k ≤ input.length - (rowEval ρ sym.stdinPos).toNat := by
      have hdl : io.stdin.length = input.length - (rowEval ρ sym.stdinPos).toNat := by rw [hdrop, List.length_drop]
      omega
    have htakeL : (io.stdin.take k).length = k := by rw [List.length_take, hdrop, List.length_drop]; omega
    have hbufMem : ∀ a, inExecFrame spec.stack s0 a = false →
        storeBytes s.mem (s.reg (sysArg1 spec.arm64)) (io.stdin.take k) a = s0.mem a := by
      intro a ha
      have hout : a < s.reg (sysArg1 spec.arm64) ∨ s.reg (sysArg1 spec.arm64) + (io.stdin.take k).length ≤ a := by
        simp only [inExecFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha; omega
      rw [storeBytes_out _ _ _ _ hout]; exact H.outFrame a ha
    have hkeptHolds : ∀ sp ∈ keptSpecs,
        SpanHolds defs input s0 (afterSyscall spec.arm64 p i s (storeBytes s.mem (s.reg (sysArg1 spec.arm64)) (io.stdin.take k)) k u)
          (extEnv ρ sym.nvars (k : Int)) (sym.nvars + 1) sp := by
      intro sp hsp
      obtain ⟨hm, o, sz, ex, rfl, hle⟩ := keepDisjointReadSpecs_sound H.facts hkept sp hsp
      obtain ⟨hloO, hhiO, bs, hbsVal, hbsLen, hbsMem⟩ := hspans' _ hm
      refine ⟨hloO, hhiO, bs, hbsVal, hbsLen, fun j hj => ?_⟩
      simp only [afterSyscall]
      rw [storeBytes_out _ _ _ _ (Or.inl (by omega))]
      exact hbsMem j hj
    have hkeptWf : ∀ sp ∈ keptSpecs, sp.bounded (sym.nvars + 1) = true := by
      intro sp hsp
      obtain ⟨hm, o, sz, ex, rfl, _⟩ := keepDisjointReadSpecs_sound H.facts hkept sp hsp
      have ws := W.spans _ hm; simp only [FrameSpan.bounded, Bool.and_eq_true] at ws ⊢
      exact ⟨sexprBounded_mono_n (Nat.le_succ _) ex ws.1, ws.2⟩
    refine hcont _ (by rw [hbr]; exact List.mem_cons_of_mem _ List.mem_cons_self) (extEnv ρ sym.nvars (k : Int)) _ _ rfl hag ?_ ?_
    · refine ⟨hv0', hv1', H.spFit, afterSyscall_small H.small, H.data, hbufMem,
              by simp [H.spBounds], by rw [afterSyscall_rsp]; simp [H.spEq],
              afterSysSym_regs hklt hkv.symm hregs', (fun _ _ hc => by simp at hc), ?_,
              by simp [flagHolds], by simp [flagHolds],
              by simp [H.failed], ?_, (fun h => by simp only [afterSysSym_stdinEof] at h; have he := H.stdinEof h; omega),
              by simp [hout'], ?_⟩
      · intro f hf; simp only [afterSysSym_facts, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hf
        · rw [rowHolds_iff, rowEval_sub, hkv, rowEval_const]; omega
        · rw [rowHolds_iff, rowEval_sub, rowEval_agree wLen hag, hkv]; omega
        · rw [rowHolds_iff, rowEval_sub, rowEval_sub, rowEval_var, hv1', rowEval_agree W.stdinPos hag, hkv]; omega
        · exact hfacts' f hf
      · simp only [afterSysSym_stdinPos, rowEval_add, rowEval_agree W.stdinPos hag, hkv]
        refine ⟨by omega, by omega, ?_⟩
        rw [hdrop, List.drop_drop, show (rowEval ρ sym.stdinPos + (k : Int)).toNat = (rowEval ρ sym.stdinPos).toNat + k by omega]
      · intro sp hsp; simp only [afterSysSym_spans, afterSysSym_nvars] at hsp ⊢
        cases hprev : matchPrevSlice sym relBuf with
        | none =>
          rw [hprev] at hsp
          cases hrc : rowAsConst relBuf with
          | none => rw [hrc] at hsp; exact hkeptHolds sp hsp
          | some off =>
            rw [hrc] at hsp; rcases List.mem_cons.mp hsp with rfl | hkm
            · have hrelC := rowAsConst_eq (ρ := ρ) hrc
              have hsp0 : rowEval (extEnv ρ sym.nvars (k : Int)) sym.stdinPos = rowEval ρ sym.stdinPos := rowEval_agree W.stdinPos hag
              simp only [SpanHolds, hsp0, hkv]
              refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j hj => ?_⟩
              have hadr : ((s0.reg RSP : Int) + off + (j : Int)).toNat = s.reg (sysArg1 spec.arm64) + j := by omega
              simp only [afterSyscall, hadr]; rw [storeBytes_in _ _ _ j (by omega)]
              simp only [List.getD, List.getElem_take, hdrop, List.getElem_drop,
                List.getElem?_eq_getElem (by omega : (rowEval ρ sym.stdinPos).toNat + j < input.length), Option.getD_some]
            · exact hkeptHolds sp hkm
        | some prev =>
          rcases prev with ⟨off, st, ln⟩; rw [hprev] at hsp
          rcases List.mem_cons.mp hsp with rfl | hkm
          · have hfound : FrameSpan.stdinSlice off st ln ∈ sym.spans ∧
                rowEval ρ relBuf = off + rowEval ρ ln ∧ rowEval ρ st + rowEval ρ ln = rowEval ρ sym.stdinPos := by
              unfold matchPrevSlice at hprev
              obtain ⟨l1, x, l2, heq, hxf, _⟩ := List.findSome?_eq_some_iff.mp hprev
              cases x with
              | specBytes _ _ _ => simp at hxf
              | stdinSlice o' s' l' =>
                simp only at hxf
                by_cases hcond : (rowSame relBuf (rowAdd (rowConst o') l') && rowSame (rowAdd s' l') sym.stdinPos) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hxf
                  obtain ⟨rfl, rfl, rfl⟩ := hxf
                  simp only [Bool.and_eq_true] at hcond
                  have e1 := rowSame_eq (ρ := ρ) hcond.1; rw [rowEval_add, rowEval_const] at e1
                  have e2 := rowSame_eq (ρ := ρ) hcond.2; rw [rowEval_add] at e2
                  exact ⟨by rw [heq]; simp, e1, e2⟩
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hxf; cases hxf
            obtain ⟨hmemPrev, hrelPrev, hstPrev⟩ := hfound
            have hspPrev := H.spans _ hmemPrev
            have wPrev := W.spans _ hmemPrev; simp only [FrameSpan.bounded, Bool.and_eq_true] at wPrev
            have hstAg : rowEval (extEnv ρ sym.nvars (k : Int)) st = rowEval ρ st := rowEval_agree wPrev.1 hag
            have hlnAg : rowEval (extEnv ρ sym.nvars (k : Int)) ln = rowEval ρ ln := rowEval_agree wPrev.2 hag
            simp only [SpanHolds, hstAg, rowEval_add, hlnAg, hkv]
            have hlo1 : -(s0.reg RSP : Int) ≤ off := hspPrev.1
            have hhi1 : off ≤ 0 := hspPrev.2.1
            have hst0 : 0 ≤ rowEval ρ st := hspPrev.2.2.1
            have hln0 : 0 ≤ rowEval ρ ln := hspPrev.2.2.2.1
            have hstln : (rowEval ρ st).toNat + (rowEval ρ ln).toNat ≤ input.length := hspPrev.2.2.2.2.1
            have hoffln : off + rowEval ρ ln ≤ 0 := hspPrev.2.2.2.2.2.1
            refine ⟨hlo1, hhi1, hst0, by omega, by omega, by omega, fun j hj => ?_⟩
            simp only [afterSyscall]
            by_cases hlt : j < (rowEval ρ ln).toNat
            · rw [storeBytes_out _ _ _ _ (Or.inl (by omega))]; exact hspPrev.2.2.2.2.2.2 j hlt
            · let j2 := j - (rowEval ρ ln).toNat
              have hj2 : j2 < k := by omega
              have hadr : ((s0.reg RSP : Int) + off + (j : Int)).toNat = s.reg (sysArg1 spec.arm64) + j2 := by omega
              rw [hadr, storeBytes_in _ _ _ j2 (by omega)]
              simp only [List.getD, List.getElem_take, hdrop, List.getElem_drop,
                List.getElem?_eq_getElem (by omega : (rowEval ρ st).toNat + j < input.length), Option.getD_some]
              congr 1; omega
          · exact hkeptHolds sp hkm
    · refine ⟨by simp; have := W.ge2; omega,
              by simp only [afterSysSym_nvars]; exact afterSysSym_regs_wf (fun p hp => rowBounded_mono (Nat.le_succ _) (W.regs p hp)) (rowVar_bounded (Nat.lt_succ_self _)),
              (fun _ hp => by simp at hp),
              ?_, by simp [flagBounded], by simp [flagBounded],
              by simp only [afterSysSym_nvars, afterSysSym_stdinPos]; exact combine_bounded (rowBounded_mono (Nat.le_succ _) W.stdinPos) (rowVar_bounded (Nat.lt_succ_self _)),
              (fun ex sz r hr => by simp only [afterSysSym_nvars, afterSysSym_stdoutRun] at hr ⊢; exact ⟨(W.stdoutRun ex sz r hr).1, rowBounded_mono (Nat.le_succ _) (W.stdoutRun ex sz r hr).2⟩), ?_⟩
      · intro f hf; simp only [afterSysSym_facts, afterSysSym_nvars, List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | rfl | hf
        · exact combine_bounded (rowVar_bounded (Nat.lt_succ_self _)) (rowConst_bounded _ _)
        · exact combine_bounded (rowBounded_mono (Nat.le_succ _) wLen) (rowVar_bounded (Nat.lt_succ_self _))
        · exact combine_bounded (combine_bounded (rowVar_bounded (by have := W.ge2; omega)) (rowBounded_mono (Nat.le_succ _) W.stdinPos)) (rowVar_bounded (Nat.lt_succ_self _))
        · exact rowBounded_mono (Nat.le_succ _) (W.facts f hf)
      · intro sp hsp; simp only [afterSysSym_spans, afterSysSym_nvars] at hsp ⊢
        cases hprev : matchPrevSlice sym relBuf with
        | none =>
          rw [hprev] at hsp
          cases hrc : rowAsConst relBuf with
          | none => rw [hrc] at hsp; exact hkeptWf sp hsp
          | some off =>
            rw [hrc] at hsp; rcases List.mem_cons.mp hsp with rfl | hkm
            · simp only [FrameSpan.bounded, Bool.and_eq_true]
              exact ⟨rowBounded_mono (Nat.le_succ _) W.stdinPos, rowVar_bounded (Nat.lt_succ_self _)⟩
            · exact hkeptWf sp hkm
        | some prev =>
          rcases prev with ⟨off, st, ln⟩; rw [hprev] at hsp
          rcases List.mem_cons.mp hsp with rfl | hkm
          · have hmemP : FrameSpan.stdinSlice off st ln ∈ sym.spans := by
              unfold matchPrevSlice at hprev
              obtain ⟨l1, x, l2, heq, hxf, _⟩ := List.findSome?_eq_some_iff.mp hprev
              cases x with
              | specBytes _ _ _ => simp at hxf
              | stdinSlice o' s' l' =>
                simp only at hxf
                by_cases hcond : (rowSame relBuf (rowAdd (rowConst o') l') && rowSame (rowAdd s' l') sym.stdinPos) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hxf
                  obtain ⟨rfl, rfl, rfl⟩ := hxf; rw [heq]; simp
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hxf; cases hxf
            have wp := W.spans _ hmemP; simp only [FrameSpan.bounded, Bool.and_eq_true] at wp
            simp only [FrameSpan.bounded, Bool.and_eq_true]
            exact ⟨rowBounded_mono (Nat.le_succ _) wp.1,
                   combine_bounded (rowBounded_mono (Nat.le_succ _) wp.2) (rowVar_bounded (Nat.lt_succ_self _))⟩
          · exact hkeptWf sp hkm
  · intro e he1' he2' errMem herrMem u
    obtain ⟨hag, hev, hv0', hv1', hregs', hfacts', hpos', heof', hout', _⟩ := eholds_extend_var (v := ((M64 - e : Nat) : Int)) H W
    have helt : M64 - e < M64 := by unfold M64; omega
    have hmemE : ∀ a, inExecFrame spec.stack s0 a = false → errMem a = s0.mem a := by
      intro a ha
      have hout : a < s.reg (sysArg1 spec.arm64) ∨ s.reg (sysArg1 spec.arm64) + s.reg (sysArg2 spec.arm64) ≤ a := by
        simp only [inExecFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha; omega
      rw [herrMem a hout]; exact H.outFrame a ha
    refine hcont _ (by rw [hbr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (extEnv ρ sym.nvars ((M64 - e : Nat) : Int)) _ _ rfl hag ?_ ?_
    · refine ⟨hv0', hv1', H.spFit, afterSyscall_small H.small, H.data, hmemE,
              by simp [H.spBounds], by rw [afterSyscall_rsp]; simp [H.spEq],
              afterSysSym_regs helt hev.symm hregs', (fun _ _ hc => by simp at hc), ?_,
              by simp [flagHolds], by simp [flagHolds],
              by simp, by simp [hpos'], (fun h => by simp only [afterSysSym_stdinEof, afterSysSym_stdinPos] at h ⊢; exact heof' h),
              by simp [hout'], (fun _ hc => by simp at hc)⟩
      intro f hf; simp only [afterSysSym_facts, List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · rw [rowHolds_iff, rowEval_sub, hev, rowEval_const]; unfold M64; omega
      · rw [rowHolds_iff, rowEval_sub, rowEval_const, hev]; unfold M64; omega
      · exact hfacts' f hf
    · refine ⟨by simp; have := W.ge2; omega,
              by simp only [afterSysSym_nvars]; exact afterSysSym_regs_wf (fun p hp => rowBounded_mono (Nat.le_succ _) (W.regs p hp)) (rowVar_bounded (Nat.lt_succ_self _)),
              (fun _ hp => by simp at hp),
              ?_, by simp [flagBounded], by simp [flagBounded],
              by simp only [afterSysSym_nvars, afterSysSym_stdinPos]; exact rowBounded_mono (Nat.le_succ _) W.stdinPos,
              (fun ex sz r hr => by simp only [afterSysSym_nvars, afterSysSym_stdoutRun] at hr ⊢; exact ⟨(W.stdoutRun ex sz r hr).1, rowBounded_mono (Nat.le_succ _) (W.stdoutRun ex sz r hr).2⟩),
              (fun _ hc => by simp at hc)⟩
      intro f hf; simp only [afterSysSym_facts, afterSysSym_nvars, List.mem_cons] at hf ⊢
      rcases hf with rfl | rfl | hf
      · exact combine_bounded (rowVar_bounded (Nat.lt_succ_self _)) (rowConst_bounded _ _)
      · exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded (Nat.lt_succ_self _))
      · exact rowBounded_mono (Nat.le_succ _) (W.facts f hf)

theorem stepSyscall_write_sound {world : List Program} {pieces : List Piece} {spec : ExecSpec} {defs : List Def}
    {input : List Byte} {s0 s : State} {io : IoState} {ρ : Nat → Int} {sym : ESym} {p : Program}
    {i : Instr} {branches : List ESym} {arr : Array EItem} {idx i1 i2 i3 i4 idx' : Nat}
    {bufRow lenRow relBuf : Row} {ex : SExpr} {sz : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hfetch : p.fetch s.rip = some i) (heff : i.effect = [.syscall])
    (hnrEq : s.reg (sysNrReg spec.arm64) = sysWriteNr spec.arm64)
    (ha0 : s.reg (sysArg0 spec.arm64) = 1)
    (hbuf : sym.getReg (sysArg1 spec.arm64) = some bufRow)
    (hlen : sym.getReg (sysArg2 spec.arm64) = some lenRow)
    (hrel : rowSpBase bufRow = some relBuf)
    (he1 : entail sym.facts (rowAdd relBuf (rowConst (spec.stack : Int))) arr idx = .ok ((), i1))
    (he2 : entail sym.facts (rowSub lenRow (rowConst 1)) arr i1 = .ok ((), i2))
    (he3 : entail sym.facts (rowSub (rowConst 0) (rowAdd relBuf lenRow)) arr i2 = .ok ((), i3))
    (hmatch : matchWriteSpan sym relBuf = some (ex, sz))
    (he4 : entail sym.facts (sentRowOf sym) arr i3 = .ok ((), i4))
    (he5 : entail sym.facts (rowSub (rowConst (sz : Int)) (rowAdd (sentRowOf sym) lenRow)) arr i4 = .ok ((), idx'))
    (hbr : branches =
      let arm := spec.arm64
      let sentRow := sentRowOf sym
      let kVar := rowVar sym.nvars
      let sWrote := afterSysSym arm
        { sym with
          nvars := sym.nvars + 1
          facts := rowSub kVar (rowConst 1) :: rowSub lenRow kVar :: sym.facts
          stdoutRun := some (ex, sz, rowAdd sentRow kVar) }
        kVar
      let eVar := rowVar sym.nvars
      let sErr := afterSysSym arm
        { sym with
          nvars := sym.nvars + 1
          facts := rowSub eVar (rowConst (M64 - 4095 : Int)) :: rowSub (rowConst (M64 - 1 : Int)) eVar :: sym.facts
          failed := true }
        eVar
      [sWrote, sErr])
    (hcont : ∀ b ∈ branches, ∀ ρ' s' io',
      s'.rip = p.base + i.next →
      (∀ j, j < sym.nvars → ρ' j = ρ j) →
      EHolds spec defs input s0 ρ' b s' io' → EWF b →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s' io') :
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  have g1 := entail_sound he1 H.facts; have g2 := entail_sound he2 H.facts
  have g3 := entail_sound he3 H.facts; have g4 := entail_sound he4 H.facts; have g5 := entail_sound he5 H.facts
  rw [rowHolds_iff, rowEval_add, rowEval_const] at g1
  rw [rowHolds_iff, rowEval_sub, rowEval_const] at g2
  rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_add] at g3
  rw [rowHolds_iff] at g4
  rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_add] at g5
  have hbufEq : (s.reg (sysArg1 spec.arm64) : Int) = (s0.reg RSP : Int) + rowEval ρ relBuf := by
    rw [H.regs _ _ hbuf, rowSpBase_eq hrel, H.v0]
  have hlenEq : (s.reg (sysArg2 spec.arm64) : Int) = rowEval ρ lenRow := H.regs _ _ hlen
  have hspFit : (spec.stack : Int) ≤ (s0.reg RSP : Int) ∧ (s0.reg RSP : Int) < (M64 : Int) := by
    have := H.spFit; omega
  have hlo : s0.reg RSP - spec.stack ≤ s.reg (sysArg1 spec.arm64) := by omega
  have hhi : s.reg (sysArg1 spec.arm64) + s.reg (sysArg2 spec.arm64) ≤ s0.reg RSP := by omega
  have hfit : s.reg (sysArg1 spec.arm64) + s.reg (sysArg2 spec.arm64) ≤ M64 := by omega
  have hal := allowed_execRead (pieces := pieces) hlo hhi
  have wLen : rowBounded sym.nvars lenRow = true := W.regs _ (lookup_mem hlen)
  have wSent : rowBounded sym.nvars (sentRowOf sym) = true := by
    unfold sentRowOf
    cases hso : sym.stdoutRun with
    | none => simp [rowConst_bounded]
    | some tr => rcases tr with ⟨e0, sz0, r0⟩; exact (W.stdoutRun e0 sz0 r0 hso).2
  have hfound : ∃ off, FrameSpan.specBytes off sz ex ∈ sym.spans ∧
      rowEval ρ relBuf = off + rowEval ρ (sentRowOf sym) ∧
      sexprNoSymVars [] ex = true ∧
      (∀ e0 sz0 r0, sym.stdoutRun = some (e0, sz0, r0) → e0 = ex ∧ sz0 = sz) := by
    unfold matchWriteSpan at hmatch
    obtain ⟨l1, x, l2, heq, hxf, _⟩ := List.findSome?_eq_some_iff.mp hmatch
    cases x with
    | stdinSlice _ _ _ => simp at hxf
    | specBytes o' sz' ex' =>
      change (if ((match sym.stdoutRun with | none => sexprNoSymVars [] ex' | some (e0, s0', _) => e0 == ex' && s0' == sz') &&
          rowSame relBuf (rowAdd (rowConst o') (sentRowOf sym))) = true then some (ex', sz') else none) = some (ex, sz) at hxf
      by_cases hcond : ((match sym.stdoutRun with | none => sexprNoSymVars [] ex' | some (e0, s0', _) => e0 == ex' && s0' == sz') &&
          rowSame relBuf (rowAdd (rowConst o') (sentRowOf sym))) = true
      · rw [if_pos hcond] at hxf; injection hxf with hxf; injection hxf with h1 h2; subst h1 h2
        simp only [Bool.and_eq_true] at hcond
        have e1 := rowSame_eq (ρ := ρ) hcond.2; rw [rowEval_add, rowEval_const] at e1
        have hnoSym : sexprNoSymVars [] ex' = true := by
          cases hso : sym.stdoutRun with
          | none => have h1 := hcond.1; rw [hso] at h1; exact h1
          | some tr =>
            rcases tr with ⟨e0, sz0, r0⟩; have h1 := hcond.1; rw [hso] at h1
            simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [← h1.1]; exact (W.stdoutRun e0 sz0 r0 hso).1
        refine ⟨o', by rw [heq]; simp, e1, hnoSym, fun e0 sz0 r0 hso => ?_⟩
        have hok := hcond.1; rw [hso] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok
      · rw [if_neg hcond] at hxf; cases hxf
  obtain ⟨off, hmemSp, hrelSp, hnoSymEx, hokEx⟩ := hfound
  obtain ⟨_, _, bs, hbsValSym, hbsLen, hbsMem⟩ := H.spans _ hmemSp
  have hbsVal : Value defs [("stdin", .bytes (input.map (·.val)))] ex (.bytes bs) :=
    (SoundExecFold.evalSpec_symEnv_stdin hnoSymEx).mp hbsValSym
  apply RunsExec.sysWrite _ _ _ s io i hfetch heff hnrEq ha0 hfit hal
  · intro hz; exact (absurd hz (by omega))
  · intro _ k hk1 hkl u
    obtain ⟨hag, hkv, hv0', hv1', hregs', hfacts', hpos', heof', _, hspans'⟩ := eholds_extend_var (v := (k : Int)) H W
    have hklt : k < M64 := by omega
    have hprevOut : io.stdout.map (·.val) = bs.take (rowEval ρ (sentRowOf sym)).toNat := by
      cases hso : sym.stdoutRun with
      | none =>
        have hs' : io.stdout = [] := by simpa [stdoutHolds, hso] using H.stdout
        simp [sentRowOf, hso, rowEval_const, hs']
      | some tr =>
        rcases tr with ⟨e0, sz0, r0⟩; obtain ⟨rfl, rfl⟩ := hokEx e0 sz0 r0 hso
        have hs' := H.stdout; rw [hso] at hs'; obtain ⟨bs0, hv0, _, _, _, hm0⟩ := hs'
        have hbsEq : bs0 = bs := by
          obtain ⟨f1, hf1⟩ := hv0; obtain ⟨f2, hf2⟩ := hbsVal
          have h1' := evalSpec_mono defs (Nat.le_max_left f1 f2) hf1
          have h2' := evalSpec_mono defs (Nat.le_max_right f1 f2) hf2
          rw [h1'] at h2'; injection h2' with h2'
          exact val_bytes_inj h2'
        subst hbsEq; simp only [sentRowOf, hso]; exact hm0
    refine hcont _ (by rw [hbr]; exact List.mem_cons_self) (extEnv ρ sym.nvars (k : Int)) _ _ rfl hag ?_ ?_
    · refine ⟨hv0', hv1', H.spFit, afterSyscall_small H.small, H.data, H.outFrame,
              by simp [H.spBounds], by rw [afterSyscall_rsp]; simp [H.spEq],
              afterSysSym_regs hklt hkv.symm hregs', (fun _ _ hc => by simp at hc), ?_,
              by simp [flagHolds], by simp [flagHolds],
              by simp [H.failed], by simp [hpos'], (fun h => by simp only [afterSysSym_stdinEof, afterSysSym_stdinPos] at h ⊢; exact heof' h),
              ?_, (fun sp hsp => by simp only [afterSysSym_spans, afterSysSym_nvars] at hsp ⊢; exact hspans' sp hsp)⟩
      · intro f hf; simp only [afterSysSym_facts, List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · rw [rowHolds_iff, rowEval_sub, hkv, rowEval_const]; omega
        · rw [rowHolds_iff, rowEval_sub, rowEval_agree wLen hag, hkv]; omega
        · exact hfacts' f hf
      · have hsentAg : rowEval (extEnv ρ sym.nvars (k : Int)) (sentRowOf sym) = rowEval ρ (sentRowOf sym) := rowEval_agree wSent hag
        simp only [afterSysSym_stdoutRun, stdoutHolds]
        refine ⟨bs, hbsVal, hbsLen, ?_, ?_, ?_⟩
        · change 0 ≤ rowEval (extEnv ρ sym.nvars (k : Int)) (rowAdd (sentRowOf sym) (rowVar sym.nvars))
          rw [rowEval_add, hsentAg, hkv]; omega
        · change (rowEval (extEnv ρ sym.nvars (k : Int)) (rowAdd (sentRowOf sym) (rowVar sym.nvars))).toNat ≤ sz
          rw [rowEval_add, hsentAg, hkv]; omega
        · change (io.stdout ++ loadBytes s.mem (s.reg (sysArg1 spec.arm64)) k).map (·.val) =
              bs.take (rowEval (extEnv ρ sym.nvars (k : Int)) (rowAdd (sentRowOf sym) (rowVar sym.nvars))).toNat
          rw [rowEval_add, hsentAg, hkv,
              show (rowEval ρ (sentRowOf sym) + (k : Int)).toNat = (rowEval ρ (sentRowOf sym)).toNat + k by omega]
          apply map_append_take hprevOut (loadBytes_length s.mem _ k) (by omega)
          intro j hj; rw [loadBytes_getElem s.mem _ k j hj]
          have hadr : s.reg (sysArg1 spec.arm64) + j = ((s0.reg RSP : Int) + off + (((rowEval ρ (sentRowOf sym)).toNat + j : Nat) : Int)).toNat := by omega
          rw [hadr]; exact hbsMem ((rowEval ρ (sentRowOf sym)).toNat + j) (by omega)
    · refine ⟨by simp; have := W.ge2; omega,
              by simp only [afterSysSym_nvars]; exact afterSysSym_regs_wf (fun p hp => rowBounded_mono (Nat.le_succ _) (W.regs p hp)) (rowVar_bounded (Nat.lt_succ_self _)),
              (fun _ hp => by simp at hp),
              ?_, by simp [flagBounded], by simp [flagBounded],
              by simp only [afterSysSym_nvars, afterSysSym_stdinPos]; exact rowBounded_mono (Nat.le_succ _) W.stdinPos,
              ?_, ?_⟩
      · intro f hf; simp only [afterSysSym_facts, afterSysSym_nvars, List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hf
        · exact combine_bounded (rowVar_bounded (Nat.lt_succ_self _)) (rowConst_bounded _ _)
        · exact combine_bounded (rowBounded_mono (Nat.le_succ _) wLen) (rowVar_bounded (Nat.lt_succ_self _))
        · exact rowBounded_mono (Nat.le_succ _) (W.facts f hf)
      · intro e1 sz1 r1 hr1; simp only [afterSysSym_stdoutRun, afterSysSym_nvars, Option.some.injEq, Prod.mk.injEq] at hr1 ⊢
        obtain ⟨rfl, _, rfl⟩ := hr1
        exact ⟨hnoSymEx, combine_bounded (rowBounded_mono (Nat.le_succ _) wSent) (rowVar_bounded (Nat.lt_succ_self _))⟩
      · intro sp hsp; simp only [afterSysSym_spans, afterSysSym_nvars] at hsp ⊢
        have ws := W.spans sp hsp
        cases sp with
        | specBytes _ _ ex_ =>
          simp only [FrameSpan.bounded, Bool.and_eq_true] at ws ⊢
          exact ⟨sexprBounded_mono_n (Nat.le_succ _) ex_ ws.1, ws.2⟩
        | stdinSlice _ _ _ =>
          simp only [FrameSpan.bounded, Bool.and_eq_true] at ws ⊢
          exact ⟨rowBounded_mono (Nat.le_succ _) ws.1, rowBounded_mono (Nat.le_succ _) ws.2⟩
  · intro e he1' he2' u
    obtain ⟨hag, hev, hv0', hv1', hregs', hfacts', hpos', heof', hout', hspans'⟩ := eholds_extend_var (v := ((M64 - e : Nat) : Int)) H W
    have helt : M64 - e < M64 := by unfold M64; omega
    refine hcont _ (by rw [hbr]; exact List.mem_cons_of_mem _ List.mem_cons_self) (extEnv ρ sym.nvars ((M64 - e : Nat) : Int)) _ _ rfl hag ?_ ?_
    · refine ⟨hv0', hv1', H.spFit, afterSyscall_small H.small, H.data, H.outFrame,
              by simp [H.spBounds], by rw [afterSyscall_rsp]; simp [H.spEq],
              afterSysSym_regs helt hev.symm hregs', (fun _ _ hc => by simp at hc), ?_,
              by simp [flagHolds], by simp [flagHolds],
              by simp, by simp [hpos'], (fun h => by simp only [afterSysSym_stdinEof, afterSysSym_stdinPos] at h ⊢; exact heof' h),
              by simp [hout'], (fun sp hsp => by simp only [afterSysSym_spans, afterSysSym_nvars] at hsp ⊢; exact hspans' sp hsp)⟩
      intro f hf; simp only [afterSysSym_facts, List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · rw [rowHolds_iff, rowEval_sub, hev, rowEval_const]; unfold M64; omega
      · rw [rowHolds_iff, rowEval_sub, rowEval_const, hev]; unfold M64; omega
      · exact hfacts' f hf
    · refine ⟨by simp; have := W.ge2; omega,
              by simp only [afterSysSym_nvars]; exact afterSysSym_regs_wf (fun p hp => rowBounded_mono (Nat.le_succ _) (W.regs p hp)) (rowVar_bounded (Nat.lt_succ_self _)),
              (fun _ hp => by simp at hp),
              ?_, by simp [flagBounded], by simp [flagBounded],
              by simp only [afterSysSym_nvars, afterSysSym_stdinPos]; exact rowBounded_mono (Nat.le_succ _) W.stdinPos,
              (fun ex1 sz1 r1 hr1 => by simp only [afterSysSym_nvars, afterSysSym_stdoutRun] at hr1 ⊢; exact ⟨(W.stdoutRun ex1 sz1 r1 hr1).1, rowBounded_mono (Nat.le_succ _) (W.stdoutRun ex1 sz1 r1 hr1).2⟩), ?_⟩
      · intro f hf; simp only [afterSysSym_facts, afterSysSym_nvars, List.mem_cons] at hf ⊢
        rcases hf with rfl | rfl | hf
        · exact combine_bounded (rowVar_bounded (Nat.lt_succ_self _)) (rowConst_bounded _ _)
        · exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded (Nat.lt_succ_self _))
        · exact rowBounded_mono (Nat.le_succ _) (W.facts f hf)
      · intro sp hsp; simp only [afterSysSym_spans, afterSysSym_nvars] at hsp ⊢
        have ws := W.spans sp hsp
        cases sp with
        | specBytes _ _ ex_ =>
          simp only [FrameSpan.bounded, Bool.and_eq_true] at ws ⊢
          exact ⟨sexprBounded_mono_n (Nat.le_succ _) ex_ ws.1, ws.2⟩
        | stdinSlice _ _ _ =>
          simp only [FrameSpan.bounded, Bool.and_eq_true] at ws ⊢
          exact ⟨rowBounded_mono (Nat.le_succ _) ws.1, rowBounded_mono (Nat.le_succ _) ws.2⟩

theorem stepSyscall_sound {world : List Program} {pieces : List Piece} {spec : ExecSpec} {defs : List Def}
    {input : List Byte} {s0 s : State} {io : IoState} {ρ : Nat → Int} {sym : ESym} {p : Program}
    {i : Instr} {branches : List ESym} {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hfetch : p.fetch s.rip = some i) (heff : i.effect = [.syscall])
    (hstep : stepSyscall spec sym arr idx = .ok (branches, idx'))
    (hcont : ∀ b ∈ branches, ∀ ρ' s' io',
      s'.rip = p.base + i.next →
      (∀ j, j < sym.nvars → ρ' j = ρ j) →
      EHolds spec defs input s0 ρ' b s' io' → EWF b →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s' io') :
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  unfold stepSyscall at hstep; dsimp only at hstep
  cases hnr : (sym.getReg (sysNrReg spec.arm64) >>= rowAsConst) with
  | none => rw [hnr] at hstep; exact (evErr_ok hstep).elim
  | some nr =>
    rw [hnr] at hstep
    cases hnrReg : sym.getReg (sysNrReg spec.arm64) with
    | none => simp [hnrReg] at hnr
    | some nrRow =>
      simp only [hnrReg, Option.bind_some] at hnr
      have hnrVal : (s.reg (sysNrReg spec.arm64) : Int) = nr := by rw [H.regs _ _ hnrReg, rowAsConst_eq hnr]
      by_cases hexit : nr == (sysExitGroupNr spec.arm64 : Int)
      · simp only [hexit, ↓reduceIte] at hstep
        have hnrEq : s.reg (sysNrReg spec.arm64) = sysExitGroupNr spec.arm64 := by have := beq_iff_eq.mp hexit; omega
        cases hcode : sym.getReg (sysArg0 spec.arm64) with
        | none => rw [hcode] at hstep; exact (evErr_ok hstep).elim
        | some codeRow => rw [hcode] at hstep; exact stepSyscall_exit_sound H hfetch heff hnrEq hcode hstep
      · simp only [hexit, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hread : nr == (sysReadNr spec.arm64 : Int)
        · simp only [hread, ↓reduceIte] at hstep
          have hnrEq : s.reg (sysNrReg spec.arm64) = sysReadNr spec.arm64 := by have := beq_iff_eq.mp hread; omega
          cases hfd : (sym.getReg (sysArg0 spec.arm64) >>= rowAsConst) with
          | none => simp only [hfd] at hstep; exact (evErr_ok hstep).elim
          | some fd =>
            cases hbuf : sym.getReg (sysArg1 spec.arm64) with
            | none => simp only [hfd, hbuf] at hstep; exact (evErr_ok hstep).elim
            | some bufRow =>
              cases hlen : sym.getReg (sysArg2 spec.arm64) with
              | none => simp only [hfd, hbuf, hlen] at hstep; exact (evErr_ok hstep).elim
              | some lenRow =>
                by_cases hfd0 : fd = 0
                · subst hfd0; simp only [hfd, hbuf, hlen] at hstep
                  cases hfdReg : sym.getReg (sysArg0 spec.arm64) with
                  | none => simp [hfdReg] at hfd
                  | some fdRow =>
                    simp only [hfdReg, Option.bind_some] at hfd
                    have ha0 : s.reg (sysArg0 spec.arm64) = 0 := by have := H.regs _ _ hfdReg; rw [rowAsConst_eq hfd] at this; omega
                    cases hrel : rowSpBase bufRow with
                    | none => rw [hrel] at hstep; exact (evErr_ok hstep).elim
                    | some relBuf =>
                      rw [hrel] at hstep
                      obtain ⟨_, _, he1, hstep⟩ := evBind_ok hstep
                      obtain ⟨_, _, he2, hstep⟩ := evBind_ok hstep
                      obtain ⟨_, _, he3, hstep⟩ := evBind_ok hstep
                      obtain ⟨keptSpecs, _, hkept, hstep⟩ := evBind_ok hstep
                      obtain ⟨hbr, _⟩ := evPure_ok hstep
                      exact stepSyscall_read_sound H W hfetch heff hnrEq ha0 hbuf hlen hrel he1 he2 he3 hkept hbr hcont
                · simp only [hfd, hbuf, hlen] at hstep
                  cases fd with
                  | ofNat n => cases n with | zero => exact (hfd0 rfl).elim | succ _ => exact (evErr_ok hstep).elim
                  | negSucc _ => exact (evErr_ok hstep).elim
        · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases hwrite : nr == (sysWriteNr spec.arm64 : Int)
          · simp only [hwrite, ↓reduceIte] at hstep
            have hnrEq : s.reg (sysNrReg spec.arm64) = sysWriteNr spec.arm64 := by have := beq_iff_eq.mp hwrite; omega
            cases hfd : (sym.getReg (sysArg0 spec.arm64) >>= rowAsConst) with
            | none => simp only [hfd] at hstep; exact (evErr_ok hstep).elim
            | some fd =>
              cases hbuf : sym.getReg (sysArg1 spec.arm64) with
              | none => simp only [hfd, hbuf] at hstep; exact (evErr_ok hstep).elim
              | some bufRow =>
                cases hlen : sym.getReg (sysArg2 spec.arm64) with
                | none => simp only [hfd, hbuf, hlen] at hstep; exact (evErr_ok hstep).elim
                | some lenRow =>
                  by_cases hfd1 : fd = 1
                  · subst hfd1; simp only [hfd, hbuf, hlen] at hstep
                    cases hfdReg : sym.getReg (sysArg0 spec.arm64) with
                    | none => simp [hfdReg] at hfd
                    | some fdRow =>
                      simp only [hfdReg, Option.bind_some] at hfd
                      have ha0 : s.reg (sysArg0 spec.arm64) = 1 := by have := H.regs _ _ hfdReg; rw [rowAsConst_eq hfd] at this; omega
                      cases hrel : rowSpBase bufRow with
                      | none => rw [hrel] at hstep; exact (evErr_ok hstep).elim
                      | some relBuf =>
                        rw [hrel] at hstep
                        obtain ⟨_, _, he1, hstep⟩ := evBind_ok hstep
                        obtain ⟨_, _, he2, hstep⟩ := evBind_ok hstep
                        obtain ⟨_, _, he3, hstep⟩ := evBind_ok hstep
                        cases hmatch : matchWriteSpan sym relBuf with
                        | none => rw [hmatch] at hstep; exact (evErr_ok hstep).elim
                        | some exsz =>
                          rcases exsz with ⟨ex, sz⟩; rw [hmatch] at hstep
                          obtain ⟨_, _, he4, hstep⟩ := evBind_ok hstep
                          obtain ⟨_, _, he5, hstep⟩ := evBind_ok hstep
                          obtain ⟨hbr, _⟩ := evPure_ok hstep
                          exact stepSyscall_write_sound H W hfetch heff hnrEq ha0 hbuf hlen hrel he1 he2 he3 hmatch he4 he5 hbr hcont
                  · simp only [hfd, hbuf, hlen] at hstep
                    cases fd with
                    | ofNat n =>
                      cases n with
                      | zero => exact (evErr_ok hstep).elim
                      | succ m => cases m with | zero => exact (hfd1 rfl).elim | succ _ => exact (evErr_ok hstep).elim
                    | negSucc _ => exact (evErr_ok hstep).elim
          · simp only [hwrite, Bool.false_eq_true, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim

/-! ## Section 8: Pure Callee Verification Soundness (`stepCall_sound`) -/

theorem store_outside (mem : Nat → Byte) (a v : Nat) :
    ∀ (n x : Nat), (x < a ∨ a + n ≤ x) → store mem a v n x = mem x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    simp only [store]
    rw [store_outside _ (a + 1) (v / 256) n x (by omega)]
    have hne : x ≠ a := by omega
    simp [hne]

theorem load_store (mem : Nat → Byte) (a : Nat) :
    ∀ (n v : Nat), load (store mem a v n) a n = v % 256 ^ n
  | 0, v => by simp [load, Nat.mod_one]
  | n + 1, v => by
    simp only [load, store]
    rw [store_outside _ (a + 1) (v / 256) n a (Or.inl (by omega))]
    simp only [↓reduceIte, load_store _ (a + 1) n (v / 256)]
    rw [Nat.pow_succ']
    have h1 : 256 * (v / 256) + v % 256 = v := Nat.div_add_mod v 256
    have h2 : 256 ^ n * ((v / 256) / 256 ^ n) + (v / 256) % 256 ^ n = v / 256 := Nat.div_add_mod (v / 256) (256 ^ n)
    have hlt1 : v % 256 < 256 := Nat.mod_lt v (by decide)
    have hlt2 : (v / 256) % 256 ^ n < 256 ^ n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hmul : 256 * (256 ^ n * ((v / 256) / 256 ^ n)) = 256 * 256 ^ n * ((v / 256) / 256 ^ n) := by
      rw [Nat.mul_assoc]
    have heq : v = 256 * 256 ^ n * ((v / 256) / 256 ^ n) + (v % 256 + 256 * ((v / 256) % 256 ^ n)) := by
      calc v = 256 * (v / 256) + v % 256 := h1.symm
        _ = 256 * (256 ^ n * ((v / 256) / 256 ^ n) + (v / 256) % 256 ^ n) + v % 256 := by rw [h2]
        _ = 256 * (256 ^ n * ((v / 256) / 256 ^ n)) + 256 * ((v / 256) % 256 ^ n) + v % 256 := by rw [Nat.mul_add]
        _ = 256 * 256 ^ n * ((v / 256) / 256 ^ n) + (v % 256 + 256 * ((v / 256) % 256 ^ n)) := by rw [hmul]; omega
    have hlt : v % 256 + 256 * ((v / 256) % 256 ^ n) < 256 * 256 ^ n := by
      have : (v / 256) % 256 ^ n + 1 ≤ 256 ^ n := hlt2
      have : 256 * ((v / 256) % 256 ^ n + 1) ≤ 256 * 256 ^ n := Nat.mul_le_mul_left 256 this
      rw [Nat.mul_add] at this; omega
    let M := 256 * 256 ^ n
    have heqM : v = M * ((v / 256) / 256 ^ n) + (v % 256 + 256 * ((v / 256) % 256 ^ n)) := heq
    have hltM : v % 256 + 256 * ((v / 256) % 256 ^ n) < M := hlt
    have hmod : (M * ((v / 256) / 256 ^ n) + (v % 256 + 256 * ((v / 256) % 256 ^ n))) % M =
        v % 256 + 256 * ((v / 256) % 256 ^ n) := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltM]
    rw [← heqM] at hmod
    exact hmod.symm

theorem afterCall_small {p q : Program} {i : Instr} {s : State} (hs : ∀ r, s.reg r < M64) :
    ∀ r, (afterCall p q i s).reg r < M64 := fun r => by
  cases hl : callLink i with
  | none =>
    rw [afterCall_stack hl]; dsimp only
    split
    · have := hs RSP; omega
    · exact hs r
  | some l =>
    rw [afterCall_link hl]; dsimp only
    split
    · exact Nat.mod_lt _ (by decide)
    · exact hs r

theorem afterCall_reg_ne {p q : Program} {i : Instr} {s : State} {arm : Bool} {r : Nat}
    (hlink : callLink i = if arm then some LINK else none)
    (hr1 : r ≠ RSP) (hr2 : arm = true → r ≠ LINK) :
    (afterCall p q i s).reg r = s.reg r := by
  cases arm
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlink
    rw [afterCall_stack hlink]; simp [hr1]
  · simp only [↓reduceIte] at hlink
    rw [afterCall_link hlink]; simp [hr2 rfl]

theorem afterCall_rsp_eq {p q : Program} {i : Instr} {s : State} {c : Contract}
    (hlink : callLink i = if c.arm64 then some LINK else none) :
    (afterCall p q i s).reg RSP = s.reg RSP - c.slot := by
  unfold Contract.slot
  cases ha : c.arm64
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlink ⊢
    rw [afterCall_stack hlink]; simp
  · simp only [ha, ↓reduceIte] at hlink ⊢
    rw [afterCall_link hlink]; simp [RSP, LINK]

theorem afterCall_backTo_eq {p q : Program} {i : Instr} {s : State} {c : Contract}
    (hlink : callLink i = if c.arm64 then some LINK else none)
    (hfit : p.base + i.next < M64) :
    c.backTo (afterCall p q i s) = p.base + i.next := by
  unfold Contract.backTo
  cases ha : c.arm64
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlink ⊢
    rw [afterCall_stack hlink]; dsimp only; simp only [↓reduceIte]
    rw [load_store]; exact Nat.mod_eq_of_lt (by simpa [M64] using hfit)
  · simp only [ha, ↓reduceIte] at hlink ⊢
    rw [afterCall_link hlink]; dsimp only; simp only [↓reduceIte]
    exact Nat.mod_eq_of_lt hfit

theorem afterCall_mem_outside {p q : Program} {i : Instr} {s : State} {c : Contract} {a : Nat}
    (hlink : callLink i = if c.arm64 then some LINK else none)
    (hslot : c.slot ≤ s.reg RSP)
    (hout : a < s.reg RSP - c.slot ∨ s.reg RSP ≤ a) :
    (afterCall p q i s).mem a = s.mem a := by
  unfold Contract.slot at hslot hout
  cases ha : c.arm64
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hlink hslot hout
    rw [afterCall_stack hlink]; dsimp only
    exact store_outside s.mem (s.reg RSP - 8) (p.base + i.next) 8 a (by omega)
  · simp only [ha, ↓reduceIte] at hlink
    rw [afterCall_link hlink]

theorem list_contains_iff_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} :
    xs.contains x = true ↔ x ∈ xs :=
  List.contains_iff_mem

theorem allDistinctStr_cons {x : String} {xs : List String}
    (h : allDistinctStr (x :: xs) = true) : x ∉ xs ∧ allDistinctStr xs = true := by
  simp only [allDistinctStr, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hm => ?_, h.2⟩
  have hc : xs.contains x = true := list_contains_iff_mem.mpr hm
  rw [hc] at h; exact Bool.noConfusion h.1

theorem allDistinctNat_cons {x : Nat} {xs : List Nat}
    (h : allDistinctNat (x :: xs) = true) : x ∉ xs ∧ allDistinctNat xs = true := by
  simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun hm => ?_, h.2⟩
  have hc : xs.contains x = true := list_contains_iff_mem.mpr hm
  rw [hc] at h; exact Bool.noConfusion h.1

theorem regOfIn_mem_regs {name : String} {r : Nat} :
    ∀ {args : List (String × Kind)} {regs : List Nat}, regOfIn name args regs = some r → r ∈ regs
  | [], _, h => by simp [regOfIn] at h
  | _ :: _, [], h => by simp [regOfIn] at h
  | (_, _) :: _, _ :: _, h => by
    simp only [regOfIn] at h
    split at h
    · injection h with h; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (regOfIn_mem_regs h)

theorem lookup_ne_cons {α β : Type} [BEq α] [LawfulBEq α] {k k' : α} {v : β} {xs : List (α × β)}
    (hne : k ≠ k') : ((k', v) :: xs).lookup k = xs.lookup k := by
  simp [List.lookup, beq_false_of_ne hne]

theorem checkBoundsFor_sound {facts : List Row} {x : String} {rv : Row} {ρ : Nat → Int}
    {arr : Array EItem} {idx idx' : Nat} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {bds : List (String × Nat)},
      checkBoundsFor facts x rv bds arr idx = .ok ((), idx') →
      ∀ b, (x, b) ∈ bds → rowEval ρ rv < (b : Int)
  | [], _, _, hm => by cases hm
  | (bx, bd) :: rest, hok, b, hm => by
    unfold checkBoundsFor at hok
    by_cases hbx : (bx == x) = true
    · simp only [hbx, ↓reduceIte] at hok
      obtain ⟨_, _, h1, h2⟩ := evBind_ok hok
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with _ hbd; subst hbd
        have g := entail_sound h1 hf
        rw [rowHolds_iff, rowEval_sub, rowEval_const] at g; omega
      · exact checkBoundsFor_sound hf h2 b hmem
    · simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hok
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with h1 _; exact (hbx (beq_iff_eq.mpr h1.symm)).elim
      · exact checkBoundsFor_sound hf hok b hmem

theorem checkOutVsOuts_sound {o1 : Int} {n1 : Nat} {arr : Array EItem} {idx idx' : Nat} :
    ∀ {os : List (Int × Nat)},
      checkOutVsOuts o1 n1 os arr idx = .ok ((), idx') →
      ∀ o2 n2, (o2, n2) ∈ os → o1 + (n1 : Int) ≤ o2 ∨ o2 + (n2 : Int) ≤ o1
  | [], _, _, _, hm => by cases hm
  | (o', n') :: rest, hok, o2, n2, hm => by
    unfold checkOutVsOuts at hok
    by_cases hcond : (o1 + (n1 : Int) ≤ o' || o' + (n' : Int) ≤ o1) = true
    · simp only [hcond, ↓reduceIte] at hok
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with ho hn; subst ho hn
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond; exact hcond
      · exact checkOutVsOuts_sound hok o2 n2 hmem
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hok; exact (evErr_ok hok).elim

theorem checkOutsPairwise_sound {arr : Array EItem} {idx idx' : Nat} :
    ∀ {os : List (Int × Nat)},
      checkOutsPairwise os arr idx = .ok ((), idx') →
      os.Pairwise fun (o1, n1) (o2, n2) => o1 + (n1 : Int) ≤ o2 ∨ o2 + (n2 : Int) ≤ o1
  | [], _ => List.Pairwise.nil
  | (o1, n1) :: rest, hok => by
    unfold checkOutsPairwise at hok
    obtain ⟨_, _, h1, h2⟩ := evBind_ok hok
    exact List.Pairwise.cons (fun p hp => checkOutVsOuts_sound h1 p.1 p.2 hp) (checkOutsPairwise_sound h2)

theorem checkOutVsReads_sound {facts : List Row} {oo : Int} {on : Nat} {ρ : Nat → Int}
    {arr : Array EItem} {idx idx' : Nat} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {rs : List (Int × Row)},
      checkOutVsReads facts oo on rs arr idx = .ok ((), idx') →
      ∀ ro rlen, (ro, rlen) ∈ rs → oo + (on : Int) ≤ ro ∨ ro + rowEval ρ rlen ≤ oo
  | [], _, _, _, hm => by cases hm
  | (ro', rl') :: rest, hok, ro, rlen, hm => by
    unfold checkOutVsReads at hok
    by_cases hle : oo + (on : Int) ≤ ro'
    · simp only [hle, ↓reduceIte] at hok
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with hr1 _; subst hr1; exact Or.inl hle
      · exact checkOutVsReads_sound hf hok ro rlen hmem
    · simp only [hle, ↓reduceIte] at hok
      obtain ⟨_, _, h1, h2⟩ := evBind_ok hok
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with hr1 hr2; subst hr1 hr2
        have g := entail_sound h1 hf
        rw [rowHolds_iff, rowEval_sub, rowEval_const] at g; exact Or.inr (by omega)
      · exact checkOutVsReads_sound hf h2 ro rlen hmem

theorem checkOutsVsReads_sound {facts : List Row} {rs : List (Int × Row)} {ρ : Nat → Int}
    {arr : Array EItem} {idx idx' : Nat} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {os : List (Int × Nat)},
      checkOutsVsReads facts rs os arr idx = .ok ((), idx') →
      ∀ oo on, (oo, on) ∈ os → ∀ ro rlen, (ro, rlen) ∈ rs → oo + (on : Int) ≤ ro ∨ ro + rowEval ρ rlen ≤ oo
  | [], _, _, _, hm, _, _, _ => by cases hm
  | (oo', on') :: rest, hok, oo, on, hm, ro, rlen, hr => by
    unfold checkOutsVsReads at hok
    obtain ⟨_, _, h1, h2⟩ := evBind_ok hok
    rcases List.mem_cons.mp hm with heq | hmem
    · injection heq with h1' h2'; subst h1' h2'
      exact checkOutVsReads_sound hf h1 ro rlen hr
    · exact checkOutsVsReads_sound hf h2 oo on hmem ro rlen hr

theorem checkDeclaredDisjoint_sound {facts : List Row} {spans : List (String × Int × Row)} {ρ : Nat → Int}
    {arr : Array EItem} {idx idx' : Nat} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {ds : List (String × String × Nat)},
      checkDeclaredDisjoint facts spans ds arr idx = .ok ((), idx') →
      ∀ x y L, (x, y, L) ∈ ds →
        L = 1 ∧ ∃ ox lx oy ly, spans.lookup x = some (ox, lx) ∧ spans.lookup y = some (oy, ly) ∧
          (ox + rowEval ρ lx ≤ oy ∨ oy + rowEval ρ ly ≤ ox)
  | [], _, _, _, _, hm => by cases hm
  | (x', y', L') :: rest, hok, x, y, L, hm => by
    unfold checkDeclaredDisjoint at hok
    by_cases hL : L' != 1
    · simp only [hL, ↓reduceIte] at hok; exact (evErr_ok hok).elim
    · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hok
      have hL1 : L' = 1 := by simp [bne] at hL; exact hL
      cases hx : spans.lookup x' with
      | none => simp only [hx] at hok; exact (evErr_ok hok).elim
      | some px =>
        rcases px with ⟨ox, lx⟩
        cases hy : spans.lookup y' with
        | none => simp only [hx, hy] at hok; exact (evErr_ok hok).elim
        | some py =>
          rcases py with ⟨oy, ly⟩
          simp only [hx, hy] at hok
          obtain ⟨_, _, hp, hrest⟩ := evBind_ok hok
          rcases List.mem_cons.mp hm with heq | hmem
          · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
            refine ⟨hL1, ox, lx, oy, ly, hx, hy, ?_⟩
            unfold checkPairDisjoint at hp
            by_cases ho : ox ≤ oy
            · simp only [ho, ↓reduceIte] at hp
              have g := entail_sound hp hf; rw [rowHolds_iff, rowEval_sub, rowEval_const] at g
              exact Or.inl (by omega)
            · simp only [ho, ↓reduceIte] at hp
              have g := entail_sound hp hf; rw [rowHolds_iff, rowEval_sub, rowEval_const] at g
              exact Or.inr (by omega)
          · exact checkDeclaredDisjoint_sound hf hrest x y L hmem

/-- Accumulator invariant carried through `checkCallArgs`. -/
structure CallAcc (spec : ExecSpec) (defs : List Def) (input : List Byte) (s0 s s_in : State)
    (ρ : Nat → Int) (sym : ESym) (c : Contract) (remArgs : List (String × Kind)) (remRegs : List Nat)
    (sub subW : List (String × SExpr)) (outs : List (String × Int × Nat))
    (reads : List (Int × Row)) (allB : List (String × Int × Row)) : Prop where
  subNames : ∀ p ∈ sub, p.1 ∉ remArgs.map Prod.fst
  subWNames : ∀ p ∈ subW, p.1 ∉ remArgs.map Prod.fst
  allBNames : ∀ p ∈ allB, p.1 ∉ remArgs.map Prod.fst
  subOk : ∀ x ex, (x, ex) ∈ sub →
    ∃ v, (envIn c s_in c.args c.argRegs).lookup x = some v ∧
      Value defs (SoundExecFold.symEnv input ρ sym.nvars) ex v
  subWOk : ∀ x ex, (x, ex) ∈ subW →
    ∃ v, (envWIn c s_in c.args c.argRegs).lookup x = some v ∧
      Value defs (SoundExecFold.symEnv input ρ sym.nvars) ex v
  subBounded : ∀ p ∈ sub, sexprBounded sym.nvars [] p.2 = true ∧ noSymBinders p.2 = true
  subWBounded : ∀ p ∈ subW, sexprBounded sym.nvars [] p.2 = true ∧ noSymBinders p.2 = true
  outsBounds : ∀ x o n, (x, o, n) ∈ outs → sym.spOff ≤ o ∧ o + (n : Int) ≤ 0
  readsBounds : ∀ o lr, (o, lr) ∈ reads → sym.spOff ≤ o ∧ 0 ≤ rowEval ρ lr ∧ o + rowEval ρ lr ≤ 0
  allBOk : ∀ x o lr, allB.lookup x = some (o, lr) →
    ∀ bx lx, c.bufSpan s_in x = some (bx, lx) →
      (bx : Int) = (s0.reg RSP : Int) + o ∧ (lx : Int) = rowEval ρ lr

theorem envIn_cons_lookup_ne {c : Contract} {s_in : State} {x y : String} {k : Kind} {r : Nat}
    {args : List (String × Kind)} {regs : List Nat} (hne : x ≠ y) :
    (envIn c s_in ((y, k) :: args) (r :: regs)).lookup x = (envIn c s_in args regs).lookup x := by
  cases k with
  | number => exact lookup_ne_cons hne
  | bytes len =>
    simp only [envIn]; cases c.regOf len
    · rfl
    · exact lookup_ne_cons hne
  | bytesConst n => exact lookup_ne_cons hne
  | out _ => rfl
  | fixed _ => rfl
  | inout _ => rfl
  | valArray _ _ _ => rfl

theorem envWIn_cons_lookup_ne {c : Contract} {s_in : State} {x y : String} {k : Kind} {r : Nat}
    {args : List (String × Kind)} {regs : List Nat} (hne : x ≠ y) :
    (envWIn c s_in ((y, k) :: args) (r :: regs)).lookup x = (envWIn c s_in args regs).lookup x := by
  cases k with
  | number => exact lookup_ne_cons hne
  | bytes len =>
    simp only [envWIn]; cases c.regOf len
    · rfl
    · exact lookup_ne_cons hne
  | bytesConst n => exact lookup_ne_cons hne
  | out _ => rfl
  | fixed _ => exact lookup_ne_cons hne
  | inout _ => exact lookup_ne_cons hne
  | valArray _ _ _ => rfl

theorem bufSpanIn_cons_ne {c : Contract} {reg : Nat → Nat} {x y : String} {k : Kind} {r : Nat}
    {args : List (String × Kind)} {regs : List Nat} (hne : x ≠ y) :
    bufSpanIn c reg x ((y, k) :: args) (r :: regs) = bufSpanIn c reg x args regs := by
  simp [bufSpanIn, beq_false_of_ne (Ne.symm hne)]

theorem bounds_step_non_number {x y : String} {k : Kind} {r r' : Nat}
    {rest : List (String × Kind)} {moreRegs : List Nat}
    (hxNotRest : x ∉ rest.map Prod.fst)
    (hnonNum : match k with | .number => False | _ => True)
    (hrg : regOfIn y ((x, k) :: rest) (r :: moreRegs) = some r')
    (hk' : ∃ k', (y, k') ∈ (x, k) :: rest ∧ match k' with | .number => True | _ => False) :
    regOfIn y rest moreRegs = some r' ∧ ∃ k', (y, k') ∈ rest ∧ match k' with | .number => True | _ => False := by
  obtain ⟨k', hkMem, hkNum⟩ := hk'
  simp only [regOfIn] at hrg
  by_cases hxy : (x == y) = true
  · have hyx : y = x := (beq_iff_eq.mp hxy).symm; subst hyx
    rcases List.mem_cons.mp hkMem with heq | hk''
    · injection heq with _ hkeq; subst hkeq
      cases k' <;> simp at hnonNum hkNum
    · exact (hxNotRest (List.mem_map.mpr ⟨(y, k'), hk'', rfl⟩)).elim
  · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hrg
    have hyx : y ≠ x := fun h => hxy (beq_iff_eq.mpr h.symm)
    have hk'' : (y, k') ∈ rest := (List.mem_cons.mp hkMem).resolve_left (fun h => hyx (Prod.mk.inj h).1)
    exact ⟨hrg, k', hk'', hkNum⟩

theorem findSpecBytes_mem {spans : List FrameSpan} {off : Int} {n : Nat} {ex : SExpr}
    (h : (spans.findSome? fun | .specBytes so sz e => if so == off && sz == n then some e else none | _ => none) = some ex) :
    FrameSpan.specBytes off n ex ∈ spans := by
  obtain ⟨l1, sp, l2, heqSp, hspf, _⟩ := List.findSome?_eq_some_iff.mp h
  cases sp with
  | stdinSlice _ _ _ => simp at hspf
  | specBytes so sz ex' =>
    simp only at hspf
    by_cases hc : (so == off && sz == n) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hspf; subst hspf
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, rfl⟩ := hc
      rw [heqSp]; simp
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hspf; cases hspf

private theorem matchStdinAtOff_mem {sym : ESym} {off : Int} {st ln : Row}
    (h : matchStdinAtOff sym off = some (st, ln)) : FrameSpan.stdinSlice off st ln ∈ sym.spans := by
  unfold matchStdinAtOff at h
  obtain ⟨l1, sp, l2, hspEq, hspf, _⟩ := List.findSome?_eq_some_iff.mp h
  cases sp with
  | specBytes _ _ _ => simp at hspf
  | stdinSlice o' s' l' =>
    simp only at hspf
    cases ho : (o' == off) with
    | false => simp [ho] at hspf
    | true =>
      simp only [ho, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspf
      obtain ⟨rfl, rfl⟩ := hspf
      have hoeq := beq_iff_eq.mp ho; subst hoeq; rw [hspEq]; simp

private theorem slice_stdin_value {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {st hi : Row}
    (hstB : rowBounded n st = true) (hhiB : rowBounded n hi = true)
    (hst0 : 0 ≤ rowEval ρ st) (hle : rowEval ρ st ≤ rowEval ρ hi) (hhiIn : rowEval ρ hi ≤ (input.length : Int)) :
    Value defs (SoundExecFold.symEnv input ρ n)
      (.slice (.name "stdin") (rowToSExpr st) (rowToSExpr hi))
      (.bytes (((input.drop (rowEval ρ st).toNat).take (rowEval ρ hi - rowEval ρ st).toNat).map (·.val))) := by
  have hhi0 : 0 ≤ rowEval ρ hi := by omega
  obtain ⟨f1, hf1⟩ := SoundExecFold.evalSpec_rowToSExpr (defs := defs) (input := input) hstB hst0
  obtain ⟨f2, hf2⟩ := SoundExecFold.evalSpec_rowToSExpr (defs := defs) (input := input) hhiB hhi0
  have hstM : evalSpec defs (max (max f1 f2) 1) (SoundExecFold.symEnv input ρ n) (.name "stdin") = some (.bytes (input.map (·.val))) :=
    evalSpec_mono defs (Nat.le_max_right _ 1) (by simp [evalSpec, SoundExecFold.symEnv_lookup_stdin])
  have h1M := evalSpec_mono defs (Nat.le_trans (Nat.le_max_left f1 f2) (Nat.le_max_left _ 1)) hf1
  have h2M := evalSpec_mono defs (Nat.le_trans (Nat.le_max_right f1 f2) (Nat.le_max_left _ 1)) hf2
  refine ⟨max (max f1 f2) 1 + 1, ?_⟩
  simp only [evalSpec, hstM, h1M, h2M, Val.bytes, List.length_map, hst0, hle, hhiIn, and_self, ↓reduceIte]
  simp only [List.map_take, List.map_drop]

/-- Suffix induction lemma for `checkCallArgs`. -/
theorem checkCallArgs_sound {spec : ExecSpec} {defs : List Def} {input : List Byte}
    {s0 s s_in : State} {io : IoState} {ρ : Nat → Int} {sym : ESym} {c : Contract}
    {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hregEq : ∀ r ∈ c.argRegs, s_in.reg r = s.reg r)
    (hmemEq : ∀ a : Nat, (s0.reg RSP : Int) + sym.spOff ≤ (a : Int) → s_in.mem a = s.mem a) :
    ∀ (args : List (String × Kind)) (regs : List Nat)
      (sub0 subW0 : List (String × SExpr)) (outs0 : List (String × Int × Nat))
      (reads0 : List (Int × Row)) (allB0 : List (String × Int × Row))
      (sub subW : List (String × SExpr)) (outs : List (String × Int × Nat))
      (reads : List (Int × Row)) (allB : List (String × Int × Row)),
      (∀ r ∈ regs, r ∈ c.argRegs) →
      allDistinctStr (args.map Prod.fst) = true →
      (∀ x, x ∈ args.map Prod.fst → (envIn c s_in c.args c.argRegs).lookup x = (envIn c s_in args regs).lookup x) →
      (∀ x, x ∈ args.map Prod.fst → (envWIn c s_in c.args c.argRegs).lookup x = (envWIn c s_in args regs).lookup x) →
      (∀ x, x ∈ args.map Prod.fst → c.bufSpan s_in x = bufSpanIn c s_in.reg x args regs) →
      CallAcc spec defs input s0 s s_in ρ sym c args regs sub0 subW0 outs0 reads0 allB0 →
      checkCallArgs sym c args regs sub0 subW0 outs0 reads0 allB0 arr idx =
        .ok ((sub, subW, outs, reads, allB), idx') →
      CallAcc spec defs input s0 s s_in ρ sym c [] [] sub subW outs reads allB ∧
      (∀ x r n, (x, r, n) ∈ outsIn args regs →
        ∃ o, (x, o, n) ∈ outs ∧ (s_in.reg r : Int) = (s0.reg RSP : Int) + o ∧ sym.spOff ≤ o ∧ o + (n : Int) ≤ 0) ∧
      (outs.length = outs0.length + (outsIn args regs).length) ∧
      (∀ r l, (r, l) ∈ regionsIn c args regs →
        ∃ o lr, (o, lr) ∈ reads ∧ (s_in.reg r : Int) = (s0.reg RSP : Int) + o ∧
          (l.val s_in : Int) = rowEval ρ lr ∧ sym.spOff ≤ o ∧ 0 ≤ rowEval ρ lr ∧ o + rowEval ρ lr ≤ 0) ∧
      (∀ x r n, (x, r, n) ∈ fixedsIn args regs →
        ∃ o, (o, rowConst n) ∈ reads ∧ (s_in.reg r : Int) = (s0.reg RSP : Int) + o ∧ sym.spOff ≤ o ∧ o + (n : Int) ≤ 0) ∧
      (∀ x b r, (x, b) ∈ c.bounds → regOfIn x args regs = some r →
        (∃ k, (x, k) ∈ args ∧ match k with | .number => True | _ => False) →
        s_in.reg r < b) ∧
      (∀ p ∈ outs0, p ∈ outs) ∧
      (∀ p ∈ reads0, p ∈ reads) := by
  intro args
  induction args generalizing idx with
  | nil =>
    intro regs sub0 subW0 outs0 reads0 allB0 sub subW outs reads allB _ _ _ _ _ acc hok
    simp only [checkCallArgs] at hok; obtain ⟨hpair, _⟩ := evPure_ok hok
    injection hpair with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4; injection h4 with h4 h5
    subst h1 h2 h3 h4 h5
    exact ⟨⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp,
             acc.subOk, acc.subWOk, acc.subBounded, acc.subWBounded, acc.outsBounds, acc.readsBounds, acc.allBOk⟩,
           (fun _ _ _ hm => by cases hm), by simp [outsIn],
           (fun _ _ hm => by cases hm), (fun _ _ _ hm => by cases hm),
           (fun _ _ _ _ hrg _ => by simp [regOfIn] at hrg),
           (fun _ h => h), (fun _ h => h)⟩
  | cons arg rest ih =>
    rcases arg with ⟨x, k⟩
    intro regs sub0 subW0 outs0 reads0 allB0 sub subW outs reads allB hregsSub hdist henv henvW hbufSp acc hok
    cases regs with
    | nil =>
      cases k <;> (simp only [checkCallArgs] at hok; exact (evErr_ok hok).elim)
    | cons r moreRegs =>
      obtain ⟨hxNotRest, hdistRest⟩ := allDistinctStr_cons hdist
      have hrIn : r ∈ c.argRegs := hregsSub r List.mem_cons_self
      have hmoreSub : ∀ q ∈ moreRegs, q ∈ c.argRegs := fun q hq => hregsSub q (List.mem_cons_of_mem _ hq)
      have hsrEq : s_in.reg r = s.reg r := hregEq r hrIn
      have henvRest : ∀ y, y ∈ rest.map Prod.fst →
          (envIn c s_in c.args c.argRegs).lookup y = (envIn c s_in rest moreRegs).lookup y := fun y hy => by
        have hne : y ≠ x := fun h => hxNotRest (h ▸ hy)
        rw [henv y (List.mem_cons_of_mem _ hy), envIn_cons_lookup_ne hne]
      have henvWRest : ∀ y, y ∈ rest.map Prod.fst →
          (envWIn c s_in c.args c.argRegs).lookup y = (envWIn c s_in rest moreRegs).lookup y := fun y hy => by
        have hne : y ≠ x := fun h => hxNotRest (h ▸ hy)
        rw [henvW y (List.mem_cons_of_mem _ hy), envWIn_cons_lookup_ne hne]
      have hbufRest : ∀ y, y ∈ rest.map Prod.fst →
          c.bufSpan s_in y = bufSpanIn c s_in.reg y rest moreRegs := fun y hy => by
        have hne : y ≠ x := fun h => hxNotRest (h ▸ hy)
        rw [hbufSp y (List.mem_cons_of_mem _ hy), bufSpanIn_cons_ne hne]
      cases k with
      | out n =>
        simp only [checkCallArgs] at hok
        cases hrv : sym.getReg r with
        | none => simp only [hrv] at hok; exact (evErr_ok hok).elim
        | some rv =>
          simp only [hrv] at hok
          cases hoff : rowSpOff rv with
          | none => simp only [hoff] at hok; exact (evErr_ok hok).elim
          | some off =>
            simp only [hoff] at hok
            by_cases hbd : (sym.spOff ≤ off && off + (n : Int) ≤ 0) = true
            · simp only [hbd, ↓reduceIte] at hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              have hsOff : (s_in.reg r : Int) = (s0.reg RSP : Int) + off := by
                rw [hsrEq, H.regs _ _ hrv, rowSpOff_eq hoff, H.v0]
              have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs sub0 subW0
                  ((x, off, n) :: outs0) reads0 ((x, off, rowConst n) :: allB0) :=
                ⟨fun p hp hm => acc.subNames p hp (List.mem_cons_of_mem _ hm),
                 fun p hp hm => acc.subWNames p hp (List.mem_cons_of_mem _ hm),
                 fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.allBNames p hp' (List.mem_cons_of_mem _ hm),
                 acc.subOk, acc.subWOk, acc.subBounded, acc.subWBounded,
                 (fun x' o' n' hm => by
                   rcases List.mem_cons.mp hm with heq | hm'
                   · injection heq with _ h2; injection h2 with ho hn; subst ho hn; exact hbd
                   · exact acc.outsBounds x' o' n' hm'),
                 acc.readsBounds,
                 fun y o' lr hlk bx lx hbs => by
                   by_cases hyx : y = x
                   · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
                     obtain ⟨rfl, rfl⟩ := hlk
                     rw [hbufSp y List.mem_cons_self] at hbs
                     simp only [bufSpanIn, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                     obtain ⟨rfl, rfl⟩ := hbs; exact ⟨hsOff, by simp [rowEval_const]⟩
                   · rw [lookup_ne_cons hyx] at hlk; exact acc.allBOk y o' lr hlk bx lx hbs⟩
              obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
                ih moreRegs sub0 subW0 ((x, off, n) :: outs0) reads0 ((x, off, rowConst n) :: allB0)
                  sub subW outs reads allB hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
              refine ⟨hAcc, ?_, by simp [outsIn, hOutLen]; omega, hReg, hFix,
                      fun y b r' hbm hrg hk' => let ⟨hr1, hk1⟩ := bounds_step_non_number hxNotRest trivial hrg hk'; hBds y b r' hbm hr1 hk1,
                      fun p hp => hOut0 p (List.mem_cons_of_mem _ hp), hRd0⟩
              intro x' r' n' hm
              rcases List.mem_cons.mp hm with heq | hm'
              · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
                exact ⟨off, hOut0 _ List.mem_cons_self, hsOff, hbd.1, hbd.2⟩
              · exact hOutIn x' r' n' hm'
            · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hok; exact (evErr_ok hok).elim
      | bytes lenNm =>
        simp only [checkCallArgs] at hok
        cases hrv : sym.getReg r with
        | none => simp only [hrv] at hok; exact (evErr_ok hok).elim
        | some rv =>
          cases hlr : c.regOf lenNm with
          | none => simp only [hrv, hlr] at hok; exact (evErr_ok hok).elim
          | some lr =>
            simp only [hrv, hlr] at hok
            cases hoff : rowSpOff rv with
            | none => simp only [hoff] at hok; exact (evErr_ok hok).elim
            | some off =>
              cases hlrow : sym.getReg lr with
              | none => simp only [hoff, hlrow] at hok; exact (evErr_ok hok).elim
              | some lrow =>
                simp only [hoff, hlrow] at hok
                by_cases hspLe : sym.spOff ≤ off
                · simp only [hspLe, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                  obtain ⟨_, _, he1, hok⟩ := evBind_ok hok
                  obtain ⟨_, _, he2, hok⟩ := evBind_ok hok
                  have g1 := entail_sound he1 H.facts; rw [rowHolds_iff] at g1
                  have g2 := entail_sound he2 H.facts; rw [rowHolds_iff, rowEval_sub, rowEval_const] at g2
                  have hlrIn : lr ∈ c.argRegs := regOfIn_mem_regs hlr
                  have hsOff : (s_in.reg r : Int) = (s0.reg RSP : Int) + off := by
                    rw [hsrEq, H.regs _ _ hrv, rowSpOff_eq hoff, H.v0]
                  have hslEq : (s_in.reg lr : Int) = rowEval ρ lrow := by
                    rw [hregEq lr hlrIn, H.regs _ _ hlrow]
                  by_cases hmat : matchStdinSlice sym off lrow = true
                  · simp only [hmat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                    obtain ⟨_, _, heqL, hok⟩ := evBind_ok hok
                    have hlIn : rowEval ρ lrow = (input.length : Int) := by
                      have := entailEq_sound heqL H.facts; rw [rowEval_var, H.v1] at this; exact this
                    have hspanBytes : ((List.range (s_in.reg lr)).map fun k => (s_in.mem (s_in.reg r + k)).val) = input.map (·.val) := by
                      unfold matchStdinSlice at hmat
                      obtain ⟨sp, hspMem, hspB⟩ := List.any_eq_true.mp hmat
                      cases sp with
                      | specBytes _ _ _ => simp at hspB
                      | stdinSlice so st sl =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hspB
                        obtain ⟨⟨rfl, hst⟩, hsl⟩ := hspB
                        have hst0 := rowSame_eq (ρ := ρ) hst; rw [rowEval_const] at hst0
                        have hsl0 := rowSame_eq (ρ := ρ) hsl
                        have hSH := H.spans _ hspMem
                        apply List.ext_getElem
                        · simp; omega
                        · intro j hj1 hj2
                          simp only [List.length_map, List.length_range] at hj1
                          simp only [List.getElem_map, List.getElem_range]
                          have hjIn : j < (rowEval ρ sl).toNat := by omega
                          have hadr : s_in.reg r + j = ((s0.reg RSP : Int) + so + (j : Int)).toNat := by omega
                          rw [hmemEq (s_in.reg r + j) (by omega), hadr]
                          have hb := hSH.2.2.2.2.2.2 j hjIn
                          rw [hb, show (rowEval ρ st).toNat + j = j by omega]
                          have hjIn' : j < input.length := by simpa using hj2
                          simp [List.getD, List.getElem?_eq_getElem hjIn']
                    have hxVal : Value defs (SoundExecFold.symEnv input ρ sym.nvars) (.name "stdin") (.bytes (input.map (·.val))) :=
                      ⟨1, by simp [evalSpec, SoundExecFold.symEnv_lookup_stdin]⟩
                    have hxEnv : (envIn c s_in c.args c.argRegs).lookup x = some (.bytes (input.map (·.val))) := by
                      rw [henv x List.mem_cons_self]; simp [envIn, hlr, hspanBytes]
                    have hxEnvW : (envWIn c s_in c.args c.argRegs).lookup x = some (.bytes (input.map (·.val))) := by
                      rw [henvW x List.mem_cons_self]; simp [envWIn, hlr, hspanBytes]
                    have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs
                        ((x, .name "stdin") :: sub0) ((x, .name "stdin") :: subW0)
                        outs0 ((off, lrow) :: reads0) ((x, off, lrow) :: allB0) :=
                      ⟨fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subNames p hp' (List.mem_cons_of_mem _ hm),
                       fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subWNames p hp' (List.mem_cons_of_mem _ hm),
                       fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.allBNames p hp' (List.mem_cons_of_mem _ hm),
                       (fun y ex hm => by
                         rcases List.mem_cons.mp hm with heq | hm'
                         · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnv, hxVal⟩
                         · exact acc.subOk y ex hm'),
                       (fun y ex hm => by
                         rcases List.mem_cons.mp hm with heq | hm'
                         · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnvW, hxVal⟩
                         · exact acc.subWOk y ex hm'),
                       (fun p hp => by
                         rcases List.mem_cons.mp hp with rfl | hp'
                         · exact ⟨by simp [sexprBounded], rfl⟩
                         · exact acc.subBounded p hp'),
                       (fun p hp => by
                         rcases List.mem_cons.mp hp with rfl | hp'
                         · exact ⟨by simp [sexprBounded], rfl⟩
                         · exact acc.subWBounded p hp'),
                       acc.outsBounds,
                       (fun o' lr' hm => by
                         rcases List.mem_cons.mp hm with heq | hm'
                         · injection heq with h1 h2; subst h1 h2; exact ⟨hspLe, g1, by omega⟩
                         · exact acc.readsBounds o' lr' hm'),
                       fun y o' lr' hlk bx lx hbs => by
                         by_cases hyx : y = x
                         · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
                           obtain ⟨rfl, rfl⟩ := hlk
                           rw [hbufSp y List.mem_cons_self] at hbs
                           simp only [bufSpanIn, beq_self_eq_true, ↓reduceIte, hlr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbs
                           obtain ⟨rfl, rfl⟩ := hbs; exact ⟨hsOff, hslEq⟩
                         · rw [lookup_ne_cons hyx] at hlk; exact acc.allBOk y o' lr' hlk bx lx hbs⟩
                    obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
                      ih moreRegs ((x, .name "stdin") :: sub0) ((x, .name "stdin") :: subW0) outs0 ((off, lrow) :: reads0) ((x, off, lrow) :: allB0)
                        sub subW outs reads allB hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
                    refine ⟨hAcc, hOutIn, hOutLen, ?_, hFix,
                            fun y b r' hbm hrg hk' => let ⟨hr1, hk1⟩ := bounds_step_non_number hxNotRest trivial hrg hk'; hBds y b r' hbm hr1 hk1,
                            hOut0, fun p hp => hRd0 p (List.mem_cons_of_mem _ hp)⟩
                    intro r' l' hm; simp only [regionsIn, hlr, List.mem_cons] at hm
                    rcases hm with heq | hm'
                    · injection heq with h1 h2; subst h1 h2
                      exact ⟨off, lrow, hRd0 _ List.mem_cons_self, hsOff, by simpa [RegionLen.val] using hslEq, hspLe, g1, by omega⟩
                    · exact hReg r' l' hm'
                  · simp only [hmat, Bool.false_eq_true, ↓reduceIte] at hok
                    cases hst : matchStdinAtOff sym off with
                    | none => simp only [hst] at hok; exact (evErr_ok hok).elim
                    | some stln =>
                      rcases stln with ⟨st, ln⟩; simp only [hst] at hok
                      obtain ⟨_, _, hlnEq, hok⟩ := evBind_ok hok
                      obtain ⟨_, _, hstNN, hok⟩ := evBind_ok hok
                      obtain ⟨_, _, hhiIn, hok⟩ := evBind_ok hok
                      have hmemSt := matchStdinAtOff_mem hst
                      have hSH := H.spans _ hmemSt
                      have wSt := W.spans _ hmemSt; simp only [FrameSpan.bounded, Bool.and_eq_true] at wSt
                      have wLr : rowBounded sym.nvars lrow = true := W.regs _ (lookup_mem hlrow)
                      have hlnEq' := entailEq_sound hlnEq H.facts
                      have hst0 := entail_sound hstNN H.facts; rw [rowHolds_iff] at hst0
                      have hhiLe := entail_sound hhiIn H.facts; rw [rowHolds_iff, rowEval_sub, rowEval_var, H.v1, rowEval_add] at hhiLe
                      let hiRow := rowAdd st lrow
                      let slBytes : List Nat := ((input.drop (rowEval ρ st).toNat).take (rowEval ρ hiRow - rowEval ρ st).toNat).map (·.val)
                      let slEx : SExpr := SExpr.slice (.name "stdin") (rowToSExpr st) (rowToSExpr hiRow)
                      have hspanBytes : ((List.range (s_in.reg lr)).map fun k => (s_in.mem (s_in.reg r + k)).val) = slBytes := by
                        apply List.ext_getElem
                        · simp only [slBytes, hiRow, rowEval_add, List.length_map, List.length_range, List.length_take, List.length_drop]; omega
                        · intro j hj1 hj2
                          simp only [List.length_map, List.length_range] at hj1
                          simp only [slBytes, hiRow, rowEval_add, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
                          have hjIn : j < (rowEval ρ ln).toNat := by omega
                          have hadr : s_in.reg r + j = ((s0.reg RSP : Int) + off + (j : Int)).toNat := by omega
                          rw [hmemEq (s_in.reg r + j) (by omega), hadr, hSH.2.2.2.2.2.2 j hjIn]
                          have hjLt : (rowEval ρ st).toNat + j < input.length := by omega
                          simp [List.getD, List.getElem?_eq_getElem hjLt]
                      have hxVal : Value defs (SoundExecFold.symEnv input ρ sym.nvars) slEx (.bytes slBytes) :=
                        slice_stdin_value wSt.1 (combine_bounded wSt.1 wLr) hst0 (by rw [rowEval_add]; omega) (by rw [rowEval_add]; omega)
                      have hxBd : sexprBounded sym.nvars [] slEx = true ∧ noSymBinders slEx = true := by
                        have b1 := SoundExecFold.rowToSExpr_bounded wSt.1
                        have b2 := SoundExecFold.rowToSExpr_bounded (r := hiRow) (combine_bounded wSt.1 wLr)
                        simp [slEx, sexprBounded, noSymBinders, b1.1, b1.2, b2.1, b2.2]
                      have hxEnv : (envIn c s_in c.args c.argRegs).lookup x = some (.bytes slBytes) := by
                        rw [henv x List.mem_cons_self]; simp [envIn, hlr, hspanBytes]
                      have hxEnvW : (envWIn c s_in c.args c.argRegs).lookup x = some (.bytes slBytes) := by
                        rw [henvW x List.mem_cons_self]; simp [envWIn, hlr, hspanBytes]
                      have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs
                          ((x, slEx) :: sub0) ((x, slEx) :: subW0)
                          outs0 ((off, lrow) :: reads0) ((x, off, lrow) :: allB0) :=
                        ⟨fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subNames p hp' (List.mem_cons_of_mem _ hm),
                         fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subWNames p hp' (List.mem_cons_of_mem _ hm),
                         fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.allBNames p hp' (List.mem_cons_of_mem _ hm),
                         (fun y ex hm => by
                           rcases List.mem_cons.mp hm with heq | hm'
                           · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnv, hxVal⟩
                           · exact acc.subOk y ex hm'),
                         (fun y ex hm => by
                           rcases List.mem_cons.mp hm with heq | hm'
                           · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnvW, hxVal⟩
                           · exact acc.subWOk y ex hm'),
                         (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxBd; exact acc.subBounded p hp'),
                         (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxBd; exact acc.subWBounded p hp'),
                         acc.outsBounds,
                         (fun o' lr' hm => by
                           rcases List.mem_cons.mp hm with heq | hm'
                           · injection heq with h1 h2; subst h1 h2; exact ⟨hspLe, g1, by omega⟩
                           · exact acc.readsBounds o' lr' hm'),
                         fun y o' lr' hlk bx lx hbs => by
                           by_cases hyx : y = x
                           · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
                             obtain ⟨rfl, rfl⟩ := hlk
                             rw [hbufSp y List.mem_cons_self] at hbs
                             simp only [bufSpanIn, beq_self_eq_true, ↓reduceIte, hlr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbs
                             obtain ⟨rfl, rfl⟩ := hbs; exact ⟨hsOff, hslEq⟩
                           · rw [lookup_ne_cons hyx] at hlk; exact acc.allBOk y o' lr' hlk bx lx hbs⟩
                      obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
                        ih moreRegs ((x, slEx) :: sub0) ((x, slEx) :: subW0) outs0 ((off, lrow) :: reads0) ((x, off, lrow) :: allB0)
                          sub subW outs reads allB hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
                      refine ⟨hAcc, hOutIn, hOutLen, ?_, hFix,
                              fun y b r' hbm hrg hk' => let ⟨hr1, hk1⟩ := bounds_step_non_number hxNotRest trivial hrg hk'; hBds y b r' hbm hr1 hk1,
                              hOut0, fun p hp => hRd0 p (List.mem_cons_of_mem _ hp)⟩
                      intro r' l' hm; simp only [regionsIn, hlr, List.mem_cons] at hm
                      rcases hm with heq | hm'
                      · injection heq with h1 h2; subst h1 h2
                        exact ⟨off, lrow, hRd0 _ List.mem_cons_self, hsOff, by simpa [RegionLen.val] using hslEq, hspLe, g1, by omega⟩
                      · exact hReg r' l' hm'
                · simp only [hspLe, decide_false, Bool.not_false, ↓reduceIte] at hok; exact (evErr_ok hok).elim
      | bytesConst n =>
        simp only [checkCallArgs] at hok
        cases hrv : sym.getReg r with
        | none => simp only [hrv] at hok; exact (evErr_ok hok).elim
        | some rv =>
          simp only [hrv] at hok
          cases hoff : rowSpOff rv with
          | none => simp only [hoff] at hok; exact (evErr_ok hok).elim
          | some off =>
            simp only [hoff] at hok
            by_cases hbd : (sym.spOff ≤ off && off + (n : Int) ≤ 0) = true
            · simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              have hsOff : (s_in.reg r : Int) = (s0.reg RSP : Int) + off := by
                rw [hsrEq, H.regs _ _ hrv, rowSpOff_eq hoff, H.v0]
              cases hsp : matchSpecBytes sym off n with
              | none =>
                simp only [hsp] at hok
                cases hst : matchStdinAtOff sym off with
                | none => simp only [hst] at hok; exact (evErr_ok hok).elim
                | some stln =>
                  rcases stln with ⟨st, ln⟩; simp only [hst] at hok
                  obtain ⟨_, _, hstNN, hok⟩ := evBind_ok hok
                  obtain ⟨_, _, hlnGe, hok⟩ := evBind_ok hok
                  obtain ⟨_, _, hhiIn, hok⟩ := evBind_ok hok
                  have hmemSt := matchStdinAtOff_mem hst
                  have hSH := H.spans _ hmemSt
                  have wSt := W.spans _ hmemSt; simp only [FrameSpan.bounded, Bool.and_eq_true] at wSt
                  have hst0 := entail_sound hstNN H.facts; rw [rowHolds_iff] at hst0
                  have hlnN := entail_sound hlnGe H.facts; rw [rowHolds_iff, rowEval_sub, rowEval_const] at hlnN
                  have hhiLe := entail_sound hhiIn H.facts; rw [rowHolds_iff, rowEval_sub, rowEval_var, H.v1, rowEval_add, rowEval_const] at hhiLe
                  let hiRow := rowAdd st (rowConst (n : Int))
                  let slBytes : List Nat := ((input.drop (rowEval ρ st).toNat).take (rowEval ρ hiRow - rowEval ρ st).toNat).map (·.val)
                  let slEx : SExpr := SExpr.slice (.name "stdin") (rowToSExpr st) (rowToSExpr hiRow)
                  have hspanBytes : ((List.range n).map fun k => (s_in.mem (s_in.reg r + k)).val) = slBytes := by
                    apply List.ext_getElem
                    · simp only [slBytes, hiRow, rowEval_add, rowEval_const, List.length_map, List.length_range, List.length_take, List.length_drop]; omega
                    · intro j hj1 hj2
                      simp only [List.length_map, List.length_range] at hj1
                      simp only [slBytes, hiRow, rowEval_add, rowEval_const, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
                      have hjIn : j < (rowEval ρ ln).toNat := by omega
                      have hadr : s_in.reg r + j = ((s0.reg RSP : Int) + off + (j : Int)).toNat := by omega
                      rw [hmemEq (s_in.reg r + j) (by omega), hadr, hSH.2.2.2.2.2.2 j hjIn]
                      have hjLt : (rowEval ρ st).toNat + j < input.length := by omega
                      simp [List.getD, List.getElem?_eq_getElem hjLt]
                  have hxVal : Value defs (SoundExecFold.symEnv input ρ sym.nvars) slEx (.bytes slBytes) :=
                    slice_stdin_value wSt.1 (combine_bounded wSt.1 (rowConst_bounded _ _)) hst0
                      (by rw [rowEval_add, rowEval_const]; omega) (by rw [rowEval_add, rowEval_const]; omega)
                  have hxBd : sexprBounded sym.nvars [] slEx = true ∧ noSymBinders slEx = true := by
                    have b1 := SoundExecFold.rowToSExpr_bounded wSt.1
                    have b2 := SoundExecFold.rowToSExpr_bounded (r := hiRow) (combine_bounded wSt.1 (rowConst_bounded _ _))
                    simp [slEx, sexprBounded, noSymBinders, b1.1, b1.2, b2.1, b2.2]
                  have hxEnv : (envIn c s_in c.args c.argRegs).lookup x = some (.bytes slBytes) := by
                    rw [henv x List.mem_cons_self]; simp [envIn, hspanBytes]
                  have hxEnvW : (envWIn c s_in c.args c.argRegs).lookup x = some (.bytes slBytes) := by
                    rw [henvW x List.mem_cons_self]; simp [envWIn, hspanBytes]
                  have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs
                      ((x, slEx) :: sub0) ((x, slEx) :: subW0) outs0 ((off, rowConst n) :: reads0) ((x, off, rowConst n) :: allB0) :=
                    ⟨fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subNames p hp' (List.mem_cons_of_mem _ hm),
                     fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subWNames p hp' (List.mem_cons_of_mem _ hm),
                     fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.allBNames p hp' (List.mem_cons_of_mem _ hm),
                     (fun y e' hm => by
                       rcases List.mem_cons.mp hm with heq | hm'
                       · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnv, hxVal⟩
                       · exact acc.subOk y e' hm'),
                     (fun y e' hm => by
                       rcases List.mem_cons.mp hm with heq | hm'
                       · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnvW, hxVal⟩
                       · exact acc.subWOk y e' hm'),
                     (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxBd; exact acc.subBounded p hp'),
                     (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxBd; exact acc.subWBounded p hp'),
                     acc.outsBounds,
                     (fun o' lr' hm => by
                       rcases List.mem_cons.mp hm with heq | hm'
                       · injection heq with h1 h2; subst h1 h2; exact ⟨hbd.1, by simp [rowEval_const], by simp [rowEval_const]; omega⟩
                       · exact acc.readsBounds o' lr' hm'),
                     fun y o' lr' hlk bx lx hbs => by
                       by_cases hyx : y = x
                       · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
                         obtain ⟨rfl, rfl⟩ := hlk
                         rw [hbufSp y List.mem_cons_self] at hbs
                         simp only [bufSpanIn, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                         obtain ⟨rfl, rfl⟩ := hbs; exact ⟨hsOff, by simp [rowEval_const]⟩
                       · rw [lookup_ne_cons hyx] at hlk; exact acc.allBOk y o' lr' hlk bx lx hbs⟩
                  obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
                    ih moreRegs ((x, slEx) :: sub0) ((x, slEx) :: subW0) outs0 ((off, rowConst n) :: reads0) ((x, off, rowConst n) :: allB0)
                      sub subW outs reads allB hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
                  refine ⟨hAcc, hOutIn, hOutLen, ?_, hFix,
                          fun y b r' hbm hrg hk' => let ⟨hr1, hk1⟩ := bounds_step_non_number hxNotRest trivial hrg hk'; hBds y b r' hbm hr1 hk1,
                          hOut0, fun p hp => hRd0 p (List.mem_cons_of_mem _ hp)⟩
                  intro r' l' hm; rcases List.mem_cons.mp hm with heq | hm'
                  · injection heq with h1 h2; subst h1 h2
                    exact ⟨off, rowConst n, hRd0 _ List.mem_cons_self, hsOff, by simp [RegionLen.val, rowEval_const], hbd.1, by simp [rowEval_const], by simp [rowEval_const]; omega⟩
                  · exact hReg r' l' hm'
              | some ex =>
                simp only [hsp] at hok
                have hmemSp := findSpecBytes_mem hsp
                obtain ⟨_, _, bs, hbsVal, hbsLen, hbsMem⟩ := H.spans _ hmemSp
                have wEx := W.spans _ hmemSp; simp only [FrameSpan.bounded, Bool.and_eq_true] at wEx
                have hspanBytes : ((List.range n).map fun k => (s_in.mem (s_in.reg r + k)).val) = bs := by
                  apply List.ext_getElem
                  · simp [hbsLen]
                  · intro j hj1 hj2
                    simp only [List.getElem_map, List.getElem_range]
                    have hadr : s_in.reg r + j = ((s0.reg RSP : Int) + off + (j : Int)).toNat := by omega
                    rw [hmemEq (s_in.reg r + j) (by omega), hadr]
                    rw [hbsMem j (by simpa using hj1)]; simp [List.getD, List.getElem?_eq_getElem hj2]
                have hxEnv : (envIn c s_in c.args c.argRegs).lookup x = some (.bytes bs) := by
                  rw [henv x List.mem_cons_self]; simp [envIn, hspanBytes]
                have hxEnvW : (envWIn c s_in c.args c.argRegs).lookup x = some (.bytes bs) := by
                  rw [henvW x List.mem_cons_self]; simp [envWIn, hspanBytes]
                have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs
                    ((x, ex) :: sub0) ((x, ex) :: subW0) outs0 ((off, rowConst n) :: reads0) ((x, off, rowConst n) :: allB0) :=
                  ⟨fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subNames p hp' (List.mem_cons_of_mem _ hm),
                   fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subWNames p hp' (List.mem_cons_of_mem _ hm),
                   fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.allBNames p hp' (List.mem_cons_of_mem _ hm),
                   (fun y e' hm => by
                     rcases List.mem_cons.mp hm with heq | hm'
                     · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnv, hbsVal⟩
                     · exact acc.subOk y e' hm'),
                   (fun y e' hm => by
                     rcases List.mem_cons.mp hm with heq | hm'
                     · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnvW, hbsVal⟩
                     · exact acc.subWOk y e' hm'),
                   (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact wEx; exact acc.subBounded p hp'),
                   (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact wEx; exact acc.subWBounded p hp'),
                   acc.outsBounds,
                   (fun o' lr' hm => by
                     rcases List.mem_cons.mp hm with heq | hm'
                     · injection heq with h1 h2; subst h1 h2; exact ⟨hbd.1, by simp [rowEval_const], by simp [rowEval_const]; omega⟩
                     · exact acc.readsBounds o' lr' hm'),
                   fun y o' lr' hlk bx lx hbs => by
                     by_cases hyx : y = x
                     · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
                       obtain ⟨rfl, rfl⟩ := hlk
                       rw [hbufSp y List.mem_cons_self] at hbs
                       simp only [bufSpanIn, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                       obtain ⟨rfl, rfl⟩ := hbs; exact ⟨hsOff, by simp [rowEval_const]⟩
                     · rw [lookup_ne_cons hyx] at hlk; exact acc.allBOk y o' lr' hlk bx lx hbs⟩
                obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
                  ih moreRegs ((x, ex) :: sub0) ((x, ex) :: subW0) outs0 ((off, rowConst n) :: reads0) ((x, off, rowConst n) :: allB0)
                    sub subW outs reads allB hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
                refine ⟨hAcc, hOutIn, hOutLen, ?_, hFix,
                        fun y b r' hbm hrg hk' => let ⟨hr1, hk1⟩ := bounds_step_non_number hxNotRest trivial hrg hk'; hBds y b r' hbm hr1 hk1,
                        hOut0, fun p hp => hRd0 p (List.mem_cons_of_mem _ hp)⟩
                intro r' l' hm; rcases List.mem_cons.mp hm with heq | hm'
                · injection heq with h1 h2; subst h1 h2
                  exact ⟨off, rowConst n, hRd0 _ List.mem_cons_self, hsOff, by simp [RegionLen.val, rowEval_const], hbd.1, by simp [rowEval_const], by simp [rowEval_const]; omega⟩
                · exact hReg r' l' hm'
            · simp only [hbd, Bool.not_false, ↓reduceIte] at hok; exact (evErr_ok hok).elim
      | fixed n =>
        simp only [checkCallArgs] at hok
        cases hrv : sym.getReg r with
        | none => simp only [hrv] at hok; exact (evErr_ok hok).elim
        | some rv =>
          simp only [hrv] at hok
          cases hoff : rowSpOff rv with
          | none => simp only [hoff] at hok; exact (evErr_ok hok).elim
          | some off =>
            simp only [hoff] at hok
            by_cases hbd : (sym.spOff ≤ off && off + (n : Int) ≤ 0) = true
            · simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
              have hsOff : (s_in.reg r : Int) = (s0.reg RSP : Int) + off := by
                rw [hsrEq, H.regs _ _ hrv, rowSpOff_eq hoff, H.v0]
              cases hsp : matchSpecBytes sym off n with
              | none => simp only [hsp] at hok; exact (evErr_ok hok).elim
              | some ex =>
                simp only [hsp] at hok
                have hmemSp := findSpecBytes_mem hsp
                obtain ⟨_, _, bs, hbsVal, hbsLen, hbsMem⟩ := H.spans _ hmemSp
                have wEx := W.spans _ hmemSp; simp only [FrameSpan.bounded, Bool.and_eq_true] at wEx
                have hspanBytes : ((List.range n).map fun k => (s_in.mem (s_in.reg r + k)).val) = bs := by
                  apply List.ext_getElem
                  · simp [hbsLen]
                  · intro j hj1 hj2
                    simp only [List.getElem_map, List.getElem_range]
                    have hadr : s_in.reg r + j = ((s0.reg RSP : Int) + off + (j : Int)).toNat := by omega
                    rw [hmemEq (s_in.reg r + j) (by omega), hadr]
                    rw [hbsMem j (by simpa using hj1)]; simp [List.getD, List.getElem?_eq_getElem hj2]
                have hxEnvW : (envWIn c s_in c.args c.argRegs).lookup x = some (.bytes bs) := by
                  rw [henvW x List.mem_cons_self]; simp [envWIn, hspanBytes]
                have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs
                    sub0 ((x, ex) :: subW0) outs0 ((off, rowConst n) :: reads0) ((x, off, rowConst n) :: allB0) :=
                  ⟨fun p hp hm => acc.subNames p hp (List.mem_cons_of_mem _ hm),
                   fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subWNames p hp' (List.mem_cons_of_mem _ hm),
                   fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.allBNames p hp' (List.mem_cons_of_mem _ hm),
                   acc.subOk,
                   (fun y e' hm => by
                     rcases List.mem_cons.mp hm with heq | hm'
                     · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnvW, hbsVal⟩
                     · exact acc.subWOk y e' hm'),
                   acc.subBounded,
                   (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact wEx; exact acc.subWBounded p hp'),
                   acc.outsBounds,
                   (fun o' lr' hm => by
                     rcases List.mem_cons.mp hm with heq | hm'
                     · injection heq with h1 h2; subst h1 h2; exact ⟨hbd.1, by simp [rowEval_const], by simp [rowEval_const]; omega⟩
                     · exact acc.readsBounds o' lr' hm'),
                   fun y o' lr' hlk bx lx hbs => by
                     by_cases hyx : y = x
                     · subst hyx; simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hlk
                       obtain ⟨rfl, rfl⟩ := hlk
                       rw [hbufSp y List.mem_cons_self] at hbs
                       simp only [bufSpanIn, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                       obtain ⟨rfl, rfl⟩ := hbs; exact ⟨hsOff, by simp [rowEval_const]⟩
                     · rw [lookup_ne_cons hyx] at hlk; exact acc.allBOk y o' lr' hlk bx lx hbs⟩
                obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
                  ih moreRegs sub0 ((x, ex) :: subW0) outs0 ((off, rowConst n) :: reads0) ((x, off, rowConst n) :: allB0)
                    sub subW outs reads allB hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
                refine ⟨hAcc, hOutIn, hOutLen, hReg, ?_,
                        fun y b r' hbm hrg hk' => let ⟨hr1, hk1⟩ := bounds_step_non_number hxNotRest trivial hrg hk'; hBds y b r' hbm hr1 hk1,
                        hOut0, fun p hp => hRd0 p (List.mem_cons_of_mem _ hp)⟩
                intro x' r' n' hm; rcases List.mem_cons.mp hm with heq | hm'
                · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
                  exact ⟨off, hRd0 _ List.mem_cons_self, hsOff, hbd.1, hbd.2⟩
                · exact hFix x' r' n' hm'
            · simp only [hbd, Bool.not_false, ↓reduceIte] at hok; exact (evErr_ok hok).elim
      | number =>
        simp only [checkCallArgs] at hok
        cases hrv : sym.getReg r with
        | none => rw [hrv] at hok; exact (evErr_ok hok).elim
        | some rv =>
          rw [hrv] at hok
          obtain ⟨_, _, he1, hok⟩ := evBind_ok hok
          obtain ⟨_, _, he2, hok⟩ := evBind_ok hok
          obtain ⟨_, _, hcb, hok⟩ := evBind_ok hok
          have hrvEq : (s_in.reg r : Int) = rowEval ρ rv := by rw [hsrEq, H.regs _ _ hrv]
          have g1 := entail_sound he1 H.facts; rw [rowHolds_iff] at g1
          have wRv : rowBounded sym.nvars rv = true := W.regs _ (lookup_mem hrv)
          have hrxVal : Value defs (SoundExecFold.symEnv input ρ sym.nvars) (rowToSExpr rv) (.int (s_in.reg r : Int)) := by
            rw [hrvEq]; exact SoundExecFold.evalSpec_rowToSExpr wRv g1
          have hrxBd : sexprBounded sym.nvars [] (rowToSExpr rv) = true ∧ noSymBinders (rowToSExpr rv) = true :=
            SoundExecFold.rowToSExpr_bounded wRv
          have hxEnv : (envIn c s_in c.args c.argRegs).lookup x = some (.int (s_in.reg r : Int)) := by
            rw [henv x List.mem_cons_self]; simp [envIn]
          have hxEnvW : (envWIn c s_in c.args c.argRegs).lookup x = some (.int (s_in.reg r : Int)) := by
            rw [henvW x List.mem_cons_self]; simp [envWIn]
          have acc' : CallAcc spec defs input s0 s s_in ρ sym c rest moreRegs
              ((x, rowToSExpr rv) :: sub0) ((x, rowToSExpr rv) :: subW0) outs0 reads0 allB0 :=
            ⟨fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subNames p hp' (List.mem_cons_of_mem _ hm),
             fun p hp hm => by rcases List.mem_cons.mp hp with rfl | hp'; exact hxNotRest hm; exact acc.subWNames p hp' (List.mem_cons_of_mem _ hm),
             fun p hp hm => acc.allBNames p hp (List.mem_cons_of_mem _ hm),
             (fun y e' hm => by
               rcases List.mem_cons.mp hm with heq | hm'
               · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnv, hrxVal⟩
               · exact acc.subOk y e' hm'),
             (fun y e' hm => by
               rcases List.mem_cons.mp hm with heq | hm'
               · injection heq with h1 h2; subst h1 h2; exact ⟨_, hxEnvW, hrxVal⟩
               · exact acc.subWOk y e' hm'),
             (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hrxBd; exact acc.subBounded p hp'),
             (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hrxBd; exact acc.subWBounded p hp'),
             acc.outsBounds, acc.readsBounds, acc.allBOk⟩
          obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, hOut0, hRd0⟩ :=
            ih moreRegs ((x, rowToSExpr rv) :: sub0) ((x, rowToSExpr rv) :: subW0) outs0 reads0 allB0 sub subW outs reads allB
              hmoreSub hdistRest henvRest henvWRest hbufRest acc' hok
          refine ⟨hAcc, hOutIn, hOutLen, hReg, hFix, ?_, hOut0, hRd0⟩
          intro y b r' hbm hrg hk'
          simp only [regOfIn] at hrg
          by_cases hxy : (x == y) = true
          · simp only [hxy, ↓reduceIte, Option.some.injEq] at hrg; subst hrg
            have hyx : y = x := (beq_iff_eq.mp hxy).symm; subst hyx
            have hlt := checkBoundsFor_sound H.facts hcb b hbm; omega
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hrg
            rcases hk' with ⟨k', hkm, hkn⟩
            have hyx : y ≠ x := fun h => hxy (beq_iff_eq.mpr h.symm)
            have hk'' : (y, k') ∈ rest := (List.mem_cons.mp hkm).resolve_left (fun h => hyx (Prod.mk.inj h).1)
            exact hBds y b r' hbm hrg ⟨k', hk'', hkn⟩
      | inout _ => simp only [checkCallArgs] at hok; exact (evErr_ok hok).elim
      | valArray _ _ _ => simp only [checkCallArgs] at hok; exact (evErr_ok hok).elim

theorem execVec512_data {perm : Perm} {bind : Bind} {s s' : State} {place v : Expr}
    (h : execVec512 perm bind s place v = some s') : s'.data = s.data := by
  unfold execVec512 at h
  cases hl : lanesOf512 perm bind s v with
  | none => simp [hl] at h
  | some lanes =>
    simp only [hl, Option.bind_eq_bind, Option.bind_some] at h
    by_cases h16 : (lanes.length != 16) = true
    · simp [h16] at h
    · simp only [h16, Bool.false_eq_true, ↓reduceIte] at h
      cases place with
      | name n =>
        simp only at h
        obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h; subst heq; rfl
      | call f args =>
        simp only at h
        cases ha : addr512 perm bind s f args with
        | none => simp [ha] at h
        | some a =>
          simp only [ha, Option.bind_eq_bind, Option.bind_some] at h
          by_cases hal : (allowed perm.write a 64) = true
          · simp [hal] at h; subst h; rfl
          · simp [hal] at h
      | number _ => simp at h
      | lane _ _ => simp at h

theorem execStmt_data {perm : Perm} {bind : Bind} {base u : Nat} {s s' : State} {st : Stmt}
    (h : execStmt perm bind base u s st = some s') : s'.data = s.data := by
  cases st with
  | nothing | touch _ => simp [execStmt] at h; subst h; rfl
  | ret | call _ | retLink _ | callLink _ _ | syscall => simp [execStmt] at h
  | vset512 place v => exact execVec512_data h
  | jump target cond =>
    simp only [execStmt] at h
    cases cond with
    | none =>
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h; subst heq; rfl
    | some fw =>
      rcases fw with ⟨fl, wn⟩
      by_cases hc : (condFlag s fl == wn) = true
      · simp only [hc, ↓reduceIte] at h
        obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h; subst heq; rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  | set place v =>
    simp only [execStmt] at h
    cases hval : (if isUnknown v = true then some u else value perm bind s v) with
    | none => simp [hval] at h
    | some x =>
      simp only [hval, Option.bind_eq_bind, Option.bind_some] at h
      cases place with
      | name n =>
        simp only at h
        by_cases hzf : n == "zf"
        · simp [hzf] at h; subst h; rfl
        · simp only [hzf, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hcf : n == "cf"
          · simp [hcf] at h; subst h; rfl
          · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h; subst heq; rfl
      | call f args =>
        simp only at h
        cases hm : memSize f with
        | none => simp [hm] at h
        | some sz =>
          cases hv : values perm bind s args with
          | none => simp [hm, hv] at h
          | some vs =>
            simp only [hm, hv] at h
            by_cases hal : allowed perm.write (sumList vs % M64) sz = true
            · simp [hal] at h; subst h; rfl
            · simp [hal] at h
      | number _ | lane _ _ => simp at h
  | vset place v =>
    simp only [execStmt] at h
    cases place with
    | name n =>
      simp only at h
      by_cases hab : (n == "above128") = true
      · simp only [hab, ↓reduceIte] at h
        by_cases hu : isUnknown v = true
        · simp [hu] at h; subst h; rfl
        · simp [hu] at h
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
        cases hv : vecOf bind n with
        | none => simp [hv] at h
        | some r =>
          cases hl : lanesOf perm bind s v with
          | none => simp [hv, hl] at h
          | some l => simp [hv, hl] at h; subst h; rfl
    | call f args =>
      simp only at h
      cases hv : values perm bind s args with
      | none => simp [hv] at h
      | some vs =>
        cases hl : vecArg bind s v with
        | none => simp [hv, hl] at h
        | some l =>
          simp only [hv, hl] at h
          by_cases hal : ((f == "mem128" || (f == "mem128a" && sumList vs % M64 % 16 == 0)) && allowed perm.write (sumList vs % M64) 16) = true
          · simp [hal] at h; subst h; rfl
          · simp [hal] at h
    | number _ | lane _ _ => simp at h

def outcomeData : Outcome → Nat → Nat
  | .next s' => s'.data
  | .returned s' => s'.data

theorem execAll_data_step {perm : Perm} {bind : Bind} {base : Nat} {u : Nat → Nat}
    {k : Nat} {s : State} {st : Stmt} {rest : List Stmt} {o : Outcome}
    (hstep : (match execStmt perm bind base (u k) s st with
      | some s' => execAll perm bind base u (k + 1) (noted bind s st s') rest
      | none => none) = some o)
    (ih : ∀ s1, execAll perm bind base u (k + 1) s1 rest = some o → outcomeData o = s1.data) :
    outcomeData o = s.data := by
  cases hs : execStmt perm bind base (u k) s st with
  | none => simp [hs] at hstep
  | some s1 =>
    simp only [hs] at hstep
    have hd1 : s1.data = s.data := execStmt_data hs
    have hd2 : outcomeData o = s1.data := ih (noted bind s st s1) hstep
    exact hd2.trans hd1

theorem execAll_data {perm : Perm} {bind : Bind} {base : Nat} {u : Nat → Nat}
    {k : Nat} {s : State} {sts : List Stmt} {o : Outcome}
    (h : execAll perm bind base u k s sts = some o) : outcomeData o = s.data := by
  induction sts generalizing k s with
  | nil => simp [execAll] at h; subst h; rfl
  | cons st rest ih =>
    cases st with
    | ret =>
      simp only [execAll] at h
      by_cases hal : allowed perm.read (s.reg RSP) 8 = true
      · simp [hal] at h; subst h; rfl
      · simp [hal] at h
    | retLink r =>
      simp only [execAll] at h
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp h; subst heq; rfl
    | nothing =>
      simp only [execAll, execStmt] at h; exact (ih h).trans (show (noted bind s .nothing s).data = s.data from rfl)
    | touch a =>
      simp only [execAll, execStmt] at h; exact (ih h).trans (show (noted bind s (.touch a) s).data = s.data from rfl)
    | call _ | callLink _ _ | syscall =>
      simp [execAll, execStmt] at h
    | set _ _ | vset _ _ | vset512 _ _ | jump _ _ =>
      exact execAll_data_step h (fun s1 h' => ih h')

theorem runsPlain_weaken {world : List Program} {perm : Perm} {p : Program} {Q Q' : State → Prop} {s : State}
    (hw : ∀ s', Q s' → Q' s') (h : RunsPlain world perm p Q s) : RunsPlain world perm p Q' s := by
  induction h with
  | step perm p Q s i hf hn _ hr ih =>
    exact RunsPlain.step perm p Q' s i hf hn (fun u s' hx => ih u s' hx hw) (fun u s' hx => hw s' (hr u s' hx))
  | call perm p Q s i nm q in1 R kp hf hc hq hsp hir hiw hr hk _ _ ihk =>
    exact RunsPlain.call perm p Q' s i nm q in1 R kp hf hc hq hsp hir hiw hr hk (fun s' hR => ihk s' hR hw)
  | tail perm p Q s i nm q in1 hf ht hq hir hiw _ ih =>
    exact RunsPlain.tail perm p Q' s i nm q in1 hf ht hq hir hiw (ih hw)

theorem runsPlain_data {world : List Program} {perm : Perm} {q : Program} {R : State → Prop} {s : State}
    (h : RunsPlain world perm q R s) : RunsPlain world perm q (fun s' => R s' ∧ s'.data = s.data) s := by
  induction h with
  | step perm p Q s i hf hn _ hr ih =>
    exact RunsPlain.step perm p _ s i hf hn
      (fun u s' hx => runsPlain_weaken (fun s2 ⟨hQ, hd⟩ => ⟨hQ, hd.trans (execAll_data hx)⟩) (ih u s' hx))
      (fun u s' hx => ⟨hr u s' hx, execAll_data hx⟩)
  | call perm p Q s i nm q1 in1 R1 kp hf hc hq hsp hir hiw _ hk _ ihc ihk =>
    exact RunsPlain.call perm p _ s i nm q1 in1 (fun s' => R1 s' ∧ s'.data = (afterCall p q1 i s).data) kp
      hf hc hq hsp hir hiw ihc (fun s' hR => hk s' hR.1)
      (fun s' hR => runsPlain_weaken (fun s2 ⟨hQ, hd⟩ => ⟨hQ, hd.trans (hR.2.trans (afterCall_data p q1 i s))⟩) (ihk s' hR.1))
  | tail perm p Q s i nm q1 in1 hf ht hq hir hiw _ ih =>
    exact RunsPlain.tail perm p _ s i nm q1 in1 hf ht hq hir hiw ih

theorem inouts_empty_outs_singleton {c : Contract} {outNm : String} {outSz : Nat}
    (hlen : c.outs.length = 1)
    (hmem : ∀ x r n, (x, r, n) ∈ c.outs → x = outNm ∧ n = outSz) :
    ∃ r, c.outs = [(outNm, r, outSz)] := by
  cases ho : c.outs with
  | nil => simp [ho] at hlen
  | cons p ps =>
    cases ps with
    | nil =>
      rcases p with ⟨x, r, n⟩
      obtain ⟨rfl, rfl⟩ := hmem x r n (by rw [ho]; exact List.mem_cons_self)
      exact ⟨r, rfl⟩
    | cons _ _ => simp [ho] at hlen

theorem regOfIn_mem {x : String} {r : Nat} :
    ∀ {args : List (String × Kind)} {regs : List Nat},
      regOfIn x args regs = some r → r ∈ regs
  | [], _, h => by simp [regOfIn] at h
  | _ :: _, [], h => by simp [regOfIn] at h
  | (n, _) :: args, r' :: regs, h => by
    simp only [regOfIn] at h
    split at h
    · injection h with heq; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (regOfIn_mem h)

theorem checkCallAligns_sound {spec : ExecSpec} {defs : List Def} {input : List Byte}
    {s0 s s_in : State} {ρ : Nat → Int} {io : IoState} {sym : ESym} {c : Contract}
    (H : EHolds spec defs input s0 ρ sym s io) (hsp16 : s0.reg RSP % 16 = 0)
    (hargRegOk : ∀ r ∈ c.argRegs, s_in.reg r = s.reg r)
    (hal : checkCallAligns sym c = true) :
    ∀ x al, (x, al) ∈ c.aligns → 0 < al → ∀ r, c.regOf x = some r → s_in.reg r % al = 0 := by
  intro x al hmem hpos r hreg
  have hall := (List.all_eq_true.mp hal) (x, al) hmem
  simp only [hreg, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  obtain ⟨⟨_, h16⟩, hbody⟩ := hall
  cases hg : sym.getReg r with
  | none => simp [hg] at hbody
  | some rv =>
    simp only [hg] at hbody
    cases ho : rowSpOff rv with
    | none => simp [ho] at hbody
    | some off =>
      simp only [ho, beq_iff_eq] at hbody
      have hsr : (s.reg r : Int) = (s0.reg RSP : Int) + off := by
        have h1 := H.regs r rv hg
        have h2 := rowSpOff_eq (ρ := ρ) ho
        rw [H.v0] at h2; omega
      have hrin : s_in.reg r = s.reg r := hargRegOk r (regOfIn_mem hreg)
      have hd16 : al ∣ 16 := Nat.dvd_of_mod_eq_zero h16
      have hdsp : al ∣ s0.reg RSP := Nat.dvd_trans hd16 (Nat.dvd_of_mod_eq_zero hsp16)
      have hspMod : (s0.reg RSP : Int) % (al : Int) = 0 := by
        obtain ⟨k, hk⟩ := hdsp
        have hkI : (s0.reg RSP : Int) = (al : Int) * (k : Int) := by exact_mod_cast hk
        rw [hkI]; exact Int.mul_emod_right _ _
      have hsum : ((s0.reg RSP : Int) + off) % (al : Int) = 0 := by
        rw [Int.add_emod, hspMod, hbody]; simp
      rw [← hsr] at hsum
      have hmodN : ((s.reg r % al : Nat) : Int) = 0 := by
        have := Int.natCast_emod (s.reg r) al
        omega
      rw [hrin]; exact Int.ofNat.inj hmodN

private theorem envIn_bytesConst_len {c : Contract} {s_in : State} {srcNm : String} {m : Nat} {v : Val} :
    ∀ {args : List (String × Kind)} {regs : List Nat},
      allDistinctStr (args.map Prod.fst) = true →
      (srcNm, Kind.bytesConst m) ∈ args →
      (envIn c s_in args regs).lookup srcNm = some v →
      ∃ bs : List Nat, v = .bytes bs ∧ bs.length = m
  | [], _, _, hm, _ => by cases hm
  | (y, k) :: rest, [], _, _, hlk => by cases k <;> simp [envIn] at hlk
  | (y, k) :: rest, r :: rgs, hdist, hm, hlk => by
    obtain ⟨hyNot, hdistR⟩ := allDistinctStr_cons hdist
    rcases List.mem_cons.mp hm with heq | hm'
    · injection heq with h1 h2; subst h1 h2
      simp only [envIn, List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
      subst hlk; exact ⟨_, rfl, by simp⟩
    · have hne : srcNm ≠ y := fun h => by
        subst h; exact hyNot (List.mem_map.mpr ⟨(srcNm, .bytesConst m), hm', rfl⟩)
      rw [envIn_cons_lookup_ne hne] at hlk
      exact envIn_bytesConst_len hdistR hm' hlk

theorem stepCall_sound {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 s : State} {io : IoState}
    {ρ : Nat → Int} {sym sNext : ESym} {p q : Program} {i : Instr} {name : String} {c : Contract}
    {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hsp16 : s0.reg RSP % 16 = 0) (hpfits : p.fits) (hqfits : q.fits)
    (hload : Loaded pieces s0) (hclear : ExecClear world pieces spec.stack s0)
    (hfetch : p.fetch s.rip = some i) (hcall : callTarget i = some name)
    (hfind : findProgram world name = some q) (hmeets : Meets world pieces c defs q)
    (hstep : stepCall defs features spec sym i c arr idx = .ok (sNext, idx'))
    (hcont : ∀ s',
      s'.rip = p.base + i.next →
      EHolds spec defs input s0 ρ sNext s' io → EWF sNext →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s' io) :
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  unfold stepCall at hstep
  cases harm : (c.arm64 != spec.arm64)
  case true => simp only [harm, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case false =>
  simp only [harm, Bool.false_eq_true, ↓reduceIte] at hstep
  have harmEq : c.arm64 = spec.arm64 := by simp only [bne_eq_false_iff_eq] at harm; exact harm
  cases hlnk : (callLink i != (if spec.arm64 then some LINK else none))
  case true => simp only [hlnk, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case false =>
  simp only [hlnk, Bool.false_eq_true, ↓reduceIte] at hstep
  have hlinkEq : callLink i = if spec.arm64 then some LINK else none := by
    simp only [bne_eq_false_iff_eq] at hlnk; exact hlnk
  have hlinkC : callLink i = if c.arm64 then some LINK else none := by rw [harmEq]; exact hlinkEq
  cases hneeds : (c.needs.all fun w => spec.needs.any fun h => featureCovers features h w)
  case false => simp only [hneeds, Bool.not_false, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case true =>
  simp only [hneeds, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hclT : callClausesOk c
  case false => simp only [hclT, Bool.not_false, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case true =>
  simp only [hclT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  unfold callClausesOk at hclT
  simp only [Bool.and_eq_true] at hclT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hlanes0⟩, hvalArr0⟩, hmbounds0⟩, hregBds0⟩, hpreLines0⟩, hatLeast0⟩, hstackBits⟩, hinouts0⟩, hdist⟩, hboundsNum⟩, hresDisj⟩ := hclT
  have hlanes : c.lanes = [] := List.isEmpty_iff.mp hlanes0
  have hvalArr : c.valArrays = [] := List.isEmpty_iff.mp hvalArr0
  have hmbounds : c.mbounds = [] := List.isEmpty_iff.mp hmbounds0
  have hregBds : c.regBounds = [] := List.isEmpty_iff.mp hregBds0
  have hpreLines : c.preLines = [] := List.isEmpty_iff.mp hpreLines0
  have hatLeast : c.atLeast = [] := List.isEmpty_iff.mp hatLeast0
  have hinouts : c.inouts = [] := List.isEmpty_iff.mp hinouts0
  cases halT : checkCallAligns sym c
  case false => simp only [halT, Bool.not_false, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case true =>
  simp only [halT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hargR : (c.argRegs.contains RSP || (spec.arm64 && c.argRegs.contains LINK))
  case true => simp only [hargR, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case false =>
  simp only [hargR, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hkeepR : (c.keeps.contains RSP || (spec.arm64 && c.keeps.contains LINK))
  case true => simp only [hkeepR, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case false =>
  simp only [hkeepR, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hmod16 : (sym.spOff % 16 != 0)
  case true => simp only [hmod16, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case false =>
  simp only [hmod16, Bool.false_eq_true, ↓reduceIte] at hstep
  have hspOff16 : sym.spOff % 16 = 0 := by simp only [bne_eq_false_iff_eq] at hmod16; exact hmod16
  by_cases hstkLe : -(spec.stack : Int) ≤ sym.spOff - (c.slot : Int) - (c.stack : Int)
  case neg => simp only [hstkLe, decide_false, Bool.not_false, ↓reduceIte] at hstep; exact (evErr_ok hstep).elim
  case pos =>
  simp only [hstkLe, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  obtain ⟨⟨sub, subW, outs, reads, allB⟩, _, hargs, hstep⟩ := evBind_ok hstep
  obtain ⟨_, _, hpair, hstep⟩ := evBind_ok hstep
  obtain ⟨_, _, hovs, hstep⟩ := evBind_ok hstep
  obtain ⟨_, _, hdisj, hstep⟩ := evBind_ok hstep
  obtain ⟨newSpans, _, hnewSp, hstep⟩ := evBind_ok hstep
  obtain ⟨hNextEq, _⟩ := evPure_ok hstep
  unfold computeCallSpans at hnewSp
  let s_in := afterCall p q i s
  have hargRegOk : ∀ r ∈ c.argRegs, s_in.reg r = s.reg r := fun r hr => by
    have h1 : r ≠ RSP := fun heq => by
      subst heq; have hc := list_contains_iff_mem.mpr hr; rw [hc] at hargR; simp at hargR
    have h2 : spec.arm64 = true → r ≠ LINK := fun ha heq => by
      subst heq; have hc := list_contains_iff_mem.mpr hr; rw [ha, hc] at hargR; simp at hargR
    exact afterCall_reg_ne hlinkEq h1 h2
  have hkeepRegOk : ∀ r ∈ c.keeps, s_in.reg r = s.reg r := fun r hr => by
    have h1 : r ≠ RSP := fun heq => by
      subst heq; have hc := list_contains_iff_mem.mpr hr; rw [hc] at hkeepR; simp at hkeepR
    have h2 : spec.arm64 = true → r ≠ LINK := fun ha heq => by
      subst heq; have hc := list_contains_iff_mem.mpr hr; rw [ha, hc] at hkeepR; simp at hkeepR
    exact afterCall_reg_ne hlinkEq h1 h2
  have hspIn : s_in.reg RSP = s.reg RSP - c.slot := afterCall_rsp_eq hlinkC
  have hsRsp : (s.reg RSP : Int) = (s0.reg RSP : Int) + sym.spOff := H.spEq
  have hspFit : (spec.stack : Int) ≤ (s0.reg RSP : Int) ∧ (s0.reg RSP : Int) < (M64 : Int) := by
    have := H.spFit; omega
  have hspBds := H.spBounds
  have hstackAt : c.stackAt s_in = c.stack := by
    unfold Contract.stackAt; cases hs : c.stackBits <;> simp [hs] at hstackBits ⊢
  have hmemEq : ∀ a : Nat, (s0.reg RSP : Int) + sym.spOff ≤ (a : Int) → s_in.mem a = s.mem a := fun a ha =>
    afterCall_mem_outside hlinkC (by omega) (Or.inr (by omega))
  have hinitAcc : CallAcc spec defs input s0 s s_in ρ sym c c.args c.argRegs [] [] [] [] [] :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ _ h => by cases h), (fun _ _ h => by cases h),
     (fun _ h => by cases h), (fun _ h => by cases h),
     (fun _ _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by simp at h)⟩
  obtain ⟨hAcc, hOutIn, hOutLen, hReg, hFix, hBds, _, _⟩ :=
    checkCallArgs_sound H W hargRegOk hmemEq c.args c.argRegs [] [] [] [] [] sub subW outs reads allB
      (fun _ h => h) hdist (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hinitAcc hargs
  have hOutSingle : ∃ outNm outOff outSz, outs = [(outNm, outOff, outSz)] := by
    cases ho : outs with
    | nil => rw [ho] at hnewSp; exact (evErr_ok hnewSp).elim
    | cons p1 ps =>
      cases ps with
      | nil => rcases p1 with ⟨a, b, d⟩; exact ⟨a, b, d, rfl⟩
      | cons _ _ => rw [ho] at hnewSp; exact (evErr_ok hnewSp).elim
  obtain ⟨outNm, outOff, outSz, hOutsEq⟩ := hOutSingle
  have hcOutsSingle : ∃ outReg, c.outs = [(outNm, outReg, outSz)] ∧ (s_in.reg outReg : Int) = (s0.reg RSP : Int) + outOff ∧
      sym.spOff ≤ outOff ∧ outOff + (outSz : Int) ≤ 0 := by
    have hl1 : c.outs.length = 1 := by
      change (outsIn c.args c.argRegs).length = 1
      rw [hOutsEq] at hOutLen; simp at hOutLen; omega
    obtain ⟨outReg, hce⟩ := inouts_empty_outs_singleton hl1 (fun x r n hm => by
      obtain ⟨o, hmo, _, _, _⟩ := hOutIn x r n hm
      rw [hOutsEq] at hmo; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmo
      exact ⟨hmo.1, hmo.2.2⟩)
    obtain ⟨o, hmo, hsr, hlo, hhi⟩ := hOutIn outNm outReg outSz (by change (outNm, outReg, outSz) ∈ c.outs; rw [hce]; exact List.mem_cons_self)
    rw [hOutsEq] at hmo; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmo
    have hoEq : o = outOff := hmo.2.1; subst hoEq
    exact ⟨outReg, hce, hsr, hlo, hhi⟩
  obtain ⟨outReg, hcOutsEq, houtRegEq, houtLo, houtHi⟩ := hcOutsSingle
  have hinFrameSub : ∀ a, c.inFrame s_in a = true → inExecFrame spec.stack s0 a = true := fun a ha => by
    simp only [Contract.inFrame, hstackAt, hspIn, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hinOutSub : ∀ a, c.inOut s_in a = true → inExecFrame spec.stack s0 a = true := fun a ha => by
    simp only [Contract.inOut, hcOutsEq, List.any_cons, List.any_nil, Bool.or_false,
      Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hinSlotSub : ∀ a, s_in.reg RSP ≤ a ∧ a < s_in.reg RSP + c.slot → inExecFrame spec.stack s0 a = true := fun a ha => by
    simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
  have hnoTables : c.tables = [] := by
    unfold Contract.tables
    have hnone : ∀ j, c.tableAt j = none := fun j => by
      unfold Contract.tableAt; cases c.fixeds[j]? with | none => rfl | some t => simp [hlanes]
    induction List.range c.fixeds.length with
    | nil => rfl
    | cons j js ih => simp [List.filterMap, hnone j, ih]
  have hnoLane : ∀ a, c.inLane s_in a = false := fun a => by simp [Contract.inLane, hnoTables]
  have hnoValArr : ∀ a, c.inValArray s_in a = false := fun a => by simp [Contract.inValArray, hvalArr]
  have hpiNext : p.base + i.next < M64 := by
    unfold Program.fetch at hfetch
    by_cases hlt : s.rip < p.base
    · simp [hlt] at hfetch
    · simp only [hlt, ↓reduceIte] at hfetch
      exact hpfits (s.rip - p.base, i) (lookup_mem hfetch)
  have hloadedIn : Loaded pieces s_in := by
    apply loaded_of_outFrame hload hclear (by rw [afterCall_data, H.data])
    intro a ha
    have hout : a < s.reg RSP - c.slot ∨ s.reg RSP ≤ a := by
      simp only [inExecFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha; omega
    rw [afterCall_mem_outside hlinkC (by omega) hout, H.outFrame a ha]
  have hclearIn : c.clear world pieces s_in := by
    intro a hfix
    have hfix0 : Fixed world pieces s0 a := by
      unfold Fixed at hfix ⊢
      have hinP : inPieces pieces s_in a = inPieces pieces s0 a := by
        unfold inPieces; simp only [s_in, afterCall_data, H.data]
      rw [hinP] at hfix; exact hfix
    have hnotF := hclear a hfix0
    refine ⟨?_, ?_, fun h => by have := hinSlotSub a h; rw [hnotF] at this; exact Bool.noConfusion this⟩
    · cases hf : c.inFrame s_in a with
      | false => rfl
      | true => have := hinFrameSub a hf; rw [hnotF] at this; exact Bool.noConfusion this
    · cases ho : c.inOut s_in a with
      | false => rfl
      | true => have := hinOutSub a ho; rw [hnotF] at this; exact Bool.noConfusion this
  have hpreIn : c.pre q s_in := by
    unfold Contract.pre
    refine ⟨afterCall_rip p q i s, afterCall_small H.small, by omega, by omega, hqfits,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r l hm; obtain ⟨o, lr, _, hsr, hlr, hlo, h0, hhi⟩ := hReg r l hm
      exact ⟨by omega, Or.inr (by omega)⟩
    · intro x r n hm; rw [hcOutsEq] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      obtain ⟨hxE, hrE, hnE⟩ := hm; rw [hrE, hnE]
      refine ⟨by omega, Or.inr (by omega), fun r' l' hm' => ?_⟩
      obtain ⟨o', lr', hmr', hsr', hlr', _, _, _⟩ := hReg r' l' hm'
      have hd := checkOutsVsReads_sound H.facts hovs outOff outSz (by rw [hOutsEq]; simp) o' lr' hmr'
      omega
    · rw [hcOutsEq]; exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
    · intro x r n hm; obtain ⟨o, hmr, hsr, hlo, hhi⟩ := hFix x r n hm
      refine ⟨by omega, Or.inr (by omega), fun x' r' n' hm' => ?_⟩
      rw [hcOutsEq] at hm'; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      obtain ⟨hxE, hrE, hnE⟩ := hm'; rw [hrE, hnE]
      have hd := checkOutsVsReads_sound H.facts hovs outOff outSz (by rw [hOutsEq]; simp) o (rowConst n) hmr
      rw [rowEval_const] at hd; omega
    · intro x b hbm r hrg
      have hnum := (List.all_eq_true.mp hboundsNum) (x, b) hbm
      obtain ⟨⟨y, ky⟩, hyMem, hyB⟩ := List.any_eq_true.mp hnum
      simp only [Bool.and_eq_true, beq_iff_eq] at hyB
      obtain ⟨rfl, hky⟩ := hyB
      exact hBds y b r hbm hrg ⟨ky, hyMem, by cases ky <;> simp at hky ⊢⟩
    · intro _ _ _ h; rw [hmbounds] at h; cases h
    · intro j _ _ _ _ h; unfold Contract.tableAt at h
      cases hfj : c.fixeds[j]? with
      | none => simp [hfj] at h
      | some t => simp [hfj, hlanes] at h
    · intro _ _ h; rw [hatLeast] at h; cases h
    · cases ha : c.arm64
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, hspIn, Contract.slot]; omega
      · simp only [ha, ↓reduceIte, hspIn, Contract.slot]; omega
    · intro _ _ h; rw [hpreLines] at h; cases h
    · intro _ _ _ _ _ h; rw [hvalArr] at h; cases h
    · exact checkCallAligns_sound H hsp16 hargRegOk halT
    · intro x y L hdm _ bx lx by_ ly hbx hby j1 hj1 j2 hj2
      obtain ⟨rfl, ox, lrx, oy, lry, hlx, hly, hsep⟩ := checkDeclaredDisjoint_sound H.facts hdisj x y L hdm
      obtain ⟨hx1, hx2⟩ := hAcc.allBOk x ox lrx hlx bx lx hbx
      obtain ⟨hy1, hy2⟩ := hAcc.allBOk y oy lry hly by_ ly hby
      omega
    · intro _ _ _ _ h; rw [hregBds] at h; cases h
  refine RunsExec.call (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io i name q
    (c.perm pieces s_in) (fun s' => c.post defs s_in s' ∧ s'.data = s_in.data) c.keeps hfetch hcall hfind ?_ ?_ ?_
    (runsPlain_data (hmeets s_in hloadedIn hclearIn hpreIn))
    (fun _ hR r hr => (hR.1.2.2.1 r hr).trans (hkeepRegOk r hr)) ?_
  · intro hnone
    have hslot8 : c.slot = 8 := by
      unfold Contract.slot; cases ha : c.arm64
      · rfl
      · simp [ha, hnone] at hlinkC
    exact ⟨by omega, allowed_execWrite (pieces := pieces) (by omega) (by omega)⟩
  · intro a ha
    simp only [Contract.perm, hnoLane, hnoValArr, Bool.or_false, Bool.or_eq_true] at ha
    simp only [execPerm, Bool.or_eq_true]
    rcases ha with (((((hf | hs) | hrg) | hfx))) | hpc
    · exact Or.inl (hinFrameSub a hf)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact Or.inl (hinSlotSub a hs)
    · obtain ⟨⟨r, l⟩, hrm, hrb⟩ := List.any_eq_true.mp hrg
      obtain ⟨o, lr, _, hsr, hlr, hlo, h0, hhi⟩ := hReg r l hrm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrb
      exact Or.inl (by simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega)
    · simp only [Contract.inFixed, hinouts, List.any_nil, Bool.or_false] at hfx
      obtain ⟨⟨x, r, n⟩, hfm, hfb⟩ := List.any_eq_true.mp hfx
      obtain ⟨o, _, hsr, hlo, hhi⟩ := hFix x r n hfm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfb
      exact Or.inl (by simp only [inExecFrame, Bool.and_eq_true, decide_eq_true_eq]; omega)
    · have hinP : inPieces pieces s_in a = inPieces pieces s0 a := by
        unfold inPieces; simp only [s_in, afterCall_data, H.data]
      exact Or.inr (hinP ▸ hpc)
  · intro a ha
    simp only [Contract.perm, Bool.or_eq_true] at ha
    rcases ha with hf | ho
    · exact hinFrameSub a hf
    · exact hinOutSub a ho
  · intro s' hR
    obtain ⟨hpost, hdataIn⟩ := hR
    have hdata' : (backFrom c.keeps s s').data = s0.data := hdataIn.trans ((afterCall_data p q i s).trans H.data)
    have hrip' : (backFrom c.keeps s s').rip = p.base + i.next := by
      show s'.rip = p.base + i.next
      rw [hpost.1, afterCall_backTo_eq hlinkC hpiNext]
    have hrsp' : (backFrom c.keeps s s').reg RSP = s.reg RSP := by
      show s'.reg RSP = s.reg RSP; rw [hpost.2.1, hspIn]; omega
    have houtFr' : ∀ a, inExecFrame spec.stack s0 a = false → (backFrom c.keeps s s').mem a = s0.mem a := by
      intro a ha
      show s'.mem a = s0.mem a
      have hf : c.inFrame s_in a = false := by
        cases h : c.inFrame s_in a
        · rfl
        · have := hinFrameSub a h; rw [ha] at this; exact Bool.noConfusion this
      have ho : c.inOut s_in a = false := by
        cases h : c.inOut s_in a
        · rfl
        · have := hinOutSub a h; rw [ha] at this; exact Bool.noConfusion this
      rw [hpost.2.2.2.1 a hf ho]
      have hout : a < s.reg RSP - c.slot ∨ s.reg RSP ≤ a := by
        simp only [inExecFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha; omega
      rw [afterCall_mem_outside hlinkC (by omega) hout, H.outFrame a ha]
    have hpreVals : c.preVals defs s_in := fun _ _ _ _ _ h => by rw [hvalArr] at h; cases h
    have hens := hpost.2.2.2.2.2.2.1 hpreVals
    have hnewSpanOk : ∃ ex', newSpans = .specBytes outOff outSz ex' :: dropOverlappingConst sym.spOff outOff (outOff + outSz) sym.spans ∧
        (sexprBounded sym.nvars [] ex' = true ∧ noSymBinders ex' = true) ∧
        SpanHolds defs input s0 (backFrom c.keeps s s') ρ sym.nvars (.specBytes outOff outSz ex') := by
      rw [hOutsEq] at hnewSp
      cases he : c.ensures with
      | nil =>
        cases hew : c.ensuresW with
        | nil => rw [he, hew] at hnewSp; exact (evErr_ok hnewSp).elim
        | cons ew ews =>
          cases ews with
          | cons _ _ => rw [he, hew] at hnewSp; exact (evErr_ok hnewSp).elim
          | nil =>
            rw [he, hew] at hnewSp
            by_cases hcond : (ew.run == outNm && ew.part.isNone) = true
            · simp only [hcond, ↓reduceIte] at hnewSp
              simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcond
              cases hsub : substSimple subW ew.value with
              | none => rw [hsub] at hnewSp; exact (evErr_ok hnewSp).elim
              | some ex' =>
                rw [hsub] at hnewSp; obtain ⟨hns, _⟩ := evPure_ok hnewSp
                have hewH := (EnsureW.holds_whole hcond.2).mp (hens.2 ew (by rw [hew]; exact List.mem_cons_self))
                obtain ⟨r, n, l, hmo, hval, hlen, hbytes⟩ := hewH
                rw [hcOutsEq] at hmo; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmo
                obtain ⟨_, hrE, hnE⟩ := hmo; rw [hrE] at hbytes; rw [hnE] at hlen
                have hval' : Value defs (SoundExecFold.symEnv input ρ sym.nvars) ex' (.bytes l) := by
                  apply substSimple_sound (fun x ex0 hlk v hvEnv => ?_) hsub hval
                  obtain ⟨v0, hlkW, hv⟩ := hAcc.subWOk x ex0 (lookup_mem hlk)
                  have hveq : v0 = v := by
                    unfold Contract.envW at hvEnv; simp only [Contract.lanesEnv, hnoTables, List.map_nil, List.nil_append] at hvEnv
                    rw [hlkW] at hvEnv; injection hvEnv
                  exact hveq ▸ hv
                refine ⟨ex', hns, substSimple_bounded hAcc.subWBounded hsub, by omega, by omega, l, hval', hlen, fun j hj => ?_⟩
                have hadr : ((s0.reg RSP : Int) + outOff + (j : Int)).toNat = s_in.reg outReg + j := by omega
                show (s'.mem ((s0.reg RSP : Int) + outOff + (j : Int)).toNat).val = l.getD j 0
                rw [hadr, hbytes j (by omega)]
                simp [List.getD, List.getElem?_eq_getElem (by omega : j < l.length)]
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnewSp; exact (evErr_ok hnewSp).elim
      | cons e es =>
        cases es with
        | cons _ _ => rw [he] at hnewSp; exact (evErr_ok hnewSp).elim
        | nil =>
          cases hew : c.ensuresW with
          | cons _ _ => rw [he, hew] at hnewSp; exact (evErr_ok hnewSp).elim
          | nil =>
            rw [he, hew] at hnewSp
            by_cases hcond : (e.run == outNm && e.lo == .num 0 && e.hi == .num (outSz : Int)) = true
            · simp only [hcond, ↓reduceIte] at hnewSp
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨_, hlo⟩, hhi⟩ := hcond
              have heH := hens.1 e (by rw [he]; exact List.mem_cons_self)
              obtain ⟨r, n, a, b, l, hmo, hva, hvb, hval, ha0, hab, _, hbytes⟩ := heH
              rw [hcOutsEq] at hmo; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmo
              obtain ⟨_, hrE, _⟩ := hmo; rw [hrE] at hbytes
              have haEq : a = 0 := by
                obtain ⟨fa, hfa⟩ := hva; rw [hlo] at hfa
                cases fa with | zero => simp [evalSpec] at hfa | succ _ => simp [evalSpec] at hfa; exact hfa.symm
              have hbEq : b = (outSz : Int) := by
                obtain ⟨fb, hfb⟩ := hvb; rw [hhi] at hfb
                cases fb with | zero => simp [evalSpec] at hfb | succ _ => simp [evalSpec] at hfb; exact hfb.symm
              have hlen : l.length = outSz := by omega
              have henvAfter_eq : ∀ x v0, (envIn c s_in c.args c.argRegs).lookup x = some v0 →
                  (c.envAfter s_in s').lookup x = some v0 := fun x v0 hlkE => by
                unfold Contract.envAfter Contract.env
                cases hres : c.result with
                | none => exact hlkE
                | some rn =>
                  rw [hres] at hresDisj
                  have hne : x ≠ rn := by
                    intro heq; subst heq
                    have hmemX : x ∈ c.args.map Prod.fst := by
                      have hsubF : ∀ args regs, (envIn c s_in args regs).lookup x = some v0 → x ∈ args.map Prod.fst := by
                        intro args; induction args with
                        | nil => intro _ h; simp [envIn] at h
                        | cons a as ih =>
                          intro regs h; cases regs with
                          | nil => cases a.2 <;> simp [envIn] at h
                          | cons rg rgs =>
                            by_cases hax : x = a.1
                            · subst hax; simp
                            · rw [envIn_cons_lookup_ne hax] at h; exact List.mem_cons_of_mem _ (ih rgs h)
                      exact hsubF c.args c.argRegs hlkE
                    obtain ⟨⟨y, ky⟩, hym, hyx⟩ := List.mem_map.mp hmemX
                    have hany : c.args.any (fun p => p.1 == x) = true :=
                      List.any_eq_true.mpr ⟨(y, ky), hym, beq_iff_eq.mpr hyx⟩
                    simp [hany] at hresDisj
                  rw [lookup_ne_cons hne, hlkE]
              let directId : Option SExpr :=
                match e.value with
                | .call g (.cons (.name srcNm) .nil) =>
                  if isIdentityByteDef defs g outSz && g != "len" && !own.contains g &&
                     c.args.any (fun (y, k) => y == srcNm && match k with | .bytesConst m => m == outSz | _ => false) then
                    sub.lookup srcNm
                  else none
                | _ => none
              have hfin : ∀ ex', (sexprBounded sym.nvars [] ex' = true ∧ noSymBinders ex' = true) →
                  Value defs (SoundExecFold.symEnv input ρ sym.nvars) ex' (.bytes l) →
                  newSpans = .specBytes outOff outSz ex' :: dropOverlappingConst sym.spOff outOff (outOff + outSz) sym.spans →
                  ∃ ex', newSpans = .specBytes outOff outSz ex' :: dropOverlappingConst sym.spOff outOff (outOff + outSz) sym.spans ∧
                    (sexprBounded sym.nvars [] ex' = true ∧ noSymBinders ex' = true) ∧
                    SpanHolds defs input s0 (backFrom c.keeps s s') ρ sym.nvars (.specBytes outOff outSz ex') := by
                intro ex' hbd' hval' hns
                refine ⟨ex', hns, hbd', by omega, by omega, l, hval', hlen, fun j hj => ?_⟩
                have hadr : ((s0.reg RSP : Int) + outOff + (j : Int)).toNat = s_in.reg outReg + a.toNat + j := by omega
                show (s'.mem ((s0.reg RSP : Int) + outOff + (j : Int)).toNat).val = l.getD j 0
                rw [hadr, hbytes j (by omega)]
                simp [List.getD, List.getElem?_eq_getElem (by omega : j < l.length)]
              cases hdir : directId with
              | some ex' =>
                have horel : (directId <|> substSimple sub e.value) = some ex' := by simp [hdir, Option.orElse]
                change (match directId <|> substSimple sub e.value with
                  | some ex' => pure (FrameSpan.specBytes outOff outSz ex' :: dropOverlappingConst sym.spOff outOff (outOff + outSz) sym.spans)
                  | none => evErr "exec-verify: cannot substitute callee `ensures` expression") arr _ = .ok (newSpans, _) at hnewSp
                rw [horel] at hnewSp; obtain ⟨hns, _⟩ := evPure_ok hnewSp
                dsimp only [directId] at hdir
                cases hev : e.value with
                | call g cargs =>
                  cases cargs with
                  | cons ca crest =>
                    cases ca with
                    | name srcNm =>
                      cases crest with
                      | nil =>
                        rw [hev] at hdir hval
                        cases hcnd : (isIdentityByteDef defs g outSz && g != "len" && !own.contains g &&
                            c.args.any (fun (y, k) => y == srcNm && match k with | .bytesConst m => m == outSz | _ => false)) with
                        | false => simp only [hcnd, Bool.false_eq_true, ↓reduceIte] at hdir; cases hdir
                        | true =>
                          simp only [hcnd, ↓reduceIte] at hdir
                          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcnd
                          obtain ⟨⟨⟨hid, hgn⟩, hgo⟩, hsrcAny⟩ := hcnd
                          obtain ⟨⟨y, ky⟩, hym, hyCond⟩ := List.any_eq_true.mp hsrcAny
                          simp only [Bool.and_eq_true, beq_iff_eq] at hyCond
                          obtain ⟨rfl, hky⟩ := hyCond
                          have hsrcMem : (y, Kind.bytesConst outSz) ∈ c.args := by
                            cases ky with
                            | bytesConst m => simp only [beq_iff_eq] at hky; subst hky; exact hym
                            | _ => simp at hky
                          obtain ⟨v0, hlkE, hv0⟩ := hAcc.subOk y ex' (lookup_mem hdir)
                          obtain ⟨bs_src, rfl, hbsLen⟩ := envIn_bytesConst_len hdist hsrcMem hlkE
                          have hlkA := henvAfter_eq y (.bytes bs_src) hlkE
                          have hidVal : Value defs (c.envAfter s_in s') (.call g (.cons (.name y) .nil)) (.bytes bs_src) :=
                            SoundExecFold.isIdentityByteDef_sound hid ⟨1, by simp [evalSpec, hlkA]⟩ hbsLen hgn hgo
                          have hbeq : Val.bytes bs_src = Val.bytes l := SoundExecFold.evalSpec_det hidVal hval
                          have hlEq : bs_src = l := val_bytes_inj hbeq
                          subst hlEq
                          exact hfin ex' (hAcc.subBounded (y, ex') (lookup_mem hdir)) hv0 hns
                      | _ => rw [hev] at hdir; simp at hdir
                    | _ => rw [hev] at hdir; simp at hdir
                  | _ => rw [hev] at hdir; simp at hdir
                | _ => rw [hev] at hdir; simp at hdir
              | none =>
                have horel : (directId <|> substSimple sub e.value) = substSimple sub e.value := by
                  simp [hdir, Option.orElse]
                change (match directId <|> substSimple sub e.value with
                  | some ex' => pure (FrameSpan.specBytes outOff outSz ex' :: dropOverlappingConst sym.spOff outOff (outOff + outSz) sym.spans)
                  | none => evErr "exec-verify: cannot substitute callee `ensures` expression") arr _ = .ok (newSpans, _) at hnewSp
                rw [horel] at hnewSp
                cases hsub : substSimple sub e.value with
                | none => rw [hsub] at hnewSp; exact (evErr_ok hnewSp).elim
                | some ex' =>
                  rw [hsub] at hnewSp; obtain ⟨hns, _⟩ := evPure_ok hnewSp
                  have hval' : Value defs (SoundExecFold.symEnv input ρ sym.nvars) ex' (.bytes l) := by
                    apply substSimple_sound (fun x ex0 hlk v hvEnv => ?_) hsub hval
                    obtain ⟨v0, hlkE, hv⟩ := hAcc.subOk x ex0 (lookup_mem hlk)
                    have hlkA := henvAfter_eq x v0 hlkE
                    rw [hlkA] at hvEnv; injection hvEnv with heq; exact heq ▸ hv
                  exact hfin ex' (substSimple_bounded hAcc.subBounded hsub) hval' hns
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hnewSp; exact (evErr_ok hnewSp).elim
    obtain ⟨ex', hnsEq, hexBd, hexHolds⟩ := hnewSpanOk
    refine hcont (backFrom c.keeps s s') hrip' ?_ ?_
    · rw [hNextEq]
      refine ⟨H.v0, H.v1, H.spFit, hpost.2.2.2.2.2.1, hdata', houtFr', H.spBounds,
        by rw [hrsp']; exact H.spEq, ?_, (fun _ _ hc => by simp at hc), H.facts, by simp [flagHolds], by simp [flagHolds],
        H.failed, H.stdinPos, H.stdinEof, H.stdout, ?_⟩
      · intro r rv hlk
        have hmem := lookup_mem hlk
        simp only [List.mem_filter, Bool.or_eq_true, beq_iff_eq] at hmem
        have hlk0 : sym.reg.lookup r = some rv := by
          have hsub : ∀ l : List (Nat × Row), (l.filter fun (r0, _) => r0 == RSP || c.keeps.contains r0).lookup r = some rv → l.lookup r = some rv := by
            intro l; induction l with
            | nil => intro h; simp at h
            | cons p ps ih =>
              rcases p with ⟨pr, prv⟩
              intro h; simp only [List.filter] at h
              by_cases hpr : pr = r
              · subst hpr
                have hpTrue : (pr == RSP || c.keeps.contains pr) = true := by
                  rcases hmem.2 with h1 | hk
                  · simp [h1]
                  · exact Bool.or_eq_true_iff.mpr (Or.inr hk)
                rw [hpTrue] at h; simp only [List.lookup, beq_self_eq_true] at h ⊢; exact h
              · have hne : r ≠ pr := fun heq => hpr heq.symm
                split at h
                · rw [lookup_ne_cons hne] at h ⊢; exact ih h
                · rw [lookup_ne_cons hne]; exact ih h
          exact hsub sym.reg hlk
        rcases hmem.2 with rfl | hk
        · rw [hrsp']; exact H.regs RSP rv hlk0
        · have hkMem : r ∈ c.keeps := list_contains_iff_mem.mp hk
          show (s'.reg r : Int) = rowEval ρ rv
          rw [hpost.2.2.1 r hkMem, hkeepRegOk r hkMem]; exact H.regs r rv hlk0
      · intro sp hsp; rw [hnsEq] at hsp
        rcases List.mem_cons.mp hsp with rfl | hkept
        · exact hexHolds
        · simp only [dropOverlappingConst, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hkept
          obtain ⟨hspMem, habove, hnoOv⟩ := hkept
          cases sp with
          | stdinSlice off st0 ln0 =>
            simp only [spanAbove, decide_eq_true_eq] at habove
            simp only [spanOverlapsConst, Bool.not_eq_false', decide_eq_true_eq] at hnoOv
            obtain ⟨hlo0, hst0, hln0, hhi0, hle0, htop0, hbsMem0⟩ := H.spans _ hspMem
            refine ⟨hlo0, hst0, hln0, hhi0, hle0, htop0, fun j hj => ?_⟩
            show (s'.mem ((s0.reg RSP : Int) + off + (j : Int)).toNat) = input.getD ((rowEval ρ st0).toNat + j) 0
            let adr := ((s0.reg RSP : Int) + off + (j : Int)).toNat
            have hf : c.inFrame s_in adr = false := by
              simp only [Contract.inFrame, hstackAt, hspIn, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            have ho : c.inOut s_in adr = false := by
              simp only [Contract.inOut, hcOutsEq, List.any_cons, List.any_nil, Bool.or_false,
                Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [hpost.2.2.2.1 adr hf ho, afterCall_mem_outside hlinkC (by omega) (Or.inr (by omega))]
            exact hbsMem0 j hj
          | specBytes off sz ex0 =>
            simp only [spanAbove, decide_eq_true_eq] at habove
            simp only [spanOverlapsConst, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hnoOv
            obtain ⟨hlo0, hhi0, bs0, hbsVal0, hbsLen0, hbsMem0⟩ := H.spans _ hspMem
            refine ⟨hlo0, hhi0, bs0, hbsVal0, hbsLen0, fun j hj => ?_⟩
            show (s'.mem ((s0.reg RSP : Int) + off + (j : Int)).toNat).val = bs0.getD j 0
            let adr := ((s0.reg RSP : Int) + off + (j : Int)).toNat
            have hf : c.inFrame s_in adr = false := by
              simp only [Contract.inFrame, hstackAt, hspIn, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            have ho : c.inOut s_in adr = false := by
              simp only [Contract.inOut, hcOutsEq, List.any_cons, List.any_nil, Bool.or_false,
                Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [hpost.2.2.2.1 adr hf ho, afterCall_mem_outside hlinkC (by omega) (Or.inr (by omega))]
            exact hbsMem0 j hj
    · rw [hNextEq]
      refine ⟨W.ge2, fun p hp => W.regs p (List.mem_filter.mp hp).1, (fun _ hp => by simp at hp),
        W.facts, by simp [flagBounded], by simp [flagBounded],
        W.stdinPos, W.stdoutRun, fun sp hsp => ?_⟩
      rw [hnsEq] at hsp
      rcases List.mem_cons.mp hsp with rfl | hkept
      · simp [FrameSpan.bounded, hexBd.1, hexBd.2]
      · exact W.spans sp (List.mem_filter.mp hkept).1

/-! ## Section 9: Loop-Place Abstraction, Exploration, and Grade A Top Soundness -/

theorem checkKeepRegs_sound {first sym : ESym} {ρ : Nat → Int} {arr : Array EItem} {idx idx' : Nat}
    (hf : ∀ f ∈ sym.facts, f.holds ρ) :
    ∀ {ks : List Nat},
      checkKeepRegs first sym ks arr idx = .ok ((), idx') →
      ∀ r ∈ ks, ∃ v0 v1, first.getReg r = some v0 ∧ sym.getReg r = some v1 ∧ rowEval ρ v1 = rowEval ρ v0
  | [], _, _, h => by cases h
  | r0 :: rest, hok, r, hm => by
    unfold checkKeepRegs at hok
    cases h0 : first.getReg r0 with
    | none => simp only [h0] at hok; exact (evErr_ok hok).elim
    | some v0 =>
      cases h1 : sym.getReg r0 with
      | none => simp only [h0, h1] at hok; exact (evErr_ok hok).elim
      | some v1 =>
        simp only [h0, h1] at hok
        obtain ⟨_, _, heq, hrest⟩ := evBind_ok hok
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨v0, v1, h0, h1, entailEq_sound heq hf⟩
        · exact checkKeepRegs_sound hf hrest r hm'

theorem collectLoopVals_sound {sym : ESym} {ρ : Nat → Int} {arr : Array EItem} {idx idx' : Nat} {plNvars : Nat}
    (hf : ∀ f ∈ sym.facts, f.holds ρ) (W : EWF sym) :
    ∀ (lvs : List (Nat × Nat)) (acc vals : List (Nat × Row)),
      (∀ p ∈ lvs, 2 ≤ p.2 ∧ p.2 < plNvars) →
      allDistinctNat (lvs.map Prod.snd) = true →
      (∀ p ∈ acc, p.1 ∉ lvs.map Prod.snd) →
      (∀ p ∈ acc, p.1 < plNvars ∧ rowBounded sym.nvars p.2 = true ∧ 0 ≤ rowEval ρ p.2) →
      collectLoopVals sym lvs acc arr idx = .ok (vals, idx') →
      (∀ j rv, acc.lookup j = some rv → vals.lookup j = some rv) ∧
      (∀ r vid, (r, vid) ∈ lvs → ∃ rv, sym.getReg r = some rv ∧ vals.lookup vid = some rv ∧
        0 ≤ rowEval ρ rv ∧ rowEval ρ rv < (M64 : Int)) ∧
      (∀ p ∈ vals, p.1 < plNvars ∧ rowBounded sym.nvars p.2 = true ∧ 0 ≤ rowEval ρ p.2) := by
  intro lvs
  induction lvs generalizing idx with
  | nil =>
    intro acc vals _ _ _ haccB hok
    simp only [collectLoopVals] at hok; obtain ⟨hveq, _⟩ := evPure_ok hok; subst hveq
    exact ⟨fun _ _ h => h, (fun _ _ h => by cases h), haccB⟩
  | cons p rest ih =>
    rcases p with ⟨r0, vid0⟩
    intro acc vals hge hdist haccDisj haccB hok
    obtain ⟨hvidNotRest, hdistRest⟩ := allDistinctNat_cons hdist
    simp only [collectLoopVals] at hok
    cases hrv : sym.getReg r0 with
    | none => simp only [hrv] at hok; exact (evErr_ok hok).elim
    | some rv =>
      simp only [hrv] at hok
      obtain ⟨_, _, he1, hok⟩ := evBind_ok hok
      obtain ⟨_, _, he2, hok⟩ := evBind_ok hok
      have g1 := entail_sound he1 hf; rw [rowHolds_iff] at g1
      have g2 := entail_sound he2 hf; rw [rowHolds_iff, rowEval_sub, rowEval_const] at g2
      have hgeRest : ∀ q ∈ rest, 2 ≤ q.2 ∧ q.2 < plNvars := fun q hq => hge q (List.mem_cons_of_mem _ hq)
      have haccDisj' : ∀ q ∈ (vid0, rv) :: acc, q.1 ∉ rest.map Prod.snd := fun q hq hm => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hvidNotRest hm
        · exact haccDisj q hq' (List.mem_cons_of_mem _ hm)
      have haccB' : ∀ q ∈ (vid0, rv) :: acc, q.1 < plNvars ∧ rowBounded sym.nvars q.2 = true ∧ 0 ≤ rowEval ρ q.2 := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨(hge (r0, vid0) List.mem_cons_self).2, W.regs (r0, rv) (lookup_mem hrv), g1⟩
        · exact haccB q hq'
      obtain ⟨hkeep, hmem, hvalsB⟩ := ih ((vid0, rv) :: acc) vals hgeRest hdistRest haccDisj' haccB' hok
      refine ⟨fun j rv' hlk => hkeep j rv' (by
        have hne : j ≠ vid0 := fun h => haccDisj (j, rv') (lookup_mem hlk) (h ▸ List.mem_cons_self)
        rw [lookup_ne_cons hne]; exact hlk),
        fun r vid hm => ?_, hvalsB⟩
      rcases List.mem_cons.mp hm with heq | hm'
      · injection heq with hrE hvE; subst hrE hvE
        exact ⟨rv, hrv, hkeep vid rv (by simp [List.lookup]), g1, by omega⟩
      · exact hmem r vid hm'

theorem checkSubstFacts_sound {facts : List Row} {vals : List (Nat × Row)} {ρ ρ' : Nat → Int}
    {arr : Array EItem} {idx idx' : Nat}
    (hf : ∀ f ∈ facts, f.holds ρ)
    (hρ' : ∀ j, ρ' j = match vals.lookup j with | some rv => rowEval ρ rv | none => ρ j) :
    ∀ {pfs : List Row},
      checkSubstFacts facts vals pfs arr idx = .ok ((), idx') →
      ∀ f ∈ pfs, f.holds ρ'
  | [], _, _, h => by cases h
  | f0 :: rest, hok, f, hm => by
    unfold checkSubstFacts at hok
    obtain ⟨_, _, he, hrest⟩ := evBind_ok hok
    rcases List.mem_cons.mp hm with rfl | hm'
    · have g := entail_sound he hf
      rw [rowHolds_iff, substRow_eval vals ρ ρ' f hρ'] at g; exact g
    · exact checkSubstFacts_sound hf hρ' hrest f hm'

theorem checkSubstSpans_sound {spec : ExecSpec} {defs : List Def} {input : List Byte}
    {s0 s : State} {io : IoState} {ρ ρ' : Nat → Int} {sym : ESym} {vals : List (Nat × Row)} {plNvars : Nat}
    {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hvalsB : ∀ p ∈ vals, p.1 < plNvars ∧ rowBounded sym.nvars p.2 = true ∧ 0 ≤ rowEval ρ p.2)
    (hρ' : ∀ j, ρ' j = match vals.lookup j with | some rv => rowEval ρ rv | none => ρ j)
    (hge : ∀ j, j < plNvars → vals.lookup j = none → j < sym.nvars) :
    ∀ {psps : List FrameSpan},
      (∀ sp ∈ psps, sp.bounded plNvars = true) →
      checkSubstSpans spec sym vals psps arr idx = .ok ((), idx') →
      ∀ sp ∈ psps, SpanHolds defs input s0 s ρ' plNvars sp
  | [], _, _, _, h => by cases h
  | psp :: rest, hpb, hok, sp, hm => by
    unfold checkSubstSpans at hok
    have hpbRest : ∀ sp' ∈ rest, sp'.bounded plNvars = true := fun sp' hs' => hpb sp' (List.mem_cons_of_mem _ hs')
    cases psp with
    | specBytes off sz pex =>
      simp only [substSpan] at hok
      cases hmat : matchSpecBytes sym off sz with
      | none => simp only [hmat] at hok; exact (evErr_ok hok).elim
      | some curEx =>
        simp only [hmat] at hok
        obtain ⟨_, _, heqEx, hrest⟩ := evBind_ok hok
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hmemCur := findSpecBytes_mem hmat
          obtain ⟨hlo, hhi, bs, hbsCur, hbsLen, hbsMem⟩ := H.spans _ hmemCur
          have wCur := W.spans _ hmemCur; simp only [FrameSpan.bounded, Bool.and_eq_true] at wCur
          have wPex := hpb _ List.mem_cons_self; simp only [FrameSpan.bounded, Bool.and_eq_true] at wPex
          have hsubB : ∀ p ∈ valsToSub vals, sexprBounded sym.nvars [] p.2 = true := by
            intro p hp; unfold valsToSub at hp
            obtain ⟨⟨j, r⟩, hjm, rfl⟩ := List.mem_map.mp hp
            exact (SoundExecFold.rowToSExpr_bounded (hvalsB (j, r) hjm).2.1).1
          have hsubstBd : sexprBounded sym.nvars [] (substSExpr (valsToSub vals) [] pex) = true := by
            have h1 : ∀ (bound : List String) (e : SExpr), sexprBounded plNvars bound e = true →
                sexprBounded sym.nvars bound (substSExpr (valsToSub vals) bound e) = true := by
              intro bound e; induction e generalizing bound with
              | num _ | nil => intro h; exact h
              | name x =>
                intro h
                cases hbx : bound.contains x with
                | true => simp only [substSExpr, hbx, ↓reduceIte, sexprBounded, Bool.true_or]
                | false =>
                  simp only [substSExpr, hbx, Bool.false_eq_true, ↓reduceIte]
                  cases hs : (valsToSub vals).lookup x with
                  | some ex0 =>
                    simp only [Option.getD]
                    exact SoundExecFold.sexprBounded_mono_bound (fun _ h0 => by simp at h0) (hsubB (x, ex0) (SoundExecFold.lookup_mem_pair hs))
                  | none =>
                    simp only [Option.getD, sexprBounded, hbx, Bool.false_or, Bool.or_eq_true] at h ⊢
                    rcases h with hst | hp
                    · exact Or.inl hst
                    · right
                      cases hpv : parseSymVar x with
                      | none => simp [hpv] at hp
                      | some j =>
                        simp only [hpv, decide_eq_true_eq] at hp ⊢
                        have hluNone : vals.lookup j = none := by
                          cases hl : vals.lookup j with
                          | none => rfl
                          | some r =>
                            have hxe := SoundExecFold.parseSymVar_eq hpv; subst hxe
                            have hmemJ : (symVarName j, rowToSExpr r) ∈ valsToSub vals :=
                              List.mem_map.mpr ⟨(j, r), lookup_mem hl, rfl⟩
                            have hne : ((valsToSub vals).lookup (symVarName j)).isSome = true := by
                              clear hsubB hvalsB hge hpb hpbRest heqEx hrest hmat hmemCur wCur wPex
                              generalize hvs : valsToSub vals = subL at hs hmemJ ⊢; clear hvs
                              induction subL with
                              | nil => cases hmemJ
                              | cons q qs ih =>
                                rcases q with ⟨k, v⟩; simp only [List.lookup]
                                cases hxk : (symVarName j == k) with
                                | true => rfl
                                | false =>
                                  rcases List.mem_cons.mp hmemJ with heq | hm'
                                  · injection heq with hk _; subst hk; simp at hxk
                                  · exact ih (by simp only [List.lookup, hxk] at hs; exact hs) hm'
                            rw [hs] at hne; simp at hne
                        exact hge j hp hluNone
              | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
                intro h; simp only [sexprBounded, Bool.and_eq_true] at h
                simp only [substSExpr, sexprBounded, Bool.and_eq_true]; exact ⟨iha bound h.1, ihb bound h.2⟩
              | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
                intro h; simp only [sexprBounded, Bool.and_eq_true] at h
                simp only [substSExpr, sexprBounded, Bool.and_eq_true]; exact ⟨⟨ihc bound h.1.1, iha bound h.1.2⟩, ihb bound h.2⟩
              | call _ a iha | list a iha | record _ a iha | field a _ iha => intro h; exact iha bound h
              | letx x a b iha ihb =>
                intro h; simp only [sexprBounded, Bool.and_eq_true] at h
                simp only [substSExpr, sexprBounded, Bool.and_eq_true]; exact ⟨iha bound h.1, ihb (x :: bound) h.2⟩
              | each bd x a b ihbd iha ihb =>
                intro h; simp only [sexprBounded, Bool.and_eq_true] at h
                simp only [substSExpr, sexprBounded, Bool.and_eq_true]; exact ⟨⟨ihbd (x :: bound) h.1.1, iha bound h.1.2⟩, ihb bound h.2⟩
              | theNumber _ x a b c iha ihb ihc =>
                intro h; simp only [sexprBounded, Bool.and_eq_true] at h
                simp only [substSExpr, sexprBounded, Bool.and_eq_true]; exact ⟨⟨iha bound h.1.1, ihb bound h.1.2⟩, ihc (x :: bound) h.2⟩
              | thePower _ x c ihc => intro h; exact ihc (x :: bound) h
            exact h1 [] pex wPex.1
          have hbsSub : Value defs (SoundExecFold.symEnv input ρ sym.nvars) (substSExpr (valsToSub vals) [] pex) (.bytes bs) :=
            SoundExecFold.specExprEq_sound H.v1 H.facts _ curEx hsubstBd wCur.1 heqEx (.bytes bs) hbsCur
          have hbsPex : Value defs (SoundExecFold.symEnv input ρ' plNvars) pex (.bytes bs) :=
            SoundExecFold.substSExpr_vals_sound wPex.1 wPex.2 hvalsB (fun j _ => hρ' j) hge hbsSub
          exact ⟨hlo, hhi, bs, hbsPex, hbsLen, hbsMem⟩
        · exact checkSubstSpans_sound H W hvalsB hρ' hge hpbRest hrest sp hm'
    | stdinSlice off st ln =>
      simp only [substSpan] at hok
      cases hmat : matchStdinAtOff sym off with
      | some pr =>
        rcases pr with ⟨st', ln'⟩
        simp only [hmat] at hok
        obtain ⟨_, _, heSt, hok⟩ := evBind_ok hok
        obtain ⟨_, _, heLn, hrest⟩ := evBind_ok hok
        rcases List.mem_cons.mp hm with rfl | hm'
        · have hmem0 := matchStdinAtOff_mem hmat
          have hsh := H.spans _ hmem0
          have eSt : rowEval ρ st' = rowEval ρ' st :=
            (entailEq_sound heSt H.facts).trans (substRow_eval vals ρ ρ' st hρ')
          have eLn : rowEval ρ ln' = rowEval ρ' ln :=
            (entailEq_sound heLn H.facts).trans (substRow_eval vals ρ ρ' ln hρ')
          simp only [SpanHolds, ← eSt, ← eLn]; exact hsh
        · exact checkSubstSpans_sound H W hvalsB hρ' hge hpbRest hrest sp hm'
      | none =>
        simp only [hmat] at hok
        by_cases hbd : (-(spec.stack : Int) ≤ off && off ≤ 0) = true
        · simp only [hbd, ↓reduceIte] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          obtain ⟨_, _, heSt, hok⟩ := evBind_ok hok
          obtain ⟨_, _, heIn, hok⟩ := evBind_ok hok
          obtain ⟨_, _, heLn, hrest⟩ := evBind_ok hok
          rcases List.mem_cons.mp hm with rfl | hm'
          · have gSt := entail_sound heSt H.facts; rw [rowHolds_iff, substRow_eval vals ρ ρ' st hρ'] at gSt
            have gIn := entail_sound heIn H.facts
            rw [rowHolds_iff, rowEval_sub, rowEval_var, H.v1, substRow_eval vals ρ ρ' st hρ'] at gIn
            have gLn := entailEq_sound heLn H.facts
            rw [substRow_eval vals ρ ρ' ln hρ', rowEval_const] at gLn
            have hspFit := H.spFit
            simp only [SpanHolds, gLn]
            exact ⟨by omega, hbd.2, gSt, by omega, by omega, by omega, fun j hj => by omega⟩
          · exact checkSubstSpans_sound H W hvalsB hρ' hge hpbRest hrest sp hm'
        · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hok; exact (evErr_ok hok).elim

theorem abstractAtPlace_wf {spec : ExecSpec} {first : ESym} {pl : ExecPlace}
    (hv : placeValid spec pl = true) : EWF (abstractAtPlace spec first pl) := by
  unfold placeValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hge2, _⟩, _⟩, _⟩, _⟩, hlv⟩, _⟩, _⟩, _⟩, hfacts⟩, hpos⟩, _⟩, hspans⟩, hout⟩ := hv
  refine ⟨hge2, ?_, (fun _ hp => by simp [abstractAtPlace] at hp), ?_,
    by simp [abstractAtPlace, flagBounded], by simp [abstractAtPlace, flagBounded],
    hpos, ?_, fun sp hsp => List.all_eq_true.mp hspans sp hsp⟩
  · intro p hp; simp only [abstractAtPlace, List.mem_append] at hp
    rcases hp with hlp | hkp
    · obtain ⟨⟨r, vid⟩, hm, rfl⟩ := List.mem_map.mp hlp
      have h1 := List.all_eq_true.mp hlv (r, vid) hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact rowVar_bounded h1.2
    · obtain ⟨r, _, hf⟩ := List.mem_filterMap.mp hkp
      cases hlk : first.getReg r with
      | none => simp [hlk] at hf
      | some rv =>
        simp only [hlk] at hf
        by_cases hb : rowBounded 2 rv = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at hf; subst hf
          exact rowBounded_mono hge2 hb
        · simp [hb] at hf
  · intro f hf; simp only [abstractAtPlace, List.mem_append] at hf
    rcases hf with (hpf | hlvf) | hbf
    · exact List.all_eq_true.mp hfacts f hpf
    · obtain ⟨⟨r, vid⟩, hm, hf2⟩ := List.mem_flatMap.mp hlvf
      have h1 := List.all_eq_true.mp hlv (r, vid) hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf2
      rcases hf2 with rfl | rfl
      · exact rowVar_bounded h1.2
      · exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded h1.2)
    · simp only [List.mem_cons] at hbf
      rcases hbf with rfl | rfl | rfl | hm
      · exact combine_bounded (rowVar_bounded (n := pl.nvars) (by omega)) (rowConst_bounded _ _)
      · exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded (n := pl.nvars) (by omega))
      · exact rowVar_bounded (n := pl.nvars) (by omega)
      · cases hmx : spec.maxStdin with
        | none => simp [hmx] at hm
        | some m =>
          simp only [hmx, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
          exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded (n := pl.nvars) (by omega))
  · intro ex sz r hr; simp only [abstractAtPlace] at hr; rw [hr] at hout
    simp only [Bool.and_eq_true] at hout; exact ⟨hout.1.1, hout.2⟩

theorem checkPlaceArrival_sound {spec : ExecSpec} {defs : List Def} {input : List Byte}
    {s0 s : State} {io : IoState} {ρ : Nat → Int} {first sym : ESym} {pl : ExecPlace}
    {prevDec : Option Row} {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hmax : ∀ m, spec.maxStdin = some m → input.length ≤ m)
    (hvalid : placeValid spec pl = true)
    (harr : checkPlaceArrival spec first pl sym prevDec arr idx = .ok ((), idx')) :
    ∃ ρ' : Nat → Int,
      EHolds spec defs input s0 ρ' (abstractAtPlace spec first pl) s io ∧
      0 ≤ rowEval ρ' pl.decreases ∧
      (∀ d0, prevDec = some d0 → rowEval ρ' pl.decreases + 1 ≤ rowEval ρ d0) := by
  have hval := hvalid; unfold placeValid at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hge2, hspLo⟩, hspHi⟩, _⟩, _⟩, hlvAll⟩, hlvCover⟩, hdistVid⟩, hdistReg⟩, _⟩, _⟩, _⟩, hspansAll⟩, _⟩ := hval
  unfold checkPlaceArrival at harr
  cases hsp : (sym.spOff != pl.spOff)
  case true => simp only [hsp, ↓reduceIte] at harr; exact (evErr_ok harr).elim
  case false =>
  simp only [hsp, Bool.false_eq_true, ↓reduceIte] at harr
  have hspEq : sym.spOff = pl.spOff := by simp only [bne_eq_false_iff_eq] at hsp; exact hsp
  cases hfl : (sym.failed != pl.failed)
  case true => simp only [hfl, ↓reduceIte] at harr; exact (evErr_ok harr).elim
  case false =>
  simp only [hfl, Bool.false_eq_true, ↓reduceIte] at harr
  have hflEq : sym.failed = pl.failed := by simp only [bne_eq_false_iff_eq] at hfl; exact hfl
  cases heof : (sym.stdinEof != pl.stdinEof)
  case true => simp only [heof, ↓reduceIte] at harr; exact (evErr_ok harr).elim
  case false =>
  simp only [heof, Bool.false_eq_true, ↓reduceIte] at harr
  have heofEq : sym.stdinEof = pl.stdinEof := by simp only [bne_eq_false_iff_eq] at heof; exact heof
  obtain ⟨_, _, hkeep, harr⟩ := evBind_ok harr
  obtain ⟨vals, _, hvals, harr⟩ := evBind_ok harr
  obtain ⟨_, _, hsfacts, harr⟩ := evBind_ok harr
  obtain ⟨_, _, hpos, harr⟩ := evBind_ok harr
  obtain ⟨_, _, hout, harr⟩ := evBind_ok harr
  obtain ⟨_, _, hsspans, harr⟩ := evBind_ok harr
  obtain ⟨_, _, hdec0, hdecPrev⟩ := evBind_ok harr
  have hlvBounds : ∀ p ∈ pl.loopVars, 2 ≤ p.2 ∧ p.2 < pl.nvars := fun p hp => by
    have h1 := List.all_eq_true.mp hlvAll p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact ⟨h1.1.2, h1.2⟩
  have haccDisj : ∀ p ∈ ([(0, rowVar 0), (1, rowVar 1)] : List (Nat × Row)), p.1 ∉ pl.loopVars.map Prod.snd := fun p hp hm => by
    obtain ⟨q, hqm, hqp⟩ := List.mem_map.mp hm
    have h2 := (hlvBounds q hqm).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  have haccB : ∀ p ∈ ([(0, rowVar 0), (1, rowVar 1)] : List (Nat × Row)),
      p.1 < pl.nvars ∧ rowBounded sym.nvars p.2 = true ∧ 0 ≤ rowEval ρ p.2 := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hw2 := W.ge2; have hsp0 := H.spFit
    rcases hp with rfl | rfl
    · exact ⟨by omega, rowVar_bounded (by omega), by rw [rowEval_var, H.v0]; omega⟩
    · exact ⟨by omega, rowVar_bounded (by omega), by rw [rowEval_var, H.v1]; omega⟩
  obtain ⟨hkeepAcc, hlvMem, hvalsB⟩ := collectLoopVals_sound H.facts W pl.loopVars [(0, rowVar 0), (1, rowVar 1)] vals
    hlvBounds hdistVid haccDisj haccB hvals
  have hgeVals : ∀ j, j < pl.nvars → vals.lookup j = none → j < sym.nvars := fun j hj hnone => by
    by_cases hj2 : j < 2
    · have hw2 := W.ge2; omega
    · have hmemR : j - 2 ∈ List.range (pl.nvars - 2) := by simp [List.mem_range]; omega
      have hcov := List.all_eq_true.mp hlvCover (j - 2) hmemR
      obtain ⟨⟨r0, vid0⟩, hm0, hvidEq⟩ := List.any_eq_true.mp hcov
      have hjeq : vid0 = j := by have := beq_iff_eq.mp hvidEq; omega
      subst hjeq
      obtain ⟨rv, _, hlkV, _, _⟩ := hlvMem r0 vid0 hm0
      rw [hnone] at hlkV; cases hlkV
  let ρ' : Nat → Int := fun j => match vals.lookup j with | some rv => rowEval ρ rv | none => ρ j
  have hρ0 : ρ' 0 = (s0.reg RSP : Int) := by
    have h0 := hkeepAcc 0 (rowVar 0) (by simp [List.lookup])
    simp only [ρ', h0, rowEval_var, H.v0]
  have hρ1 : ρ' 1 = (input.length : Int) := by
    have h1 := hkeepAcc 1 (rowVar 1) (by simp [List.lookup])
    simp only [ρ', h1, rowEval_var, H.v1]
  have hdecNN : 0 ≤ rowEval ρ' pl.decreases := by
    have g := entail_sound hdec0 H.facts
    rw [rowHolds_iff, substRow_eval vals ρ ρ' pl.decreases (fun _ => rfl)] at g; exact g
  refine ⟨ρ', ?_, hdecNN, ?_⟩
  · refine ⟨hρ0, hρ1, H.spFit, H.small, H.data, H.outFrame, ⟨hspLo, hspHi⟩,
      by simp only [abstractAtPlace]; rw [← hspEq]; exact H.spEq, ?_, (fun _ _ hc => by simp [abstractAtPlace] at hc),
      ?_, by simp [abstractAtPlace, flagHolds], by simp [abstractAtPlace, flagHolds],
      by simp only [abstractAtPlace]; rw [← hflEq]; exact H.failed, ?_, ?_, ?_,
      checkSubstSpans_sound H W hvalsB (fun _ => rfl) hgeVals (fun sp hsp => List.all_eq_true.mp hspansAll sp hsp) hsspans⟩
    · intro r rv hlk
      have hmem := lookup_mem hlk
      simp only [abstractAtPlace, List.mem_append] at hmem
      rcases hmem with hlp | hkp
      · obtain ⟨⟨r', vid⟩, hlm, heq⟩ := List.mem_map.mp hlp
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨rv0, hget, hvlk, _, _⟩ := hlvMem r' vid hlm
        rw [H.regs r' rv0 hget, rowEval_var]; simp only [ρ', hvlk]
      · obtain ⟨r', hr'k, hfm⟩ := List.mem_filterMap.mp hkp
        cases h0 : first.getReg r' with
        | none => simp [h0] at hfm
        | some v0 =>
          simp only [h0] at hfm
          by_cases hb2 : rowBounded 2 v0 = true
          · simp only [hb2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfm
            obtain ⟨hrE, hvE⟩ := hfm; rw [hrE] at hr'k h0; rw [← hvE]
            obtain ⟨v0', v1, h0', h1', heqv⟩ := checkKeepRegs_sound H.facts hkeep r hr'k
            rw [h0] at h0'; injection h0' with h0'; subst h0'
            rw [H.regs r v1 h1', heqv]
            apply rowEval_agree hb2
            intro j hj
            cases j with
            | zero => rw [H.v0, hρ0]
            | succ j' =>
              cases j' with
              | zero => rw [H.v1, hρ1]
              | succ _ => omega
          · simp [hb2] at hfm
    · intro f hf; simp only [abstractAtPlace, List.mem_append] at hf
      rcases hf with (hpf | hlvf) | hbf
      · exact checkSubstFacts_sound H.facts (fun _ => rfl) hsfacts f hpf
      · obtain ⟨⟨r, vid⟩, hlm, hfm⟩ := List.mem_flatMap.mp hlvf
        obtain ⟨rv0, _, hvlk, hlo, hhi⟩ := hlvMem r vid hlm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfm
        rcases hfm with rfl | rfl
        · rw [rowHolds_iff, rowEval_var]; simp only [ρ', hvlk]; exact hlo
        · rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_var]; simp only [ρ', hvlk]; omega
      · simp only [List.mem_cons] at hbf
        have hspF := H.spFit
        rcases hbf with rfl | rfl | rfl | hmx
        · rw [rowHolds_iff, rowEval_sub, rowEval_var, rowEval_const, hρ0]; omega
        · rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_var, hρ0]; omega
        · rw [rowHolds_iff, rowEval_var, hρ1]; omega
        · cases hm : spec.maxStdin with
          | none => simp [hm] at hmx
          | some m =>
            simp only [hm, List.mem_cons, List.not_mem_nil, or_false] at hmx; subst hmx
            have hle := hmax m hm
            rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_var, hρ1]; omega
    · have hpeq : rowEval ρ sym.stdinPos = rowEval ρ' pl.stdinPos :=
        (entailEq_sound hpos H.facts).trans (substRow_eval vals ρ ρ' pl.stdinPos (fun _ => rfl))
      simp only [abstractAtPlace, ← hpeq]; exact H.stdinPos
    · intro he; have he' : sym.stdinEof = true := heofEq.trans he
      have hpeq : rowEval ρ sym.stdinPos = rowEval ρ' pl.stdinPos :=
        (entailEq_sound hpos H.facts).trans (substRow_eval vals ρ ρ' pl.stdinPos (fun _ => rfl))
      simp only [abstractAtPlace, ← hpeq]; exact H.stdinEof he'
    · unfold checkPlaceStdout at hout
      cases hpo : pl.stdoutRun with
      | none =>
        cases hso : sym.stdoutRun with
        | none =>
          have hs := H.stdout; rw [hso] at hs; simp only [stdoutHolds] at hs
          simp only [abstractAtPlace, hpo, stdoutHolds]; exact hs
        | some _ => simp only [hpo, hso] at hout; exact (evErr_ok hout).elim
      | some ppr =>
        rcases ppr with ⟨pe, psz, pr⟩
        cases hso : sym.stdoutRun with
        | none =>
          simp only [hpo, hso] at hout
          cases hsh : hasSpecBytesShape sym psz pe with
          | false => simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hout; exact (evErr_ok hout).elim
          | true =>
            simp only [hsh, ↓reduceIte] at hout
            have hr0 : rowEval ρ' pr = 0 := by
              have h1 := entailEq_sound hout H.facts
              rw [substRow_eval vals ρ ρ' pr (fun _ => rfl), rowEval_const] at h1; exact h1
            unfold hasSpecBytesShape at hsh
            obtain ⟨sp0, hspMem, hspB⟩ := List.any_eq_true.mp hsh
            cases sp0 with
            | stdinSlice _ _ _ => simp at hspB
            | specBytes o' s' e' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hspB
              obtain ⟨⟨rfl, rfl⟩, hnoSym⟩ := hspB
              obtain ⟨_, _, bs, hbsValSym, hbsLen, _⟩ := H.spans _ hspMem
              have hbsVal : Value defs [("stdin", .bytes (input.map (·.val)))] e' (.bytes bs) :=
                (SoundExecFold.evalSpec_symEnv_stdin hnoSym).mp hbsValSym
              have hio : io.stdout = [] := by
                have hs := H.stdout; rw [hso] at hs; exact hs
              simp only [abstractAtPlace, hpo, stdoutHolds, hr0, hio]
              exact ⟨bs, hbsVal, hbsLen, by omega, by omega, by simp⟩
        | some spr =>
          rcases spr with ⟨se, ssz, sr⟩
          simp only [hpo, hso] at hout
          by_cases hcond : (pe == se && psz == ssz) = true
          · simp only [hcond, ↓reduceIte] at hout
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, rfl⟩ := hcond
            have hreq : rowEval ρ sr = rowEval ρ' pr :=
              (entailEq_sound hout H.facts).trans (substRow_eval vals ρ ρ' pr (fun _ => rfl))
            have hs := H.stdout; rw [hso] at hs
            simp only [abstractAtPlace, hpo, stdoutHolds, ← hreq]; exact hs
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hout; exact (evErr_ok hout).elim
  · intro d0 hd0; rw [hd0] at hdecPrev
    have g := entail_sound hdecPrev H.facts
    rw [rowHolds_iff, rowEval_sub, rowEval_sub, rowEval_const,
        substRow_eval vals ρ ρ' pl.decreases (fun _ => rfl)] at g
    omega

/-- Inductive invariant for the currently active loop place (if any). -/
def ActiveInv (world : List Program) (pieces : List Piece) (spec : ExecSpec) (defs : List Def)
    (input : List Byte) (s0 : State) (p : Program) (ρ : Nat → Int) (sym : ESym) :
    Option (Nat × ESym × ExecPlace) → Prop
  | none => True
  | some (apc, first, pl) =>
    placeValid spec pl = true ∧
    pl.nvars ≤ sym.nvars ∧
    ∃ ρ0 : Nat → Int,
      (∀ j, j < pl.nvars → ρ j = ρ0 j) ∧
      0 ≤ rowEval ρ0 pl.decreases ∧
      ∀ ρ' s' io',
        s'.rip = p.base + apc →
        EHolds spec defs input s0 ρ' (abstractAtPlace spec first pl) s' io' →
        0 ≤ rowEval ρ' pl.decreases →
        (rowEval ρ' pl.decreases).toNat < (rowEval ρ0 pl.decreases).toNat →
        RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s' io'

theorem ActiveInv.extend {world : List Program} {pieces : List Piece} {spec : ExecSpec} {defs : List Def}
    {input : List Byte} {s0 : State} {p : Program} {ρ ρ' : Nat → Int} {sym sym' : ESym}
    {active : Option (Nat × ESym × ExecPlace)}
    (ha : ActiveInv world pieces spec defs input s0 p ρ sym active)
    (hnv : sym.nvars ≤ sym'.nvars) (hag : ∀ j, j < sym.nvars → ρ' j = ρ j) :
    ActiveInv world pieces spec defs input s0 p ρ' sym' active := by
  cases active with
  | none => trivial
  | some act =>
    rcases act with ⟨apc, first, pl⟩
    obtain ⟨hval, hle, ρ0, hρ, hd0, hrun⟩ := ha
    exact ⟨hval, Nat.le_trans hle hnv, ρ0, fun j hj => (hag j (Nat.lt_of_lt_of_le hj hle)).trans (hρ j hj), hd0, hrun⟩

theorem exploreList_sound {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {spec : ExecSpec} {defs : List Def} {callees : List (String × Contract)}
    {input : List Byte} {s0 : State} {p : Program} {places : List ExecPlace}
    {fuel : Nat} {active : Option (Nat × ESym × ExecPlace)} {pc : Nat}
    {arr : Array EItem} {idx idx' : Nat}
    (ih : ∀ active sym pc ρ s io idx0 idx1,
      s.rip = p.base + pc →
      EHolds spec defs input s0 ρ sym s io → EWF sym →
      ActiveInv world pieces spec defs input s0 p ρ sym active →
      explore defs features spec callees p places fuel active sym pc arr idx0 = .ok ((), idx1) →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io) :
    ∀ {bs : List ESym},
      exploreList defs features spec callees p places fuel active pc bs arr idx = .ok ((), idx') →
      ∀ b ∈ bs, ∀ ρ s io,
        s.rip = p.base + pc →
        EHolds spec defs input s0 ρ b s io → EWF b →
        ActiveInv world pieces spec defs input s0 p ρ b active →
        RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io
  | [], _, _, hb, _, _, _, _, _, _, _ => by cases hb
  | b0 :: more, hok, b, hb, ρ, s, io, hrip, H, W, hact => by
    unfold exploreList at hok
    obtain ⟨_, _, h1, h2⟩ := evBind_ok hok
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ih active b pc ρ s io _ _ hrip H W hact h1
    · exact exploreList_sound ih h2 b hb' ρ s io hrip H W hact

theorem exploreCases_sound {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {spec : ExecSpec} {defs : List Def} {callees : List (String × Contract)}
    {input : List Byte} {s0 s : State} {io : IoState} {ρ : Nat → Int} {sym : ESym}
    {p : Program} {places : List ExecPlace} {fuel : Nat}
    {active : Option (Nat × ESym × ExecPlace)} {pc : Nat} {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hact : ActiveInv world pieces spec defs input s0 p ρ sym active)
    (hrip : s.rip = p.base + pc)
    (ih : ∀ active sym pc ρ s io idx0 idx1,
      s.rip = p.base + pc →
      EHolds spec defs input s0 ρ sym s io → EWF sym →
      ActiveInv world pieces spec defs input s0 p ρ sym active →
      explore defs features spec callees p places fuel active sym pc arr idx0 = .ok ((), idx1) →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io) :
    ∀ {cs : List (List Row)},
      (∀ rs ∈ cs, ∀ r ∈ rs, rowBounded sym.nvars r = true) →
      exploreCases defs features spec callees p places fuel active sym pc cs arr idx = .ok ((), idx') →
      (∃ rs ∈ cs, ∀ r ∈ rs, r.holds ρ) →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io
  | [], _, _, ⟨_, hm, _⟩ => by cases hm
  | extra :: more, hwf, hok, ⟨rs, hrm, hrs⟩ => by
    unfold exploreCases at hok
    obtain ⟨item, _, _, hrest⟩ := evBind_ok hok
    cases item with
    | refute _ _ | split _ | fold _ _ _ _ _ _ => exact (evErr_ok hrest).elim
    | dead starts steps =>
      by_cases href : refutes (extra ++ sym.facts) starts steps = true
      · simp only [href, ↓reduceIte] at hrest
        rcases List.mem_cons.mp hrm with rfl | hrm'
        · exfalso
          apply refutes_sound _ _ _ href ρ
          intro r hr
          rcases List.mem_append.mp hr with he | hf
          · exact hrs r he
          · exact H.facts r hf
        · exact exploreCases_sound H W hact hrip ih (fun xs hxm => hwf xs (List.mem_cons_of_mem _ hxm)) hrest ⟨rs, hrm', hrs⟩
      · simp only [href, Bool.false_eq_true, ↓reduceIte] at hrest; exact (evErr_ok hrest).elim
    | live =>
      obtain ⟨_, _, h1, h2⟩ := evBind_ok hrest
      rcases List.mem_cons.mp hrm with rfl | hrm'
      · have H' : EHolds spec defs input s0 ρ { sym with facts := rs ++ sym.facts } s io :=
          ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
           (fun f hf => (List.mem_append.mp hf).elim (hrs f) (H.facts f)),
           H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
        have W' : EWF { sym with facts := rs ++ sym.facts } :=
          ⟨W.ge2, W.regs, W.byteRegs, (fun f hf => (List.mem_append.mp hf).elim (hwf rs List.mem_cons_self f) (W.facts f)),
           W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩
        exact ih active _ pc ρ s io _ _ hrip H' W' (hact.extend (Nat.le_refl _) (fun _ _ => rfl)) h1
      · exact exploreCases_sound H W hact hrip ih (fun xs hxm => hwf xs (List.mem_cons_of_mem _ hxm)) h2 ⟨rs, hrm', hrs⟩

theorem fetch_of_lookup {p : Program} {pc : Nat} {i : Instr}
    (h : p.code.lookup pc = some i) : p.fetch (p.base + pc) = some i := by
  unfold Program.fetch
  have hlt : ¬(p.base + pc < p.base) := by omega
  simp only [hlt, ↓reduceIte, Nat.add_sub_cancel_left]
  exact h

theorem stepSyscall_nvars {spec : ExecSpec} {sym : ESym} {branches : List ESym}
    {arr : Array EItem} {idx idx' : Nat}
    (hsys : stepSyscall spec sym arr idx = .ok (branches, idx')) :
    ∀ b ∈ branches, sym.nvars ≤ b.nvars := by
  intro b hb
  unfold stepSyscall at hsys
  cases hnr : (sym.getReg (sysNrReg spec.arm64) >>= rowAsConst) with
  | none => simp only [hnr] at hsys; exact (evErr_ok hsys).elim
  | some nr =>
    simp only [hnr] at hsys
    by_cases hex : (nr == (sysExitGroupNr spec.arm64 : Int)) = true
    · simp only [hex, ↓reduceIte] at hsys
      cases hcg : sym.getReg (sysArg0 spec.arm64) with
      | none => simp only [hcg] at hsys; exact (evErr_ok hsys).elim
      | some cr =>
        simp only [hcg] at hsys
        cases hfl : sym.failed with
        | true =>
          simp only [hfl, ↓reduceIte] at hsys
          obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
          obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
          obtain ⟨rfl, _⟩ := evPure_ok hsys; cases hb
        | false =>
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hsys
          obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
          obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
          cases hso : sym.stdoutRun with
          | none => simp only [hso] at hsys; exact (evErr_ok hsys).elim
          | some tr =>
            rcases tr with ⟨ex0, sz0, sr0⟩; simp only [hso] at hsys
            by_cases hx : (ex0 == spec.outExpr) = true
            · simp only [hx, ↓reduceIte] at hsys
              obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
              obtain ⟨rfl, _⟩ := evPure_ok hsys; cases hb
            · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hsys; exact (evErr_ok hsys).elim
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hsys
      by_cases hrd : (nr == (sysReadNr spec.arm64 : Int)) = true
      · simp only [hrd, ↓reduceIte] at hsys
        cases hfd : (sym.getReg (sysArg0 spec.arm64) >>= rowAsConst) with
        | none => simp only [hfd] at hsys; exact (evErr_ok hsys).elim
        | some fd =>
          cases hbf : sym.getReg (sysArg1 spec.arm64) with
          | none => simp only [hfd, hbf] at hsys; exact (evErr_ok hsys).elim
          | some br =>
            cases hln : sym.getReg (sysArg2 spec.arm64) with
            | none => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
            | some lr =>
              cases fd with
              | negSucc _ => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
              | ofNat fdN =>
                cases fdN with
                | succ _ => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
                | zero =>
                  have hfd0 : (sym.getReg (sysArg0 spec.arm64) >>= rowAsConst) = some 0 := hfd
                  simp only [hfd0, hbf, hln] at hsys
                  cases hrb : rowSpBase br with
                  | none => simp only [hrb] at hsys; exact (evErr_ok hsys).elim
                  | some rb =>
                    simp only [hrb] at hsys
                    obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                    obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                    obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                    obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                    obtain ⟨hbr, _⟩ := evPure_ok hsys; rw [hbr] at hb
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                    rcases hb with rfl | rfl | rfl <;> (simp only [afterSysSym_nvars, addFact_nvars]; omega)
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hsys
        by_cases hwr : (nr == (sysWriteNr spec.arm64 : Int)) = true
        · simp only [hwr, ↓reduceIte] at hsys
          cases hfd : (sym.getReg (sysArg0 spec.arm64) >>= rowAsConst) with
          | none => simp only [hfd] at hsys; exact (evErr_ok hsys).elim
          | some fd =>
            cases hbf : sym.getReg (sysArg1 spec.arm64) with
            | none => simp only [hfd, hbf] at hsys; exact (evErr_ok hsys).elim
            | some br =>
              cases hln : sym.getReg (sysArg2 spec.arm64) with
              | none => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
              | some lr =>
                cases fd with
                | negSucc _ => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
                | ofNat fdN =>
                  cases fdN with
                  | zero => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
                  | succ fdM =>
                    cases fdM with
                    | succ _ => simp only [hfd, hbf, hln] at hsys; exact (evErr_ok hsys).elim
                    | zero =>
                      have hfd1 : (sym.getReg (sysArg0 spec.arm64) >>= rowAsConst) = some 1 := hfd
                      simp only [hfd1, hbf, hln] at hsys
                      cases hrb : rowSpBase br with
                      | none => simp only [hrb] at hsys; exact (evErr_ok hsys).elim
                      | some rb =>
                        simp only [hrb] at hsys
                        obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                        obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                        obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                        cases hm : matchWriteSpan sym rb with
                        | none => simp only [hm] at hsys; exact (evErr_ok hsys).elim
                        | some p0 =>
                          rcases p0 with ⟨ex0, sz0⟩; simp only [hm] at hsys
                          obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                          obtain ⟨_, _, _, hsys⟩ := evBind_ok hsys
                          obtain ⟨hbr, _⟩ := evPure_ok hsys; rw [hbr] at hb
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                          rcases hb with rfl | rfl <;> (simp only [afterSysSym_nvars, addFact_nvars]; omega)
        · simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hsys; exact (evErr_ok hsys).elim

theorem stepCall_nvars {defs : List Def} {features : List (String × List String)} {spec : ExecSpec} {sym sNext : ESym}
    {i : Instr} {c : Contract} {arr : Array EItem} {idx idx' : Nat}
    (hsc : stepCall defs features spec sym i c arr idx = .ok (sNext, idx')) : sNext.nvars = sym.nvars := by
  unfold stepCall at hsc
  cases h1 : (c.arm64 != spec.arm64)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hsc
    cases h2 : (callLink i != (if spec.arm64 then some LINK else none))
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hsc
      cases h3 : (c.needs.all fun w => spec.needs.any fun h => featureCovers features h w)
      · simp only [h3, Bool.not_false, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsc
        cases h4 : callClausesOk c
        · simp only [h4, Bool.not_false, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
        · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsc
          cases h4a : checkCallAligns sym c
          · simp only [h4a, Bool.not_false, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
          · simp only [h4a, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsc
            cases h5 : (c.argRegs.contains RSP || (spec.arm64 && c.argRegs.contains LINK))
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hsc
              cases h6 : (c.keeps.contains RSP || (spec.arm64 && c.keeps.contains LINK))
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hsc
                cases h7 : (sym.spOff % 16 != 0)
                · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hsc
                  by_cases h8 : -(spec.stack : Int) ≤ sym.spOff - (c.slot : Int) - (c.stack : Int)
                  · simp only [h8, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsc
                    obtain ⟨_, _, _, hsc⟩ := evBind_ok hsc; obtain ⟨_, _, _, hsc⟩ := evBind_ok hsc
                    obtain ⟨_, _, _, hsc⟩ := evBind_ok hsc; obtain ⟨_, _, _, hsc⟩ := evBind_ok hsc
                    obtain ⟨_, _, _, hsc⟩ := evBind_ok hsc; obtain ⟨rfl, _⟩ := evPure_ok hsc; rfl
                  · simp only [h8, decide_false, Bool.not_false, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
                · simp only [h7, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
              · simp only [h6, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
            · simp only [h5, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
    · simp only [h2, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim
  · simp only [h1, ↓reduceIte] at hsc; exact (evErr_ok hsc).elim

theorem exploreInstr_sound {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {spec : ExecSpec} {defs : List Def} {callees : List (String × Contract)}
    {input : List Byte} {s0 s : State} {io : IoState} {ρ : Nat → Int} {sym : ESym}
    {p : Program} {places : List ExecPlace} {fuel : Nat}
    {active : Option (Nat × ESym × ExecPlace)} {pc : Nat} {arr : Array EItem} {idx idx' : Nat}
    (H : EHolds spec defs input s0 ρ sym s io) (W : EWF sym)
    (hact : ActiveInv world pieces spec defs input s0 p ρ sym active)
    (hsp16 : s0.reg RSP % 16 = 0) (hpfits : p.fits)
    (hload : Loaded pieces s0) (hclear : ExecClear world pieces spec.stack s0)
    (hcallees : ∀ nm c, (nm, c) ∈ callees → ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c defs q)
    (hrip : s.rip = p.base + pc)
    (ih : ∀ active sym pc ρ s io idx0 idx1,
      s.rip = p.base + pc →
      EHolds spec defs input s0 ρ sym s io → EWF sym →
      ActiveInv world pieces spec defs input s0 p ρ sym active →
      explore defs features spec callees p places fuel active sym pc arr idx0 = .ok ((), idx1) →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io)
    (hok : exploreInstr defs features spec callees p places fuel active sym pc arr idx = .ok ((), idx')) :
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  unfold exploreInstr at hok
  cases hlk : p.code.lookup pc with
  | none => simp only [hlk] at hok; exact (evErr_ok hok).elim
  | some i =>
    simp only [hlk] at hok
    have hfetch : p.fetch s.rip = some i := by rw [hrip]; exact fetch_of_lookup hlk
    obtain ⟨_, _, _, hok⟩ := evBind_ok hok
    cases heff : i.effect with
    | cons st more =>
      cases st with
      | syscall =>
        cases more with
        | nil =>
          simp only [heff] at hok
          obtain ⟨branches, _, hsys, hexp⟩ := evBind_ok hok
          refine stepSyscall_sound H W hfetch heff hsys ?_
          intro b hb ρ' s' io' hrip' hag H' W'
          exact exploreList_sound ih hexp b hb ρ' s' io' hrip' H' W'
            (hact.extend (stepSyscall_nvars hsys b hb) hag)
        | cons _ _ =>
          simp only [heff, callTarget] at hok
          obtain ⟨sNext, _, hst, _⟩ := evBind_ok hok
          simp only [stepStmts] at hst; obtain ⟨_, _, h1, _⟩ := evBind_ok hst
          unfold stepStmt at h1; exact (evErr_ok h1).elim
      | jump tgt cond =>
        cases more with
        | nil =>
          simp only [heff, callTarget] at hok
          cases hjt : jumpTarget i.bind tgt with
          | none => simp only [hjt] at hok; exact (evErr_ok hok).elim
          | some tpc =>
            simp only [hjt] at hok
            have hv : value (execPerm spec.stack pieces s0) i.bind { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } tgt = some tpc :=
              jumpTarget_eq hjt
            cases cond with
            | none =>
              apply RunsExec.step _ _ _ s io i hfetch
              · intro u; simp [exec, heff, execAll, execStmt, hv]
              · intro u s' hx; simp [exec, heff, execAll, execStmt, hv] at hx
              · intro u s' hx
                simp only [exec, heff, execAll, execStmt, hv, Option.map_some] at hx
                injection hx with hx; injection hx with hx; rw [← hx]
                have H' : EHolds spec defs input s0 ρ sym (noted i.bind { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } (.jump tgt none) { s with rip := p.base + tpc, trace := s.trace ++ [(s.rip, 0)] }) io :=
                  ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                exact ih active sym tpc ρ _ io _ _ rfl H' W hact hok
            | some fw =>
              rcases fw with ⟨flag, want⟩
              cases hcc : condCases sym flag want with
              | none => simp only [hcc] at hok; exact (evErr_ok hok).elim
              | some tfc =>
                rcases tfc with ⟨tCases, fCases⟩; simp only [hcc] at hok
                obtain ⟨_, _, ht, hf⟩ := evBind_ok hok
                obtain ⟨hT, hF⟩ := condCases_sound H hcc
                obtain ⟨hwT, hwF⟩ := condCases_wf W hcc
                have hcfEq : condFlag { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } flag = condFlag s flag := rfl
                apply RunsExec.step _ _ _ s io i hfetch
                · intro u
                  by_cases hc : (condFlag s flag == want) = true
                  · simp [exec, heff, execAll, execStmt, hcfEq, hc, hv]
                  · simp [exec, heff, execAll, execStmt, hcfEq, hc]
                · intro u s' hx
                  by_cases hc : (condFlag s flag == want) = true
                  · simp [exec, heff, execAll, execStmt, hcfEq, hc, hv] at hx
                  · simp [exec, heff, execAll, execStmt, hcfEq, hc] at hx
                · intro u s' hx
                  by_cases hc : (condFlag s flag == want) = true
                  · simp only [exec, heff, execAll, execStmt, hcfEq, hc, ↓reduceIte, hv, Option.map_some, Option.some.injEq, Outcome.next.injEq] at hx
                    rw [← hx]
                    have H' : EHolds spec defs input s0 ρ sym (noted i.bind { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } (.jump tgt (some (flag, want))) { s with rip := p.base + tpc, trace := s.trace ++ [(s.rip, 0)] }) io :=
                      ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                    exact exploreCases_sound H' W hact rfl ih hwT ht (hT (beq_iff_eq.mp hc))
                  · simp only [exec, heff, execAll, execStmt, hcfEq, hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Outcome.next.injEq] at hx
                    rw [← hx]
                    have H' : EHolds spec defs input s0 ρ sym (noted i.bind { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } (.jump tgt (some (flag, want))) { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] }) io :=
                      ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
                    exact exploreCases_sound H' W hact rfl ih hwF hf (hF (by intro heq; exact hc (beq_iff_eq.mpr heq)))
        | cons _ _ =>
          simp only [heff, callTarget] at hok
          obtain ⟨sNext, _, hst, _⟩ := evBind_ok hok
          simp only [stepStmts] at hst; obtain ⟨_, _, h1, _⟩ := evBind_ok hst
          unfold stepStmt at h1; exact (evErr_ok h1).elim
      | call _ | callLink _ _ =>
        cases hct : callTarget i with
        | none =>
          simp only [heff, hct] at hok
          obtain ⟨sNext, _, hst, _⟩ := evBind_ok hok
          simp only [stepStmts] at hst; obtain ⟨_, _, h1, _⟩ := evBind_ok hst
          unfold stepStmt at h1; exact (evErr_ok h1).elim
        | some name =>
          simp only [heff, hct] at hok
          cases hcl : callees.lookup name with
          | none => simp only [hcl] at hok; exact (evErr_ok hok).elim
          | some c =>
            simp only [hcl] at hok
            obtain ⟨sNext, _, hsc, hexp⟩ := evBind_ok hok
            obtain ⟨q, hfind, hqfits, hmeets⟩ := hcallees name c (lookup_mem hcl)
            refine stepCall_sound H W hsp16 hpfits hqfits hload hclear hfetch hct hfind hmeets hsc ?_
            intro s' hrip' H' W'
            have hnv := stepCall_nvars hsc
            exact ih active sNext i.next ρ s' io _ _ hrip' H' W' (hact.extend (by omega) (fun _ _ => rfl)) hexp
      | nothing | touch _ | set _ _ | vset _ _ | vset512 _ _ | ret | retLink _ =>
        simp only [heff, callTarget] at hok
        obtain ⟨sNext, _, hst, hexp⟩ := evBind_ok hok
        obtain ⟨hWNext, hnv⟩ := stepStmts_wf W hst
        have hpermR : ∀ a, inExecFrame spec.stack s0 a = true → (execPerm spec.stack pieces s0).read a = true :=
          fun a ha => by simp [execPerm, ha]
        have hpermW : ∀ a, inExecFrame spec.stack s0 a = true → (execPerm spec.stack pieces s0).write a = true :=
          fun a ha => ha
        apply RunsExec.step _ _ _ s io i hfetch
        · intro u
          have Hs : EHolds spec defs input s0 ρ sym { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } io :=
            ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
          obtain ⟨s', hx, _, _⟩ := stepStmts_sound (perm := execPerm spec.stack pieces s0) (base := p.base) u hpermR hpermW Hs hst
          unfold exec; rw [heff, hx]; intro hc; cases hc
        · intro u s' hx
          have Hs : EHolds spec defs input s0 ρ sym { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } io :=
            ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
          obtain ⟨s1, hx1, _, _⟩ := stepStmts_sound (perm := execPerm spec.stack pieces s0) (base := p.base) u hpermR hpermW Hs hst
          unfold exec at hx; rw [heff, hx1] at hx; cases hx
        · intro u s' hx
          have Hs : EHolds spec defs input s0 ρ sym { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } io :=
            ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
          obtain ⟨s1, hx1, hrip1, H1⟩ := stepStmts_sound (perm := execPerm spec.stack pieces s0) (base := p.base) u hpermR hpermW Hs hst
          unfold exec at hx; rw [heff, hx1] at hx
          injection hx with hx; injection hx with hx; rw [← hx]
          exact ih active sNext i.next ρ s1 io _ _ hrip1 H1 hWNext (hact.extend (by omega) (fun _ _ => rfl)) hexp
    | nil =>
      simp only [heff, callTarget] at hok
      obtain ⟨sNext, _, hst, hexp⟩ := evBind_ok hok
      obtain ⟨hns, _⟩ := evPure_ok hst; rw [hns] at hexp
      apply RunsExec.step _ _ _ s io i hfetch
      · intro u; simp [exec, heff, execAll]
      · intro u s' hx; simp [exec, heff, execAll] at hx
      · intro u s' hx
        simp only [exec, heff, execAll, Option.some.injEq, Outcome.next.injEq] at hx; rw [← hx]
        have H' : EHolds spec defs input s0 ρ sym { s with rip := p.base + i.next, trace := s.trace ++ [(s.rip, 0)] } io :=
          ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs, H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
        exact ih active sym i.next ρ _ io _ _ rfl H' W hact hexp

private theorem replaceSpecSpan_mem {off : Int} {targetEx : SExpr} :
    ∀ {sps : List FrameSpan} {sz : Nat} {curEx : SExpr} {newSpans : List FrameSpan},
      replaceSpecSpan off targetEx sps = some (sz, curEx, newSpans) →
      FrameSpan.specBytes off sz curEx ∈ sps ∧
      ∀ sp ∈ newSpans, sp = .specBytes off sz targetEx ∨ sp ∈ sps
  | [], _, _, _, h => by simp [replaceSpecSpan] at h
  | .specBytes o' sz' ex' :: rest, sz, curEx, newSpans, h => by
    simp only [replaceSpecSpan] at h
    cases ho : (o' == off) with
    | true =>
      simp only [ho, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; have hoeq := beq_iff_eq.mp ho; subst hoeq
      refine ⟨List.mem_cons_self, fun sp hsp => ?_⟩
      rcases List.mem_cons.mp hsp with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    | false =>
      simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : replaceSpecSpan off targetEx rest with
      | none => simp [hr] at h
      | some t =>
        rcases t with ⟨a, b, c⟩; simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hcur, hnew⟩ := replaceSpecSpan_mem hr
        refine ⟨List.mem_cons_of_mem _ hcur, fun sp hsp => ?_⟩
        rcases List.mem_cons.mp hsp with rfl | hm
        · exact Or.inr List.mem_cons_self
        · rcases hnew sp hm with rfl | hm'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hm')
  | .stdinSlice o' st' ln' :: rest, sz, curEx, newSpans, h => by
    simp only [replaceSpecSpan] at h
    cases hr : replaceSpecSpan off targetEx rest with
    | none => simp [hr] at h
    | some t =>
      rcases t with ⟨a, b, c⟩; simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hcur, hnew⟩ := replaceSpecSpan_mem hr
      refine ⟨List.mem_cons_of_mem _ hcur, fun sp hsp => ?_⟩
      rcases List.mem_cons.mp hsp with rfl | hm
      · exact Or.inr List.mem_cons_self
      · rcases hnew sp hm with rfl | hm'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm')

theorem explore_sound {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {spec : ExecSpec} {defs : List Def} {callees : List (String × Contract)}
    {input : List Byte} {s0 : State} {p : Program} {places : List ExecPlace} {arr : Array EItem}
    (hmax : ∀ m, spec.maxStdin = some m → input.length ≤ m)
    (hsp16 : s0.reg RSP % 16 = 0) (hpfits : p.fits)
    (hload : Loaded pieces s0) (hclear : ExecClear world pieces spec.stack s0)
    (hcallees : ∀ nm c, (nm, c) ∈ callees → ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c defs q) :
    ∀ (fuel : Nat) (active : Option (Nat × ESym × ExecPlace)) (sym : ESym) (pc : Nat)
      (ρ : Nat → Int) (s : State) (io : IoState) (idx idx' : Nat),
      s.rip = p.base + pc →
      EHolds spec defs input s0 ρ sym s io → EWF sym →
      ActiveInv world pieces spec defs input s0 p ρ sym active →
      explore defs features spec callees p places fuel active sym pc arr idx = .ok ((), idx') →
      RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hok; unfold explore at hok; exact (evErr_ok hok).elim
  | succ fuel ih =>
    intro active sym pc ρ s io idx idx' hrip H W hact hok
    have enterLoop : ∀ (idx0 : Nat) (pl : ExecPlace),
        (if !placeValid spec pl then evErr s!"exec-verify: invalid loop place at pc {pc}"
         else if !(pl.keep.all fun r => match sym.getReg r with | some rv => rowBounded 2 rv | none => false) then
           evErr s!"exec-verify: kept register at loop place {pc} not bounded by entry variables"
         else do
           checkPlaceArrival spec sym pl sym none
           let abs := abstractAtPlace spec sym pl
           exploreInstr defs features spec callees p places fuel (some (pc, sym, pl)) abs pc) arr idx0 = .ok ((), idx') →
        RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
      intro idx0 pl hlp
      cases hval : placeValid spec pl
      case false => simp only [hval, Bool.not_false, ↓reduceIte] at hlp; exact (evErr_ok hlp).elim
      case true =>
      simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlp
      cases hkb : (pl.keep.all fun r => match sym.getReg r with | some rv => rowBounded 2 rv | none => false)
      case false => simp only [hkb, Bool.not_false, ↓reduceIte] at hlp; exact (evErr_ok hlp).elim
      case true =>
      simp only [hkb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlp
      obtain ⟨_, _, harr, hbody⟩ := evBind_ok hlp
      obtain ⟨ρInit, HInit, hdInit, _⟩ := checkPlaceArrival_sound H W hmax hval harr
      have hWAbs : EWF (abstractAtPlace spec sym pl) := abstractAtPlace_wf hval
      have hLoop : ∀ n : Nat, ∀ ρa sa ioa,
          sa.rip = p.base + pc →
          EHolds spec defs input s0 ρa (abstractAtPlace spec sym pl) sa ioa →
          0 ≤ rowEval ρa pl.decreases →
          (rowEval ρa pl.decreases).toNat = n →
          RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) sa ioa := by
        intro n
        refine Nat.strongRecOn n (fun n ihn ρa sa ioa hripa Ha hda hna => ?_)
        have hactA : ActiveInv world pieces spec defs input s0 p ρa (abstractAtPlace spec sym pl) (some (pc, sym, pl)) :=
          ⟨hval, Nat.le_refl _, ρa, (fun _ _ => rfl), hda,
           fun ρ' s' io' hrip' H' hd' hlt => ihn (rowEval ρ' pl.decreases).toNat (hna ▸ hlt) ρ' s' io' hrip' H' hd' rfl⟩
        exact exploreInstr_sound Ha hWAbs hactA hsp16 hpfits hload hclear hcallees hripa ih hbody
      exact hLoop (rowEval ρInit pl.decreases).toNat ρInit s io hrip HInit hdInit rfl
    have handleNormal : ∀ (idx0 : Nat),
        (match active with
         | some (apc, first, pl) =>
           if apc == pc then
             checkPlaceArrival spec first pl sym (some pl.decreases)
           else
             match findPlace places pc with
             | none => exploreInstr defs features spec callees p places fuel active sym pc
             | some pl2 =>
               if !placeValid spec pl2 then evErr s!"exec-verify: invalid loop place at pc {pc}"
               else if !(pl2.keep.all fun r => match sym.getReg r with | some rv => rowBounded 2 rv | none => false) then
                 evErr s!"exec-verify: kept register at loop place {pc} not bounded by entry variables"
               else do
                 checkPlaceArrival spec sym pl2 sym none
                 let abs := abstractAtPlace spec sym pl2
                 exploreInstr defs features spec callees p places fuel (some (pc, sym, pl2)) abs pc
         | none =>
           match findPlace places pc with
           | none => exploreInstr defs features spec callees p places fuel none sym pc
           | some pl =>
             if !placeValid spec pl then evErr s!"exec-verify: invalid loop place at pc {pc}"
             else if !(pl.keep.all fun r => match sym.getReg r with | some rv => rowBounded 2 rv | none => false) then
               evErr s!"exec-verify: kept register at loop place {pc} not bounded by entry variables"
             else do
               checkPlaceArrival spec sym pl sym none
               let abs := abstractAtPlace spec sym pl
               exploreInstr defs features spec callees p places fuel (some (pc, sym, pl)) abs pc) arr idx0 = .ok ((), idx') →
        RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s0) p (ExecPost spec defs input) s io := by
      intro idx0 hnorm
      cases active with
      | none =>
        cases hfp : findPlace places pc with
        | none =>
          simp only [hfp] at hnorm
          exact exploreInstr_sound H W hact hsp16 hpfits hload hclear hcallees hrip ih hnorm
        | some pl =>
          simp only [hfp] at hnorm; exact enterLoop idx0 pl hnorm
      | some act =>
        rcases act with ⟨apc, first, pl⟩
        by_cases heq : (apc == pc) = true
        · simp only [heq, ↓reduceIte] at hnorm
          have hapc : apc = pc := beq_iff_eq.mp heq; subst hapc
          obtain ⟨hval, hle, ρ0, hρ, hd0, hrun⟩ := hact
          obtain ⟨ρ', H', hd', hdec⟩ := checkPlaceArrival_sound H W hmax hval hnorm
          have hdecLt := hdec pl.decreases rfl
          have hwDec : rowBounded pl.nvars pl.decreases = true := by
            unfold placeValid at hval; simp only [Bool.and_eq_true] at hval; exact hval.1.1.2
          have hagDec : rowEval ρ pl.decreases = rowEval ρ0 pl.decreases := rowEval_agree hwDec hρ
          rw [hagDec] at hdecLt
          exact hrun ρ' s io hrip H' hd' (by omega)
        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hnorm
          cases hfp : findPlace places pc with
          | none =>
            simp only [hfp] at hnorm
            exact exploreInstr_sound H W hact hsp16 hpfits hload hclear hcallees hrip ih hnorm
          | some pl2 =>
            simp only [hfp] at hnorm; exact enterLoop idx0 pl2 hnorm
    unfold explore at hok
    obtain ⟨dir, idx1, _, hok⟩ := evBind_ok hok
    cases dir with
    | none => exact handleNormal idx1 hok
    | some it =>
      cases it with
      | split _ r =>
        cases hrb : rowBounded sym.nvars r with
        | false => simp only [hrb, Bool.not_false, ↓reduceIte] at hok; exact (evErr_ok hok).elim
        | true =>
          simp only [hrb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
          obtain ⟨_, _, hex1, hex2⟩ := evBind_ok hok
          by_cases hr : 0 ≤ rowEval ρ r
          · have H1 : EHolds spec defs input s0 ρ (sym.addFact r) s io :=
              ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
               (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf'; exact hr; exact H.facts f hf'),
               H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
            have W1 : EWF (sym.addFact r) :=
              ⟨W.ge2, W.regs, W.byteRegs,
               (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf'; exact hrb; exact W.facts f hf'),
               W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩
            exact ih active (sym.addFact r) pc ρ s io _ _ hrip H1 W1 (hact.extend (Nat.le_refl _) (fun _ _ => rfl)) hex1
          · have hrNeg : (rowNegStrict r).holds ρ := by rw [rowHolds_iff, rowEval_negStrict]; omega
            have hrbNeg : rowBounded sym.nvars (rowNegStrict r) = true := by
              unfold rowBounded rowNegStrict; simp only [scale_length]; exact hrb
            have H2 : EHolds spec defs input s0 ρ (sym.addFact (rowNegStrict r)) s io :=
              ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
               (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf'; exact hrNeg; exact H.facts f hf'),
               H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, H.spans⟩
            have W2 : EWF (sym.addFact (rowNegStrict r)) :=
              ⟨W.ge2, W.regs, W.byteRegs,
               (fun f hf => by rcases List.mem_cons.mp hf with rfl | hf'; exact hrbNeg; exact W.facts f hf'),
               W.zf, W.cf, W.stdinPos, W.stdoutRun, W.spans⟩
            exact ih active (sym.addFact (rowNegStrict r)) pc ρ s io _ _ hrip H2 W2 (hact.extend (Nat.le_refl _) (fun _ _ => rfl)) hex2
      | fold _ off defName br peel targetEx letW =>
        obtain ⟨sym', _, hfold, hexp⟩ := evBind_ok hok
        have hcurB : ∀ o sz ex, FrameSpan.specBytes o sz ex ∈ sym.spans →
            sexprBounded sym.nvars [] ex = true ∧ noSymBinders ex = true := fun o sz ex hm => by
          have ws := W.spans _ hm; simp only [FrameSpan.bounded, Bool.and_eq_true] at ws; exact ws
        obtain ⟨sz, curEx, newSpans, hrep, hsym'Eq, htB, htN, hvalFold⟩ :=
          SoundExecFold.applyFold_value_sound H.v1 H.facts hcurB hfold
        obtain ⟨hcurMem, hnewMem⟩ := replaceSpecSpan_mem hrep
        have H' : EHolds spec defs input s0 ρ sym' s io := by
          rw [hsym'Eq]
          refine ⟨H.v0, H.v1, H.spFit, H.small, H.data, H.outFrame, H.spBounds, H.spEq, H.regs, H.byteRegs,
            H.facts, H.zf, H.cf, H.failed, H.stdinPos, H.stdinEof, H.stdout, fun sp hsp => ?_⟩
          rcases hnewMem sp hsp with rfl | hspOld
          · obtain ⟨hlo, hhi, bs, hbsCur, hbsLen, hbsMem⟩ := H.spans _ hcurMem
            exact ⟨hlo, hhi, bs, hvalFold (.bytes bs) hbsCur, hbsLen, hbsMem⟩
          · exact H.spans sp hspOld
        have W' : EWF sym' := by
          rw [hsym'Eq]
          refine ⟨W.ge2, W.regs, W.byteRegs, W.facts, W.zf, W.cf, W.stdinPos, W.stdoutRun, fun sp hsp => ?_⟩
          rcases hnewMem sp hsp with rfl | hspOld
          · simp [FrameSpan.bounded, htB, htN]
          · exact W.spans sp hspOld
        have hnv : sym'.nvars = sym.nvars := by rw [hsym'Eq]
        exact ih active sym' pc ρ s io _ _ hrip H' W' (hact.extend (by omega) (fun _ _ => rfl)) hexp
      | refute _ _ | live | dead _ _ => exact handleNormal idx1 hok

theorem entryESym_holds {spec : ExecSpec} {defs : List Def} {input : List Byte} {s0 : State}
    (hmax : ∀ m, spec.maxStdin = some m → input.length ≤ m)
    (hent : ExecEntry spec.stack p s0) :
    EHolds spec defs input s0 (fun j => if j = 0 then (s0.reg RSP : Int) else (input.length : Int))
      (entryESym spec) s0 { stdin := input, stdout := [], failed := false } := by
  obtain ⟨_, hsmall, hstk, hspLt, _, _⟩ := hent
  refine ⟨rfl, rfl, ⟨hstk, hspLt⟩, hsmall, rfl, (fun _ _ => rfl),
    ⟨Int.neg_nonpos_of_nonneg (Int.ofNat_nonneg _), Int.le_refl 0⟩, by simp [entryESym],
    ?_, (fun _ _ h => by simp [entryESym] at h), ?_, by simp [entryESym, flagHolds], by simp [entryESym, flagHolds], rfl,
    by simp [entryESym, rowEval_const], (fun h => by simp [entryESym] at h),
    by simp [entryESym, stdoutHolds], (fun _ h => by simp [entryESym] at h)⟩
  · intro r rv hlk; simp only [entryESym, List.lookup] at hlk
    by_cases hr : (r == RSP) = true
    · simp only [hr, Option.some.injEq] at hlk; subst hlk
      have := beq_iff_eq.mp hr; subst this; simp [rowEval_var]
    · simp [hr] at hlk
  · intro f hf; simp only [entryESym, List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hm
    · rw [rowHolds_iff, rowEval_sub, rowEval_var, rowEval_const]; simp; omega
    · rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_var]; simp; omega
    · rw [rowHolds_iff, rowEval_var]; simp
    · cases hmx : spec.maxStdin with
      | none => simp [hmx] at hm
      | some m =>
        simp only [hmx, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        have := hmax m hmx
        rw [rowHolds_iff, rowEval_sub, rowEval_const, rowEval_var]; simp; omega

theorem entryESym_wf (spec : ExecSpec) : EWF (entryESym spec) := by
  refine ⟨Nat.le_refl 2, ?_, (fun _ h => by simp [entryESym] at h), ?_,
    by simp [entryESym, flagBounded], by simp [entryESym, flagBounded],
    by simp [entryESym, rowConst_bounded], (fun _ _ _ h => by simp [entryESym] at h),
    (fun _ h => by simp [entryESym] at h)⟩
  · intro p hp; simp only [entryESym, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact rowVar_bounded (n := 2) (by omega)
  · intro f hf; simp only [entryESym, List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | hm
    · exact combine_bounded (rowVar_bounded (n := 2) (by omega)) (rowConst_bounded _ _)
    · exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded (n := 2) (by omega))
    · exact rowVar_bounded (n := 2) (by omega)
    · cases hmx : spec.maxStdin with
      | none => simp [hmx] at hm
      | some m =>
        simp only [hmx, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm
        exact combine_bounded (rowConst_bounded _ _) (rowVar_bounded (n := 2) (by omega))

/-- Soundness of `verifyExec`: if the deterministic executable verifier accepts `_start` given verified
pure callees, then `_start` meets `spec` across every legal Linux entry state and finite `stdin`. -/
theorem verifyExec_sound {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {spec : ExecSpec} {defs : List Def} {callees : List (String × Contract)}
    {p : Program} {ep : ExecProof}
    (hcallees : ∀ nm c, (nm, c) ∈ callees →
      ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c defs q)
    (hver : verifyExec defs features spec callees p ep = .ok ()) :
    MeetsExec world pieces spec defs p := by
  unfold verifyExec at hver
  cases h16 : (spec.stack % 16 != 0)
  case true => simp only [h16, ↓reduceIte] at hver; cases hver
  case false =>
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at hver
  cases hns : sexprNoSymVars [] spec.outExpr
  case false => simp only [hns, Bool.not_false, ↓reduceIte] at hver; cases hver
  case true =>
  simp only [hns, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
  cases hexp : explore defs features spec callees p ep.places 512 none (entryESym spec) 0 ep.items 0 with
  | error e => simp only [hexp] at hver; cases hver
  | ok res =>
    rcases res with ⟨_, used⟩
    intro input s0 hmax hload hclear hent
    have hrip : s0.rip = p.base + 0 := by simpa using hent.1
    exact explore_sound hmax hent.2.2.2.2.1 hent.2.2.2.2.2 hload hclear hcallees
      512 none (entryESym spec) 0 _ s0 _ 0 used hrip
      (entryESym_holds (p := p) hmax hent) (entryESym_wf spec) trivial hexp

/-- **Grade A Direct Accord Executable Soundness Theorem.**
If Carol's canonical `.ocl` bytes parse directly inside Lean (`ExecRead.parseExecOcl`) into `(defs, spec)`,
the executable embeds byte-identical `.ode.ocl` bytes, every pure callee meets its contract under `defs`,
and `ExecVerify.verifyExec` accepts `_start` with proof `ep`, then `_start` satisfies `MeetsExec` directly
against the mathematical meaning of Carol's raw `.ocl` bytes. -/
theorem verifyExecBytes_sound
    {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {arm : Bool} {expectedOcl embeddedOcl : ByteArray}
    {defs : List Def} {spec : ExecSpec} {callees : List (String × Contract)}
    {p : Program} {ep : ExecProof}
    (_hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (defs, spec))
    (_hbytes : expectedOcl == embeddedOcl)
    (hcallees : ∀ nm c, (nm, c) ∈ callees →
      ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c defs q)
    (hver : verifyExec defs features spec callees p ep = .ok ()) :
    MeetsExec world pieces spec defs p :=
  verifyExec_sound hcallees hver

/-- Does every non-builtin function call in `e` target a name listed in `names`? -/
def closedSExpr (names : List String) : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b | .letx _ a b | .withx a b =>
    closedSExpr names a && closedSExpr names b
  | .ifx c a b | .each c _ a b | .slice c a b =>
    closedSExpr names c && closedSExpr names a && closedSExpr names b
  | .call f args =>
    (f == "len" || own.contains f || names.contains f) && closedSExpr names args
  | .list items | .record _ items | .field items _ => closedSExpr names items
  | .theNumber _ _ a b cond => closedSExpr names a && closedSExpr names b && closedSExpr names cond
  | .thePower _ _ cond => closedSExpr names cond

/-- Are `defs` and `e` self-contained (every call inside `defs` and `e` targets `defs` or builtins)? -/
def closedDefs (defs : List Def) (e : SExpr) : Bool :=
  let names := defs.map Def.name
  closedSExpr names e && defs.all fun d => closedSExpr names d.body

theorem findDef_append_left (defs extra : List Def) (f : String)
    (hm : (defs.map Def.name).contains f = true) :
    findDef (defs ++ extra) f = findDef defs f := by
  induction defs with
  | nil => simp at hm
  | cons d ds ih =>
    unfold findDef
    simp only [List.cons_append, List.find?_cons]
    cases hd : (d.name == f)
    · simp only [List.map_cons, List.contains_cons, Bool.or_eq_true] at hm
      have hne : (f == d.name) = false := by
        cases h : (f == d.name)
        · rfl
        · have heq := beq_iff_eq.mp h; rw [heq, beq_self_eq_true] at hd; exact Bool.noConfusion hd
      rcases hm with h1 | h2
      · rw [hne] at h1; exact Bool.noConfusion h1
      · exact ih h2
    · rfl

theorem evalSpec_append_extra (defs extra : List Def)
    (hdefs : defs.all (fun d => closedSExpr (defs.map Def.name) d.body) = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (e : SExpr),
      closedSExpr (defs.map Def.name) e = true →
      evalSpec (defs ++ extra) fuel env e = evalSpec defs fuel env e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    have ihList : ∀ env args, closedSExpr (defs.map Def.name) args = true →
        evalList (evalSpec (defs ++ extra) fuel env) args = evalList (evalSpec defs fuel env) args := by
      intro env args
      induction args with
      | nil => intro _; rfl
      | cons a rest _ iha =>
        intro hc; simp only [closedSExpr, Bool.and_eq_true] at hc
        unfold evalList; rw [ih env a hc.1, iha hc.2]
      | num _ | name _ | bin _ _ _ | ifx _ _ _ | index _ _ | call _ _ | list _ | letx _ _ _
      | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
        intro _; rfl
    have ihEach : ∀ (ev1 ev2 : Int → Option Val) (cnt : Nat) (i : Int),
        (∀ k, ev1 k = ev2 k) → evalEach ev1 cnt i = evalEach ev2 cnt i := by
      intro ev1 ev2 cnt
      induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ihe => intro i he; simp only [evalEach, he i, ihe (i + 1) he]
    have ihFirst : ∀ (ev1 ev2 : Int → Option Val) (ns : List Int),
        (∀ k, ev1 k = ev2 k) → firstWith ev1 ns = firstWith ev2 ns := by
      intro ev1 ev2 ns
      induction ns with
      | nil => intro _; rfl
      | cons n ns ihf => intro he; simp only [firstWith, he n, ihf he]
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
        simp only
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
            rw [findDef_append_left defs extra f hmem]
            cases hfd : findDef defs f with
            | none => rfl
            | some d =>
              simp only
              by_cases hpl : (d.params.length == vs.length) = true
              · simp only [hpl, ↓reduceIte]
                have hdMem : d ∈ defs := by
                  unfold findDef at hfd; exact List.mem_of_find?_eq_some hfd
                exact ih (d.params.zip vs) d.body (List.all_eq_true.mp hdefs d hdMem)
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
            | int hi => simp only; rw [ihEach _ _ _ _ (fun k => ih ((x, .int k) :: env) body hc.1.1)]
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1.1, ih env lo hc.1.2, ih env hi hc.2]
    | withx a puts =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1, ihList env puts hc.2]
    | record nms items =>
      simp only [closedSExpr] at hc; simp only [evalSpec, ihList env items hc]
    | field a nm =>
      simp only [closedSExpr] at hc; simp only [evalSpec, ih env a hc]
    | theNumber gr x a b cond =>
      simp only [closedSExpr, Bool.and_eq_true] at hc
      simp only [evalSpec, ih env a hc.1.1, ih env b hc.1.2]
      cases evalSpec defs fuel env a with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec defs fuel env b with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi => simp only; rw [ihFirst _ _ _ (fun k => ih ((x, .int k) :: env) cond hc.2)]
            | _ => rfl
        | _ => rfl
    | thePower gr x cond =>
      simp only [closedSExpr] at hc
      simp only [evalSpec]
      rw [ihFirst _ _ _ (fun k => ih ((x, .int k) :: env) cond hc)]

/-- **Grade A Direct Accord Executable Soundness Theorem (with private callee helper definitions).**
Even when Alice's or Bob's internal pure functions use additional private `spec fn` definitions `extraDefs`,
as long as Carol's raw canonical `.ocl` definitions `defs` are self-contained (`closedDefs defs spec.outExpr`),
acceptance of `verifyExec` implies `MeetsExec world pieces spec defs p` purely against Carol's own
definitions `defs` parsed directly from `expectedOcl`. -/
theorem verifyExecBytes_sound_closed
    {world : List Program} {pieces : List Piece} {features : List (String × List String)}
    {arm : Bool} {expectedOcl embeddedOcl : ByteArray}
    {defs extraDefs : List Def} {spec : ExecSpec} {callees : List (String × Contract)}
    {p : Program} {ep : ExecProof}
    (_hparse : ExecRead.parseExecOcl arm expectedOcl = .ok (defs, spec))
    (_hbytes : expectedOcl == embeddedOcl)
    (hclosed : closedDefs defs spec.outExpr = true)
    (hcallees : ∀ nm c, (nm, c) ∈ callees →
      ∃ q, findProgram world nm = some q ∧ q.fits ∧ Meets world pieces c (defs ++ extraDefs) q)
    (hver : verifyExec (defs ++ extraDefs) features spec callees p ep = .ok ()) :
    MeetsExec world pieces spec defs p := by
  have h1 := verifyExec_sound hcallees hver
  unfold closedDefs at hclosed
  simp only [Bool.and_eq_true] at hclosed
  intro input s0 hmax hload hclear hent
  refine RunsExec.weaken (fun code io hpost => ?_) (h1 input s0 hmax hload hclear hent)
  unfold ExecPost at hpost ⊢
  cases hfl : io.failed with
  | true => simp only [hfl, ↓reduceIte] at hpost ⊢; exact hpost
  | false =>
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
    obtain ⟨hc0, hin0, out, ⟨f, hf⟩, hout⟩ := hpost
    rw [evalSpec_append_extra defs extraDefs hclosed.2 f _ spec.outExpr hclosed.1] at hf
    exact ⟨hc0, hin0, out, ⟨f, hf⟩, hout⟩

end SoundExec

end Ode
