import Exec
import ExecVerify
/-!
# Soundness of Symbolic `SExpr` Environments, Linear `SExpr` Checking, and 1-Step Definition Folding

Proves all pure specification-evaluation lemmas needed by `SoundExec.lean`:
- `symEnv` lookup & injectivity of `symVarName` (`_v0`, `_v1`, ...),
- `evalSpec` fuel monotonicity & environment agreement (`evalSpec_mono`, `evalSpec_env_agree`),
- `evalSpec_symEnv_stdin`, `evalSpec_symEnv_ext`, `evalSpec_rowToSExpr`, `evalSpec_substSExpr`,
- `checkLinSExpr_sound`, `specExprEq_sound`, `checkSpecCond_sound`,
- `isIdentityByteDef_sound`, and `applyFold_sound`.

Standard Lean 4 core axioms only (`[propext, Classical.choice, Quot.sound]`).
-/
namespace Ode

open Arithmetic ExecVerify

namespace SoundExecFold

/-! ## `symVarName` Injectivity & `symEnv` Lookups -/

private def parseDigs (l : List Char) (acc : Nat) : Nat :=
  l.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc

private theorem digitChar_val (d : Nat) (hd : d < 10) : (Nat.digitChar d).toNat - '0'.toNat = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem parseDigs_toDigitsCore : ∀ (fuel n : Nat) (ds : List Char), n < fuel →
    parseDigs (Nat.toDigitsCore 10 fuel n ds) 0 = parseDigs ds n := by
  intro fuel
  induction fuel with
  | zero => intro n _ h; omega
  | succ fuel ih =>
    intro n ds hn
    unfold Nat.toDigitsCore
    dsimp only
    split
    · rename_i h0
      simp only [parseDigs, List.foldl_cons]
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
      rw [digitChar_val (n % 10) hlt]
      have hmod : n % 10 = n := by omega
      simp [hmod]
    · rename_i hne
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
      have hdiv : n / 10 < fuel := by omega
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) hdiv]
      simp only [parseDigs, List.foldl_cons]
      rw [digitChar_val (n % 10) hlt]
      have heq : n / 10 * 10 + n % 10 = n := by omega
      rw [heq]

theorem nat_repr_inj {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have hl : Nat.toDigits 10 a = Nat.toDigits 10 b := String.ofList_inj.mp h
  have hp := congrArg (fun l => parseDigs l 0) hl
  simp only [Nat.toDigits] at hp
  rw [parseDigs_toDigitsCore (a + 1) a [] (by omega),
      parseDigs_toDigitsCore (b + 1) b [] (by omega)] at hp
  simpa [parseDigs] using hp

theorem symVarName_inj {a b : Nat} (h : symVarName a = symVarName b) : a = b := by
  unfold symVarName at h
  have h1 : ("_v" ++ Nat.repr a).toList = ("_v" ++ Nat.repr b).toList := congrArg String.toList h
  simp only [String.toList_append] at h1
  have h2 : (Nat.repr a).toList = (Nat.repr b).toList := List.append_cancel_left h1
  have h3 : Nat.repr a = Nat.repr b := by
    have := congrArg String.ofList h2
    rw [String.ofList_toList, String.ofList_toList] at this; exact this
  exact nat_repr_inj h3

theorem symVarName_ne_stdin (j : Nat) : symVarName j ≠ "stdin" := by
  intro h
  have h1 := congrArg String.toList h
  simp [symVarName, String.toList_append] at h1

theorem parseSymVar_eq {x : String} {j : Nat} (h : parseSymVar x = some j) : x = symVarName j := by
  unfold parseSymVar at h
  split at h
  · split at h
    · split at h
      · rename_i heq; injection h with hj; subst hj; exact beq_iff_eq.mp heq
      · cases h
    · cases h
  · cases h

theorem parseSymVar_stdin : parseSymVar "stdin" = none := by decide

/-- Symbolic evaluation environment at symbolic state with `n` variables:
binds `"stdin"` to `input` and `"_v{j}"` (`j < n`) to `ρ j`. -/
def symEnv (input : List Byte) (ρ : Nat → Int) (n : Nat) : List (String × Val) :=
  ("stdin", .bytes (input.map (·.val))) :: (List.range n).map fun j => (symVarName j, .int (ρ j))

private theorem lookup_map_range_var (ρ : Nat → Int) :
    ∀ (l : List Nat) (j : Nat), j ∈ l →
      (l.map fun k => (symVarName k, Val.int (ρ k))).lookup (symVarName j) = some (.int (ρ j))
  | [], _, hm => by cases hm
  | k :: ks, j, hm => by
    simp only [List.map_cons, List.lookup]
    by_cases hkj : symVarName j == symVarName k
    · have heq : j = k := symVarName_inj (beq_iff_eq.mp hkj)
      subst heq; simp
    · simp only [hkj]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp at hkj
      · exact lookup_map_range_var ρ ks j hm'

theorem symEnv_lookup_stdin (input : List Byte) (ρ : Nat → Int) (n : Nat) :
    (symEnv input ρ n).lookup "stdin" = some (.bytes (input.map (·.val))) := by
  simp [symEnv, List.lookup]

theorem symEnv_lookup_var (input : List Byte) (ρ : Nat → Int) {n j : Nat} (hj : j < n) :
    (symEnv input ρ n).lookup (symVarName j) = some (.int (ρ j)) := by
  simp only [symEnv, List.lookup]
  have hne : (symVarName j == "stdin") = false := beq_false_of_ne (symVarName_ne_stdin j)
  rw [hne]
  exact lookup_map_range_var ρ (List.range n) j (List.mem_range.mpr hj)

/-! ## `evalSpec` Fuel Monotonicity & Environment Agreement -/

theorem evalList_mono {ev1 ev2 : SExpr → Option Val}
    (hm : ∀ e v, ev1 e = some v → ev2 e = some v) :
    ∀ args vs, evalList ev1 args = some vs → evalList ev2 args = some vs
  | .nil, vs, h => by simp [evalList] at h; subst h; rfl
  | .cons a rest, vs, h => by
    simp only [evalList] at h
    cases ha : ev1 a with
    | none => simp [ha] at h
    | some va =>
      cases hr : evalList ev1 rest with
      | none => simp [ha, hr] at h
      | some vr =>
        simp only [ha, hr, Option.some.injEq] at h; subst h
        simp only [evalList, hm a va ha, evalList_mono hm rest vr hr]
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h
  | .index _ _, _, h | .call _ _, _, h | .list _, _, h | .letx _ _ _, _, h
  | .each _ _ _ _, _, h | .slice _ _ _, _, h | .withx _ _, _, h | .record _ _, _, h
  | .field _ _, _, h | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by simp [evalList] at h

theorem evalEach_mono {ev1 ev2 : Int → Option Val}
    (hm : ∀ i v, ev1 i = some v → ev2 i = some v) :
    ∀ cnt i vs, evalEach ev1 cnt i = some vs → evalEach ev2 cnt i = some vs
  | 0, _, vs, h => by simp [evalEach] at h; subst h; rfl
  | cnt + 1, i, vs, h => by
    simp only [evalEach] at h
    cases hi : ev1 i with
    | none => simp [hi] at h
    | some vi =>
      cases hr : evalEach ev1 cnt (i + 1) with
      | none => simp [hi, hr] at h
      | some vr =>
        simp only [hi, hr, Option.some.injEq] at h; subst h
        simp only [evalEach, hm i vi hi, evalEach_mono hm cnt (i + 1) vr hr]

theorem firstWith_mono {ev1 ev2 : Int → Option Val}
    (hm : ∀ i v, ev1 i = some v → ev2 i = some v) :
    ∀ ns v, firstWith ev1 ns = some v → firstWith ev2 ns = some v
  | [], _, h => by simp [firstWith] at h
  | n :: ns, v, h => by
    simp only [firstWith] at h
    cases hn : ev1 n with
    | none => simp [hn] at h
    | some vn =>
      cases vn with
      | bool b =>
        cases b with
        | true => simp [hn] at h; subst h; simp [firstWith, hm n (.bool true) hn]
        | false =>
          simp only [hn] at h
          simp only [firstWith, hm n (.bool false) hn]
          exact firstWith_mono hm ns v h
      | int _ | word _ | counter _ | list _ | record _ => simp [hn] at h

theorem evalSpec_mono (defs : List Def) :
    ∀ {f1 f2 : Nat}, f1 ≤ f2 → ∀ env e v, evalSpec defs f1 env e = some v → evalSpec defs f2 env e = some v := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ h; simp [evalSpec] at h
  | succ f1 ih =>
    intro f2 hle env e v h
    cases f2 with
    | zero => omega
    | succ f2 =>
      have hf : f1 ≤ f2 := by omega
      cases e with
      | num k => simpa [evalSpec] using h
      | name x => simpa [evalSpec] using h
      | nil => simp [evalSpec] at h
      | cons _ _ => simp [evalSpec] at h
      | bin op a b =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          cases hb : evalSpec defs f1 env b with
          | none => simp [ha, hb] at h
          | some vb =>
            simp only [ha, hb] at h
            rw [ih hf env a va ha, ih hf env b vb hb]; exact h
      | ifx c a b =>
        simp only [evalSpec] at h ⊢
        cases hc : evalSpec defs f1 env c with
        | none => simp [hc] at h
        | some vc =>
          rw [ih hf env c vc hc]
          cases vc with
          | bool b' =>
            cases b' <;> simp only [hc] at h <;> exact ih hf env _ v h
          | _ => simp [hc] at h
      | index a i =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          cases hi : evalSpec defs f1 env i with
          | none => simp [ha, hi] at h
          | some vi =>
            simp only [ha, hi] at h
            rw [ih hf env a va ha, ih hf env i vi hi]; exact h
      | call fn args =>
        simp only [evalSpec] at h ⊢
        cases hl : evalList (evalSpec defs f1 env) args with
        | none => simp [hl] at h
        | some vs =>
          simp only [hl] at h
          rw [evalList_mono (fun e' v' => ih hf env e' v') args vs hl]
          by_cases hlen : fn == "len"
          · simp only [hlen, ↓reduceIte] at h ⊢; exact h
          · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hown : own.contains fn
            · simp only [hown, ↓reduceIte] at h ⊢; exact h
            · simp only [hown, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hfd : findDef defs fn with
              | none => simp [hfd] at h
              | some d =>
                simp only [hfd] at h ⊢
                split at h
                · rename_i hpl; simp only [hpl, ↓reduceIte]; exact ih hf (d.params.zip vs) d.body v h
                · cases h
      | list items =>
        simp only [evalSpec] at h ⊢
        cases hl : evalList (evalSpec defs f1 env) items with
        | none => simp [hl] at h
        | some vs =>
          simp only [hl] at h
          rw [evalList_mono (fun e' v' => ih hf env e' v') items vs hl]; exact h
      | letx x a b =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          simp only [ha] at h
          rw [ih hf env a va ha]; exact ih hf ((x, va) :: env) b v h
      | each body x a b =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          cases hb : evalSpec defs f1 env b with
          | none => simp [ha, hb] at h
          | some vb =>
            simp only [ha, hb] at h
            rw [ih hf env a va ha, ih hf env b vb hb]
            cases va with
            | int lo =>
              cases vb with
              | int hi =>
                cases he : evalEach (fun i => evalSpec defs f1 ((x, .int i) :: env) body) (hi - lo).toNat lo with
                | none => simp [he] at h
                | some vs =>
                  simp only [he] at h
                  simp only [evalEach_mono (fun i vi => ih hf ((x, .int i) :: env) body vi) _ _ vs he]; exact h
              | _ => simp at h
            | _ => simp at h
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
            | some vhi =>
              simp only [ha, hlo, hhi] at h
              rw [ih hf env a va ha, ih hf env lo vlo hlo, ih hf env hi vhi hhi]; exact h
      | withx a puts =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          cases hp : evalList (evalSpec defs f1 env) puts with
          | none => simp [ha, hp] at h
          | some ps =>
            simp only [ha, hp] at h
            rw [ih hf env a va ha, evalList_mono (fun e' v' => ih hf env e' v') puts ps hp]; exact h
      | record nms items =>
        simp only [evalSpec] at h ⊢
        cases hl : evalList (evalSpec defs f1 env) items with
        | none => simp [hl] at h
        | some vs =>
          simp only [hl] at h
          rw [evalList_mono (fun e' v' => ih hf env e' v') items vs hl]; exact h
      | field a nm =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          simp only [ha] at h; rw [ih hf env a va ha]; exact h
      | theNumber gr x a b cond =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs f1 env a with
        | none => simp [ha] at h
        | some va =>
          cases hb : evalSpec defs f1 env b with
          | none => simp [ha, hb] at h
          | some vb =>
            simp only [ha, hb] at h
            rw [ih hf env a va ha, ih hf env b vb hb]
            cases va with
            | int lo =>
              cases vb with
              | int hi =>
                exact firstWith_mono (fun i vi => ih hf ((x, .int i) :: env) cond vi) _ v h
              | _ => simp at h
            | _ => simp at h
      | thePower gr x cond =>
        simp only [evalSpec] at h ⊢
        exact firstWith_mono (fun i vi => ih hf ((x, .int i) :: env) cond vi) _ v h

theorem evalSpec_env_agree (defs : List Def) :
    ∀ (fuel : Nat) (env1 env2 : List (String × Val)) (bound : List String) (n : Nat) (e : SExpr),
      sexprBounded n bound e = true →
      (∀ x, (bound.contains x || x == "stdin" || (match parseSymVar x with | some j => decide (j < n) | none => false)) = true →
        env1.lookup x = env2.lookup x) →
      evalSpec defs fuel env1 e = evalSpec defs fuel env2 e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    have ihList : ∀ env1 env2 bound n args,
        sexprBounded n bound args = true →
        (∀ x, (bound.contains x || x == "stdin" || (match parseSymVar x with | some j => decide (j < n) | none => false)) = true →
          env1.lookup x = env2.lookup x) →
        evalList (evalSpec defs fuel env1) args = evalList (evalSpec defs fuel env2) args := by
      intro env1 env2 bound n args
      induction args with
      | nil => intro _ _; rfl
      | cons a rest _ iha =>
        intro hb hag; simp only [sexprBounded, Bool.and_eq_true] at hb
        unfold evalList; rw [ih env1 env2 bound n a hb.1 hag, iha hb.2 hag]
      | num _ | name _ | bin _ _ _ | ifx _ _ _ | index _ _ | call _ _ | list _ | letx _ _ _
      | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
        intro _ _; rfl
    have extAg : ∀ {env1 env2 : List (String × Val)} {bound : List String} {n : Nat} (x : String) (v : Val),
        (∀ y, (bound.contains y || y == "stdin" || (match parseSymVar y with | some j => decide (j < n) | none => false)) = true →
          env1.lookup y = env2.lookup y) →
        ∀ y, ((x :: bound).contains y || y == "stdin" || (match parseSymVar y with | some j => decide (j < n) | none => false)) = true →
          ((x, v) :: env1).lookup y = ((x, v) :: env2).lookup y := by
      intro env1 env2 bound n x v hag y hy
      simp only [List.lookup]
      by_cases hyx : (y == x) = true
      · simp [hyx]
      · have hyxf : (y == x) = false := by cases h : (y == x) <;> simp [h] at hyx ⊢
        simp only [hyxf]
        have hy' : (bound.contains y || y == "stdin" || (match parseSymVar y with | some j => decide (j < n) | none => false)) = true := by
          simp only [List.contains_cons, hyxf, Bool.false_or] at hy; exact hy
        exact hag y hy'
    have ihEach : ∀ (ev1 ev2 : Int → Option Val) (cnt : Nat) (i : Int),
        (∀ k, ev1 k = ev2 k) → evalEach ev1 cnt i = evalEach ev2 cnt i := by
      intro ev1 ev2 cnt; induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ihe => intro i he; simp only [evalEach, he i, ihe (i + 1) he]
    have ihFirst : ∀ (ev1 ev2 : Int → Option Val) (ns : List Int),
        (∀ k, ev1 k = ev2 k) → firstWith ev1 ns = firstWith ev2 ns := by
      intro ev1 ev2 ns; induction ns with
      | nil => intro _; rfl
      | cons k ks ihf => intro he; simp only [firstWith, he k, ihf he]
    intro env1 env2 bound n e hb hag
    cases e with
    | num _ | nil | cons _ _ => rfl
    | name x => simp only [sexprBounded] at hb; simp only [evalSpec, hag x hb]
    | bin op a b =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1 hag, ih env1 env2 bound n b hb.2 hag]
    | ifx c a b =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n c hb.1.1 hag, ih env1 env2 bound n a hb.1.2 hag, ih env1 env2 bound n b hb.2 hag]
    | index a i =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1 hag, ih env1 env2 bound n i hb.2 hag]
    | call f args =>
      simp only [sexprBounded] at hb
      simp only [evalSpec, ihList env1 env2 bound n args hb hag]
    | list items =>
      simp only [sexprBounded] at hb
      simp only [evalSpec, ihList env1 env2 bound n items hb hag]
    | letx x a b =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1 hag]
      cases evalSpec defs fuel env2 a with
      | none => rfl
      | some va => exact ih _ _ (x :: bound) n b hb.2 (extAg x va hag)
    | each body x a b =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1.2 hag, ih env1 env2 bound n b hb.2 hag]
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
              rw [ihEach _ _ _ _ (fun k => ih _ _ (x :: bound) n body hb.1.1 (extAg x (.int k) hag))]
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1.1 hag, ih env1 env2 bound n lo hb.1.2 hag, ih env1 env2 bound n hi hb.2 hag]
    | withx a puts =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1 hag, ihList env1 env2 bound n puts hb.2 hag]
    | record _ items =>
      simp only [sexprBounded] at hb
      simp only [evalSpec, ihList env1 env2 bound n items hb hag]
    | field a _ =>
      simp only [sexprBounded] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb hag]
    | theNumber _ x a b cond =>
      simp only [sexprBounded, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound n a hb.1.1 hag, ih env1 env2 bound n b hb.1.2 hag]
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
              exact ihFirst _ _ _ (fun k => ih _ _ (x :: bound) n cond hb.2 (extAg x (.int k) hag))
            | _ => rfl
        | _ => rfl
    | thePower _ x cond =>
      simp only [sexprBounded] at hb
      simp only [evalSpec]
      exact ihFirst _ _ _ (fun k => ih _ _ (x :: bound) n cond hb (extAg x (.int k) hag))

theorem evalSpec_symEnv_stdin {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {e : SExpr} {v : Val} (hno : sexprNoSymVars [] e = true) :
    Value defs (symEnv input ρ n) e v ↔ Value defs [("stdin", .bytes (input.map (·.val)))] e v := by
  have hag : ∀ x, ([].contains x || x == "stdin" ||
      (match parseSymVar x with | some j => decide (j < 0) | none => false)) = true →
      (symEnv input ρ n).lookup x = ([("stdin", Val.bytes (input.map (·.val)))]).lookup x := by
    intro x hx
    have hxs : x = "stdin" := by
      cases hp : parseSymVar x with
      | none => simp [hp] at hx; exact hx
      | some j => simp [hp] at hx; exact hx
    subst hxs; simp [symEnv, List.lookup]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, (evalSpec_env_agree defs f _ _ [] 0 e hno hag).symm.trans hf⟩
  · rintro ⟨f, hf⟩; exact ⟨f, (evalSpec_env_agree defs f _ _ [] 0 e hno hag).trans hf⟩

theorem evalSpec_symEnv_ext {defs : List Def} {input : List Byte} {ρ ρ' : Nat → Int} {n n' : Nat}
    {e : SExpr} {v : Val} (hb : sexprBounded n [] e = true) (hle : n ≤ n')
    (hρ : ∀ j < n, ρ' j = ρ j) (hv : Value defs (symEnv input ρ n) e v) :
    Value defs (symEnv input ρ' n') e v := by
  obtain ⟨f, hf⟩ := hv
  refine ⟨f, (evalSpec_env_agree defs f _ _ [] n e hb ?_).symm.trans hf⟩
  intro x hx
  simp only [List.contains_nil, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | hp
  · simp [symEnv_lookup_stdin]
  · cases hpv : parseSymVar x with
    | none => simp [hpv] at hp
    | some j =>
      simp only [hpv, decide_eq_true_eq] at hp
      rw [parseSymVar_eq hpv, symEnv_lookup_var input ρ hp, symEnv_lookup_var input ρ' (by omega), hρ j hp]


/-! ## `rowToSExpr` Boundedness & Exact Evaluation -/

private theorem addSExprTerm_bounded {n : Nat} {acc : Option SExpr} {t : SExpr}
    (ht : sexprBounded n [] t = true) (hnt : noSymBinders t = true)
    (ha : ∀ e, acc = some e → sexprBounded n [] e = true ∧ noSymBinders e = true) :
    ∀ e, addSExprTerm acc t = some e → sexprBounded n [] e = true ∧ noSymBinders e = true := by
  intro e he
  cases acc with
  | none => simp [addSExprTerm] at he; subst he; exact ⟨ht, hnt⟩
  | some a =>
    simp [addSExprTerm] at he; subst he
    obtain ⟨hb1, hn1⟩ := ha a rfl
    exact ⟨by simp [sexprBounded, hb1, ht], by simp [noSymBinders, hn1, hnt]⟩

private theorem digitChar_range (d : Nat) (hd : d < 10) :
    ('0' ≤ Nat.digitChar d && Nat.digitChar d ≤ '9') = true ∧
    (Nat.digitChar d).toNat - '0'.toNat = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem parseDigsOpt_toDigitsCore : ∀ (fuel n : Nat) (ds : List Char), n < fuel →
    parseDigsOpt (Nat.toDigitsCore 10 fuel n ds) 0 = parseDigsOpt ds n := by
  intro fuel
  induction fuel with
  | zero => intro n _ h; omega
  | succ fuel ih =>
    intro n ds hn
    unfold Nat.toDigitsCore; dsimp only; split
    · rename_i h0
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
      obtain ⟨hr, hv⟩ := digitChar_range (n % 10) hlt
      simp only [parseDigsOpt, hr, ↓reduceIte, hv]
      have hmod : n % 10 = n := by omega
      simp [hmod]
    · rename_i hne
      have hlt : n % 10 < 10 := Nat.mod_lt _ (by omega)
      obtain ⟨hr, hv⟩ := digitChar_range (n % 10) hlt
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega)]
      simp only [parseDigsOpt, hr, ↓reduceIte, hv]
      rw [show n / 10 * 10 + n % 10 = n by omega]

private theorem toDigitsCore_nonempty : ∀ (fuel n : Nat) (ds : List Char), n < fuel →
    Nat.toDigitsCore 10 fuel n ds ≠ [] := by
  intro fuel
  induction fuel with
  | zero => intro n _ h; omega
  | succ fuel ih =>
    intro n ds hn
    unfold Nat.toDigitsCore; dsimp only; split
    · simp
    · exact ih (n / 10) _ (by omega)

theorem parseSymVar_symVarName (j : Nat) : parseSymVar (symVarName j) = some j := by
  unfold parseSymVar
  have hlist : (symVarName j).toList = '_' :: 'v' :: Nat.toDigits 10 j := by
    simp [symVarName, Nat.repr, String.toList_append, String.toList_ofList]
  rw [hlist]
  have hne : Nat.toDigits 10 j ≠ [] := toDigitsCore_nonempty (j + 1) j [] (by omega)
  cases hd : Nat.toDigits 10 j with
  | nil => exact (hne hd).elim
  | cons d ds =>
    have hp : parseDigsOpt (d :: ds) 0 = some j := by
      rw [← hd]; exact parseDigsOpt_toDigitsCore (j + 1) j [] (by omega)
    simp [hp]

def rowSideVal (pos : Bool) (ρ : Nat → Int) : Nat → List Int → Int
  | _, [] => 0
  | j, c :: cs =>
    let k : Int := if pos then c else -c
    (if k > 0 then k * ρ j else 0) + rowSideVal pos ρ (j + 1) cs

private theorem rowTermsAux_eval (defs : List Def) (input : List Byte) (ρ : Nat → Int) (n : Nat) (pos : Bool) :
    ∀ (j : Nat) (cs : List Int) (acc : Option SExpr) (accV : Int),
      j + cs.length ≤ n →
      (match acc with | none => accV = 0 | some e => Value defs (symEnv input ρ n) e (.int accV)) →
      (∀ e, acc = some e → sexprBounded n [] e = true ∧ noSymBinders e = true) →
      (match rowTermsAux pos j cs acc with
       | none => accV + rowSideVal pos ρ j cs = 0
       | some e => Value defs (symEnv input ρ n) e (.int (accV + rowSideVal pos ρ j cs)) ∧
                   sexprBounded n [] e = true ∧ noSymBinders e = true) := by
  intro j cs
  induction cs generalizing j with
  | nil =>
    intro acc accV _ hacc hbd
    cases acc with
    | none => simp only [rowTermsAux, rowSideVal]; omega
    | some e =>
      simp only [rowTermsAux, rowSideVal, Int.add_zero]
      exact ⟨hacc, (hbd e rfl).1, (hbd e rfl).2⟩
  | cons c cs ih =>
    intro acc accV hlen hacc hbd
    simp only [List.length_cons] at hlen
    have hj : j < n := by omega
    unfold rowTermsAux
    dsimp only
    by_cases hk : (if pos then c else -c) > 0
    · simp only [hk, ↓reduceIte]
      let k : Int := if pos then c else -c
      have hk0 : k > 0 := hk
      let term : SExpr := if k == 1 then SExpr.name (symVarName j) else .bin "*" (.num k) (.name (symVarName j))
      have htermV : Value defs (symEnv input ρ n) term (.int (k * ρ j)) := by
        dsimp only [term]
        by_cases hk1 : (k == 1) = true
        · have hkeq : k = 1 := beq_iff_eq.mp hk1
          simp only [hk1, ↓reduceIte, hkeq, Int.one_mul]
          exact ⟨1, by simp [evalSpec, symEnv_lookup_var input ρ hj]⟩
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
          refine ⟨2, ?_⟩
          simp only [evalSpec, show 0 ≤ k by omega, ↓reduceIte, symEnv_lookup_var input ρ hj, binop]
          rfl
      have htermB : sexprBounded n [] term = true ∧ noSymBinders term = true := by
        dsimp only [term]
        by_cases hk1 : (k == 1) = true
        · simp [hk1, sexprBounded, parseSymVar_symVarName, hj, noSymBinders]
        · simp [hk1, sexprBounded, parseSymVar_symVarName, hj, show 0 ≤ k by omega, noSymBinders]
      have hacc' : match addSExprTerm acc term with
          | none => accV + k * ρ j = 0
          | some e => Value defs (symEnv input ρ n) e (.int (accV + k * ρ j)) := by
        cases acc with
        | none =>
          simp only [addSExprTerm]
          have h0 : accV = 0 := hacc; subst h0; simpa using htermV
        | some a =>
          simp only [addSExprTerm]
          obtain ⟨f1, hf1⟩ := hacc; obtain ⟨f2, hf2⟩ := htermV
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec,
            evalSpec_mono defs (Nat.le_max_left f1 f2) _ a _ hf1,
            evalSpec_mono defs (Nat.le_max_right f1 f2) _ term _ hf2, binop]
          rfl
      have hbd' : ∀ e, addSExprTerm acc term = some e → sexprBounded n [] e = true ∧ noSymBinders e = true :=
        addSExprTerm_bounded htermB.1 htermB.2 hbd
      have hrec := ih (j + 1) (addSExprTerm acc term) (accV + k * ρ j) (by omega) hacc' hbd'
      have hsum : accV + rowSideVal pos ρ j (c :: cs) = (accV + k * ρ j) + rowSideVal pos ρ (j + 1) cs := by
        simp only [rowSideVal, hk, ↓reduceIte]; exact (Int.add_assoc _ _ _).symm
      rw [hsum]; exact hrec
    · simp only [hk, ↓reduceIte]
      have hrec := ih (j + 1) acc accV (by omega) hacc hbd
      have hsum : accV + rowSideVal pos ρ j (c :: cs) = accV + rowSideVal pos ρ (j + 1) cs := by
        simp only [rowSideVal, hk, ↓reduceIte]; omega
      rw [hsum]; exact hrec

private theorem rowSideVal_diff (ρ : Nat → Int) :
    ∀ (j : Nat) (cs : List Int),
      rowSideVal true ρ j cs - rowSideVal false ρ j cs = dot cs (fun k => ρ (j + k))
  | _, [] => by simp [rowSideVal, dot]
  | j, c :: cs => by
    simp only [rowSideVal, dot, Nat.add_zero]
    have ih := rowSideVal_diff ρ (j + 1) cs
    have hshift : (fun k => ρ (j + (k + 1))) = (fun k => ρ (j + 1 + k)) := by
      funext k; congr 1; omega
    rw [hshift, ← ih]
    by_cases hc : c > 0
    · have hnc : ¬(-c > 0) := by omega
      simp only [↓reduceIte, Bool.false_eq_true, hc, hnc]; omega
    · by_cases hnc : -c > 0
      · simp only [↓reduceIte, Bool.false_eq_true, hc, hnc]
        have hmul : (-c) * ρ j = -(c * ρ j) := Int.neg_mul c (ρ j)
        omega
      · have h0 : c = 0 := by omega
        subst h0
        have hnz : ¬((0 : Int) > 0) := by omega
        simp only [↓reduceIte, Bool.false_eq_true, hnz, Int.neg_zero, Int.zero_mul]; omega

theorem rowToSExpr_bounded {n : Nat} {r : Row} (hb : rowBounded n r = true) :
    sexprBounded n [] (rowToSExpr r) = true ∧ noSymBinders (rowToSExpr r) = true := by
  have hlen : 0 + r.coeff.length ≤ n := by
    simp only [rowBounded, decide_eq_true_eq] at hb; omega
  have hside : ∀ pos, ∀ e, rowSideExpr pos r = some e → sexprBounded n [] e = true ∧ noSymBinders e = true := by
    intro pos e he
    have h1 := rowTermsAux_eval [] [] (fun _ => 0) n pos 0 r.coeff none 0 hlen rfl (fun _ h => by cases h)
    unfold rowSideExpr at he; dsimp only at he
    by_cases hk : (if pos then r.constant else -r.constant) > 0
    · simp only [hk, ↓reduceIte] at he
      exact addSExprTerm_bounded (by simp only [sexprBounded, decide_eq_true_eq]; omega) rfl
        (fun e' he' => by rw [he'] at h1; exact ⟨h1.2.1, h1.2.2⟩) e he
    · simp only [hk, ↓reduceIte] at he
      rw [he] at h1; exact ⟨h1.2.1, h1.2.2⟩
  unfold rowToSExpr
  have hpos : sexprBounded n [] ((rowSideExpr true r).getD (.num 0)) = true ∧
      noSymBinders ((rowSideExpr true r).getD (.num 0)) = true := by
    cases hp : rowSideExpr true r with
    | none => simp [sexprBounded, noSymBinders]
    | some e => exact hside true e hp
  cases hn : rowSideExpr false r with
  | none => exact hpos
  | some ne =>
    obtain ⟨hnb, hnn⟩ := hside false ne hn
    exact ⟨by simp [sexprBounded, hpos.1, hnb], by simp [noSymBinders, hpos.2, hnn]⟩

theorem evalSpec_rowToSExpr {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat} {r : Row}
    (hb : rowBounded n r = true) (hnn : 0 ≤ rowEval ρ r) :
    Value defs (symEnv input ρ n) (rowToSExpr r) (.int (rowEval ρ r)) := by
  have hlen : 0 + r.coeff.length ≤ n := by
    simp only [rowBounded, decide_eq_true_eq] at hb; omega
  have hside : ∀ pos,
      let sideV := rowSideVal pos ρ 0 r.coeff + (if (if pos then r.constant else -r.constant) > 0 then (if pos then r.constant else -r.constant) else 0)
      match rowSideExpr pos r with
      | none => sideV = 0
      | some e => Value defs (symEnv input ρ n) e (.int sideV) := by
    intro pos
    have h1 := rowTermsAux_eval defs input ρ n pos 0 r.coeff none 0 hlen rfl (fun _ h => by cases h)
    unfold rowSideExpr; dsimp only
    by_cases hk : (if pos then r.constant else -r.constant) > 0
    · simp only [hk, ↓reduceIte]
      let kc : Int := if pos then r.constant else -r.constant
      have hkcV : Value defs (symEnv input ρ n) (.num kc) (.int kc) :=
        ⟨1, by simp [evalSpec, show 0 ≤ kc by omega]⟩
      cases ht : rowTermsAux pos 0 r.coeff none with
      | none =>
        rw [ht] at h1; simp only [addSExprTerm, Int.zero_add] at h1 ⊢
        rw [h1, Int.zero_add]; exact hkcV
      | some te =>
        rw [ht] at h1; simp only [addSExprTerm, Int.zero_add] at h1 ⊢
        obtain ⟨f1, hf1⟩ := h1.1; obtain ⟨f2, hf2⟩ := hkcV
        refine ⟨max f1 f2 + 1, ?_⟩
        have hf1' := evalSpec_mono defs (Nat.le_max_left f1 f2) _ te _ hf1
        have hf2' := evalSpec_mono defs (Nat.le_max_right f1 f2) _ (.num kc) _ hf2
        dsimp only [kc] at hf2'
        simp only [evalSpec, hf1', hf2']; rfl
    · simp only [hk, ↓reduceIte, Int.add_zero]
      cases ht : rowTermsAux pos 0 r.coeff none with
      | none => rw [ht] at h1; simpa using h1
      | some te => rw [ht] at h1; simpa using h1.1
  have hpos := hside true
  have hneg := hside false
  simp only [↓reduceIte, Bool.false_eq_true] at hpos hneg
  let pv : Int := rowSideVal true ρ 0 r.coeff + (if r.constant > 0 then r.constant else 0)
  let nv : Int := rowSideVal false ρ 0 r.coeff + (if -r.constant > 0 then -r.constant else 0)
  have hdiff : pv - nv = rowEval ρ r := by
    unfold rowEval
    have hd := rowSideVal_diff ρ 0 r.coeff
    have hfn : (fun k => ρ (0 + k)) = ρ := by funext k; simp
    rw [hfn] at hd
    dsimp only [pv, nv]
    by_cases hc : r.constant > 0
    · have hnc : ¬(-r.constant > 0) := by omega
      simp only [hc, hnc, ↓reduceIte]; omega
    · by_cases hnc : -r.constant > 0
      · simp only [hc, hnc, ↓reduceIte]; omega
      · have h0 : r.constant = 0 := by omega
        simp only [h0]; omega
  have hposV : Value defs (symEnv input ρ n) ((rowSideExpr true r).getD (.num 0)) (.int pv) := by
    cases hp : rowSideExpr true r with
    | none => rw [hp] at hpos; simp only [Option.getD]; rw [show pv = 0 from hpos]; exact ⟨1, by simp [evalSpec]⟩
    | some pe => rw [hp] at hpos; simpa [Option.getD] using hpos
  unfold rowToSExpr
  cases hn : rowSideExpr false r with
  | none =>
    rw [hn] at hneg
    have hnv0 : nv = 0 := hneg
    have heq : pv = rowEval ρ r := by omega
    simp only [← heq]; exact hposV
  | some ne =>
    rw [hn] at hneg
    obtain ⟨f1, hf1⟩ := hposV; obtain ⟨f2, hf2⟩ := hneg
    refine ⟨max f1 f2 + 1, ?_⟩
    have hf1' := evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1
    have hf2' := evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ _ hf2
    simp only [evalSpec, hf1', hf2']
    have hle : nv ≤ pv := by omega
    dsimp only [nv] at hle hdiff
    simp only [binop, beq_self_eq_true, ↓reduceIte, hle, hdiff]
    simp [binop]

/-! ## Capture-Free Bidirectional Substitution Theorems -/

theorem evalSpec_det {defs : List Def} {env : List (String × Val)} {e : SExpr} {v1 v2 : Val}
    (h1 : Value defs env e v1) (h2 : Value defs env e v2) : v1 = v2 := by
  obtain ⟨f1, hf1⟩ := h1
  obtain ⟨f2, hf2⟩ := h2
  have ha := evalSpec_mono defs (Nat.le_max_left f1 f2) env e v1 hf1
  have hb := evalSpec_mono defs (Nat.le_max_right f1 f2) env e v2 hf2
  rw [ha] at hb; injection hb

private theorem value_env_sym_eq {defs : List Def} {n : Nat} {env1 env0 : List (String × Val)}
    {e : SExpr} {v : Val}
    (hb : sexprBounded n [] e = true)
    (hsym : ∀ x, isSymOrStdin x = true → env1.lookup x = env0.lookup x) :
    Value defs env1 e v ↔ Value defs env0 e v := by
  have hag : ∀ x, ([].contains x || x == "stdin" ||
      (match parseSymVar x with | some j => decide (j < n) | none => false)) = true →
      env1.lookup x = env0.lookup x := by
    intro x hx; apply hsym
    simp only [List.contains_nil, Bool.false_or, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · simp [isSymOrStdin, h1]
    · cases hp : parseSymVar x with
      | none => simp [hp] at h2
      | some j => simp [isSymOrStdin, hp]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, (evalSpec_env_agree defs f env1 env0 [] n e hb hag).symm.trans hf⟩
  · rintro ⟨f, hf⟩; exact ⟨f, (evalSpec_env_agree defs f env1 env0 [] n e hb hag).trans hf⟩

theorem lookup_mem_pair {α : Type} {sub : List (String × α)} {x : String} {v : α}
    (h : sub.lookup x = some v) : (x, v) ∈ sub := by
  induction sub with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    rcases p with ⟨k, val⟩
    simp only [List.lookup] at h
    by_cases hxk : (x == k) = true
    · simp only [hxk] at h; injection h with hv; subst hv
      have hk : x = k := beq_iff_eq.mp hxk; subst hk; exact List.mem_cons_self
    · simp only [hxk] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem evalList_cons_value {defs : List Def} {env : List (String × Val)}
    {a rest : SExpr} {va : Val} {vr : List Val}
    (ha : Value defs env a va) (hr : ∃ f, evalList (evalSpec defs f env) rest = some vr) :
    ∃ f, evalList (evalSpec defs f env) (.cons a rest) = some (va :: vr) := by
  obtain ⟨f1, hf1⟩ := ha; obtain ⟨f2, hf2⟩ := hr
  refine ⟨max f1 f2, ?_⟩
  simp only [evalList,
    evalSpec_mono defs (Nat.le_max_left f1 f2) env a va hf1,
    evalList_mono (fun e' v' => evalSpec_mono defs (Nat.le_max_right f1 f2) env e' v') rest vr hf2]

private theorem evalEach_of_values {defs : List Def} {env : List (String × Val)} {x : String} {body : SExpr} :
    ∀ (cnt : Nat) (lo : Int) (vs : List Val) (hlen : vs.length = cnt),
      (∀ (k : Nat) (hk : k < cnt), Value defs ((x, .int (lo + k)) :: env) body (vs[k]'(by omega))) →
      ∃ f, evalEach (fun i => evalSpec defs f ((x, .int i) :: env) body) cnt lo = some vs
  | 0, _, [], _, _ => ⟨0, rfl⟩
  | 0, _, _ :: _, hl, _ => by simp at hl
  | cnt + 1, lo, [], hl, _ => by simp at hl
  | cnt + 1, lo, v :: vs, hl, hall => by
    have hv0 := hall 0 (by omega)
    simp only [Int.ofNat_zero, Int.add_zero, List.getElem_cons_zero] at hv0
    have hrest := evalEach_of_values cnt (lo + 1) vs (by simpa using hl) (fun k hk => by
      have hk1 := hall (k + 1) (by omega)
      simp only [List.getElem_cons_succ, Int.natCast_add] at hk1
      rw [show lo + 1 + (k : Int) = lo + ((k : Int) + (1 : Nat)) by omega]; exact hk1)
    obtain ⟨f1, hf1⟩ := hv0; obtain ⟨f2, hf2⟩ := hrest
    refine ⟨max f1 f2, ?_⟩
    simp only [evalEach,
      evalSpec_mono defs (Nat.le_max_left f1 f2) _ body v hf1,
      evalEach_mono (fun i vi => evalSpec_mono defs (Nat.le_max_right f1 f2) _ body vi) cnt (lo + 1) vs hf2]

private theorem evalEach_extract {ev : Int → Option Val} :
    ∀ {cnt : Nat} {lo : Int} {vs : List Val},
      evalEach ev cnt lo = some vs →
      ∃ (hlen : vs.length = cnt), ∀ (k : Nat) (hk : k < cnt), ev (lo + k) = some (vs[k]'(by omega))
  | 0, _, vs, h => by simp [evalEach] at h; subst h; exact ⟨rfl, fun _ hk => by omega⟩
  | cnt + 1, lo, vs, h => by
    simp only [evalEach] at h
    cases h0 : ev lo with
    | none => simp [h0] at h
    | some v0 =>
      cases hr : evalEach ev cnt (lo + 1) with
      | none => simp [h0, hr] at h
      | some vr =>
        simp only [h0, hr, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hall⟩ := evalEach_extract hr
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => simpa using h0
        | succ k' =>
          simp only [List.getElem_cons_succ, Int.natCast_add]
          rw [show lo + ((k' : Int) + (1 : Nat)) = (lo + 1) + (k' : Int) by omega]
          exact hall k' (by omega)

private theorem firstWith_transfer {defs : List Def} {x : String} {e1 e2 : SExpr}
    {env1 env2 : List (String × Val)} {fuel : Nat}
    (htr : ∀ k v, evalSpec defs fuel ((x, .int k) :: env1) e1 = some v →
      Value defs ((x, .int k) :: env2) e2 v) :
    ∀ (ns : List Int) (v : Val),
      firstWith (fun k => evalSpec defs fuel ((x, .int k) :: env1) e1) ns = some v →
      ∃ f, firstWith (fun k => evalSpec defs f ((x, .int k) :: env2) e2) ns = some v
  | [], _, h => by simp [firstWith] at h
  | k :: ks, v, h => by
    simp only [firstWith] at h
    cases hk : evalSpec defs fuel ((x, .int k) :: env1) e1 with
    | none => simp [hk] at h
    | some vk =>
      cases vk with
      | bool bv =>
        cases bv with
        | true =>
          simp only [hk, Option.some.injEq] at h; subst h
          obtain ⟨f1, hf1⟩ := htr k (.bool true) hk; exact ⟨f1, by simp [firstWith, hf1]⟩
        | false =>
          simp only [hk] at h
          obtain ⟨f1, hf1⟩ := htr k (.bool false) hk
          obtain ⟨f2, hf2⟩ := firstWith_transfer htr ks v h
          refine ⟨max f1 f2, ?_⟩
          simp only [firstWith,
            evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
            firstWith_mono (fun i vi => evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ vi) ks v hf2]
      | _ => simp [hk] at h

private theorem subst_ext_envs {defs : List Def} {sub : List (String × SExpr)}
    {env0 env1 env2 : List (String × Val)} {bound : List String} (x : String) (vx : Val)
    (hnx : (!isSymOrStdin x) = true)
    (hsym : ∀ y, isSymOrStdin y = true → env1.lookup y = env0.lookup y)
    (hbd : ∀ y, bound.contains y = true → env1.lookup y = env2.lookup y)
    (hfr : ∀ y, bound.contains y = false →
      match sub.lookup y with
      | some ex => ∀ vy, Value defs env0 ex vy → env2.lookup y = some vy
      | none => env1.lookup y = env2.lookup y) :
    (∀ y, isSymOrStdin y = true → ((x, vx) :: env1).lookup y = env0.lookup y) ∧
    (∀ y, (x :: bound).contains y = true → ((x, vx) :: env1).lookup y = ((x, vx) :: env2).lookup y) ∧
    (∀ y, (x :: bound).contains y = false →
      match sub.lookup y with
      | some ex => ∀ vy, Value defs env0 ex vy → ((x, vx) :: env2).lookup y = some vy
      | none => ((x, vx) :: env1).lookup y = ((x, vx) :: env2).lookup y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hne : (y == x) = false := by
      cases h : (y == x)
      · rfl
      · have heq := beq_iff_eq.mp h; subst heq; rw [hy] at hnx; simp at hnx
    simp only [List.lookup, hne]; exact hsym y hy
  · intro y hy
    simp only [List.lookup]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · have hyxf : (y == x) = false := Bool.eq_false_iff.mpr hyx
      simp only [hyxf]; simp only [List.contains_cons, hyxf, Bool.false_or] at hy; exact hbd y hy
  · intro y hy
    simp only [List.contains_cons, Bool.or_eq_false_iff] at hy
    obtain ⟨hyx, hyb⟩ := hy
    have hfr' := hfr y hyb
    cases hs : sub.lookup y with
    | some ex => rw [hs] at hfr'; intro vy hvy; simp only [List.lookup, hyx]; exact hfr' vy hvy
    | none => rw [hs] at hfr'; simp only [List.lookup, hyx]; exact hfr'

theorem evalSpec_substSExpr_bwd (defs : List Def) (n : Nat) (sub : List (String × SExpr))
    (hsubB : ∀ p ∈ sub, sexprBounded n [] p.2 = true)
    (env0 : List (String × Val))
    (hsubV : ∀ x ex, sub.lookup x = some ex → ∃ vx, Value defs env0 ex vx) :
    ∀ (fuel : Nat) (bound : List String) (env1 env2 : List (String × Val)) (e : SExpr) (v : Val),
      noSymBinders e = true →
      (∀ x, isSymOrStdin x = true → env1.lookup x = env0.lookup x) →
      (∀ x, bound.contains x = true → env1.lookup x = env2.lookup x) →
      (∀ x, bound.contains x = false →
        match sub.lookup x with
        | some ex => ∀ vx, Value defs env0 ex vx → env2.lookup x = some vx
        | none => env1.lookup x = env2.lookup x) →
      evalSpec defs fuel env1 (substSExpr sub bound e) = some v →
      Value defs env2 e v := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [evalSpec] at h
  | succ fuel ih =>
    have ihList : ∀ bound env1 env2 args vs,
        noSymBinders args = true →
        (∀ x, isSymOrStdin x = true → env1.lookup x = env0.lookup x) →
        (∀ x, bound.contains x = true → env1.lookup x = env2.lookup x) →
        (∀ x, bound.contains x = false →
          match sub.lookup x with
          | some ex => ∀ vx, Value defs env0 ex vx → env2.lookup x = some vx
          | none => env1.lookup x = env2.lookup x) →
        evalList (evalSpec defs fuel env1) (substSExpr sub bound args) = some vs →
        ∃ f, evalList (evalSpec defs f env2) args = some vs := by
      intro bound env1 env2 args
      induction args with
      | nil => intro vs _ _ _ _ h; simp [substSExpr, evalList] at h; subst h; exact ⟨0, rfl⟩
      | cons a rest _ ihr =>
        intro vs hnb hsym hbd hfr h
        simp only [noSymBinders, Bool.and_eq_true] at hnb
        simp only [substSExpr, evalList] at h
        cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
        | none => simp [h1] at h
        | some va =>
          cases h2 : evalList (evalSpec defs fuel env1) (substSExpr sub bound rest) with
          | none => simp [h1, h2] at h
          | some vr =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            exact evalList_cons_value (ih bound env1 env2 a va hnb.1 hsym hbd hfr h1)
              (ihr vr hnb.2 hsym hbd hfr h2)
      | name x =>
        intro _ _ _ _ _ h
        simp only [substSExpr] at h
        cases hbx : bound.contains x with
        | true => simp only [hbx, ↓reduceIte, evalList] at h; cases h
        | false =>
          simp only [hbx, Bool.false_eq_true, ↓reduceIte] at h
          cases hs : sub.lookup x with
          | none => simp only [hs, Option.getD, evalList] at h; cases h
          | some ex =>
            simp only [hs, Option.getD] at h
            obtain ⟨vx, ⟨ff, hff⟩⟩ := hsubV x ex hs
            cases ex with
            | nil => cases ff <;> simp [evalSpec] at hff
            | cons _ _ => cases ff <;> simp [evalSpec] at hff
            | num _ | name _ | bin _ _ _ | ifx _ _ _ | index _ _ | call _ _ | list _ | letx _ _ _
            | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
              simp [evalList] at h
      | num _ | bin _ _ _ | ifx _ _ _ | index _ _ | call _ _ | list _ | letx _ _ _
      | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
        intro _ _ _ _ _ h; simp [substSExpr, evalList] at h
    intro bound env1 env2 e v hnb hsym hbd hfr h
    cases e with
    | num k => exact ⟨1, by simpa [substSExpr, evalSpec] using h⟩
    | nil | cons _ _ => simp [substSExpr, evalSpec] at h
    | name x =>
      cases hbx : bound.contains x with
      | true =>
        simp only [substSExpr, hbx, ↓reduceIte] at h
        exact ⟨1, by simp only [evalSpec] at h ⊢; rw [← hbd x hbx]; exact h⟩
      | false =>
        simp only [substSExpr, hbx, Bool.false_eq_true, ↓reduceIte] at h
        have hf := hfr x hbx
        cases hs : sub.lookup x with
        | none =>
          rw [hs] at hf h; simp only [Option.getD] at h
          exact ⟨1, by simp only [evalSpec] at h ⊢; rw [← hf]; exact h⟩
        | some ex =>
          rw [hs] at hf h; simp only [Option.getD] at h
          have hexB := hsubB (x, ex) (lookup_mem_pair hs)
          obtain ⟨vx0, hvx0⟩ := hsubV x ex hs
          have hv1' : Value defs env0 ex v := (value_env_sym_eq hexB hsym).mp ⟨fuel + 1, h⟩
          have heq : v = vx0 := evalSpec_det hv1' hvx0
          subst heq
          exact ⟨1, by simp [evalSpec, hf v hvx0]⟩
    | bin op a b =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb
      simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        cases h2 : evalSpec defs fuel env1 (substSExpr sub bound b) with
        | none => simp [h1, h2] at h
        | some vb =>
          simp only [h1, h2] at h
          obtain ⟨f1, hf1⟩ := ih bound env1 env2 a va hnb.1 hsym hbd hfr h1
          obtain ⟨f2, hf2⟩ := ih bound env1 env2 b vb hnb.2 hsym hbd hfr h2
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
            evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ _ hf2]; exact h
    | ifx c a b =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb
      simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound c) with
      | none => simp [h1] at h
      | some vc =>
        cases vc with
        | bool bv =>
          obtain ⟨f1, hf1⟩ := ih bound env1 env2 c (.bool bv) hnb.1.1 hsym hbd hfr h1
          cases bv with
          | true =>
            simp only [h1] at h
            obtain ⟨f2, hf2⟩ := ih bound env1 env2 a v hnb.1.2 hsym hbd hfr h
            refine ⟨max f1 f2 + 1, ?_⟩
            simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
              evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ _ hf2]
          | false =>
            simp only [h1] at h
            obtain ⟨f2, hf2⟩ := ih bound env1 env2 b v hnb.2 hsym hbd hfr h
            refine ⟨max f1 f2 + 1, ?_⟩
            simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
              evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ _ hf2]
        | _ => simp [h1] at h
    | index a i =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb
      simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        cases h2 : evalSpec defs fuel env1 (substSExpr sub bound i) with
        | none => simp [h1, h2] at h
        | some vi =>
          simp only [h1, h2] at h
          obtain ⟨f1, hf1⟩ := ih bound env1 env2 a va hnb.1 hsym hbd hfr h1
          obtain ⟨f2, hf2⟩ := ih bound env1 env2 i vi hnb.2 hsym hbd hfr h2
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
            evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ _ hf2]; exact h
    | call fn args =>
      simp only [noSymBinders] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalList (evalSpec defs fuel env1) (substSExpr sub bound args) with
      | none => simp [h1] at h
      | some vs =>
        simp only [h1] at h
        obtain ⟨f1, hf1⟩ := ihList bound env1 env2 args vs hnb hsym hbd hfr h1
        refine ⟨max f1 fuel + 1, ?_⟩
        simp only [evalSpec,
          evalList_mono (fun e' v' => evalSpec_mono defs (Nat.le_max_left f1 fuel) _ e' v') _ vs hf1]
        by_cases hlen : fn == "len"
        · simp only [hlen, ↓reduceIte] at h ⊢; exact h
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hown : own.contains fn
          · simp only [hown, ↓reduceIte] at h ⊢; exact h
          · simp only [hown, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hfd : findDef defs fn with
            | none => simp [hfd] at h
            | some d =>
              simp only [hfd] at h ⊢; split at h
              · rename_i hpl; simp only [hpl, ↓reduceIte]; exact evalSpec_mono defs (Nat.le_max_right f1 fuel) _ d.body v h
              · cases h
    | list items =>
      simp only [noSymBinders] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalList (evalSpec defs fuel env1) (substSExpr sub bound items) with
      | none => simp [h1] at h
      | some vs =>
        simp only [h1] at h; obtain ⟨f1, hf1⟩ := ihList bound env1 env2 items vs hnb hsym hbd hfr h1
        exact ⟨f1 + 1, by simp only [evalSpec, hf1]; exact h⟩
    | letx x a b =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        simp only [h1] at h
        obtain ⟨f1, hf1⟩ := ih bound env1 env2 a va hnb.1.2 hsym hbd hfr h1
        obtain ⟨hs', hb', hf'⟩ := subst_ext_envs (defs := defs) x va hnb.1.1 hsym hbd hfr
        obtain ⟨f2, hf2⟩ := ih (x :: bound) _ _ b v hnb.2 hs' hb' hf' h
        refine ⟨max f1 f2 + 1, ?_⟩
        simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
          evalSpec_mono defs (Nat.le_max_right f1 f2) _ _ _ hf2]
    | each body x a b =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        cases h2 : evalSpec defs fuel env1 (substSExpr sub bound b) with
        | none => simp [h1, h2] at h
        | some vb =>
          simp only [h1, h2] at h
          cases va with
          | int lo =>
            cases vb with
            | int hi =>
              cases he : evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env1) (substSExpr sub (x :: bound) body)) (hi - lo).toNat lo with
              | none => simp [he] at h
              | some vs =>
                simp only [he, Option.map_some, Option.some.injEq] at h; subst h
                obtain ⟨hlen, hall⟩ := evalEach_extract he
                obtain ⟨f1, hf1⟩ := ih bound env1 env2 a (.int lo) hnb.1.2 hsym hbd hfr h1
                obtain ⟨f2, hf2⟩ := ih bound env1 env2 b (.int hi) hnb.2 hsym hbd hfr h2
                obtain ⟨f3, hf3⟩ := evalEach_of_values (hi - lo).toNat lo vs hlen (fun k hk => by
                  obtain ⟨hs', hb', hf'⟩ := subst_ext_envs (defs := defs) x (.int (lo + k)) hnb.1.1.1 hsym hbd hfr
                  exact ih (x :: bound) _ _ body _ hnb.1.1.2 hs' hb' hf' (hall k hk))
                refine ⟨max (max f1 f2) f3 + 1, ?_⟩
                simp only [evalSpec,
                  evalSpec_mono defs (Nat.le_trans (Nat.le_max_left f1 f2) (Nat.le_max_left _ f3)) _ _ _ hf1,
                  evalSpec_mono defs (Nat.le_trans (Nat.le_max_right f1 f2) (Nat.le_max_left _ f3)) _ _ _ hf2,
                  evalEach_mono (fun i vi => evalSpec_mono defs (Nat.le_max_right _ f3) _ _ vi) _ _ vs hf3, Option.map_some]
            | _ => simp at h
          | _ => simp at h
    | slice a lo hi =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        cases h2 : evalSpec defs fuel env1 (substSExpr sub bound lo) with
        | none => simp [h1, h2] at h
        | some vlo =>
          cases h3 : evalSpec defs fuel env1 (substSExpr sub bound hi) with
          | none => simp [h1, h2, h3] at h
          | some vhi =>
            simp only [h1, h2, h3] at h
            obtain ⟨f1, hf1⟩ := ih bound env1 env2 a va hnb.1.1 hsym hbd hfr h1
            obtain ⟨f2, hf2⟩ := ih bound env1 env2 lo vlo hnb.1.2 hsym hbd hfr h2
            obtain ⟨f3, hf3⟩ := ih bound env1 env2 hi vhi hnb.2 hsym hbd hfr h3
            refine ⟨max (max f1 f2) f3 + 1, ?_⟩
            simp only [evalSpec,
              evalSpec_mono defs (Nat.le_trans (Nat.le_max_left f1 f2) (Nat.le_max_left _ f3)) _ _ _ hf1,
              evalSpec_mono defs (Nat.le_trans (Nat.le_max_right f1 f2) (Nat.le_max_left _ f3)) _ _ _ hf2,
              evalSpec_mono defs (Nat.le_max_right _ f3) _ _ _ hf3]; exact h
    | withx a puts =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        cases h2 : evalList (evalSpec defs fuel env1) (substSExpr sub bound puts) with
        | none => simp [h1, h2] at h
        | some ps =>
          simp only [h1, h2] at h
          obtain ⟨f1, hf1⟩ := ih bound env1 env2 a va hnb.1 hsym hbd hfr h1
          obtain ⟨f2, hf2⟩ := ihList bound env1 env2 puts ps hnb.2 hsym hbd hfr h2
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ _ _ hf1,
            evalList_mono (fun e' v' => evalSpec_mono defs (Nat.le_max_right f1 f2) _ e' v') _ ps hf2]; exact h
    | record _ items =>
      simp only [noSymBinders] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalList (evalSpec defs fuel env1) (substSExpr sub bound items) with
      | none => simp [h1] at h
      | some vs =>
        simp only [h1] at h; obtain ⟨f1, hf1⟩ := ihList bound env1 env2 items vs hnb hsym hbd hfr h1
        exact ⟨f1 + 1, by simp only [evalSpec, hf1]; exact h⟩
    | field a _ =>
      simp only [noSymBinders] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        simp only [h1] at h; obtain ⟨f1, hf1⟩ := ih bound env1 env2 a va hnb hsym hbd hfr h1
        exact ⟨f1 + 1, by simp only [evalSpec, hf1]; exact h⟩
    | theNumber _ x a b cond =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb; simp only [substSExpr, evalSpec] at h
      cases h1 : evalSpec defs fuel env1 (substSExpr sub bound a) with
      | none => simp [h1] at h
      | some va =>
        cases h2 : evalSpec defs fuel env1 (substSExpr sub bound b) with
        | none => simp [h1, h2] at h
        | some vb =>
          simp only [h1, h2] at h
          cases va with
          | int lo =>
            cases vb with
            | int hi =>
              obtain ⟨f1, hf1⟩ := ih bound env1 env2 a (.int lo) hnb.1.1.2 hsym hbd hfr h1
              obtain ⟨f2, hf2⟩ := ih bound env1 env2 b (.int hi) hnb.1.2 hsym hbd hfr h2
              obtain ⟨f3, hf3⟩ := firstWith_transfer (fun k vk hkv => by
                obtain ⟨hs', hb', hf'⟩ := subst_ext_envs (defs := defs) x (.int k) hnb.1.1.1 hsym hbd hfr
                exact ih (x :: bound) _ _ cond vk hnb.2 hs' hb' hf' hkv) _ v h
              refine ⟨max (max f1 f2) f3 + 1, ?_⟩
              simp only [evalSpec,
                evalSpec_mono defs (Nat.le_trans (Nat.le_max_left f1 f2) (Nat.le_max_left _ f3)) _ _ _ hf1,
                evalSpec_mono defs (Nat.le_trans (Nat.le_max_right f1 f2) (Nat.le_max_left _ f3)) _ _ _ hf2,
                firstWith_mono (fun i vi => evalSpec_mono defs (Nat.le_max_right _ f3) _ _ vi) _ v hf3]
            | _ => simp at h
          | _ => simp at h
    | thePower _ x cond =>
      simp only [noSymBinders, Bool.and_eq_true] at hnb; simp only [substSExpr, evalSpec] at h
      obtain ⟨f1, hf1⟩ := firstWith_transfer (fun k vk hkv => by
        obtain ⟨hs', hb', hf'⟩ := subst_ext_envs (defs := defs) x (.int k) hnb.1 hsym hbd hfr
        exact ih (x :: bound) _ _ cond vk hnb.2 hs' hb' hf' hkv) _ v h
      exact ⟨f1 + 1, by simpa [evalSpec] using hf1⟩



/-! ## `EV` Helper Lemmas & Arithmetic Row Soundness -/

private theorem evBind_ok' {α β : Type} {m : EV α} {f : α → EV β} {arr : Array EItem} {idx idx' : Nat} {b : β}
    (h : (m >>= f) arr idx = .ok (b, idx')) : ∃ a idx1, m arr idx = .ok (a, idx1) ∧ f a arr idx1 = .ok (b, idx') := by
  change evBind m f arr idx = .ok (b, idx') at h
  unfold evBind at h
  cases hm : m arr idx with
  | error e => simp [hm] at h
  | ok p => rcases p with ⟨a, idx1⟩; simp [hm] at h; exact ⟨a, idx1, rfl, h⟩

private theorem evPure_ok' {α : Type} {a b : α} {arr : Array EItem} {idx idx' : Nat}
    (h : (pure a : EV α) arr idx = .ok (b, idx')) : a = b ∧ idx = idx' := by
  change evPure a arr idx = .ok (b, idx') at h
  unfold evPure at h; injection h with hp; exact Prod.mk.inj hp

private theorem evErr_ok' {α : Type} {msg : String} {arr : Array EItem} {idx idx' : Nat} {a : α}
    (h : (evErr msg : EV α) arr idx = .ok (a, idx')) : False := by
  unfold evErr at h; cases h

private theorem rowEval_const' (ρ : Nat → Int) (k : Int) : rowEval ρ (rowConst k) = k := by
  simp [rowEval, rowConst, dot]

private theorem rowEval_var' (ρ : Nat → Int) (j : Nat) : rowEval ρ (rowVar j) = ρ j := by
  unfold rowEval rowVar
  suffices ∀ (m : Nat) (v : Nat → Int), dot (List.replicate m 0 ++ [1]) v = v m by
    simpa using this j ρ
  intro m
  induction m with
  | zero => intro v; simp [dot]
  | succ m ih => intro v; simp only [List.replicate_succ, List.cons_append, dot, Int.zero_mul, Int.zero_add]; exact ih (fun n => v (n + 1))

private theorem rowEval_add' (ρ : Nat → Int) (a b : Row) : rowEval ρ (rowAdd a b) = rowEval ρ a + rowEval ρ b := by
  unfold rowEval rowAdd combine
  simp only [beq_self_eq_true, ↓reduceIte, dot_sum, dot_scale, Int.one_mul]; omega

private theorem rowEval_sub' (ρ : Nat → Int) (a b : Row) : rowEval ρ (rowSub a b) = rowEval ρ a - rowEval ρ b := by
  unfold rowEval rowSub combine
  simp only [beq_self_eq_true, ↓reduceIte, show ((-1 : Int) == 1) = false by decide, Bool.false_eq_true,
    dot_sum, dot_scale, Int.one_mul, Int.neg_mul]; omega

private theorem rowEval_scale' (ρ : Nat → Int) (k : Int) (a : Row) : rowEval ρ (rowScale k a) = k * rowEval ρ a := by
  unfold rowEval rowScale
  rw [dot_scale, Int.mul_add]

private theorem entail_ok' {facts : List Row} {g : Row} {ρ : Nat → Int} {arr : Array EItem} {idx idx' : Nat}
    (h : entail facts g arr idx = .ok ((), idx')) (hf : ∀ f ∈ facts, f.holds ρ) : 0 ≤ rowEval ρ g := by
  unfold entail at h
  cases hc : (allZero g.coeff && decide (0 ≤ g.constant)) with
  | true =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hz := dot_allZero g.coeff ρ hc.1
    unfold rowEval; omega
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : facts.any (fun f => rowSame f g) with
    | true =>
      have hmem : ∃ f ∈ facts, rowSame f g = true := by
        clear hf h
        induction facts with
        | nil => simp at hm
        | cons x xs ih =>
          simp only [List.any_cons, Bool.or_eq_true] at hm
          rcases hm with hx | h2
          · exact ⟨x, List.mem_cons_self, hx⟩
          · obtain ⟨f, hfm, hfs⟩ := ih h2
            exact ⟨f, List.mem_cons_of_mem _ hfm, hfs⟩
      obtain ⟨f, hfm, hfs⟩ := hmem
      have hsame : rowEval ρ f = rowEval ρ g := by
        unfold rowSame at hfs
        simp only [Bool.and_eq_true, beq_iff_eq] at hfs
        have hd0 : rowEval ρ (rowSub f g) = 0 := by
          unfold rowEval; rw [dot_allZero _ ρ hfs.1, hfs.2]; rfl
        rw [rowEval_sub'] at hd0; omega
      have hf0 := hf f hfm; change 0 ≤ rowEval ρ f at hf0; omega
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨it, idx1, hpop, hrem⟩ := evBind_ok' h
      cases it with
      | refute starts steps =>
        cases href : refutes (rowNegStrict g :: facts) starts steps with
        | true =>
          apply Classical.byContradiction
          intro hlt
          have hneg : (rowNegStrict g).holds ρ := by
            unfold Row.holds rowNegStrict; dsimp only
            rw [dot_scale (-1) g.coeff ρ]; unfold rowEval at hlt; omega
          exact refutes_sound (rowNegStrict g :: facts) starts steps href ρ (fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hm'
            · exact hneg
            · exact hf r hm')
        | false => simp only [href, Bool.false_eq_true, ↓reduceIte] at hrem; exact (evErr_ok' hrem).elim
      | live | dead _ _ | split _ | fold _ _ _ _ _ _ => exact (evErr_ok' hrem).elim

private theorem entailEq_ok' {facts : List Row} {a b : Row} {ρ : Nat → Int} {arr : Array EItem} {idx idx' : Nat}
    (h : entailEq facts a b arr idx = .ok ((), idx')) (hf : ∀ f ∈ facts, f.holds ρ) :
    rowEval ρ a = rowEval ρ b := by
  unfold entailEq at h
  obtain ⟨_, _, h1, h2⟩ := evBind_ok' h
  have ha := entail_ok' h1 hf; have hb := entail_ok' h2 hf
  rw [rowEval_sub'] at ha hb; omega

/-! ## `checkLinSExpr`, `specExprEq`, `checkSpecCond`, `isIdentityByteDef`, `applyFold` Soundness -/

theorem checkLinSExpr_sound {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {facts : List Row} {arr : Array EItem} {idx idx' : Nat}
    (hv1 : ρ 1 = (input.length : Int)) (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {e : SExpr} {r : Row},
      sexprBounded n [] e = true →
      checkLinSExpr facts e arr idx = .ok (r, idx') →
      Value defs (symEnv input ρ n) e (.int (rowEval ρ r)) ∧ 0 ≤ rowEval ρ r := by
  intro e
  induction e generalizing idx idx' with
  | num k =>
    intro r _ h
    unfold checkLinSExpr at h
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte] at h; obtain ⟨rfl, _⟩ := evPure_ok' h
      rw [rowEval_const']; exact ⟨⟨1, by simp [evalSpec, hk]⟩, hk⟩
    · simp only [hk, ↓reduceIte] at h; exact (evErr_ok' h).elim
  | name x =>
    intro r hb h
    unfold checkLinSExpr at h
    cases hp : parseSymVar x with
    | none => simp [hp] at h; exact (evErr_ok' h).elim
    | some j =>
      simp only [hp] at h
      obtain ⟨_, _, h1, h2⟩ := evBind_ok' h
      obtain ⟨rfl, _⟩ := evPure_ok' h2
      have hnn := entail_ok' h1 hf
      rw [rowEval_var'] at hnn ⊢
      have hx := parseSymVar_eq hp
      have hj : j < n := by
        simp only [sexprBounded, List.contains_nil, Bool.false_or, Bool.or_eq_true, hp, decide_eq_true_eq] at hb
        rcases hb with hs | hj'
        · have heq := beq_iff_eq.mp hs; rw [heq, parseSymVar_stdin] at hp; cases hp
        · exact hj'
      rw [hx]
      exact ⟨⟨1, by simp [evalSpec, symEnv_lookup_var input ρ hj]⟩, hnn⟩
  | call f args =>
    intro r _ h
    by_cases hlen : f = "len" ∧ args = .cons (.name "stdin") .nil
    · rcases hlen with ⟨rfl, rfl⟩
      unfold checkLinSExpr at h
      obtain ⟨rfl, _⟩ := evPure_ok' h
      rw [rowEval_var', hv1]
      refine ⟨⟨2, ?_⟩, by omega⟩
      simp [evalSpec, evalList, symEnv_lookup_stdin, Val.bytes]
    · have herr : checkLinSExpr facts (.call f args) = evErr "exec-verify: non-linear integer expression in spec fold" := by
        by_cases hf' : f = "len"
        · subst hf'
          cases args with
          | cons a rest =>
            cases a with
            | name s =>
              by_cases hs' : s = "stdin"
              · subst hs'
                cases rest with
                | nil => exact (hlen ⟨rfl, rfl⟩).elim
                | _ => rfl
              · unfold checkLinSExpr; simp [hs']
            | _ => rfl
          | _ => rfl
        · unfold checkLinSExpr; simp [hf']
      rw [herr] at h; exact (evErr_ok' h).elim
  | bin op a b iha ihb =>
    intro r hb h
    simp only [sexprBounded, Bool.and_eq_true] at hb
    by_cases hop1 : op = "+"
    · subst hop1; unfold checkLinSExpr at h
      obtain ⟨ra, idx1, ha, h⟩ := evBind_ok' h
      obtain ⟨rb, idx2, hb', h⟩ := evBind_ok' h
      obtain ⟨rfl, _⟩ := evPure_ok' h
      obtain ⟨⟨f1, hf1⟩, hnn1⟩ := iha hb.1 ha
      obtain ⟨⟨f2, hf2⟩, hnn2⟩ := ihb hb.2 hb'
      rw [rowEval_add']
      refine ⟨⟨max f1 f2 + 1, ?_⟩, by omega⟩
      simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ a _ hf1,
        evalSpec_mono defs (Nat.le_max_right f1 f2) _ b _ hf2, binop]; rfl
    · by_cases hop2 : op = "-"
      · subst hop2; unfold checkLinSExpr at h
        obtain ⟨ra, idx1, ha, h⟩ := evBind_ok' h
        obtain ⟨rb, idx2, hb', h⟩ := evBind_ok' h
        obtain ⟨_, _, hnn, h⟩ := evBind_ok' h
        obtain ⟨rfl, _⟩ := evPure_ok' h
        obtain ⟨⟨f1, hf1⟩, _⟩ := iha hb.1 ha
        obtain ⟨⟨f2, hf2⟩, _⟩ := ihb hb.2 hb'
        have hd := entail_ok' hnn hf
        rw [rowEval_sub'] at hd ⊢
        refine ⟨⟨max f1 f2 + 1, ?_⟩, hd⟩
        simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ a _ hf1,
          evalSpec_mono defs (Nat.le_max_right f1 f2) _ b _ hf2, binop]
        have hle : rowEval ρ rb ≤ rowEval ρ ra := by omega
        simp [hle]
      · by_cases hop3 : op = "*"
        · subst hop3; unfold checkLinSExpr at h
          cases a with
          | num k =>
            by_cases hk : 0 ≤ k
            · simp only [hk, ↓reduceIte] at h
              obtain ⟨rb, _, hb', h⟩ := evBind_ok' h
              obtain ⟨rfl, _⟩ := evPure_ok' h
              obtain ⟨⟨f2, hf2⟩, hnn2⟩ := ihb hb.2 hb'
              rw [rowEval_scale']
              refine ⟨⟨max f2 1 + 1, ?_⟩, Int.mul_nonneg hk hnn2⟩
              have hnum : evalSpec defs (max f2 1) (symEnv input ρ n) (.num k) = some (.int k) :=
                evalSpec_mono defs (Nat.le_max_right f2 1) _ (.num k) (.int k) (by simp [evalSpec, hk])
              simp only [evalSpec, hnum, evalSpec_mono defs (Nat.le_max_left f2 1) _ b _ hf2, binop]; rfl
            · simp only [hk, ↓reduceIte] at h; exact (evErr_ok' h).elim
          | _ =>
            cases b with
            | num k =>
              by_cases hk : 0 ≤ k
              · simp only [hk, ↓reduceIte] at h
                obtain ⟨ra, _, ha, h⟩ := evBind_ok' h
                obtain ⟨rfl, _⟩ := evPure_ok' h
                obtain ⟨⟨f1, hf1⟩, hnn1⟩ := iha hb.1 ha
                rw [rowEval_scale', Int.mul_comm]
                refine ⟨⟨max f1 1 + 1, ?_⟩, Int.mul_nonneg hnn1 hk⟩
                have hnum : evalSpec defs (max f1 1) (symEnv input ρ n) (.num k) = some (.int k) :=
                  evalSpec_mono defs (Nat.le_max_right f1 1) _ (.num k) (.int k) (by simp [evalSpec, hk])
                have hfa' := evalSpec_mono defs (Nat.le_max_left f1 1) _ _ _ hf1
                simp only [evalSpec, hfa', hnum]; rfl
              · simp only [hk, ↓reduceIte] at h; exact (evErr_ok' h).elim
            | _ => exact (evErr_ok' h).elim
        · have herr : checkLinSExpr facts (.bin op a b) = evErr "exec-verify: non-linear integer expression in spec fold" := by
            unfold checkLinSExpr; simp [hop1, hop2, hop3]
          rw [herr] at h; exact (evErr_ok' h).elim
  | ifx _ _ _ | index _ _ | list _ | nil | cons _ _ | letx _ _ _ | each _ _ _ _
  | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
    intro _ _ h; unfold checkLinSExpr at h; exact (evErr_ok' h).elim

mutual
theorem specExprEq_sound {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {facts : List Row} {arr : Array EItem} {idx idx' : Nat}
    (hv1 : ρ 1 = (input.length : Int)) (hf : ∀ f ∈ facts, f.holds ρ)
    (e1 e2 : SExpr) (hb1 : sexprBounded n [] e1 = true) (hb2 : sexprBounded n [] e2 = true)
    (h : specExprEq facts e1 e2 arr idx = .ok ((), idx')) :
    ∀ v, Value defs (symEnv input ρ n) e2 v → Value defs (symEnv input ρ n) e1 v := by
  unfold specExprEq at h
  by_cases heq : (e1 == e2) = true
  · have h12 : e1 = e2 := beq_iff_eq.mp heq; subst h12; intro v hv; exact hv
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hlin : (isLinSExpr e1 && isLinSExpr e2) = true
    · simp only [hlin, ↓reduceIte] at h
      obtain ⟨r1, _, h1, h⟩ := evBind_ok' h
      obtain ⟨r2, _, h2, h⟩ := evBind_ok' h
      have he := entailEq_ok' h hf
      obtain ⟨hv1', _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb1 h1
      obtain ⟨hv2', _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb2 h2
      intro v hv
      have hvv := evalSpec_det hv hv2'; subst hvv; rw [← he]; exact hv1'
    · simp only [hlin, Bool.false_eq_true, ↓reduceIte] at h
      cases e1 with
      | call f1 a1 =>
        cases e2 with
        | call f2 a2 =>
          by_cases hf12 : (f1 == f2) = true
          · have hfeq : f1 = f2 := beq_iff_eq.mp hf12; subst hfeq
            simp only [beq_self_eq_true, ↓reduceIte] at h
            have hlist := specExprListEq_sound (defs := defs) hv1 hf a1 a2 hb1 hb2 h
            intro v ⟨fuel, hfv⟩
            cases fuel with
            | zero => simp [evalSpec] at hfv
            | succ fuel =>
              simp only [evalSpec] at hfv
              cases hl : evalList (evalSpec defs fuel (symEnv input ρ n)) a2 with
              | none => simp [hl] at hfv
              | some vs =>
                simp only [hl] at hfv
                obtain ⟨f', hf'⟩ := hlist vs ⟨fuel, hl⟩
                refine ⟨max f' fuel + 1, ?_⟩
                simp only [evalSpec, evalList_mono (fun e' v' => evalSpec_mono defs (Nat.le_max_left f' fuel) _ e' v') a1 vs hf']
                by_cases hlen : f1 == "len"
                · simp only [hlen, ↓reduceIte] at hfv ⊢; exact hfv
                · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hfv ⊢
                  by_cases hown : own.contains f1
                  · simp only [hown, ↓reduceIte] at hfv ⊢; exact hfv
                  · simp only [hown, Bool.false_eq_true, ↓reduceIte] at hfv ⊢
                    cases hfd : findDef defs f1 with
                    | none => simp [hfd] at hfv
                    | some d =>
                      simp only [hfd] at hfv ⊢; split at hfv
                      · rename_i hpl; simp only [hpl, ↓reduceIte]; exact evalSpec_mono defs (Nat.le_max_right f' fuel) _ d.body v hfv
                      · cases hfv
          · simp only [hf12, Bool.false_eq_true, ↓reduceIte] at h; exact (evErr_ok' h).elim
        | _ => exact (evErr_ok' h).elim
      | slice a1 l1 h1' =>
        cases e2 with
        | slice a2 l2 h2' =>
          simp only [sexprBounded, Bool.and_eq_true] at hb1 hb2
          obtain ⟨_, _, ha, h⟩ := evBind_ok' h
          obtain ⟨_, _, hl, hh⟩ := evBind_ok' h
          have iha := specExprEq_sound (defs := defs) hv1 hf a1 a2 hb1.1.1 hb2.1.1 ha
          have ihl := specExprEq_sound (defs := defs) hv1 hf l1 l2 hb1.1.2 hb2.1.2 hl
          have ihh := specExprEq_sound (defs := defs) hv1 hf h1' h2' hb1.2 hb2.2 hh
          intro v ⟨fuel, hfv⟩
          cases fuel with
          | zero => simp [evalSpec] at hfv
          | succ fuel =>
            simp only [evalSpec] at hfv
            cases hca : evalSpec defs fuel (symEnv input ρ n) a2 with
            | none => simp [hca] at hfv
            | some va =>
              cases hcl : evalSpec defs fuel (symEnv input ρ n) l2 with
              | none => simp [hca, hcl] at hfv
              | some vl =>
                cases hch : evalSpec defs fuel (symEnv input ρ n) h2' with
                | none => simp [hca, hcl, hch] at hfv
                | some vh =>
                  simp only [hca, hcl, hch] at hfv
                  obtain ⟨fa, hfa⟩ := iha va ⟨fuel, hca⟩
                  obtain ⟨fl, hfl⟩ := ihl vl ⟨fuel, hcl⟩
                  obtain ⟨fh, hfh⟩ := ihh vh ⟨fuel, hch⟩
                  refine ⟨max (max fa fl) fh + 1, ?_⟩
                  simp only [evalSpec,
                    evalSpec_mono defs (Nat.le_trans (Nat.le_max_left fa fl) (Nat.le_max_left _ fh)) _ a1 va hfa,
                    evalSpec_mono defs (Nat.le_trans (Nat.le_max_right fa fl) (Nat.le_max_left _ fh)) _ l1 vl hfl,
                    evalSpec_mono defs (Nat.le_max_right _ fh) _ h1' vh hfh]; exact hfv
        | _ => exact (evErr_ok' h).elim
      | list i1 =>
        cases e2 with
        | list i2 =>
          have hlist := specExprListEq_sound (defs := defs) hv1 hf i1 i2 hb1 hb2 h
          intro v ⟨fuel, hfv⟩
          cases fuel with
          | zero => simp [evalSpec] at hfv
          | succ fuel =>
            simp only [evalSpec] at hfv
            cases hl : evalList (evalSpec defs fuel (symEnv input ρ n)) i2 with
            | none => simp [hl] at hfv
            | some vs =>
              simp only [hl] at hfv; obtain ⟨f', hf'⟩ := hlist vs ⟨fuel, hl⟩
              exact ⟨f' + 1, by simp only [evalSpec, hf']; exact hfv⟩
        | _ => exact (evErr_ok' h).elim
      | index a1 i1 =>
        cases e2 with
        | index a2 i2 =>
          simp only [sexprBounded, Bool.and_eq_true] at hb1 hb2
          obtain ⟨_, _, ha, hi⟩ := evBind_ok' h
          have iha := specExprEq_sound (defs := defs) hv1 hf a1 a2 hb1.1 hb2.1 ha
          have ihi := specExprEq_sound (defs := defs) hv1 hf i1 i2 hb1.2 hb2.2 hi
          intro v ⟨fuel, hfv⟩
          cases fuel with
          | zero => simp [evalSpec] at hfv
          | succ fuel =>
            simp only [evalSpec] at hfv
            cases hca : evalSpec defs fuel (symEnv input ρ n) a2 with
            | none => simp [hca] at hfv
            | some va =>
              cases hci : evalSpec defs fuel (symEnv input ρ n) i2 with
              | none => simp [hca, hci] at hfv
              | some vi =>
                simp only [hca, hci] at hfv
                obtain ⟨fa, hfa⟩ := iha va ⟨fuel, hca⟩; obtain ⟨fi, hfi⟩ := ihi vi ⟨fuel, hci⟩
                refine ⟨max fa fi + 1, ?_⟩
                simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left fa fi) _ a1 va hfa,
                  evalSpec_mono defs (Nat.le_max_right fa fi) _ i1 vi hfi]; exact hfv
        | _ => exact (evErr_ok' h).elim
      | bin op1 a1 b1 =>
        cases e2 with
        | bin op2 a2 b2 =>
          by_cases hop : (op1 == op2) = true
          · have hoeq : op1 = op2 := beq_iff_eq.mp hop; subst hoeq
            simp only [beq_self_eq_true, ↓reduceIte] at h
            simp only [sexprBounded, Bool.and_eq_true] at hb1 hb2
            obtain ⟨_, _, ha, hb'⟩ := evBind_ok' h
            have iha := specExprEq_sound (defs := defs) hv1 hf a1 a2 hb1.1 hb2.1 ha
            have ihb := specExprEq_sound (defs := defs) hv1 hf b1 b2 hb1.2 hb2.2 hb'
            intro v ⟨fuel, hfv⟩
            cases fuel with
            | zero => simp [evalSpec] at hfv
            | succ fuel =>
              simp only [evalSpec] at hfv
              cases hca : evalSpec defs fuel (symEnv input ρ n) a2 with
              | none => simp [hca] at hfv
              | some va =>
                cases hcb : evalSpec defs fuel (symEnv input ρ n) b2 with
                | none => simp [hca, hcb] at hfv
                | some vb =>
                  simp only [hca, hcb] at hfv
                  obtain ⟨fa, hfa⟩ := iha va ⟨fuel, hca⟩; obtain ⟨fb, hfb⟩ := ihb vb ⟨fuel, hcb⟩
                  refine ⟨max fa fb + 1, ?_⟩
                  simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left fa fb) _ a1 va hfa,
                    evalSpec_mono defs (Nat.le_max_right fa fb) _ b1 vb hfb]; exact hfv
          · simp only [hop, Bool.false_eq_true, ↓reduceIte] at h; exact (evErr_ok' h).elim
        | _ => exact (evErr_ok' h).elim
      | num _ | name _ | ifx _ _ _ | nil | cons _ _ | letx _ _ _ | each _ _ _ _
      | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ => exact (evErr_ok' h).elim

theorem specExprListEq_sound {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {facts : List Row} {arr : Array EItem} {idx idx' : Nat}
    (hv1 : ρ 1 = (input.length : Int)) (hf : ∀ f ∈ facts, f.holds ρ)
    (l1 l2 : SExpr) (hb1 : sexprBounded n [] l1 = true) (hb2 : sexprBounded n [] l2 = true)
    (h : specExprListEq facts l1 l2 arr idx = .ok ((), idx')) :
    ∀ vs, (∃ f, evalList (evalSpec defs f (symEnv input ρ n)) l2 = some vs) →
      ∃ f, evalList (evalSpec defs f (symEnv input ρ n)) l1 = some vs := by
  unfold specExprListEq at h
  cases l1 with
  | nil =>
    cases l2 with
    | nil => intro vs ⟨_, hv⟩; simp [evalList] at hv; subst hv; exact ⟨0, rfl⟩
    | _ => exact (evErr_ok' h).elim
  | cons a1 r1 =>
    cases l2 with
    | cons a2 r2 =>
      simp only [sexprBounded, Bool.and_eq_true] at hb1 hb2
      obtain ⟨_, _, ha, hr⟩ := evBind_ok' h
      have iha := specExprEq_sound (defs := defs) hv1 hf a1 a2 hb1.1 hb2.1 ha
      have ihr := specExprListEq_sound (defs := defs) hv1 hf r1 r2 hb1.2 hb2.2 hr
      intro vs ⟨fuel, hfv⟩
      simp only [evalList] at hfv
      cases h1 : evalSpec defs fuel (symEnv input ρ n) a2 with
      | none => simp [h1] at hfv
      | some va =>
        cases h2 : evalList (evalSpec defs fuel (symEnv input ρ n)) r2 with
        | none => simp [h1, h2] at hfv
        | some vr =>
          simp only [h1, h2, Option.some.injEq] at hfv; subst hfv
          exact evalList_cons_value (iha va ⟨fuel, h1⟩) (ihr vr ⟨fuel, h2⟩)
    | _ => exact (evErr_ok' h).elim
  | _ => exact (evErr_ok' h).elim
end

theorem checkSpecCond_sound {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {facts : List Row} {cond : SExpr} {want : Bool} {arr : Array EItem} {idx idx' : Nat}
    (hv1 : ρ 1 = (input.length : Int)) (hf : ∀ f ∈ facts, f.holds ρ)
    (hb : sexprBounded n [] cond = true)
    (h : checkSpecCond facts cond want arr idx = .ok ((), idx')) :
    Value defs (symEnv input ρ n) cond (.bool want) := by
  unfold checkSpecCond at h
  cases cond with
  | bin op a b =>
    simp only [sexprBounded, Bool.and_eq_true] at hb
    by_cases hop1 : op = "=="
    · subst hop1
      obtain ⟨ra, _, ha, h⟩ := evBind_ok' h; obtain ⟨rb, _, hb', h⟩ := evBind_ok' h
      obtain ⟨⟨f1, hf1⟩, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.1 ha
      obtain ⟨⟨f2, hf2⟩, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.2 hb'
      refine ⟨max f1 f2 + 1, ?_⟩
      simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ a _ hf1,
        evalSpec_mono defs (Nat.le_max_right f1 f2) _ b _ hf2, binop]
      cases want with
      | true => have he := entailEq_ok' h hf; simp [he]
      | false =>
        have hg := entail_ok' h hf; rw [rowEval_sub', rowEval_sub', rowEval_const'] at hg
        have hne : rowEval ρ ra ≠ rowEval ρ rb := by omega
        simp [hne]
    · by_cases hop2 : op = "<="
      · subst hop2
        obtain ⟨ra, _, ha, h⟩ := evBind_ok' h; obtain ⟨rb, _, hb', h⟩ := evBind_ok' h
        obtain ⟨⟨f1, hf1⟩, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.1 ha
        obtain ⟨⟨f2, hf2⟩, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.2 hb'
        refine ⟨max f1 f2 + 1, ?_⟩
        simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ a _ hf1,
          evalSpec_mono defs (Nat.le_max_right f1 f2) _ b _ hf2, binop]
        cases want with
        | true =>
          have hg := entail_ok' h hf; rw [rowEval_sub'] at hg
          have hle : rowEval ρ ra ≤ rowEval ρ rb := by omega
          simp [hle]
        | false =>
          have hg := entail_ok' h hf; rw [rowEval_sub', rowEval_sub', rowEval_const'] at hg
          have hgt : ¬(rowEval ρ ra ≤ rowEval ρ rb) := by omega
          simp [hgt]
      · by_cases hop3 : op = "<"
        · subst hop3
          obtain ⟨ra, _, ha, h⟩ := evBind_ok' h; obtain ⟨rb, _, hb', h⟩ := evBind_ok' h
          obtain ⟨⟨f1, hf1⟩, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.1 ha
          obtain ⟨⟨f2, hf2⟩, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.2 hb'
          refine ⟨max f1 f2 + 1, ?_⟩
          simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left f1 f2) _ a _ hf1,
            evalSpec_mono defs (Nat.le_max_right f1 f2) _ b _ hf2, binop]
          cases want with
          | true =>
            have hg := entail_ok' h hf; rw [rowEval_sub', rowEval_sub', rowEval_const'] at hg
            have hlt : rowEval ρ ra < rowEval ρ rb := by omega
            simp [hlt]
          | false =>
            have hg := entail_ok' h hf; rw [rowEval_sub'] at hg
            have hge : ¬(rowEval ρ ra < rowEval ρ rb) := by omega
            simp [hge]
        · have herr : checkSpecCond facts (.bin op a b) want = evErr "exec-verify: unsupported condition in `efold`" := by
            unfold checkSpecCond; simp [hop1, hop2, hop3]
          change checkSpecCond facts (.bin op a b) want arr idx = .ok ((), idx') at h
          rw [herr] at h; exact (evErr_ok' h).elim
  | _ => exact (evErr_ok' h).elim


/-! ## `isIdentityByteDef_sound`, `applyFold_sound`, and `substSExpr_vals_sound` -/

private theorem evalEach_identity_index (defs : List Def) (p i : String) (hne : p ≠ i)
    (l : List Val) :
    ∀ (cnt start : Nat), start + cnt ≤ l.length →
      evalEach (fun k => evalSpec defs 2 ((i, .int k) :: [(p, .list l)]) (.index (.name p) (.name i))) cnt start =
      some ((l.drop start).take cnt)
  | 0, _, _ => by simp [evalEach]
  | cnt + 1, start, hle => by
    have hlt : start < l.length := by omega
    have hpi : (p == i) = false := beq_false_of_ne hne
    have h0 : evalSpec defs 2 ((i, .int start) :: [(p, .list l)]) (.index (.name p) (.name i)) = some (l[start]'hlt) := by
      simp [evalSpec, List.lookup, hpi, hlt]
    have ih := evalEach_identity_index defs p i hne l cnt (start + 1) (by omega)
    simp only [evalEach, h0, show (start : Int) + 1 = ((start + 1 : Nat) : Int) by omega, ih]
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]

private theorem evalEach_identity_helper (defs : List Def) (p i g p1 i1 : String)
    (hne : p ≠ i) (hne1 : p1 ≠ i1) (hg : findDef defs g = some ⟨g, [p1, i1], .index (.name p1) (.name i1)⟩)
    (hglen : g ≠ "len") (hgown : own.contains g = false) (l : List Val) :
    ∀ (cnt start : Nat), start + cnt ≤ l.length →
      evalEach (fun k => evalSpec defs 4 ((i, .int k) :: [(p, .list l)])
        (.call g (.cons (.name p) (.cons (.name i) .nil)))) cnt start =
      some ((l.drop start).take cnt)
  | 0, _, _ => by simp [evalEach]
  | cnt + 1, start, hle => by
    have hlt : start < l.length := by omega
    have hpi : (p == i) = false := beq_false_of_ne hne
    have hi1p1 : (i1 == p1) = false := beq_false_of_ne hne1.symm
    have hgl : (g == "len") = false := beq_false_of_ne hglen
    have h0 : evalSpec defs 4 ((i, .int start) :: [(p, .list l)])
        (.call g (.cons (.name p) (.cons (.name i) .nil))) = some (l[start]'hlt) := by
      have h0le : (0 : Int) ≤ (start : Int) := by omega
      simp only [evalSpec, evalList, List.lookup, beq_self_eq_true, hpi, hgl, Bool.false_eq_true, ↓reduceIte,
        hgown, hg, List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_left,
        hi1p1, h0le, Int.toNat_natCast, List.getElem?_eq_getElem hlt]
    have ih := evalEach_identity_helper defs p i g p1 i1 hne hne1 hg hglen hgown l cnt (start + 1) (by omega)
    simp only [evalEach, h0, show (start : Int) + 1 = ((start + 1 : Nat) : Int) by omega, ih]
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]

private theorem evalSpec_each_zero (defs : List Def) (f : Nat) (env : List (String × Val))
    (body : SExpr) (i : String) (sz : Nat) :
    evalSpec defs (f + 2) env (.each body i (.num 0) (.num sz)) =
    (evalEach (fun k => evalSpec defs (f + 1) ((i, .int k) :: env) body) sz 0).map .list := by
  simp only [evalSpec, show (0 : Int) ≤ 0 by omega, show (0 : Int) ≤ (sz : Int) by omega,
    ↓reduceIte, Int.sub_zero, Int.toNat_natCast]

theorem isIdentityByteDef_sound {defs : List Def} {env : List (String × Val)} {g : String} {sz : Nat}
    {srcEx : SExpr} {bs : List Nat}
    (hid : isIdentityByteDef defs g sz = true)
    (hsrc : Value defs env srcEx (.bytes bs)) (hlen : bs.length = sz)
    (hgn : g ≠ "len") (hgo : own.contains g = false) :
    Value defs env (.call g (.cons srcEx .nil)) (.bytes bs) := by
  unfold isIdentityByteDef at hid
  cases hfd : findDef defs g with
  | none => simp [hfd] at hid
  | some d =>
    rcases d with ⟨dnm, params, body⟩
    simp only [hfd] at hid
    cases params with
    | nil => simp at hid
    | cons p more =>
      cases more with
      | cons _ _ => simp at hid
      | nil =>
        cases body with
        | each b i lo hi =>
          cases lo with
          | num loK =>
            by_cases hlo0 : loK = 0
            · subst hlo0
              cases hi with
              | num hiK =>
                simp only [Bool.and_eq_true] at hid
                obtain ⟨⟨hhiB, hneB⟩, hb⟩ := hid
                have hhi : hiK = (sz : Int) := beq_iff_eq.mp hhiB
                have hne : p ≠ i := bne_iff_ne.mp hneB
                subst hhi
                obtain ⟨fs, hfs⟩ := hsrc
                let bl : List Val := bs.map (fun (b : Nat) => Val.int (b : Int))
                have hlistLen : bl.length = sz := by simp [bl, hlen]
                have hgl : (g == "len") = false := beq_false_of_ne hgn
                have hbodyVal : ∃ fb, evalSpec defs fb [(p, .bytes bs)] (.each b i (.num 0) (.num sz)) = some (.bytes bs) := by
                  cases b with
                  | index a1 a2 =>
                    cases a1 with
                    | name p' =>
                      cases a2 with
                      | name i' =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hb
                        obtain ⟨hp', hi'⟩ := hb; rw [hp', hi']
                        refine ⟨3, ?_⟩
                        rw [evalSpec_each_zero]
                        have he := evalEach_identity_index defs p i hne bl sz 0 (by omega)
                        change evalEach (fun k => evalSpec defs 2 ((i, .int k) :: [(p, .list bl)]) (.index (.name p) (.name i))) sz 0 = some ((bl.drop 0).take sz) at he
                        change Option.map Val.list (evalEach (fun k => evalSpec defs 2 ((i, .int k) :: [(p, .list bl)]) (.index (.name p) (.name i))) sz 0) = some (.list bl)
                        rw [he]
                        simp [List.take_of_length_le (Nat.le_of_eq hlistLen)]
                      | _ => simp at hb
                    | _ => simp at hb
                  | call g2 args2 =>
                    cases args2 with
                    | cons a1 r1 =>
                      cases a1 with
                      | name p' =>
                        cases r1 with
                        | cons a2 r2 =>
                          cases a2 with
                          | name i' =>
                            cases r2 with
                            | nil =>
                              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hb
                              obtain ⟨⟨⟨⟨hp', hi'⟩, hg2l⟩, hg2o'⟩, hg2⟩ := hb
                              rw [hp', hi']
                              cases hfd2 : findDef defs g2 with
                              | none => simp [hfd2] at hg2
                              | some d2 =>
                                rcases d2 with ⟨dnm2, ps2, bd2⟩
                                simp only [hfd2] at hg2
                                cases ps2 with
                                | cons p1 rps =>
                                  cases rps with
                                  | cons i1 rps2 =>
                                    cases rps2 with
                                    | nil =>
                                      cases bd2 with
                                      | index a3 a4 =>
                                        cases a3 with
                                        | name p2 =>
                                          cases a4 with
                                          | name i2 =>
                                            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hg2
                                            obtain ⟨⟨hne1, hp2⟩, hi2⟩ := hg2
                                            have hdnm2 : dnm2 = g2 := by
                                              unfold findDef at hfd2
                                              have hds := List.find?_some hfd2
                                              simp only [beq_iff_eq] at hds; exact hds
                                            rw [hp2, hi2, hdnm2] at hfd2
                                            refine ⟨5, ?_⟩
                                            rw [evalSpec_each_zero]
                                            have he := evalEach_identity_helper defs p i g2 p1 i1 hne hne1 hfd2 hg2l hg2o' bl sz 0 (by omega)
                                            change evalEach (fun k => evalSpec defs 4 ((i, .int k) :: [(p, .list bl)]) (.call g2 (.cons (.name p) (.cons (.name i) .nil)))) sz 0 = some ((bl.drop 0).take sz) at he
                                            change Option.map Val.list (evalEach (fun k => evalSpec defs 4 ((i, .int k) :: [(p, .list bl)]) (.call g2 (.cons (.name p) (.cons (.name i) .nil)))) sz 0) = some (.list bl)
                                            rw [he]
                                            simp [List.take_of_length_le (Nat.le_of_eq hlistLen)]
                                          | _ => simp at hg2
                                        | _ => simp at hg2
                                      | _ => simp at hg2
                                    | _ => simp at hg2
                                  | _ => simp at hg2
                                | _ => simp at hg2
                            | _ => simp at hb
                          | _ => simp at hb
                        | _ => simp at hb
                      | _ => simp at hb
                    | _ => simp at hb
                  | _ => simp at hb
                obtain ⟨fb, hfb⟩ := hbodyVal
                refine ⟨max fs fb + 1, ?_⟩
                simp only [evalSpec, evalList,
                  evalSpec_mono defs (Nat.le_max_left fs fb) env srcEx _ hfs,
                  hgl, Bool.false_eq_true, ↓reduceIte, hgo, hfd, List.length_singleton, beq_self_eq_true,
                  List.zip_cons_cons, List.zip_nil_left]
                exact evalSpec_mono defs (Nat.le_max_right fs fb) _ _ _ hfb
              | _ => simp at hid
            · cases loK with
              | ofNat n => cases n with | zero => exact (hlo0 rfl).elim | succ _ => cases hid
              | negSucc _ => cases hid
          | _ => simp at hid
        | _ => simp at hid

theorem sexprArgsToList_eval {defs : List Def} {input : List Byte} {ρ : Nat → Int} {n : Nat}
    {facts : List Row} {arr : Array EItem} {idx idx' : Nat}
    (hv1 : ρ 1 = (input.length : Int)) (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ {targs : SExpr} {argList : List SExpr},
      sexprBounded n [] targs = true →
      sexprArgsToList targs = some argList →
      checkFoldArgs facts argList arr idx = .ok ((), idx') →
      ∃ (vs : List Val) (hlen : vs.length = argList.length),
        (∃ f, evalList (evalSpec defs f (symEnv input ρ n)) targs = some vs) ∧
        ∀ k (hk : k < argList.length),
          Value defs (symEnv input ρ n) (argList[k]'hk) (vs[k]'(by omega))
  | .nil, argList, _, hs, _ => by
    simp only [sexprArgsToList, Option.some.injEq] at hs; subst hs
    exact ⟨[], rfl, ⟨0, rfl⟩, fun _ hk => by simp at hk⟩
  | .cons a rest, argList, hb, hs, hck => by
    simp only [sexprBounded, Bool.and_eq_true] at hb
    simp only [sexprArgsToList] at hs
    cases hsr : sexprArgsToList rest with
    | none => simp [hsr] at hs
    | some rlist =>
      simp only [hsr, Option.map_some, Option.some.injEq] at hs; subst hs
      have ⟨va, hva, idx1, hckRest⟩ : ∃ va, Value defs (symEnv input ρ n) a va ∧
          ∃ idx1, checkFoldArgs facts rlist arr idx1 = .ok ((), idx') := by
        cases a with
        | name s =>
          by_cases hs' : s = "stdin"
          · subst hs'; unfold checkFoldArgs at hck
            exact ⟨.bytes (input.map (·.val)), ⟨1, by simp [evalSpec, symEnv_lookup_stdin]⟩, idx, hck⟩
          · have hdef : checkFoldArgs facts (.name s :: rlist) =
                (do let _ ← checkLinSExpr facts (.name s); checkFoldArgs facts rlist) := by
              rw [checkFoldArgs]; simp [hs']
            rw [hdef] at hck
            obtain ⟨r, idx1, hl, hr⟩ := evBind_ok' hck
            obtain ⟨hv, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.1 hl
            exact ⟨.int (rowEval ρ r), hv, idx1, hr⟩
        | _ =>
          unfold checkFoldArgs at hck
          obtain ⟨r, idx1, hl, hr⟩ := evBind_ok' hck
          obtain ⟨hv, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hb.1 hl
          exact ⟨.int (rowEval ρ r), hv, idx1, hr⟩
      obtain ⟨vr, hvrLen, hvrList, hvrAll⟩ := sexprArgsToList_eval hv1 hf hb.2 hsr hckRest
      refine ⟨va :: vr, by simp [hvrLen], evalList_cons_value hva hvrList, fun k hk => ?_⟩
      cases k with
      | zero => simpa using hva
      | succ k' => exact hvrAll k' (by simp at hk; omega)

private theorem zip_lookup_distinct {α β : Type} :
    ∀ {ps : List String} {as : List α} {vs : List β},
      allDistinctStr ps = true → ps.length = as.length → (hl2 : vs.length = as.length) →
      ∀ (x : String),
        match (ps.zip as).lookup x with
        | some a => ∃ (k : Nat) (hk : k < as.length), as[k]'hk = a ∧ (ps.zip vs).lookup x = some (vs[k]'(by omega))
        | none => (ps.zip vs).lookup x = none
  | [], [], [], _, _, _, _ => by simp
  | p :: ps, a :: as, v :: vs, hd, hl1, hl2, x => by
    simp only [allDistinctStr, Bool.and_eq_true] at hd
    simp only [List.zip_cons_cons, List.lookup]
    cases hxp : (x == p) with
    | true => exact ⟨0, Nat.zero_lt_succ _, rfl, rfl⟩
    | false =>
      have ih := zip_lookup_distinct hd.2 (by simpa using hl1) (by simpa using hl2) x
      cases hl : (ps.zip as).lookup x with
      | none => rw [hl] at ih; exact ih
      | some a' =>
        rw [hl] at ih; obtain ⟨k, hk, ha', hv'⟩ := ih
        exact ⟨k + 1, Nat.succ_lt_succ hk, ha', hv'⟩
  | [], _ :: _, _, _, hl1, _, _ => by simp at hl1
  | _ :: _, [], _, _, hl1, _, _ => by simp at hl1
  | _ :: _, _ :: _, [], _, _, hl2, _ => by simp at hl2

theorem sexprBounded_mono_bound {n : Nat} :
    ∀ {b1 b2 : List String} {e : SExpr},
      (∀ x, b1.contains x = true → b2.contains x = true) →
      sexprBounded n b1 e = true → sexprBounded n b2 e = true := by
  intro b1 b2 e
  induction e generalizing b1 b2 with
  | num _ | nil => intro _ h; exact h
  | name x =>
    intro hsub h
    simp only [sexprBounded, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl (hsub x h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
    intro hsub h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨iha hsub h.1, ihb hsub h.2⟩
  | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
    intro hsub h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ihc hsub h.1.1, iha hsub h.1.2⟩, ihb hsub h.2⟩
  | call _ a iha | list a iha | record _ a iha | field a _ iha =>
    intro hsub h; exact iha hsub h
  | letx x a b iha ihb =>
    intro hsub h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    refine ⟨iha hsub h.1, ihb (fun y hy => ?_) h.2⟩
    simp only [List.contains_cons, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hsub y h2)
  | each bd x a b ihbd iha ihb =>
    intro hsub h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    refine ⟨⟨ihbd (fun y hy => ?_) h.1.1, iha hsub h.1.2⟩, ihb hsub h.2⟩
    simp only [List.contains_cons, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hsub y h2)
  | theNumber _ x a b c iha ihb ihc =>
    intro hsub h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢
    refine ⟨⟨iha hsub h.1.1, ihb hsub h.1.2⟩, ihc (fun y hy => ?_) h.2⟩
    simp only [List.contains_cons, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hsub y h2)
  | thePower _ x c ihc =>
    intro hsub h
    refine ihc (fun y hy => ?_) h
    simp only [List.contains_cons, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hsub y h2)

theorem sexprBounded_substSExpr {n : Nat} {sub : List (String × SExpr)}
    (hsub : ∀ p ∈ sub, sexprBounded n [] p.2 = true) :
    ∀ (bound : List String) (e : SExpr),
      sexprBounded n (sub.map Prod.fst ++ bound) e = true →
      sexprBounded n bound (substSExpr sub bound e) = true := by
  intro bound e
  induction e generalizing bound with
  | num _ | nil => intro h; exact h
  | name x =>
    intro h
    cases hbx : bound.contains x with
    | true => simp only [substSExpr, hbx, ↓reduceIte, sexprBounded, Bool.true_or]
    | false =>
      simp only [substSExpr, hbx, Bool.false_eq_true, ↓reduceIte]
      cases hs : sub.lookup x with
      | some ex =>
        simp only [Option.getD]
        exact sexprBounded_mono_bound (fun _ h0 => by simp at h0) (hsub (x, ex) (lookup_mem_pair hs))
      | none =>
        simp only [Option.getD, sexprBounded, hbx, Bool.false_or]
        simp only [sexprBounded, List.contains_append, hbx, Bool.or_false, Bool.or_eq_true] at h
        rcases h with (h1 | h2) | h3
        · have hmem : ∃ ex, (x, ex) ∈ sub := by
            clear hsub hs hbx
            induction sub with
            | nil => simp at h1
            | cons q qs ih =>
              rcases q with ⟨k, val⟩
              simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h1
              rcases h1 with rfl | hq
              · exact ⟨val, List.mem_cons_self⟩
              · obtain ⟨ex, hex⟩ := ih hq; exact ⟨ex, List.mem_cons_of_mem _ hex⟩
          obtain ⟨ex, hex⟩ := hmem
          have hsome : (sub.lookup x).isSome = true := by
            clear h1 hsub hs hbx
            induction sub with
            | nil => cases hex
            | cons q qs ih =>
              rcases q with ⟨k, val⟩
              simp only [List.lookup]
              cases hxk : (x == k) with
              | true => rfl
              | false =>
                rcases List.mem_cons.mp hex with heq | hmem'
                · injection heq with hk _; subst hk; simp at hxk
                · exact ih hmem'
          rw [hs] at hsome; simp at hsome
        · simp [h2]
        · simp [h3]
  | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h
    simp only [substSExpr, sexprBounded, Bool.and_eq_true]
    exact ⟨iha bound h.1, ihb bound h.2⟩
  | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h
    simp only [substSExpr, sexprBounded, Bool.and_eq_true]
    exact ⟨⟨ihc bound h.1.1, iha bound h.1.2⟩, ihb bound h.2⟩
  | call _ a iha | list a iha | record _ a iha | field a _ iha =>
    intro h; exact iha bound h
  | letx x a b iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h
    simp only [substSExpr, sexprBounded, Bool.and_eq_true]
    refine ⟨iha bound h.1, ihb (x :: bound) (sexprBounded_mono_bound (fun y hy => ?_) h.2)⟩
    simp only [List.contains_cons, List.contains_append, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | (h2 | h3)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  | each bd x a b ihbd iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h
    simp only [substSExpr, sexprBounded, Bool.and_eq_true]
    refine ⟨⟨ihbd (x :: bound) (sexprBounded_mono_bound (fun y hy => ?_) h.1.1), iha bound h.1.2⟩, ihb bound h.2⟩
    simp only [List.contains_cons, List.contains_append, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | (h2 | h3)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  | theNumber _ x a b c iha ihb ihc =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h
    simp only [substSExpr, sexprBounded, Bool.and_eq_true]
    refine ⟨⟨iha bound h.1.1, ihb bound h.1.2⟩, ihc (x :: bound) (sexprBounded_mono_bound (fun y hy => ?_) h.2)⟩
    simp only [List.contains_cons, List.contains_append, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | (h2 | h3)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  | thePower _ x c ihc =>
    intro h
    refine ihc (x :: bound) (sexprBounded_mono_bound (fun y hy => ?_) h)
    simp only [List.contains_cons, List.contains_append, Bool.or_eq_true] at hy ⊢
    rcases hy with h1 | (h2 | h3)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)


theorem sexprBounded_mono_n {n1 n2 : Nat} (hle : n1 ≤ n2) :
    ∀ {bound : List String} {e : SExpr},
      sexprBounded n1 bound e = true → sexprBounded n2 bound e = true := by
  intro bound e
  induction e generalizing bound with
  | num _ | nil => intro h; exact h
  | name x =>
    intro h; simp only [sexprBounded, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl h1
    · cases hp : parseSymVar x with
      | none => simp [hp] at h2
      | some j => simp only [hp, decide_eq_true_eq] at h2 ⊢; exact Or.inr (by omega)
  | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢; exact ⟨⟨ihc h.1.1, iha h.1.2⟩, ihb h.2⟩
  | call _ a iha | list a iha | record _ a iha | field a _ iha => intro h; exact iha h
  | letx _ a b iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | each _ _ a b ihbd iha ihb =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢; exact ⟨⟨ihbd h.1.1, iha h.1.2⟩, ihb h.2⟩
  | theNumber _ _ a b _ iha ihb ihc =>
    intro h; simp only [sexprBounded, Bool.and_eq_true] at h ⊢; exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihc h.2⟩
  | thePower _ _ _ ihc => intro h; exact ihc h

theorem sexprOnlyBound_to_bounded {n : Nat} :
    ∀ {bound : List String} {e : SExpr},
      sexprOnlyBound bound e = true → sexprBounded n bound e = true := by
  intro bound e
  induction e generalizing bound with
  | num _ | nil => intro h; exact h
  | name x => intro h; simp [sexprOnlyBound] at h; simp [sexprBounded, h]
  | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
    intro h; simp only [sexprOnlyBound, Bool.and_eq_true] at h; simp [sexprBounded, iha h.1, ihb h.2]
  | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
    intro h; simp only [sexprOnlyBound, Bool.and_eq_true] at h; simp [sexprBounded, ihc h.1.1, iha h.1.2, ihb h.2]
  | call _ a iha | list a iha | record _ a iha | field a _ iha => intro h; exact iha h
  | letx _ a b iha ihb =>
    intro h; simp only [sexprOnlyBound, Bool.and_eq_true] at h; simp [sexprBounded, iha h.1, ihb h.2]
  | each _ _ a b ihbd iha ihb =>
    intro h; simp only [sexprOnlyBound, Bool.and_eq_true] at h; simp [sexprBounded, ihbd h.1.1, iha h.1.2, ihb h.2]
  | theNumber _ _ a b _ iha ihb ihc =>
    intro h; simp only [sexprOnlyBound, Bool.and_eq_true] at h; simp [sexprBounded, iha h.1.1, ihb h.1.2, ihc h.2]
  | thePower _ _ _ ihc => intro h; exact ihc h

theorem evalSpec_onlyBound (defs : List Def) :
    ∀ (fuel : Nat) (env1 env2 : List (String × Val)) (bound : List String) (e : SExpr),
      sexprOnlyBound bound e = true →
      (∀ x, bound.contains x = true → env1.lookup x = env2.lookup x) →
      evalSpec defs fuel env1 e = evalSpec defs fuel env2 e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    have ihList : ∀ env1 env2 bound args, sexprOnlyBound bound args = true →
        (∀ x, bound.contains x = true → env1.lookup x = env2.lookup x) →
        evalList (evalSpec defs fuel env1) args = evalList (evalSpec defs fuel env2) args := by
      intro env1 env2 bound args
      induction args with
      | nil => intro _ _; rfl
      | cons a rest _ ihr =>
        intro hb hag; simp only [sexprOnlyBound, Bool.and_eq_true] at hb
        unfold evalList; rw [ih env1 env2 bound a hb.1 hag, ihr hb.2 hag]
      | num _ | name _ | bin _ _ _ | ifx _ _ _ | index _ _ | call _ _ | list _ | letx _ _ _
      | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
        intro _ _; rfl
    have extA : ∀ {env1 env2 : List (String × Val)} {bound : List String} (x : String) (v : Val),
        (∀ y, bound.contains y = true → env1.lookup y = env2.lookup y) →
        ∀ y, (x :: bound).contains y = true → ((x, v) :: env1).lookup y = ((x, v) :: env2).lookup y := by
      intro env1 env2 bound x v hag y hy
      simp only [List.lookup]; by_cases hyx : (y == x) = true
      · simp [hyx]
      · simp only [hyx]; simp only [List.contains_cons, hyx, Bool.false_or] at hy; exact hag y hy
    have ihEach : ∀ (ev1 ev2 : Int → Option Val) (cnt : Nat) (i : Int),
        (∀ k, ev1 k = ev2 k) → evalEach ev1 cnt i = evalEach ev2 cnt i := by
      intro ev1 ev2 cnt; induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ihe => intro i he; simp only [evalEach, he i, ihe (i + 1) he]
    have ihFirst : ∀ (ev1 ev2 : Int → Option Val) (ns : List Int),
        (∀ k, ev1 k = ev2 k) → firstWith ev1 ns = firstWith ev2 ns := by
      intro ev1 ev2 ns; induction ns with
      | nil => intro _; rfl
      | cons k ks ihf => intro he; simp only [firstWith, he k, ihf he]
    intro env1 env2 bound e hb hag
    cases e with
    | num _ | nil | cons _ _ => rfl
    | name x => simp only [sexprOnlyBound] at hb; simp only [evalSpec, hag x hb]
    | bin _ a b | index a b =>
      simp only [sexprOnlyBound, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound a hb.1 hag, ih env1 env2 bound b hb.2 hag]
    | ifx c a b | slice c a b =>
      simp only [sexprOnlyBound, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound c hb.1.1 hag, ih env1 env2 bound a hb.1.2 hag, ih env1 env2 bound b hb.2 hag]
    | call _ args | list args | record _ args =>
      simp only [sexprOnlyBound] at hb; simp only [evalSpec, ihList env1 env2 bound args hb hag]
    | field a _ =>
      simp only [sexprOnlyBound] at hb; simp only [evalSpec, ih env1 env2 bound a hb hag]
    | withx a puts =>
      simp only [sexprOnlyBound, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound a hb.1 hag, ihList env1 env2 bound puts hb.2 hag]
    | letx x a b =>
      simp only [sexprOnlyBound, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound a hb.1 hag]
      cases evalSpec defs fuel env2 a with
      | none => rfl
      | some va => exact ih _ _ (x :: bound) b hb.2 (extA x va hag)
    | each body x a b =>
      simp only [sexprOnlyBound, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound a hb.1.2 hag, ih env1 env2 bound b hb.2 hag]
      cases evalSpec defs fuel env2 a with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec defs fuel env2 b with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi => simp only; rw [ihEach _ _ _ _ (fun k => ih _ _ (x :: bound) body hb.1.1 (extA x (.int k) hag))]
            | _ => rfl
        | _ => rfl
    | theNumber _ x a b cond =>
      simp only [sexprOnlyBound, Bool.and_eq_true] at hb
      simp only [evalSpec, ih env1 env2 bound a hb.1.1 hag, ih env1 env2 bound b hb.1.2 hag]
      cases evalSpec defs fuel env2 a with
      | none => rfl
      | some va =>
        cases va with
        | int lo =>
          cases evalSpec defs fuel env2 b with
          | none => rfl
          | some vb =>
            cases vb with
            | int hi => simp only; exact ihFirst _ _ _ (fun k => ih _ _ (x :: bound) cond hb.2 (extA x (.int k) hag))
            | _ => rfl
        | _ => rfl
    | thePower _ x cond =>
      simp only [sexprOnlyBound] at hb; simp only [evalSpec]
      exact ihFirst _ _ _ (fun k => ih _ _ (x :: bound) cond hb (extA x (.int k) hag))

private theorem lookup_append_left {α : Type} {l1 l2 : List (String × α)} {x : String} :
    (l1 ++ l2).lookup x = match l1.lookup x with | some v => some v | none => l2.lookup x := by
  induction l1 with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, List.lookup]
    by_cases h : (x == k) = true <;> simp [h, ih]

private theorem sexprArgsToList_bounded {n : Nat} :
    ∀ {targs : SExpr} {argList : List SExpr},
      sexprBounded n [] targs = true → sexprArgsToList targs = some argList →
      ∀ a ∈ argList, sexprBounded n [] a = true
  | .nil, _, _, hs, _, hm => by simp [sexprArgsToList] at hs; subst hs; cases hm
  | .cons hd rest, argList, hb, hs, a, hm => by
    simp only [sexprBounded, Bool.and_eq_true] at hb; simp only [sexprArgsToList] at hs
    cases hr : sexprArgsToList rest with
    | none => simp [hr] at hs
    | some rlist =>
      simp only [hr, Option.map_some, Option.some.injEq] at hs; subst hs
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact hb.1
      · exact sexprArgsToList_bounded hb.2 hr a hmem

private theorem noSymBinders_substSExpr {sub : List (String × SExpr)}
    (hsub : ∀ p ∈ sub, noSymBinders p.2 = true) :
    ∀ {bound : List String} {e : SExpr},
      noSymBinders e = true → noSymBinders (substSExpr sub bound e) = true := by
  intro bound e
  induction e generalizing bound with
  | num _ | nil => intro _; rfl
  | name x =>
    intro _; cases hbx : bound.contains x with
    | true => simp only [substSExpr, hbx, ↓reduceIte, noSymBinders]
    | false =>
      simp only [substSExpr, hbx, Bool.false_eq_true, ↓reduceIte]
      cases hs : sub.lookup x with
      | none => simp [noSymBinders]
      | some ex => exact hsub (x, ex) (lookup_mem_pair hs)
  | bin _ a b iha ihb | index a b iha ihb | cons a b iha ihb | withx a b iha ihb =>
    intro h; simp only [noSymBinders, Bool.and_eq_true] at h; simp [substSExpr, noSymBinders, iha h.1, ihb h.2]
  | ifx c a b ihc iha ihb | slice c a b ihc iha ihb =>
    intro h; simp only [noSymBinders, Bool.and_eq_true] at h
    simp [substSExpr, noSymBinders, ihc h.1.1, iha h.1.2, ihb h.2]
  | call _ a iha | list a iha | record _ a iha | field a _ iha => intro h; exact iha h
  | letx _ a b iha ihb =>
    intro h; simp only [noSymBinders, Bool.and_eq_true] at h; simp [substSExpr, noSymBinders, h.1.1, iha h.1.2, ihb h.2]
  | each _ _ a b ihbd iha ihb =>
    intro h; simp only [noSymBinders, Bool.and_eq_true] at h
    simp [substSExpr, noSymBinders, h.1.1.1, ihbd h.1.1.2, iha h.1.2, ihb h.2]
  | theNumber _ _ a b _ iha ihb ihc =>
    intro h; simp only [noSymBinders, Bool.and_eq_true] at h
    simp [substSExpr, noSymBinders, h.1.1.1, iha h.1.1.2, ihb h.1.2, ihc h.2]
  | thePower _ _ _ ihc =>
    intro h; simp only [noSymBinders, Bool.and_eq_true] at h; simp [substSExpr, noSymBinders, h.1, ihc h.2]

private theorem peelBytesOf_bounded {n : Nat} {peel : Bool} {e inner : SExpr}
    (hb : sexprBounded n [] e = true) (hnb : noSymBinders e = true)
    (hp : peelBytesOfExpr peel e = some inner) :
    sexprBounded n [] inner = true ∧ noSymBinders inner = true := by
  unfold peelBytesOfExpr at hp
  cases peel with
  | false => simp at hp; subst hp; exact ⟨hb, hnb⟩
  | true =>
    cases e with
    | call f args =>
      cases args with
      | cons a rest =>
        cases rest with
        | nil =>
          by_cases hf : f = "bytes_of"
          · subst hf
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hp; subst hp
            simp only [sexprBounded, noSymBinders, Bool.and_eq_true] at hb hnb
            exact ⟨hb.1, hnb.1⟩
          · have : peelBytesOfExpr true (.call f (.cons a .nil)) = none := by
              unfold peelBytesOfExpr; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i heq; injection heq with h1 _; exact (hf h1).elim
              · rfl
            unfold peelBytesOfExpr at this; rw [this] at hp; cases hp
        | _ => simp at hp
      | _ => simp at hp
    | _ => simp at hp


/-- Core semantic soundness of `applyFold`: preserves the exact value of the replaced `.specBytes` span. -/
private theorem sexprArgsToList_noSymBinders :
    ∀ {targs : SExpr} {argList : List SExpr},
      noSymBinders targs = true → sexprArgsToList targs = some argList →
      ∀ a ∈ argList, noSymBinders a = true
  | .nil, argList, _, hs => by
    simp only [sexprArgsToList, Option.some.injEq] at hs; subst hs; intro _ hm; cases hm
  | .cons a r, argList, hnb, hs => by
    simp only [noSymBinders, Bool.and_eq_true] at hnb
    simp only [sexprArgsToList] at hs
    cases hr : sexprArgsToList r with
    | none => simp [hr] at hs
    | some rl =>
      simp only [hr, Option.map_some, Option.some.injEq] at hs; subst hs
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm
      · exact hnb.1
      · exact sexprArgsToList_noSymBinders hnb.2 hr x hm

private theorem lookup_zip_isSome {α : Type} :
    ∀ {ps : List String} {as : List α} {x : String},
      ps.length = as.length → x ∈ ps → ((ps.zip as).lookup x).isSome = true
  | [], _, _, _, hm => by cases hm
  | p :: ps, [], _, hl, _ => by simp at hl
  | p :: ps, a :: as, x, hl, hm => by
    simp only [List.zip_cons_cons, List.lookup]
    cases hxp : (x == p) with
    | true => rfl
    | false =>
      rcases List.mem_cons.mp hm with rfl | hmem'
      · simp at hxp
      · exact lookup_zip_isSome (by simpa using hl) hmem'

private theorem int_div_of_bounds {a k w : Int}
    (hk : 0 < k) (hw : 0 ≤ w) (hlo : 0 ≤ a - k * w) (hhi : 0 ≤ k * w + (k - 1) - a) :
    a / k = w := by
  have ha0 : 0 ≤ a := by
    have := Int.mul_nonneg (Int.le_of_lt hk) hw; omega
  cases k with
  | negSucc _ => omega
  | ofNat kn =>
    cases a with
    | negSucc _ => omega
    | ofNat nn =>
      cases w with
      | negSucc _ => omega
      | ofNat wn =>
        simp only [Int.ofNat_eq_natCast] at hk hlo hhi
        have hm : (kn : Int) * (wn : Int) = ((kn * wn : Nat) : Int) := (Int.natCast_mul kn wn).symm
        rw [hm] at hlo hhi
        have hknPos : 0 < kn := by omega
        have hloN : kn * wn ≤ nn := by omega
        have hhiN : nn < kn * wn + kn := by omega
        have hdivN : nn / kn = wn := by
          have heqN : nn = kn * wn + (nn - kn * wn) := by omega
          rw [heqN, Nat.mul_add_div hknPos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        change Int.ofNat (nn / kn) = Int.ofNat wn
        rw [hdivN]

theorem applyFold_value_sound {defs : List Def} {input : List Byte} {ρ : Nat → Int}
    {s s' : ESym} {off : Int} {defName : String} {branch peel : Bool}
    {targetEx : SExpr} {letW : Option Row} {arr : Array EItem} {idx idx' : Nat}
    (hv1 : ρ 1 = (input.length : Int)) (hf : ∀ f ∈ s.facts, f.holds ρ)
    (hcurB : ∀ o sz ex, FrameSpan.specBytes o sz ex ∈ s.spans → sexprBounded s.nvars [] ex = true ∧ noSymBinders ex = true)
    (hfold : applyFold defs s off defName branch peel targetEx letW arr idx = .ok (s', idx')) :
    ∃ sz curEx newSpans,
      replaceSpecSpan off targetEx s.spans = some (sz, curEx, newSpans) ∧
      s' = { s with spans := newSpans } ∧
      sexprBounded s.nvars [] targetEx = true ∧ noSymBinders targetEx = true ∧
      (∀ v, Value defs (symEnv input ρ s.nvars) curEx v →
            Value defs (symEnv input ρ s.nvars) targetEx v) := by
  unfold applyFold at hfold
  cases htb : (!sexprBounded s.nvars [] targetEx || !noSymBinders targetEx) with
  | true => simp only [htb, ↓reduceIte] at hfold; exact (evErr_ok' hfold).elim
  | false =>
    simp only [htb, Bool.false_eq_true, ↓reduceIte] at hfold
    have htbB : sexprBounded s.nvars [] targetEx = true := by
      cases h1 : sexprBounded s.nvars [] targetEx with
      | true => rfl
      | false => rw [h1] at htb; simp at htb
    have htbN : noSymBinders targetEx = true := by
      cases h2 : noSymBinders targetEx with
      | true => rfl
      | false => rw [htbB, h2] at htb; simp at htb
    cases hrep : replaceSpecSpan off targetEx s.spans with
    | none => simp only [hrep] at hfold; exact (evErr_ok' hfold).elim
    | some trip =>
      rcases trip with ⟨sz, curEx, newSpans⟩
      simp only [hrep] at hfold
      have hcurMem : FrameSpan.specBytes off sz curEx ∈ s.spans := by
        clear hfold
        generalize hsp : s.spans = sps at hrep ⊢
        clear hsp
        induction sps generalizing sz curEx newSpans with
        | nil => simp [replaceSpecSpan] at hrep
        | cons sp rest ih =>
          cases sp with
          | specBytes o' sz' ex' =>
            simp only [replaceSpecSpan] at hrep
            cases ho : (o' == off) with
            | true =>
              simp only [ho, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrep
              obtain ⟨rfl, rfl, _⟩ := hrep; have hoeq := beq_iff_eq.mp ho; subst hoeq; exact List.mem_cons_self
            | false =>
              simp only [ho, Bool.false_eq_true, ↓reduceIte] at hrep
              cases hr : replaceSpecSpan off targetEx rest with
              | none => simp [hr] at hrep
              | some t =>
                rcases t with ⟨a, b, c⟩; simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrep
                obtain ⟨rfl, rfl, _⟩ := hrep; exact List.mem_cons_of_mem _ (ih a b c hr)
          | stdinSlice _ _ _ =>
            simp only [replaceSpecSpan] at hrep
            cases hr : replaceSpecSpan off targetEx rest with
            | none => simp [hr] at hrep
            | some t =>
              rcases t with ⟨a, b, c⟩; simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrep
              obtain ⟨rfl, rfl, _⟩ := hrep; exact List.mem_cons_of_mem _ (ih a b c hr)
      obtain ⟨hcurBd, hcurNb⟩ := hcurB off sz curEx hcurMem
      cases hpc : peelBytesOfExpr peel curEx with
      | none => simp only [hpc] at hfold; exact (evErr_ok' hfold).elim
      | some curInner =>
        cases hpt : peelBytesOfExpr peel targetEx with
        | none => simp only [hpc, hpt] at hfold; exact (evErr_ok' hfold).elim
        | some tgtInner =>
          cases tgtInner with
          | call f targs =>
            simp only [hpc, hpt] at hfold
            cases hfn : (f != defName) with
            | true => simp only [hfn, ↓reduceIte] at hfold; exact (evErr_ok' hfold).elim
            | false =>
              simp only [hfn, Bool.false_eq_true, ↓reduceIte] at hfold
              have hfeq : f = defName := by simp [bne] at hfn; exact hfn
              subst hfeq
              cases hfd : findDef defs f with
              | none => simp only [hfd] at hfold; exact (evErr_ok' hfold).elim
              | some d =>
                cases hsl : sexprArgsToList targs with
                | none => simp only [hfd, hsl] at hfold; exact (evErr_ok' hfold).elim
                | some argList =>
                  simp only [hfd, hsl] at hfold
                  cases hbad : (d.params.length != argList.length || !noSymBinders d.body ||
                      !sexprOnlyBound d.params d.body || !allDistinctStr d.params ||
                      d.params.any isSymOrStdin || d.name == "len" || own.contains d.name) with
                  | true => simp only [hbad, ↓reduceIte] at hfold; exact (evErr_ok' hfold).elim
                  | false =>
                    simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hfold
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false',
                      beq_eq_false_iff_ne] at hbad
                    obtain ⟨⟨⟨⟨⟨⟨hplen, hdNb⟩, hdOnly⟩, hdist⟩, hnoSymP⟩, hdLen⟩, hdOwn⟩ := hbad
                    have hdfNm : d.name = f := by
                      unfold findDef at hfd
                      have hs := List.find?_some hfd
                      exact beq_iff_eq.mp hs
                    obtain ⟨_, _, hckArgs, hfold⟩ := evBind_ok' hfold
                    obtain ⟨hcurInB, _⟩ := peelBytesOf_bounded hcurBd hcurNb hpc
                    obtain ⟨htgtInB, htgtInN⟩ := peelBytesOf_bounded htbB htbN hpt
                    simp only [sexprBounded, noSymBinders] at htgtInB htgtInN
                    have hargB : ∀ a ∈ argList, sexprBounded s.nvars [] a = true :=
                      sexprArgsToList_bounded htgtInB hsl
                    have hargN : ∀ a ∈ argList, noSymBinders a = true :=
                      sexprArgsToList_noSymBinders htgtInN hsl
                    have hsubB : ∀ p ∈ d.params.zip argList, sexprBounded s.nvars [] p.2 = true :=
                      fun p hp => hargB p.2 (List.of_mem_zip hp).2
                    have hsubN : ∀ p ∈ d.params.zip argList, noSymBinders p.2 = true :=
                      fun p hp => hargN p.2 (List.of_mem_zip hp).2
                    have hbodySubB : sexprBounded s.nvars [] (substSExpr (d.params.zip argList) [] d.body) = true := by
                      have h1 : sexprBounded s.nvars (d.params ++ []) d.body = true := by
                        rw [List.append_nil]; exact sexprOnlyBound_to_bounded hdOnly
                      have hmp : (d.params.zip argList).map Prod.fst = d.params := by
                        rw [List.map_fst_zip (Nat.le_of_eq hplen)]
                      rw [← hmp] at h1
                      exact sexprBounded_substSExpr hsubB [] d.body h1
                    have hbodySubN : noSymBinders (substSExpr (d.params.zip argList) [] d.body) = true :=
                      noSymBinders_substSExpr hsubN hdNb
                    cases hsub : substSExpr (d.params.zip argList) [] d.body with
                    | ifx condE thenE elseE =>
                      simp only [hsub] at hfold
                      rw [hsub] at hbodySubB hbodySubN
                      simp only [sexprBounded, noSymBinders, Bool.and_eq_true] at hbodySubB hbodySubN
                      obtain ⟨_, _, hcondOk, hfold⟩ := evBind_ok' hfold
                      let body0 := if branch then thenE else elseE
                      have hbody0B : sexprBounded s.nvars [] body0 = true := by
                        dsimp only [body0]; cases branch
                        · exact hbodySubB.2
                        · exact hbodySubB.1.2
                      have hbody0N : noSymBinders body0 = true := by
                        dsimp only [body0]; cases branch
                        · exact hbodySubN.2
                        · exact hbodySubN.1.2
                      have ⟨hs', hbody0Sound⟩ :
                          s' = { s with spans := newSpans } ∧
                          ∀ vi, Value defs (symEnv input ρ s.nvars) curInner vi →
                            Value defs (symEnv input ρ s.nvars) body0 vi := by
                        cases hlw : letW with
                        | none =>
                          simp only [hlw] at hfold
                          obtain ⟨_, _, hpure, hfold⟩ := evBind_ok' hfold
                          obtain ⟨rfl, _⟩ := evPure_ok' hpure
                          obtain ⟨_, _, heqOk, hfold⟩ := evBind_ok' hfold
                          obtain ⟨rfl, _⟩ := evPure_ok' hfold
                          exact ⟨rfl, fun vi hvi => specExprEq_sound hv1 hf body0 curInner hbody0B hcurInB heqOk vi hvi⟩
                        | some wRow =>
                          simp only [hlw] at hfold
                          change (match body0, some wRow with
                            | .letx lv (.bin "/" numE (.num k)) rest, some wRow =>
                              if !(0 < k) || !rowBounded s.nvars wRow || isSymOrStdin lv then do
                                let body1 ← evErr "exec-verify: invalid `efold` division witness"
                                specExprEq s.facts body1 curInner
                                pure { s with spans := newSpans }
                              else do
                                entail s.facts wRow
                                let numRow ← checkLinSExpr s.facts numE
                                entail s.facts (rowSub numRow (rowScale k wRow))
                                entail s.facts (rowSub (rowAdd (rowScale k wRow) (rowConst (k - 1))) numRow)
                                let body1 := substSExpr [(lv, rowToSExpr wRow)] [] rest
                                specExprEq s.facts body1 curInner
                                pure { s with spans := newSpans }
                            | b, none => do
                              specExprEq s.facts b curInner
                              pure { s with spans := newSpans }
                            | _, _ => do
                              let body1 ← evErr "exec-verify: `efold` let-witness mismatch"
                              specExprEq s.facts body1 curInner
                              pure { s with spans := newSpans }) arr _ = .ok (s', idx') at hfold
                          cases hb0 : body0 with
                          | letx lv rhs rest =>
                            cases rhs with
                            | bin op numE denE =>
                              cases denE with
                              | num k =>
                                by_cases hop : op = "/"
                                · subst hop
                                  simp only [hb0] at hfold
                                  rw [hb0] at hbody0B hbody0N
                                  simp only [sexprBounded, noSymBinders, Bool.and_eq_true] at hbody0B hbody0N
                                  cases hbadw : (!(0 < k) || !rowBounded s.nvars wRow || isSymOrStdin lv) with
                                  | true =>
                                    simp only [hbadw, ↓reduceIte] at hfold
                                    obtain ⟨_, _, herr, _⟩ := evBind_ok' hfold
                                    exact (evErr_ok' herr).elim
                                  | false =>
                                    simp only [hbadw, Bool.false_eq_true, ↓reduceIte] at hfold
                                    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hbadw
                                    obtain ⟨⟨hkPos, hwBd⟩, _⟩ := hbadw
                                    obtain ⟨_, _, hwNN, hfold⟩ := evBind_ok' hfold
                                    obtain ⟨numRow, _, hnumOk, hfold⟩ := evBind_ok' hfold
                                    obtain ⟨_, _, hlo, hfold⟩ := evBind_ok' hfold
                                    obtain ⟨_, _, hhi, hfold⟩ := evBind_ok' hfold
                                    obtain ⟨_, _, heqOk, hfold⟩ := evBind_ok' hfold
                                    obtain ⟨rfl, _⟩ := evPure_ok' hfold
                                    refine ⟨rfl, fun vi hvi => ?_⟩
                                    have hwNN' := entail_ok' hwNN hf
                                    have hlo' := entail_ok' hlo hf
                                    have hhi' := entail_ok' hhi hf
                                    rw [rowEval_sub', rowEval_scale'] at hlo'
                                    rw [rowEval_sub', rowEval_add', rowEval_scale', rowEval_const'] at hhi'
                                    obtain ⟨hnumV, _⟩ := checkLinSExpr_sound (defs := defs) hv1 hf hbody0B.1.1 hnumOk
                                    obtain ⟨hwB, _⟩ := rowToSExpr_bounded hwBd
                                    have hrestSubB : sexprBounded s.nvars [] (substSExpr [(lv, rowToSExpr wRow)] [] rest) = true := by
                                      have h1 : sexprBounded s.nvars ([(lv, rowToSExpr wRow)].map Prod.fst ++ []) rest = true := by
                                        simpa using hbody0B.2
                                      exact sexprBounded_substSExpr (fun p hp => by
                                        simp only [List.mem_singleton] at hp; rw [hp]; exact hwB) [] rest h1
                                    have hrestSubV := specExprEq_sound hv1 hf _ curInner hrestSubB hcurInB heqOk vi hvi
                                    have hwVal : Value defs (symEnv input ρ s.nvars) (rowToSExpr wRow) (.int (rowEval ρ wRow)) :=
                                      evalSpec_rowToSExpr hwBd hwNN'
                                    obtain ⟨fr, hfr⟩ := hrestSubV
                                    have hrestV : Value defs ((lv, .int (rowEval ρ wRow)) :: symEnv input ρ s.nvars) rest vi :=
                                      evalSpec_substSExpr_bwd defs s.nvars [(lv, rowToSExpr wRow)]
                                        (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hwB)
                                        (symEnv input ρ s.nvars)
                                        (fun x ex hx => by
                                          simp only [List.lookup] at hx
                                          cases hxl : (x == lv) with
                                          | true => rw [hxl] at hx; injection hx with he; subst he; exact ⟨_, hwVal⟩
                                          | false => rw [hxl] at hx; cases hx)
                                        fr [] (symEnv input ρ s.nvars) _ rest vi hbody0N.2
                                        (fun _ _ => rfl) (fun _ h => by simp at h)
                                        (fun x _ => by
                                          simp only [List.lookup]
                                          cases hxl : (x == lv) with
                                          | true =>
                                            intro vx hvx; have he := evalSpec_det hvx hwVal; subst he; rfl
                                          | false => rfl)
                                        hfr
                                    have hdivEq : rowEval ρ numRow / k = rowEval ρ wRow :=
                                      int_div_of_bounds hkPos hwNN' hlo' hhi'
                                    obtain ⟨fn, hfn'⟩ := hnumV; obtain ⟨f2, hf2⟩ := hrestV
                                    refine ⟨max (max fn 1 + 1) f2 + 1, ?_⟩
                                    have hnumK : evalSpec defs (max fn 1) (symEnv input ρ s.nvars) (.num k) = some (.int k) :=
                                      evalSpec_mono defs (Nat.le_max_right fn 1) _ (.num k) (.int k) (by simp [evalSpec, show 0 ≤ k by omega])
                                    have hfnM := evalSpec_mono defs (Nat.le_max_left fn 1) _ numE _ hfn'
                                    have hdivV : evalSpec defs (max fn 1 + 1) (symEnv input ρ s.nvars) (.bin "/" numE (.num k)) =
                                        some (.int (rowEval ρ wRow)) := by
                                      simp only [evalSpec, hfnM, hnumK]
                                      simp [binop, hkPos, hdivEq]
                                    simp only [evalSpec,
                                      evalSpec_mono defs (Nat.le_max_left (max fn 1 + 1) f2) _ _ _ hdivV,
                                      evalSpec_mono defs (Nat.le_max_right (max fn 1 + 1) f2) _ _ _ hf2]
                                · simp only [hb0] at hfold
                                  have hfail : (match SExpr.letx lv (SExpr.bin op numE (SExpr.num k)) rest, some wRow with
                                    | .letx lv (.bin "/" numE (.num k)) rest, some wRow =>
                                      if !(0 < k) || !rowBounded s.nvars wRow || isSymOrStdin lv then do
                                        let body1 ← evErr "exec-verify: invalid `efold` division witness"
                                        specExprEq s.facts body1 curInner
                                        pure { s with spans := newSpans }
                                      else do
                                        entail s.facts wRow
                                        let numRow ← checkLinSExpr s.facts numE
                                        entail s.facts (rowSub numRow (rowScale k wRow))
                                        entail s.facts (rowSub (rowAdd (rowScale k wRow) (rowConst (k - 1))) numRow)
                                        let body1 := substSExpr [(lv, rowToSExpr wRow)] [] rest
                                        specExprEq s.facts body1 curInner
                                        pure { s with spans := newSpans }
                                    | b, none => do
                                      specExprEq s.facts b curInner
                                      pure { s with spans := newSpans }
                                    | _, _ => do
                                      let body1 ← evErr "exec-verify: `efold` let-witness mismatch"
                                      specExprEq s.facts body1 curInner
                                      pure { s with spans := newSpans }) =
                                    (do
                                      let body1 ← evErr "exec-verify: `efold` let-witness mismatch"
                                      specExprEq s.facts body1 curInner
                                      pure { s with spans := newSpans }) := by simp [hop]
                                  rw [hfail] at hfold
                                  obtain ⟨_, _, herr, _⟩ := evBind_ok' hfold
                                  exact (evErr_ok' herr).elim
                              | _ =>
                                simp only [hb0] at hfold
                                obtain ⟨_, _, herr, _⟩ := evBind_ok' hfold
                                exact (evErr_ok' herr).elim
                            | _ =>
                              simp only [hb0] at hfold
                              obtain ⟨_, _, herr, _⟩ := evBind_ok' hfold
                              exact (evErr_ok' herr).elim
                          | _ =>
                            simp only [hb0] at hfold
                            obtain ⟨_, _, herr, _⟩ := evBind_ok' hfold
                            exact (evErr_ok' herr).elim
                      refine ⟨sz, curEx, newSpans, rfl, hs', htbB, htbN, fun v hvCur => ?_⟩
                      have hInner : ∀ vi, Value defs (symEnv input ρ s.nvars) curInner vi →
                          Value defs (symEnv input ρ s.nvars) (.call f targs) vi := by
                        intro vi hvi
                        have hbody0V := hbody0Sound vi hvi
                        have hcondV := checkSpecCond_sound (defs := defs) hv1 hf hbodySubB.1.1 hcondOk
                        obtain ⟨fc, hfc⟩ := hcondV; obtain ⟨fb, hfb⟩ := hbody0V
                        have hifV : Value defs (symEnv input ρ s.nvars) (substSExpr (d.params.zip argList) [] d.body) vi := by
                          rw [hsub]; refine ⟨max fc fb + 1, ?_⟩
                          simp only [evalSpec, evalSpec_mono defs (Nat.le_max_left fc fb) _ condE _ hfc]
                          cases branch <;> exact evalSpec_mono defs (Nat.le_max_right fc fb) _ _ vi hfb
                        obtain ⟨vs, hvsLen, ⟨fl, hfl⟩, hvsAll⟩ := sexprArgsToList_eval (defs := defs) hv1 hf htgtInB hsl hckArgs
                        obtain ⟨fif, hfif⟩ := hifV
                        have hdBodyApp : Value defs (d.params.zip vs ++ symEnv input ρ s.nvars) d.body vi :=
                          evalSpec_substSExpr_bwd defs s.nvars (d.params.zip argList) hsubB
                            (symEnv input ρ s.nvars)
                            (fun x ex hx => by
                              have hz := zip_lookup_distinct hdist hplen hvsLen x; rw [hx] at hz
                              obtain ⟨k, hk, rfl, _⟩ := hz; exact ⟨vs[k]'(by omega), hvsAll k hk⟩)
                            fif [] (symEnv input ρ s.nvars) (d.params.zip vs ++ symEnv input ρ s.nvars) d.body vi hdNb
                            (fun _ _ => rfl) (fun _ h => by simp at h)
                            (fun x _ => by
                              have hz := zip_lookup_distinct hdist hplen hvsLen x
                              cases hlx : (d.params.zip argList).lookup x with
                              | some ex =>
                                rw [hlx] at hz; obtain ⟨k, hk, rfl, hvx⟩ := hz
                                intro vy hvy; have he := evalSpec_det hvy (hvsAll k hk); subst he
                                rw [lookup_append_left, hvx]
                              | none =>
                                rw [hlx] at hz; rw [lookup_append_left, hz])
                            hfif
                        obtain ⟨fbd, hfbd⟩ := hdBodyApp
                        have hdBodyV : evalSpec defs fbd (d.params.zip vs) d.body = some vi := by
                          rw [← evalSpec_onlyBound defs fbd (d.params.zip vs ++ symEnv input ρ s.nvars)
                              (d.params.zip vs) d.params d.body hdOnly (fun x hx => by
                                rw [lookup_append_left]
                                have hps : x ∈ d.params := by
                                  clear hfbd
                                  generalize hdp : d.params = ps at hx ⊢; clear hdp
                                  induction ps with
                                  | nil => simp at hx
                                  | cons p ps ih =>
                                    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hx
                                    rcases hx with rfl | h2
                                    · exact List.mem_cons_self
                                    · exact List.mem_cons_of_mem _ (ih h2)
                                have hz := zip_lookup_distinct hdist hplen hvsLen x
                                have hsome1 : ((d.params.zip argList).lookup x).isSome = true :=
                                  lookup_zip_isSome hplen hps
                                cases hlx : (d.params.zip argList).lookup x with
                                | none => rw [hlx] at hsome1; simp at hsome1
                                | some a' => rw [hlx] at hz; obtain ⟨_, _, _, hvx⟩ := hz; rw [hvx])]
                          exact hfbd
                        refine ⟨max fl fbd + 1, ?_⟩
                        have hflen : (f == "len") = false := by rw [← hdfNm]; exact beq_false_of_ne hdLen
                        have hfown : own.contains f = false := by rw [← hdfNm]; exact hdOwn
                        simp only [evalSpec,
                          evalList_mono (fun e' v' => evalSpec_mono defs (Nat.le_max_left fl fbd) _ e' v') targs vs hfl,
                          hflen, Bool.false_eq_true, ↓reduceIte, hfown, hfd,
                          show (d.params.length == vs.length) = true by rw [hplen, hvsLen, beq_self_eq_true]]
                        exact evalSpec_mono defs (Nat.le_max_right fl fbd) _ d.body vi hdBodyV
                      cases peel with
                      | false =>
                        simp only [peelBytesOfExpr, Bool.not_false, ↓reduceIte, Option.some.injEq] at hpc hpt
                        subst hpc; subst hpt; exact hInner v hvCur
                      | true =>
                        cases curEx with
                        | call fc ac =>
                          cases ac with
                          | cons ci ac2 =>
                            cases ac2 with
                            | nil =>
                              by_cases hfc : fc = "bytes_of"
                              · subst hfc
                                simp only [peelBytesOfExpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpc
                                subst hpc
                                cases targetEx with
                                | call ft at_ =>
                                  cases at_ with
                                  | cons ti at2 =>
                                    cases at2 with
                                    | nil =>
                                      by_cases hft : ft = "bytes_of"
                                      · subst hft
                                        simp only [peelBytesOfExpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpt
                                        subst hpt
                                        obtain ⟨ff, hff⟩ := hvCur
                                        cases ff with
                                        | zero => simp [evalSpec] at hff
                                        | succ ff =>
                                          simp only [evalSpec, evalList] at hff
                                          cases hciV : evalSpec defs ff (symEnv input ρ s.nvars) ci with
                                          | none => simp [hciV] at hff
                                          | some vi =>
                                            simp only [hciV] at hff
                                            obtain ⟨ft', hft'⟩ := hInner vi ⟨ff, hciV⟩
                                            refine ⟨ft' + 1, ?_⟩
                                            simp only [evalSpec, evalList, hft']; exact hff
                                      · unfold peelBytesOfExpr at hpt; simp [hft] at hpt
                                    | _ => simp [peelBytesOfExpr] at hpt
                                  | _ => simp [peelBytesOfExpr] at hpt
                                | _ => simp [peelBytesOfExpr] at hpt
                              · unfold peelBytesOfExpr at hpc; simp [hfc] at hpc
                            | _ => simp [peelBytesOfExpr] at hpc
                          | _ => simp [peelBytesOfExpr] at hpc
                        | _ => simp [peelBytesOfExpr] at hpc
                    | num _ | name _ | bin _ _ _ | index _ _ | call _ _ | list _ | nil | cons _ _ | letx _ _ _
                    | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
                      simp only [hsub] at hfold; exact (evErr_ok' hfold).elim
          | num _ | name _ | bin _ _ _ | ifx _ _ _ | index _ _ | list _ | nil | cons _ _ | letx _ _ _
          | each _ _ _ _ | slice _ _ _ | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
            simp only [hpc, hpt] at hfold; exact (evErr_ok' hfold).elim


/-- Substituting `valsToSub vals` into a loop-place `.specBytes` expression transfers `Value`
from `symEnv input ρ sNvars` to `symEnv input ρ' plNvars`. -/
theorem substSExpr_vals_sound {defs : List Def} {input : List Byte} {ρ ρ' : Nat → Int}
    {sNvars plNvars : Nat} {vals : List (Nat × Row)} {ex : SExpr} {v : Val}
    (hb : sexprBounded plNvars [] ex = true) (hnb : noSymBinders ex = true)
    (hvalsB : ∀ p ∈ vals, p.1 < plNvars ∧ rowBounded sNvars p.2 = true ∧ 0 ≤ rowEval ρ p.2)
    (hρ' : ∀ j < plNvars, ρ' j = match vals.lookup j with | some r => rowEval ρ r | none => ρ j)
    (hge : ∀ j < plNvars, vals.lookup j = none → j < sNvars)
    (hv : Value defs (symEnv input ρ sNvars) (substSExpr (valsToSub vals) [] ex) v) :
    Value defs (symEnv input ρ' plNvars) ex v := by
  have hsubLookup : ∀ x, (valsToSub vals).lookup x =
      match parseSymVar x with
      | some j => (vals.lookup j).map rowToSExpr
      | none => none := by
    intro x; unfold valsToSub
    clear hvalsB hρ' hge hv
    induction vals with
    | nil => cases parseSymVar x <;> rfl
    | cons p ps ih =>
      rcases p with ⟨j, r⟩
      simp only [List.map_cons, List.lookup]
      cases hxj : (x == symVarName j) with
      | true =>
        have heq := beq_iff_eq.mp hxj; subst heq; rw [parseSymVar_symVarName]; simp
      | false =>
        cases hp : parseSymVar x with
        | none => rw [ih, hp]
        | some j' =>
          have hne : (j' == j) = false := by
            cases h : (j' == j)
            · rfl
            · have heq := beq_iff_eq.mp h; subst heq
              have hxe := parseSymVar_eq hp; rw [hxe, beq_self_eq_true] at hxj; cases hxj
          simp only [hne]; rw [ih, hp]
  have hsubB : ∀ p ∈ valsToSub vals, sexprBounded sNvars [] p.2 = true := by
    intro p hp; unfold valsToSub at hp
    obtain ⟨⟨j, r⟩, hmem, rfl⟩ := List.mem_map.mp hp
    exact (rowToSExpr_bounded (hvalsB (j, r) hmem).2.1).1
  obtain ⟨f, hf⟩ := hv
  have hApp : Value defs (symEnv input ρ' plNvars ++ symEnv input ρ sNvars) ex v :=
    evalSpec_substSExpr_bwd defs sNvars (valsToSub vals) hsubB (symEnv input ρ sNvars)
      (fun x ex' hx => by
        have hmem := lookup_mem_pair hx; unfold valsToSub at hmem
        obtain ⟨⟨j, r⟩, hm, heq⟩ := List.mem_map.mp hmem
        injection heq with _ hre; subst hre
        obtain ⟨_, hrb, hrnn⟩ := hvalsB (j, r) hm
        exact ⟨.int (rowEval ρ r), evalSpec_rowToSExpr hrb hrnn⟩)
      f [] (symEnv input ρ sNvars) (symEnv input ρ' plNvars ++ symEnv input ρ sNvars) ex v hnb
      (fun _ _ => rfl) (fun _ h => by simp at h)
      (fun x _ => by
        rw [hsubLookup x]
        cases hp : parseSymVar x with
        | none =>
          rw [lookup_append_left]
          by_cases hst : x = "stdin"
          · subst hst; simp [symEnv_lookup_stdin]
          · have hnone : (symEnv input ρ' plNvars).lookup x = none := by
              unfold symEnv; simp only [List.lookup, beq_false_of_ne hst]
              clear hsubLookup hsubB hvalsB hρ' hge hf
              generalize hrg : List.range plNvars = rg; clear hrg
              induction rg with
              | nil => rfl
              | cons k ks ih =>
                simp only [List.map_cons, List.lookup]
                have hne : (x == symVarName k) = false := by
                  cases h : (x == symVarName k)
                  · rfl
                  · have heq := beq_iff_eq.mp h; rw [heq, parseSymVar_symVarName] at hp; cases hp
                simp [hne, ih]
            rw [hnone]
        | some j =>
          dsimp only
          have hxe := parseSymVar_eq hp; subst hxe
          cases hlu : vals.lookup j with
          | none =>
            dsimp only [Option.map]; rw [lookup_append_left]
            by_cases hj : j < plNvars
            · rw [symEnv_lookup_var input ρ' hj, hρ' j hj, hlu, symEnv_lookup_var input ρ (hge j hj hlu)]
            · have hnone : (symEnv input ρ' plNvars).lookup (symVarName j) = none := by
                unfold symEnv; simp only [List.lookup, beq_false_of_ne (symVarName_ne_stdin j)]
                have hnot : j ∉ List.range plNvars := by simp [List.mem_range, hj]
                clear hsubLookup hsubB hvalsB hρ' hge hf
                generalize hrg : List.range plNvars = rg at hnot ⊢; clear hrg
                induction rg with
                | nil => rfl
                | cons k ks ih =>
                  simp only [List.map_cons, List.lookup]
                  have hne : (symVarName j == symVarName k) = false := by
                    cases h : (symVarName j == symVarName k)
                    · rfl
                    · have heq := symVarName_inj (beq_iff_eq.mp h); subst heq; exact (hnot List.mem_cons_self).elim
                  simp [hne, ih (fun hm => hnot (List.mem_cons_of_mem _ hm))]
              rw [hnone]
          | some r =>
            dsimp only [Option.map]
            intro vx hvx
            have hmem : (j, r) ∈ vals := by
              clear hsubLookup hsubB hvalsB hρ' hge hf
              induction vals with
              | nil => simp [List.lookup] at hlu
              | cons q qs ih =>
                rcases q with ⟨k, val⟩; simp only [List.lookup] at hlu
                cases hjk : (j == k) with
                | true =>
                  rw [hjk] at hlu; injection hlu with hv'; subst hv'
                  have hk := beq_iff_eq.mp hjk; subst hk; exact List.mem_cons_self
                | false => rw [hjk] at hlu; exact List.mem_cons_of_mem _ (ih hlu)
            obtain ⟨hjLt, hrb, hrnn⟩ := hvalsB (j, r) hmem
            have hrv := evalSpec_rowToSExpr (defs := defs) (input := input) hrb hrnn
            have heq := evalSpec_det hvx hrv; subst heq
            rw [lookup_append_left, symEnv_lookup_var input ρ' hjLt, hρ' j hjLt, hlu])
      hf
  obtain ⟨f2, hf2⟩ := hApp
  refine ⟨f2, (evalSpec_env_agree defs f2 _ _ [] plNvars ex hb ?_).symm.trans hf2⟩
  intro x hx
  simp only [List.contains_nil, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hx
  rw [lookup_append_left]
  rcases hx with rfl | hp
  · simp [symEnv_lookup_stdin]
  · cases hpv : parseSymVar x with
    | none => simp [hpv] at hp
    | some j =>
      simp only [hpv, decide_eq_true_eq] at hp
      rw [parseSymVar_eq hpv, symEnv_lookup_var input ρ' hp]

end SoundExecFold

end Ode
