import SoundTop
import Reader

/-!
Fuel-free structural evaluator `evalBody`, `Oracle`, `onNat`/`onBytes` combinators,
`.letx` support, and `Value.each` comprehension helper for `examples/verifier/arith256/`.
-/

namespace Arith256Eval
open Ode

deriving instance DecidableEq for Ode.Def

abbrev Oracle := String → List Val → Option Val

def OracleOk (ds : List Def) (F : Oracle) : Prop :=
  ∀ f vs val, (f == "len") = false → F f vs = some val →
    ∀ env args, Values ds env args vs → Value ds env (.call f args) val

def emptyOracle : Oracle := fun _ _ => none

theorem emptyOracle_ok (ds : List Def) : OracleOk ds emptyOracle :=
  fun _ _ _ _ h => nomatch h

def ext (F : Oracle) (name : String) (g : List Val → Option Val) : Oracle :=
  fun f vs => if f = name then g vs else F f vs

theorem ext_ok {ds : List Def} {F : Oracle} {name : String} {g : List Val → Option Val}
    (hF : OracleOk ds F)
    (hg : ∀ vs val, g vs = some val →
      ∀ env args, Values ds env args vs → Value ds env (.call name args) val) :
    OracleOk ds (ext F name g) := by
  intro f vs val hlen h env args hargs
  unfold ext at h
  by_cases hfn : f = name
  · subst hfn; rw [ite_eq_left_iff.mpr fun h0 => absurd rfl h0] at h; exact hg vs val h env args hargs
  · rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hfn] at h; exact hF f vs val hlen h env args hargs

mutual
def evalBody (F : Oracle) (env : List (String × Val)) : SExpr → Option Val
  | .num k => if 0 ≤ k then some (.int k) else none
  | .name x => env.lookup x
  | .bin op x y =>
    match evalBody F env x, evalBody F env y with
    | some vx, some vy => binop op vx vy
    | _, _ => none
  | .ifx cond x y =>
    match evalBody F env cond with
    | some (.bool true) => evalBody F env x
    | some (.bool false) => evalBody F env y
    | _ => none
  | .index a i =>
    match evalBody F env a, evalBody F env i with
    | some (.list l), some (.int k) => if 0 ≤ k then l[k.toNat]? else none
    | _, _ => none
  | .letx x e rest =>
    match evalBody F env e with
    | some v => evalBody F ((x, v) :: env) rest
    | none => none
  | .call f args =>
    match evalBodyArgs F env args with
    | none => none
    | some vs =>
      if f == "len" then
        match vs with
        | [.list l] => some (.int l.length)
        | _ => none
      else F f vs
  | _ => none

def evalBodyArgs (F : Oracle) (env : List (String × Val)) : SExpr → Option (List Val)
  | .nil => some []
  | .cons a rest =>
    match evalBody F env a, evalBodyArgs F env rest with
    | some va, some vs => some (va :: vs)
    | _, _ => none
  | _ => none
end

mutual
theorem evalBody_sound {ds : List Def} {F : Oracle} (hF : OracleOk ds F)
    {env : List (String × Val)} :
    ∀ {e : SExpr} {val : Val}, evalBody F env e = some val → Value ds env e val
  | .num k, val, h => by
    dsimp only [evalBody] at h
    split at h
    · rename_i hk; injection h with h; subst h; exact Value.num hk
    · contradiction
  | .name x, val, h => Value.name h
  | .bin op x y, val, h => by
    dsimp only [evalBody] at h
    cases hx : evalBody F env x with
    | none => rw [hx] at h; contradiction
    | some vx =>
      rw [hx] at h
      cases hy : evalBody F env y with
      | none => rw [hy] at h; contradiction
      | some vy =>
        rw [hy] at h
        exact Value.bin (evalBody_sound hF hx) (evalBody_sound hF hy) h
  | .ifx cond x y, val, h => by
    dsimp only [evalBody] at h
    cases hc : evalBody F env cond with
    | none => rw [hc] at h; contradiction
    | some vc =>
      rw [hc] at h
      cases vc with
      | bool b =>
        cases b with
        | true => exact (Value.ifx (evalBody_sound hF hc) _).mpr (evalBody_sound hF h)
        | false => exact (Value.ifx (evalBody_sound hF hc) _).mpr (evalBody_sound hF h)
      | _ => contradiction
  | .index a i, val, h => by
    dsimp only [evalBody] at h
    cases ha : evalBody F env a with
    | none => rw [ha] at h; dsimp only at h; contradiction
    | some va =>
      rw [ha] at h
      cases hi : evalBody F env i with
      | none => rw [hi] at h; cases va <;> contradiction
      | some vi =>
        rw [hi] at h
        cases va with
        | list l =>
          cases vi with
          | int k =>
            dsimp only at h
            split at h
            · rename_i hk
              obtain ⟨f1, h1⟩ := evalBody_sound hF ha
              obtain ⟨f2, h2⟩ := evalBody_sound hF hi
              refine ⟨max f1 f2 + 1, ?_⟩
              simp only [evalSpec]
              rw [evalSpec_mono ds f1 h1 _ (Nat.le_max_left _ _),
                  evalSpec_mono ds f2 h2 _ (Nat.le_max_right _ _)]
              simp [hk, h]
            · contradiction
          | _ => dsimp only at h; contradiction
        | _ => dsimp only at h; contradiction
  | .letx x e rest, val, h => by
    dsimp only [evalBody] at h
    cases he : evalBody F env e with
    | none => rw [he] at h; contradiction
    | some v =>
      rw [he] at h; dsimp only at h
      obtain ⟨f1, h1⟩ := evalBody_sound hF he
      obtain ⟨f2, h2⟩ := evalBody_sound hF h
      refine ⟨max f1 f2 + 1, ?_⟩
      simp only [evalSpec]
      rw [evalSpec_mono ds f1 h1 _ (Nat.le_max_left _ _)]
      exact evalSpec_mono ds f2 h2 _ (Nat.le_max_right _ _)
  | .call f args, val, h => by
    dsimp only [evalBody] at h
    cases hargs : evalBodyArgs F env args with
    | none => rw [hargs] at h; dsimp only at h; contradiction
    | some vs =>
      rw [hargs] at h; dsimp only at h
      have hvs := evalBodyArgs_sound hF hargs
      by_cases hlen : (f == "len") = true
      · rw [ite_eq_left_iff.mpr fun h0 => absurd hlen h0] at h
        have hf : f = "len" := beq_iff_eq.mp hlen
        subst hf
        cases vs with
        | cons x xs =>
          cases xs with
          | nil =>
            cases x with
            | list l =>
              injection h with hv; subst hv
              obtain ⟨f1, h1⟩ := hvs
              refine ⟨f1 + 1, ?_⟩
              simp only [evalSpec, h1, beq_self_eq_true, ↓reduceIte]
            | _ => simp at h
          | cons _ _ => simp at h
        | nil => simp at h
      · have hlf : (f == "len") = false := Bool.eq_false_iff.mpr hlen
        rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hlen] at h
        exact hF f vs val hlf h env args hvs
  | .list _, _, h | .nil, _, h | .cons _ _, _, h | .each _ _ _ _, _, h
  | .slice _ _ _, _, h | .withx _ _, _, h | .record _ _, _, h | .field _ _, _, h
  | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by
    dsimp only [evalBody] at h; contradiction

theorem evalBodyArgs_sound {ds : List Def} {F : Oracle} (hF : OracleOk ds F)
    {env : List (String × Val)} :
    ∀ {args : SExpr} {vs : List Val}, evalBodyArgs F env args = some vs → Values ds env args vs
  | .nil, vs, h => by
    dsimp only [evalBodyArgs] at h; injection h with h; subst h; exact ⟨1, rfl⟩
  | .cons a rest, vs, h => by
    dsimp only [evalBodyArgs] at h
    cases ha : evalBody F env a with
    | none => rw [ha] at h; contradiction
    | some va =>
      rw [ha] at h
      cases hr : evalBodyArgs F env rest with
      | none => rw [hr] at h; contradiction
      | some vr =>
        rw [hr] at h; injection h with h; subst h
        obtain ⟨f1, h1⟩ := evalBody_sound hF ha
        obtain ⟨f2, h2⟩ := evalBodyArgs_sound hF hr
        refine ⟨max f1 f2, ?_⟩
        simp only [evalList]
        rw [evalSpec_mono ds f1 h1 _ (Nat.le_max_left _ _),
            evalList_mono (fun a v hv => evalSpec_mono ds f2 hv (max f1 f2) (Nat.le_max_right _ _)) rest h2]
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h | .index _ _, _, h
  | .call _ _, _, h | .list _, _, h | .letx _ _ _, _, h | .each _ _ _ _, _, h
  | .slice _ _ _, _, h | .withx _ _, _, h | .record _ _, _, h | .field _ _, _, h
  | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by
    dsimp only [evalBodyArgs] at h; contradiction
end

/-! ## Combinators -/

def onNat : Val → (Nat → Option Val) → Option Val
  | .int k, f => if 0 ≤ k then f k.toNat else none
  | _, _ => none

def onBytes : Val → (List Nat → Option Val) → Option Val
  | .list xs, f =>
    let rec go : List Val → Option (List Nat)
      | [] => some []
      | .int k :: rest => if 0 ≤ k then (go rest).map (k.toNat :: ·) else none
      | _ :: _ => none
    (go xs).bind f
  | _, _ => none

theorem onNat_eq (n : Nat) (f : Nat → Option Val) : onNat (.int n) f = f n := by
  simp [onNat]

theorem onNat_elim {v : Val} {f : Nat → Option Val} {res : Val}
    (h : onNat v f = some res) : ∃ n : Nat, v = .int n ∧ f n = some res := by
  cases v with
  | int k =>
    dsimp only [onNat] at h
    split at h
    · rename_i hk; refine ⟨k.toNat, ?_, h⟩; congr 1; omega
    · contradiction
  | _ => dsimp only [onNat] at h; contradiction

theorem onBytes_go_bytes : ∀ bs : List Nat,
    onBytes.go (bs.map fun (b : Nat) => Val.int b) = some bs
  | [] => rfl
  | b :: bs => by simp [onBytes.go, onBytes_go_bytes bs]

theorem onBytes_eq (bs : List Nat) (f : List Nat → Option Val) :
    onBytes (Val.bytes bs) f = f bs := by
  simp [onBytes, Val.bytes, onBytes_go_bytes]

theorem onBytes_go_elim : ∀ {xs : List Val} {bs : List Nat},
    onBytes.go xs = some bs → xs = bs.map fun (b : Nat) => Val.int b
  | [], bs, h => by simp [onBytes.go] at h; subst h; rfl
  | .int k :: rest, bs, h => by
    unfold onBytes.go at h
    split at h
    · rename_i hk
      cases hr : onBytes.go rest with
      | none => rw [hr] at h; simp at h
      | some br =>
        rw [hr] at h; simp at h; subst h
        simp only [List.map_cons, onBytes_go_elim hr, Int.toNat_of_nonneg hk]
    · contradiction
  | .bool _ :: _, _, h | .list _ :: _, _, h | .record _ :: _, _, h => by
    unfold onBytes.go at h; contradiction

theorem onBytes_elim {v : Val} {f : List Nat → Option Val} {res : Val}
    (h : onBytes v f = some res) : ∃ bs : List Nat, v = Val.bytes bs ∧ f bs = some res := by
  cases v with
  | list xs =>
    dsimp only [onBytes] at h
    cases hg : onBytes.go xs with
    | none => rw [hg] at h; simp at h
    | some bs =>
      rw [hg] at h; simp only [Option.bind_some] at h
      exact ⟨bs, congrArg Val.list (onBytes_go_elim hg), h⟩
  | _ => dsimp only [onBytes] at h; contradiction

theorem bytes_inj : ∀ {a b : List Nat}, Val.bytes a = Val.bytes b → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have hl : Val.int x :: xs.map (fun (b : Nat) => Val.int b) = Val.int y :: ys.map (fun (b : Nat) => Val.int b) :=
      Val.list.inj h
    injection hl with hxy hrest
    have hx : x = y := Int.ofNat_inj.mp (Val.int.inj hxy)
    have hxs : xs = ys := bytes_inj (congrArg Val.list hrest)
    rw [hx, hxs]
  | [], _ :: _, h | _ :: _, [], h => by have hl := Val.list.inj h; contradiction

/-! ## `evalBody` step lemmas -/

theorem eb_num {F env} (k : Nat) : evalBody F env (.num k) = some (.int k) := by
  simp [evalBody]

theorem eb_let {F env x e rest v res}
    (he : evalBody F env e = some v) (hr : evalBody F ((x, v) :: env) rest = some res) :
    evalBody F env (.letx x e rest) = some res := by
  simp only [evalBody, he, hr]

theorem eb_nil {F env} : evalBodyArgs F env .nil = some [] := rfl

theorem eb_cons {F env a rest va vr}
    (ha : evalBody F env a = some va) (hr : evalBodyArgs F env rest = some vr) :
    evalBodyArgs F env (.cons a rest) = some (va :: vr) := by
  simp only [evalBodyArgs, ha, hr]

theorem eb_call {F env f args vs val} (hlen : (f == "len") = false)
    (ha : evalBodyArgs F env args = some vs) (hf : F f vs = some val) :
    evalBody F env (.call f args) = some val := by
  simp only [evalBody, ha, hlen, Bool.false_eq_true, ↓reduceIte, hf]

theorem eb_len {F env a bs} (ha : evalBody F env a = some (Val.bytes bs)) :
    evalBody F env (.call "len" (.cons a .nil)) = some (.int bs.length) := by
  simp [evalBody, evalBodyArgs, ha, Val.bytes]

theorem eb_idx {F env a i} {bs : List Nat} {k : Nat} (ha : evalBody F env a = some (Val.bytes bs))
    (hi : evalBody F env i = some (.int k)) (hk : k < bs.length) :
    evalBody F env (.index a i) = some (.int (bs[k]'hk)) := by
  have hk' : k < (bs.map fun (b : Nat) => Val.int b).length := by simpa using hk
  simp only [evalBody, ha, hi, Val.bytes, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
    List.getElem?_eq_getElem hk', List.getElem_map]

theorem eb_add {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "+" x y) = some (.int ((i + j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop]

theorem eb_sub {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) (hji : j ≤ i) :
    evalBody F env (.bin "-" x y) = some (.int ((i - j : Nat) : Int)) := by
  simp only [evalBody, hx, hy, binop]
  have hle : (j : Int) ≤ (i : Int) := Int.ofNat_le.mpr hji
  simp [hle]; omega

theorem eb_mul {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "*" x y) = some (.int ((i * j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop]

theorem eb_div {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) (hj : j ≠ 0) :
    evalBody F env (.bin "/" x y) = some (.int ((i / j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, hj, Int.natCast_ediv]

theorem eb_mod {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) (hj : j ≠ 0) :
    evalBody F env (.bin "%" x y) = some (.int ((i % j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, hj, Int.natCast_emod]

theorem eb_eq {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "==" x y) = some (.bool (decide (i = j))) := by
  have h : ((i : Int) == (j : Int)) = decide (i = j) :=
    Bool.eq_iff_iff.mpr (by simp [Int.ofNat_inj])
  simp [evalBody, hx, hy, binop, h]

theorem eb_ne {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "!=" x y) = some (.bool (decide (i ≠ j))) := by
  have h : ((i : Int) != (j : Int)) = decide (i ≠ j) :=
    Bool.eq_iff_iff.mpr (by simp [bne, Int.ofNat_inj])
  simp [evalBody, hx, hy, binop, h]

theorem eb_lt {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "<" x y) = some (.bool (decide (i < j))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_le {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "<=" x y) = some (.bool (decide (i ≤ j))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_gt {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin ">" x y) = some (.bool (decide (i > j))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_ge {F env x y} {i j : Nat} (hx : evalBody F env x = some (.int i))
    (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin ">=" x y) = some (.bool (decide (i ≥ j))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_or {F env c1 c2} {p q : Prop} [Decidable p] [Decidable q]
    (h1 : evalBody F env c1 = some (.bool (decide p)))
    (h2 : ¬ p → evalBody F env c2 = some (.bool (decide q))) :
    evalBody F env (.ifx c1 (.bin "==" (.num 0) (.num 0)) c2) = some (.bool (decide (p ∨ q))) := by
  by_cases hp : p
  · simp [evalBody, h1, hp, binop]
  · simp [evalBody, h1, hp, h2 hp]

theorem eb_and {F env c1 c2} {p q : Prop} [Decidable p] [Decidable q]
    (h1 : evalBody F env c1 = some (.bool (decide p)))
    (h2 : p → evalBody F env c2 = some (.bool (decide q))) :
    evalBody F env (.ifx c1 c2 (.bin "==" (.num 0) (.num 1))) = some (.bool (decide (p ∧ q))) := by
  by_cases hp : p
  · simp [evalBody, h1, hp, h2 hp]
  · simp [evalBody, h1, hp, binop]

theorem eb_ite_prop {F env c t e} {p : Prop} [Decidable p] {vt ve : Val}
    (hc : evalBody F env c = some (.bool (decide p)))
    (ht : p → evalBody F env t = some vt)
    (he : ¬ p → evalBody F env e = some ve) :
    evalBody F env (.ifx c t e) = some (if p then vt else ve) := by
  by_cases hp : p
  · simp [evalBody, hc, hp, ht hp]
  · simp [evalBody, hc, hp, he hp]

theorem eb_ite_nat {F env c t e} {p : Prop} [Decidable p] {nt ne : Nat}
    (hc : evalBody F env c = some (.bool (decide p)))
    (ht : p → evalBody F env t = some (.int nt))
    (he : ¬ p → evalBody F env e = some (.int ne)) :
    evalBody F env (.ifx c t e) = some (.int (if p then nt else ne)) := by
  by_cases hp : p
  · simp [evalBody, hc, hp, ht hp]
  · simp [evalBody, hc, hp, he hp]

theorem val_each_one {ds : List Def} {env : List (String × Val)} {e : SExpr} {x : String} {v : Nat}
    (he : Value ds ((x, .int 0) :: env) e (.int v)) :
    Value ds env (.each e x (.num 0) (.num 1)) (Val.bytes [v]) := by
  obtain ⟨f, hf⟩ := he
  refine ⟨f + 2, ?_⟩
  have hf' := evalSpec_mono ds f hf (f + 1) (by omega)
  have h0 : evalSpec ds (f + 1) env (.num 0) = some (.int 0) := by simp [evalSpec]
  have h1 : evalSpec ds (f + 1) env (.num 1) = some (.int 1) := by simp [evalSpec]
  have heq : evalSpec ds (f + 2) env (.each e x (.num 0) (.num 1)) =
      match evalSpec ds (f + 1) env (.num 0), evalSpec ds (f + 1) env (.num 1) with
      | some (.int lo), some (.int hi) =>
        (evalEach (fun i => evalSpec ds (f + 1) ((x, .int i) :: env) e) (hi - lo).toNat lo).map .list
      | _, _ => none := rfl
  rw [heq, h0, h1]
  change (evalEach (fun i => evalSpec ds (f + 1) ((x, .int i) :: env) e) 1 0).map .list = some (Val.bytes [v])
  simp [evalEach, hf', Val.bytes]

end Arith256Eval
