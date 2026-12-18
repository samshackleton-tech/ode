import SoundTop
import Reader

/-!
Shared fuel-free structural evaluator `evalBody`, `Oracle`, `onNat`/`onBytes`
combinators, and `Value.each` comprehension helper for `examples/gate/`.
-/

namespace GateEval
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
              obtain ⟨fl, hfl⟩ := hvs
              refine ⟨fl + 1, ?_⟩
              simp [evalSpec, hfl]
            | _ => simp at h
          | cons _ _ => simp at h
        | nil => simp at h
      · have hlenF : (f == "len") = false := by cases h' : (f == "len") <;> simp_all
        rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hlen] at h
        exact hF f vs val hlenF h env args hvs
  | .list _, _, h | .nil, _, h | .cons _ _, _, h | .letx _ _ _, _, h
  | .each _ _ _ _, _, h | .slice _ _ _, _, h | .withx _ _, _, h
  | .record _ _, _, h | .field _ _, _, h | .theNumber _ _ _ _ _, _, h
  | .thePower _ _ _, _, h => by dsimp only [evalBody] at h; contradiction

theorem evalBodyArgs_sound {ds : List Def} {F : Oracle} (hF : OracleOk ds F)
    {env : List (String × Val)} :
    ∀ {args : SExpr} {vs : List Val}, evalBodyArgs F env args = some vs → Values ds env args vs
  | .nil, vs, h => by dsimp only [evalBodyArgs] at h; injection h with h; subst h; exact Values.nil
  | .cons a rest, vs, h => by
    dsimp only [evalBodyArgs] at h
    cases ha : evalBody F env a with
    | none => rw [ha] at h; contradiction
    | some va =>
      rw [ha] at h
      cases hr : evalBodyArgs F env rest with
      | none => rw [hr] at h; contradiction
      | some vr =>
        rw [hr] at h; injection h with hv; subst hv
        exact Values.cons (evalBody_sound hF ha) (evalBodyArgs_sound hF hr)
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h
  | .index _ _, _, h | .call _ _, _, h | .list _, _, h | .letx _ _ _, _, h
  | .each _ _ _ _, _, h | .slice _ _ _, _, h | .withx _ _, _, h
  | .record _ _, _, h | .field _ _, _, h | .theNumber _ _ _ _ _, _, h
  | .thePower _ _ _, _, h => by dsimp only [evalBodyArgs] at h; contradiction
end

/-! ## Comprehension helper for `[e for x in 0..N]` -/

private theorem evalEach_mono {ds : List Def} {env : List (String × Val)} {e : SExpr} {x : String} :
    ∀ (k : Nat) (lo : Int) (f1 f2 : Nat) (vs : List Val),
      f1 ≤ f2 →
      evalEach (fun i => evalSpec ds f1 ((x, .int i) :: env) e) k lo = some vs →
      evalEach (fun i => evalSpec ds f2 ((x, .int i) :: env) e) k lo = some vs
  | 0, _, _, _, _, _, h => h
  | k + 1, lo, f1, f2, vs, hle, h => by
    simp only [evalEach] at h ⊢
    cases h1 : evalSpec ds f1 ((x, .int lo) :: env) e with
    | none => rw [h1] at h; contradiction
    | some v =>
      rw [h1] at h
      rw [evalSpec_mono ds f1 h1 f2 hle]
      cases h2 : evalEach (fun i => evalSpec ds f1 ((x, .int i) :: env) e) k (lo + 1) with
      | none => rw [h2] at h; contradiction
      | some rest =>
        rw [h2] at h
        rw [evalEach_mono k (lo + 1) f1 f2 rest hle h2]
        exact h

private theorem evalEach_of_values {ds : List Def} {env : List (String × Val)}
    {e : SExpr} {x : String} :
    ∀ (k : Nat) (lo : Nat) (fn : Nat → Val),
      (∀ i < k, Value ds ((x, .int (lo + i : Nat)) :: env) e (fn (lo + i))) →
      ∃ fuel, evalEach (fun i => evalSpec ds fuel ((x, .int i) :: env) e) k (lo : Int) =
        some ((List.range k).map fun i => fn (lo + i))
  | 0, _, _, _ => ⟨0, rfl⟩
  | k + 1, lo, fn, hall => by
    obtain ⟨f0, hf0⟩ := hall 0 (by omega)
    have hrest : ∀ i < k, Value ds ((x, .int ((lo + 1) + i : Nat)) :: env) e (fn ((lo + 1) + i)) := by
      intro i hi
      have h := hall (i + 1) (by omega)
      have heq : lo + (i + 1) = (lo + 1) + i := by omega
      rw [heq] at h; exact h
    obtain ⟨f1, hf1⟩ := evalEach_of_values k (lo + 1) fn hrest
    refine ⟨max f0 f1, ?_⟩
    simp only [evalEach]
    have hf0' : evalSpec ds (max f0 f1) ((x, .int (lo : Int)) :: env) e = some (fn lo) := by
      have h := evalSpec_mono ds f0 hf0 (max f0 f1) (Nat.le_max_left f0 f1)
      simpa using h
    have hf1' : evalEach (fun i => evalSpec ds (max f0 f1) ((x, .int i) :: env) e) k ((lo : Int) + 1) =
        some ((List.range k).map fun i => fn (lo + 1 + i)) := by
      have h := evalEach_mono k ((lo + 1 : Nat) : Int) f1 (max f0 f1) _ (Nat.le_max_right f0 f1) hf1
      simpa [Int.natCast_add] using h
    rw [hf0', hf1']
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2; apply List.map_congr_left; intro i _; congr 1; omega

/-- Evaluate `[e for x in 0..N]` into `Val.bytes ((List.range N).map fn)` when each element evaluates. -/
theorem value_each_bytes {ds : List Def} {env : List (String × Val)}
    {e : SExpr} {x : String} (N : Nat) (fn : Nat → Nat)
    (hall : ∀ i < N, Value ds ((x, .int i) :: env) e (.int (fn i))) :
    Value ds env (.each e x (.num 0) (.num N)) (.bytes ((List.range N).map fn)) := by
  have hall' : ∀ i < N, Value ds ((x, .int (0 + i : Nat)) :: env) e (.int (fn (0 + i))) := by
    intro i hi; simpa using hall i hi
  obtain ⟨f, hf⟩ := evalEach_of_values N 0 (fun i => Val.int (fn i)) hall'
  refine ⟨f + 2, ?_⟩
  have hf1 : evalEach (fun i => evalSpec ds (f + 1) ((x, .int i) :: env) e) N 0 =
      some ((List.range N).map fun i => Val.int (fn i)) := by
    have h := evalEach_mono N 0 f (f + 1) _ (Nat.le_succ f) hf
    simpa using h
  have hlo : evalSpec ds (f + 1) env (.num 0) = some (.int 0) := by
    simp [evalSpec]
  have hhi : evalSpec ds (f + 1) env (.num N) = some (.int N) := by
    simp [evalSpec]
  change (match evalSpec ds (f + 1) env (.num 0), evalSpec ds (f + 1) env (.num N) with
    | some (.int lo), some (.int hi) =>
      (evalEach (fun i => evalSpec ds (f + 1) ((x, .int i) :: env) e) (hi - lo).toNat lo).map Val.list
    | _, _ => none) = some (Val.bytes ((List.range N).map fn))
  rw [hlo, hhi]
  simp only [Int.sub_zero, Int.toNat_natCast, hf1, Option.map_some]
  simp [Val.bytes, List.map_map, Function.comp_def]

/-! ## `onNat` and `onBytes` combinators -/

def onNat (v : Val) (k : Nat → Option Val) : Option Val :=
  match v with
  | .int z => if 0 ≤ z then k z.toNat else none
  | _ => none

def valToNatBytes : List Val → Option (List Nat)
  | [] => some []
  | .int z :: rest =>
    if 0 ≤ z then (valToNatBytes rest).map (z.toNat :: ·) else none
  | _ => none

def onBytes (v : Val) (k : List Nat → Option Val) : Option Val :=
  match v with
  | .list xs => (valToNatBytes xs).bind k
  | _ => none

theorem valToNatBytes_bytes (bs : List Nat) :
    valToNatBytes (bs.map fun (b : Nat) => Val.int b) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [valToNatBytes, ih]

theorem onNat_eq (n : Nat) (k : Nat → Option Val) :
    onNat (.int n) k = k n := by
  simp [onNat]

theorem onBytes_eq (bs : List Nat) (k : List Nat → Option Val) :
    onBytes (.bytes bs) k = k bs := by
  simp [onBytes, Val.bytes, valToNatBytes_bytes]

theorem onNat_elim {v : Val} {k : Nat → Option Val} {res : Val}
    (h : onNat v k = some res) : ∃ n : Nat, v = .int n ∧ k n = some res := by
  cases v with
  | int z =>
    simp only [onNat] at h
    split at h
    · rename_i hge; exact ⟨z.toNat, by rw [Int.toNat_of_nonneg hge], h⟩
    · simp at h
  | _ => simp [onNat] at h

theorem valToNatBytes_elim : ∀ {xs : List Val} {bs : List Nat},
    valToNatBytes xs = some bs → xs = bs.map fun (b : Nat) => Val.int b
  | [], bs, h => by simp [valToNatBytes] at h; subst h; rfl
  | .int z :: rest, bs, h => by
    simp only [valToNatBytes] at h
    split at h
    · rename_i hge
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨bs', hbs', rfl⟩
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨congrArg Val.int (Int.toNat_of_nonneg hge).symm, valToNatBytes_elim hbs'⟩
    · simp at h
  | .bool _ :: _, _, h | .list _ :: _, _, h | .record _ :: _, _, h => by
    simp [valToNatBytes] at h

theorem onBytes_elim {v : Val} {k : List Nat → Option Val} {res : Val}
    (h : onBytes v k = some res) : ∃ bs : List Nat, v = .bytes bs ∧ k bs = some res := by
  cases v with
  | list xs =>
    simp only [onBytes, Option.bind_eq_some_iff] at h
    rcases h with ⟨bs, hbs, hk⟩
    exact ⟨bs, congrArg Val.list (valToNatBytes_elim hbs), hk⟩
  | _ => simp [onBytes] at h

theorem bytes_inj : ∀ {a b : List Nat}, Val.bytes a = Val.bytes b → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have hl : Val.int x :: xs.map (fun (b : Nat) => Val.int b) =
        Val.int y :: ys.map (fun (b : Nat) => Val.int b) := Val.list.inj h
    injection hl with hxy hrest
    rw [Int.ofNat_inj.mp (Val.int.inj hxy), bytes_inj (congrArg Val.list hrest)]
  | [], _ :: _, h | _ :: _, [], h => by
    have hl := Val.list.inj h; contradiction

theorem idx_bytes {bs : List Nat} {i : Nat} (hi : i < bs.length) :
    (bs.map fun (b : Nat) => Val.int b)[i]? = some (.int (bs.getD i 0)) := by
  simp [hi, List.getD]

/-! ## Structured `evalBody` lemmas (zero `binop` unfolding in bridge files) -/

section EvalLemmas
variable {F : Oracle} {env : List (String × Val)} {x y z : SExpr} {i j : Nat} {t u : Bool}

theorem eb_num (k : Nat) : evalBody F env (.num k) = some (.int k) := by
  simp [evalBody]

theorem eb_name {s : String} {val : Val} (h : env.lookup s = some val) :
    evalBody F env (.name s) = some val := h

theorem eb_add (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "+" x y) = some (.int ((i + j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop]

theorem eb_sub (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : j ≤ i) :
    evalBody F env (.bin "-" x y) = some (.int ((i - j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, h, Int.ofNat_sub]

theorem eb_mul (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "*" x y) = some (.int ((i * j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop]

theorem eb_div (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : 0 < j) :
    evalBody F env (.bin "/" x y) = some (.int ((i / j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, h]

theorem eb_mod (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) (h : 0 < j) :
    evalBody F env (.bin "%" x y) = some (.int ((i % j : Nat) : Int)) := by
  simp [evalBody, hx, hy, binop, h]

theorem eb_xor (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "^" x y) = some (.int (((i ^^^ j : Nat) : Int))) := by
  simp [evalBody, hx, hy, binop]

private theorem nat_beq_int (i j : Nat) : ((i : Int) == (j : Int)) = decide (i = j) :=
  Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)

theorem eb_eq (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "==" x y) = some (.bool (decide (i = j))) := by
  simp [evalBody, hx, hy, binop, nat_beq_int]

theorem eb_ne (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "!=" x y) = some (.bool (decide (i ≠ j))) := by
  simp [evalBody, hx, hy, binop, bne, nat_beq_int]

theorem eb_lt (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "<" x y) = some (.bool (decide (i < j))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_le (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin "<=" x y) = some (.bool (decide (i ≤ j))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_gt (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin ">" x y) = some (.bool (decide (j < i))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_ge (hx : evalBody F env x = some (.int i)) (hy : evalBody F env y = some (.int j)) :
    evalBody F env (.bin ">=" x y) = some (.bool (decide (j ≤ i))) := by
  simp [evalBody, hx, hy, binop]

theorem eb_ite_true {val : Val} (hc : evalBody F env x = some (.bool true)) (ht : evalBody F env y = some val) :
    evalBody F env (.ifx x y z) = some val := by
  simp [evalBody, hc, ht]

theorem eb_ite_false {val : Val} (hc : evalBody F env x = some (.bool false)) (hf : evalBody F env z = some val) :
    evalBody F env (.ifx x y z) = some val := by
  simp [evalBody, hc, hf]

theorem eb_ite {val : Val} (hc : evalBody F env x = some (.bool t))
    (hb : evalBody F env (if t then y else z) = some val) :
    evalBody F env (.ifx x y z) = some val := by
  cases t <;> simp [evalBody, hc] <;> exact hb

theorem eb_or_true (hx : evalBody F env x = some (.bool true)) :
    evalBody F env (.ifx x (.bin "==" (.num 0) (.num 0)) y) = some (.bool true) := by
  simp [evalBody, hx, binop]

theorem eb_or_false (hx : evalBody F env x = some (.bool false)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (.ifx x (.bin "==" (.num 0) (.num 0)) y) = some (.bool u) := by
  simp [evalBody, hx, hy]

theorem eb_or (hx : evalBody F env x = some (.bool t)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (.ifx x (.bin "==" (.num 0) (.num 0)) y) = some (.bool (t || u)) := by
  cases t
  · exact eb_or_false hx hy
  · exact eb_or_true hx

theorem eb_and_false (hx : evalBody F env x = some (.bool false)) :
    evalBody F env (.ifx x y (.bin "==" (.num 0) (.num 1))) = some (.bool false) := by
  simp [evalBody, hx, binop]

theorem eb_and_true (hx : evalBody F env x = some (.bool true)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (.ifx x y (.bin "==" (.num 0) (.num 1))) = some (.bool u) := by
  simp [evalBody, hx, hy]

theorem eb_and (hx : evalBody F env x = some (.bool t)) (hy : evalBody F env y = some (.bool u)) :
    evalBody F env (.ifx x y (.bin "==" (.num 0) (.num 1))) = some (.bool (t && u)) := by
  cases t
  · exact eb_and_false hx
  · exact eb_and_true hx hy

theorem eb_idx {bs : List Nat} (ha : evalBody F env x = some (.bytes bs))
    (hi : evalBody F env y = some (.int i)) (h : i < bs.length) :
    evalBody F env (.index x y) = some (.int (bs.getD i 0)) := by
  simp [evalBody, ha, hi, Val.bytes, idx_bytes h]

theorem eb_len {bs : List Nat} (ha : evalBody F env x = some (.bytes bs)) :
    evalBody F env (.call "len" (.cons x .nil)) = some (.int bs.length) := by
  simp [evalBody, evalBodyArgs, ha, Val.bytes]

theorem eb_call {f : String} {args : SExpr} {vs : List Val} {val : Val}
    (hlen : (f == "len") = false)
    (hargs : evalBodyArgs F env args = some vs)
    (hf : F f vs = some val) :
    evalBody F env (.call f args) = some val := by
  simp [evalBody, hargs, hlen, hf]

theorem eb_nil : evalBodyArgs F env .nil = some [] := rfl

theorem eb_cons {va : Val} {vs : List Val}
    (ha : evalBody F env x = some va) (hr : evalBodyArgs F env y = some vs) :
    evalBodyArgs F env (.cons x y) = some (va :: vs) := by
  simp [evalBodyArgs, ha, hr]

theorem eb_ite_prop {c a b : SExpr} {P : Prop} [Decidable P] {va vb : Val}
    (hc : evalBody F env c = some (.bool (decide P)))
    (ha : P → evalBody F env a = some va)
    (hb : ¬P → evalBody F env b = some vb) :
    evalBody F env (.ifx c a b) = some (if P then va else vb) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact eb_ite_true (by rw [decide_eq_true h] at hc; exact hc) (ha h)
  · simp only [h, ↓reduceIte]; exact eb_ite_false (by rw [decide_eq_false h] at hc; exact hc) (hb h)

theorem eb_ite_nat {c a b : SExpr} {P : Prop} [Decidable P] {na nb : Nat}
    (hc : evalBody F env c = some (.bool (decide P)))
    (ha : P → evalBody F env a = some (.int na))
    (hb : ¬P → evalBody F env b = some (.int nb)) :
    evalBody F env (.ifx c a b) = some (.int (if P then na else nb : Nat)) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact eb_ite_true (by rw [decide_eq_true h] at hc; exact hc) (ha h)
  · simp only [h, ↓reduceIte]; exact eb_ite_false (by rw [decide_eq_false h] at hc; exact hc) (hb h)

theorem eb_and_prop {x y : SExpr} {P Q : Prop} [Decidable P] [Decidable Q]
    (hx : evalBody F env x = some (.bool (decide P)))
    (hy : P → evalBody F env y = some (.bool (decide Q))) :
    evalBody F env (.ifx x y (.bin "==" (.num 0) (.num 1))) = some (.bool (decide (P ∧ Q))) := by
  by_cases hp : P
  · have h1 := eb_and_true (by rw [decide_eq_true hp] at hx; exact hx) (hy hp)
    by_cases hq : Q
    · rw [decide_eq_true hq] at h1; rw [decide_eq_true ⟨hp, hq⟩]; exact h1
    · rw [decide_eq_false hq] at h1; rw [decide_eq_false (fun h => hq h.2)]; exact h1
  · have h1 := eb_and_false (y := y) (by rw [decide_eq_false hp] at hx; exact hx)
    rw [decide_eq_false (fun h => hp h.1)]; exact h1

theorem eb_or_prop {x y : SExpr} {P Q : Prop} [Decidable P] [Decidable Q]
    (hx : evalBody F env x = some (.bool (decide P)))
    (hy : ¬P → evalBody F env y = some (.bool (decide Q))) :
    evalBody F env (.ifx x (.bin "==" (.num 0) (.num 0)) y) = some (.bool (decide (P ∨ Q))) := by
  by_cases hp : P
  · have h1 := eb_or_true (y := y) (by rw [decide_eq_true hp] at hx; exact hx)
    rw [decide_eq_true (Or.inl hp)]; exact h1
  · have h1 := eb_or_false (by rw [decide_eq_false hp] at hx; exact hx) (hy hp)
    by_cases hq : Q
    · rw [decide_eq_true hq] at h1; rw [decide_eq_true (Or.inr hq)]; exact h1
    · rw [decide_eq_false hq] at h1; rw [decide_eq_false (fun h => h.elim hp hq)]; exact h1

theorem eb_and_prop_r {x y : SExpr} {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hx : evalBody F env x = some (.bool (decide P)))
    (hy : P → evalBody F env y = some (.bool (decide Q)))
    (heq : (P ∧ Q) ↔ R) :
    evalBody F env (.ifx x y (.bin "==" (.num 0) (.num 1))) = some (.bool (decide R)) := by
  have h := eb_and_prop hx hy
  have hd : decide (P ∧ Q) = decide R := Bool.eq_iff_iff.mpr (by simpa using heq)
  rw [hd] at h; exact h

theorem eb_or_prop_r {x y : SExpr} {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (hx : evalBody F env x = some (.bool (decide P)))
    (hy : ¬P → evalBody F env y = some (.bool (decide Q)))
    (heq : (P ∨ Q) ↔ R) :
    evalBody F env (.ifx x (.bin "==" (.num 0) (.num 0)) y) = some (.bool (decide R)) := by
  have h := eb_or_prop hx hy
  have hd : decide (P ∨ Q) = decide R := Bool.eq_iff_iff.mpr (by simpa using heq)
  rw [hd] at h; exact h

theorem eb_ite_nat_r {c a b : SExpr} {P Q : Prop} [Decidable P] [Decidable Q] {na nb : Nat}
    (hc : evalBody F env c = some (.bool (decide P)))
    (heq : P ↔ Q)
    (ha : Q → evalBody F env a = some (.int na))
    (hb : ¬Q → evalBody F env b = some (.int nb)) :
    evalBody F env (.ifx c a b) = some (.int (if Q then na else nb : Nat)) := by
  have hd : decide P = decide Q := Bool.eq_iff_iff.mpr (by simpa using heq)
  rw [hd] at hc
  exact eb_ite_nat hc ha hb

end EvalLemmas

end GateEval
