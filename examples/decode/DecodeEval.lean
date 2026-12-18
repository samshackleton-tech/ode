import SoundTop
import Reader

/-!
Shared fuel-free structural evaluator `evalBody`, `Oracle`, `onNat`/`onBytes`
combinators, and `Value.each` comprehension helper for `examples/decode/`.
-/

namespace DecodeEval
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

/-! ## `le_bytes(4, [e for x in 0..N])` helper -/

def u32BytesLE (w : Nat) : List Nat :=
  [w % 256, (w / 256) % 256, (w / 65536) % 256, (w / 16777216) % 256]

private theorem bytesLE_4 (w : Nat) :
    bytesLE 4 w = (u32BytesLE w).map (fun (b : Nat) => Val.int b) := by
  simp only [bytesLE, u32BytesLE, List.map_cons, List.map_nil, Nat.div_div_eq_div_mul]

private theorem ofIntsLE_4_map : ∀ (ws : List Nat),
    (∀ w ∈ ws, w < 4294967296) →
    ofIntsLE 4 (ws.map fun (w : Nat) => Val.int w) =
      some ((ws.flatMap u32BytesLE).map fun (b : Nat) => Val.int b)
  | [], _ => rfl
  | w :: ws, h => by
    have hw : w < 4294967296 := h w (List.mem_cons_self ..)
    have hrest := ofIntsLE_4_map ws (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, ofIntsLE, Int.natCast_nonneg, true_and, Int.toNat_natCast,
      show (256 : Nat) ^ 4 = 4294967296 from rfl, hw, ↓reduceIte, hrest, Option.map_some,
      bytesLE_4, List.flatMap_cons, List.map_append]

theorem value_le_bytes4_each {ds : List Def} {env : List (String × Val)} {e : SExpr} {x : String}
    (n : Nat) (fn : Nat → Nat)
    (he : ∀ i, i < n → Value ds ((x, .int i) :: env) e (.int (fn i)))
    (hb : ∀ i, i < n → fn i < 4294967296) :
    Value ds env (.call "le_bytes" (.cons (.num 4) (.cons (.each e x (.num 0) (.num n)) .nil)))
      (Val.bytes (((List.range n).map fn).flatMap u32BytesLE)) := by
  have heach : Value ds env (.each e x (.num 0) (.num n))
      (.list (((List.range n).map fn).map fun (w : Nat) => Val.int w)) := by
    have h1 := value_each_bytes (ds := ds) (env := env) (e := e) (x := x) n fn he
    unfold Val.bytes at h1
    simpa [List.map_map] using h1
  have hof : ofIntsLE 4 (((List.range n).map fn).map fun (w : Nat) => Val.int w) =
      some ((((List.range n).map fn).flatMap u32BytesLE).map fun (b : Nat) => Val.int b) := by
    apply ofIntsLE_4_map
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact hb i (List.mem_range.mp hi)
  obtain ⟨f, hf⟩ := heach
  have hf1 : evalSpec ds (f + 1) env (.each e x (.num 0) (.num n)) =
      some (.list (((List.range n).map fn).map fun (w : Nat) => Val.int w)) :=
    evalSpec_mono ds f hf (f + 1) (Nat.le_succ f)
  have hargs : evalList (evalSpec ds (f + 1) env)
      (.cons (.num 4) (.cons (.each e x (.num 0) (.num n)) .nil)) =
      some [.int 4, .list (((List.range n).map fn).map fun (w : Nat) => Val.int w)] := by
    simp only [evalList, hf1]
    have h4 : evalSpec ds (f + 1) env (.num 4) = some (.int 4) := by simp [evalSpec]
    rw [h4]
  refine ⟨f + 2, ?_⟩
  show evalSpec ds ((f + 1) + 1) env _ = _
  unfold evalSpec
  dsimp only
  rw [hargs]
  simp only [show ("le_bytes" == "len") = false from rfl,
    show own.contains "le_bytes" = true from rfl, Bool.false_eq_true, ↓reduceIte, builtin,
    show Int.toNat 4 = 4 from rfl, hof, Option.map_some, Val.bytes]
  rfl

/-! ## Generic `Value` transport under definition renaming -/

def renameExpr (ren : String → String) : SExpr → SExpr
  | .num n => .num n
  | .name x => .name x
  | .bin op a b => .bin op (renameExpr ren a) (renameExpr ren b)
  | .ifx c a b => .ifx (renameExpr ren c) (renameExpr ren a) (renameExpr ren b)
  | .index a i => .index (renameExpr ren a) (renameExpr ren i)
  | .call f args =>
    let f' := if f == "len" || own.contains f then f else ren f
    .call f' (renameExpr ren args)
  | .list items => .list (renameExpr ren items)
  | .nil => .nil
  | .cons a rest => .cons (renameExpr ren a) (renameExpr ren rest)
  | .letx x e rest => .letx x (renameExpr ren e) (renameExpr ren rest)
  | .each e x a b => .each (renameExpr ren e) x (renameExpr ren a) (renameExpr ren b)
  | .slice a lo hi => .slice (renameExpr ren a) (renameExpr ren lo) (renameExpr ren hi)
  | .withx a puts => .withx (renameExpr ren a) (renameExpr ren puts)
  | .record names items => .record names (renameExpr ren items)
  | .field e nm => .field (renameExpr ren e) nm
  | .theNumber g x a b cond =>
    .theNumber g x (renameExpr ren a) (renameExpr ren b) (renameExpr ren cond)
  | .thePower g x cond => .thePower g x (renameExpr ren cond)

def renameDef (ren : String → String) (d : Def) : Def :=
  { d with name := ren d.name, body := renameExpr ren d.body }

private theorem evalList_rename {ev1 ev2 : SExpr → Option Val} {ren : String → String}
    (h : ∀ e v, ev1 e = some v → ev2 (renameExpr ren e) = some v) :
    ∀ {args : SExpr} {vs : List Val},
      evalList ev1 args = some vs → evalList ev2 (renameExpr ren args) = some vs
  | .nil, _, hs => by simpa [renameExpr, evalList] using hs
  | .cons a rest, _, hs => by
    simp only [evalList] at hs
    cases ha : ev1 a with
    | none => rw [ha] at hs; contradiction
    | some va =>
      rw [ha] at hs
      cases hr : evalList ev1 rest with
      | none => rw [hr] at hs; contradiction
      | some vr =>
        rw [hr] at hs
        simp only [renameExpr, evalList, h a va ha, evalList_rename h hr]
        exact hs
  | .num _, _, hs | .name _, _, hs | .bin _ _ _, _, hs | .ifx _ _ _, _, hs
  | .index _ _, _, hs | .call _ _, _, hs | .list _, _, hs | .letx _ _ _, _, hs
  | .each _ _ _ _, _, hs | .slice _ _ _, _, hs | .withx _ _, _, hs
  | .record _ _, _, hs | .field _ _, _, hs | .theNumber _ _ _ _ _, _, hs
  | .thePower _ _ _, _, hs => by simp [evalList] at hs

private theorem evalEach_rename {f1 f2 : Int → Option Val}
    (h : ∀ i v, f1 i = some v → f2 i = some v) :
    ∀ (k : Nat) (lo : Int) (vs : List Val),
      evalEach f1 k lo = some vs → evalEach f2 k lo = some vs
  | 0, _, _, hs => hs
  | k + 1, lo, _, hs => by
    simp only [evalEach] at hs ⊢
    cases h1 : f1 lo with
    | none => rw [h1] at hs; contradiction
    | some v =>
      rw [h1] at hs
      cases h2 : evalEach f1 k (lo + 1) with
      | none => rw [h2] at hs; contradiction
      | some rest =>
        rw [h2] at hs
        rw [h lo v h1, evalEach_rename h k (lo + 1) rest h2]
        exact hs

private theorem firstWith_rename {f1 f2 : Int → Option Val}
    (h : ∀ i v, f1 i = some v → f2 i = some v) :
    ∀ (ns : List Int) (v : Val),
      firstWith f1 ns = some v → firstWith f2 ns = some v
  | [], _, hs => by simp [firstWith] at hs
  | n :: rest, v, hs => by
    simp only [firstWith] at hs ⊢
    cases hn : f1 n with
    | none => rw [hn] at hs; contradiction
    | some vn =>
      rw [hn] at hs
      cases vn with
      | bool b =>
        rw [h n (.bool b) hn]
        cases b
        · exact firstWith_rename h rest v hs
        · exact hs
      | _ => contradiction

private theorem evalSpec_rename {ds ds' : List Def} {ren : String → String}
    (hsafe : ∀ f, f ≠ "len" → !own.contains f → ren f ≠ "len" ∧ !own.contains (ren f))
    (hsub : ∀ f d, findDef ds f = some d → f ≠ "len" → !own.contains f →
      findDef ds' (ren f) = some (renameDef ren d)) :
    ∀ (fuel : Nat) (env : List (String × Val)) (e : SExpr) (v : Val),
      evalSpec ds fuel env e = some v → evalSpec ds' fuel env (renameExpr ren e) = some v
  | 0, _, _, _, hs => by simp [evalSpec] at hs
  | fuel + 1, env, e, v, hs => by
    have ih : ∀ env' e' v', evalSpec ds fuel env' e' = some v' →
        evalSpec ds' fuel env' (renameExpr ren e') = some v' :=
      evalSpec_rename hsafe hsub fuel
    cases e with
    | num n => simpa [renameExpr, evalSpec] using hs
    | name x => simpa [renameExpr, evalSpec] using hs
    | bin op a b =>
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec ds fuel env b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          simp only [renameExpr, evalSpec, ih env a va ha, ih env b vb hb]
          exact hs
    | ifx c a b =>
      simp only [evalSpec] at hs
      cases hc : evalSpec ds fuel env c with
      | none => rw [hc] at hs; simp at hs
      | some vc =>
        rw [hc] at hs
        cases vc with
        | bool t =>
          simp only [renameExpr, evalSpec, ih env c (.bool t) hc]
          cases t <;> exact ih env _ v hs
        | _ => simp at hs
    | index a i =>
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hi : evalSpec ds fuel env i with
        | none => rw [hi] at hs; simp at hs
        | some vi =>
          rw [hi] at hs
          simp only [renameExpr, evalSpec, ih env a va ha, ih env i vi hi]
          exact hs
    | call f args =>
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec ds fuel env) args with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hargs' := evalList_rename (ih env) hargs
        by_cases hlen : f == "len"
        · have hfl : f = "len" := eq_of_beq hlen
          subst hfl
          simp only [renameExpr, beq_self_eq_true, Bool.true_or, ↓reduceIte, evalSpec, hargs']
          exact hs
        · by_cases hown : own.contains f
          · simp only [hlen, hown, Bool.false_eq_true, ↓reduceIte] at hs
            simp only [renameExpr, hlen, hown, Bool.or_true, ↓reduceIte, evalSpec, hargs']
            exact hs
          · simp only [hlen, hown, Bool.false_eq_true, ↓reduceIte] at hs
            cases hfd : findDef ds f with
            | none => rw [hfd] at hs; simp at hs
            | some d =>
              rw [hfd] at hs
              dsimp only at hs
              have hne : f ≠ "len" := fun h => hlen (beq_iff_eq.mpr h)
              have hownF : own.contains f = false := Bool.eq_false_iff.mpr hown
              have hno : (!own.contains f) = true := by rw [hownF]; rfl
              have ⟨hrne, hrno⟩ := hsafe f hne hno
              have hfd' := hsub f d hfd hne hno
              have hrl : (ren f == "len") = false := beq_false_of_ne hrne
              have hro : own.contains (ren f) = false := by
                cases h : own.contains (ren f)
                · rfl
                · rw [h] at hrno; contradiction
              simp only [renameExpr, hlen, hown, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                evalSpec, hargs', hrl, hro, hfd', renameDef]
              by_cases hlenp : (d.params.length == vs.length) = true
              · simp only [hlenp, ↓reduceIte] at hs ⊢
                exact ih (d.params.zip vs) d.body v hs
              · simp only [hlenp] at hs; contradiction
    | list items =>
      simp only [evalSpec] at hs
      cases hi : evalList (evalSpec ds fuel env) items with
      | none => rw [hi] at hs; simp at hs
      | some vs =>
        rw [hi] at hs
        simp only [renameExpr, evalSpec, evalList_rename (ih env) hi]
        exact hs
    | nil => simp [evalSpec] at hs
    | cons _ _ => simp [evalSpec] at hs
    | letx x e1 rest =>
      simp only [evalSpec] at hs
      cases he1 : evalSpec ds fuel env e1 with
      | none => rw [he1] at hs; simp at hs
      | some v1 =>
        rw [he1] at hs
        simp only [renameExpr, evalSpec, ih env e1 v1 he1]
        exact ih ((x, v1) :: env) rest v hs
    | each body x a b =>
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec ds fuel env b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          cases va with
          | int lo =>
            cases vb with
            | int hi =>
              dsimp only at hs
              simp only [renameExpr, evalSpec, ih env a (.int lo) ha, ih env b (.int hi) hb]
              cases he : evalEach (fun i => evalSpec ds fuel ((x, .int i) :: env) body) (hi - lo).toNat lo with
              | none => rw [he] at hs; simp at hs
              | some vs =>
                rw [he] at hs
                rw [evalEach_rename (fun i w hw => ih ((x, .int i) :: env) body w hw) _ _ _ he]
                exact hs
            | _ => simp at hs
          | _ => simp at hs
    | slice a lo hi =>
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hlo : evalSpec ds fuel env lo with
        | none => rw [hlo] at hs; simp at hs
        | some vlo =>
          rw [hlo] at hs
          cases hhi : evalSpec ds fuel env hi with
          | none => rw [hhi] at hs; simp at hs
          | some vhi =>
            rw [hhi] at hs
            simp only [renameExpr, evalSpec, ih env a va ha, ih env lo vlo hlo, ih env hi vhi hhi]
            exact hs
    | withx a puts =>
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hp : evalList (evalSpec ds fuel env) puts with
        | none => rw [hp] at hs; simp at hs
        | some ps =>
          rw [hp] at hs
          simp only [renameExpr, evalSpec, ih env a va ha, evalList_rename (ih env) hp]
          exact hs
    | record names items =>
      simp only [evalSpec] at hs
      cases hi : evalList (evalSpec ds fuel env) items with
      | none => rw [hi] at hs; simp at hs
      | some vs =>
        rw [hi] at hs
        simp only [renameExpr, evalSpec, evalList_rename (ih env) hi]
        exact hs
    | field e1 nm =>
      simp only [evalSpec] at hs
      cases he1 : evalSpec ds fuel env e1 with
      | none => rw [he1] at hs; simp at hs
      | some v1 =>
        rw [he1] at hs
        simp only [renameExpr, evalSpec, ih env e1 v1 he1]
        exact hs
    | theNumber g x a b cond =>
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec ds fuel env b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          cases va with
          | int lo =>
            cases vb with
            | int hi =>
              simp only [renameExpr, evalSpec, ih env a (.int lo) ha, ih env b (.int hi) hb]
              exact firstWith_rename (fun n w hw => ih ((x, .int n) :: env) cond w hw) _ v hs
            | _ => simp at hs
          | _ => simp at hs
    | thePower g x cond =>
      simp only [evalSpec] at hs
      simp only [renameExpr, evalSpec]
      exact firstWith_rename (fun n w hw => ih ((x, .int n) :: env) cond w hw) _ v hs

theorem Value_rename {ds ds' : List Def} {ren : String → String}
    (hsafe : ∀ f, f ≠ "len" → !own.contains f → ren f ≠ "len" ∧ !own.contains (ren f))
    (hsub : ∀ f d, findDef ds f = some d → f ≠ "len" → !own.contains f →
      findDef ds' (ren f) = some (renameDef ren d))
    {env : List (String × Val)} {e : SExpr} {v : Val}
    (hv : Value ds env e v) :
    Value ds' env (renameExpr ren e) v := by
  obtain ⟨fuel, hf⟩ := hv
  exact ⟨fuel, evalSpec_rename hsafe hsub fuel env e v hf⟩

end DecodeEval
