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

/-! ## Generic `Value` transport removing `.letx` and renaming definitions -/

def freeVars : SExpr → List String
  | .num _ | .nil => []
  | .name x => [x]
  | .bin _ a b | .index a b | .cons a b => freeVars a ++ freeVars b
  | .ifx c a b | .slice c a b => freeVars c ++ freeVars a ++ freeVars b
  | .call _ args | .list args => freeVars args
  | .letx x e rest => freeVars e ++ (freeVars rest).filter (· != x)
  | .each b x lo hi => freeVars lo ++ freeVars hi ++ (freeVars b).filter (· != x)
  | _ => []

def noCapture (fv : List String) : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => noCapture fv a && noCapture fv b
  | .ifx c a b | .slice c a b => noCapture fv c && noCapture fv a && noCapture fv b
  | .call _ args | .list args => noCapture fv args
  | .letx x e rest => !fv.contains x && noCapture fv e && noCapture fv rest
  | .each b x lo hi => !fv.contains x && noCapture fv lo && noCapture fv hi && noCapture fv b
  | _ => false

def isCoreExpr : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => isCoreExpr a && isCoreExpr b
  | .ifx c a b | .slice c a b => isCoreExpr c && isCoreExpr a && isCoreExpr b
  | .call _ args | .list args => isCoreExpr args
  | .letx _ e rest => isCoreExpr e && isCoreExpr rest
  | .each b _ lo hi => isCoreExpr lo && isCoreExpr hi && isCoreExpr b
  | _ => false

def callsIn (names : List String) : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => callsIn names a && callsIn names b
  | .ifx c a b | .slice c a b => callsIn names c && callsIn names a && callsIn names b
  | .call f args => (f == "len" || own.contains f || names.contains f) && callsIn names args
  | .list args => callsIn names args
  | .letx _ e rest => callsIn names e && callsIn names rest
  | .each b _ lo hi => callsIn names lo && callsIn names hi && callsIn names b
  | _ => false

def substExpr (x : String) (e' : SExpr) : SExpr → SExpr
  | .num n => .num n
  | .name y => if y == x then e' else .name y
  | .bin op a b => .bin op (substExpr x e' a) (substExpr x e' b)
  | .ifx c a b => .ifx (substExpr x e' c) (substExpr x e' a) (substExpr x e' b)
  | .slice a lo hi => .slice (substExpr x e' a) (substExpr x e' lo) (substExpr x e' hi)
  | .index a i => .index (substExpr x e' a) (substExpr x e' i)
  | .call f args => .call f (substExpr x e' args)
  | .list items => .list (substExpr x e' items)
  | .nil => .nil
  | .cons a rest => .cons (substExpr x e' a) (substExpr x e' rest)
  | .letx y a b => .letx y (substExpr x e' a) (if y == x then b else substExpr x e' b)
  | .each b y lo hi => .each (if y == x then b else substExpr x e' b) y (substExpr x e' lo) (substExpr x e' hi)
  | other => other

def unletExpr : SExpr → SExpr
  | .num n => .num n
  | .name y => .name y
  | .bin op a b => .bin op (unletExpr a) (unletExpr b)
  | .ifx c a b => .ifx (unletExpr c) (unletExpr a) (unletExpr b)
  | .slice a lo hi => .slice (unletExpr a) (unletExpr lo) (unletExpr hi)
  | .index a i => .index (unletExpr a) (unletExpr i)
  | .call f args => .call f (unletExpr args)
  | .list items => .list (unletExpr items)
  | .nil => .nil
  | .cons a rest => .cons (unletExpr a) (unletExpr rest)
  | .letx x e rest => substExpr x (unletExpr e) (unletExpr rest)
  | .each b y lo hi => .each (unletExpr b) y (unletExpr lo) (unletExpr hi)
  | other => other

def noLetShadow : SExpr → Bool
  | .num _ | .name _ | .nil => true
  | .bin _ a b | .index a b | .cons a b => noLetShadow a && noLetShadow b
  | .ifx c a b | .slice c a b => noLetShadow c && noLetShadow a && noLetShadow b
  | .call _ args | .list args => noLetShadow args
  | .letx _ e rest =>
    noLetShadow e && noLetShadow rest && noCapture (freeVars (unletExpr e)) (unletExpr rest)
  | .each b _ lo hi => noLetShadow lo && noLetShadow hi && noLetShadow b
  | _ => false

private theorem freeVars_rename (ren : String → String) :
    ∀ (e : SExpr), freeVars (renameExpr ren e) = freeVars e
  | .num _ | .nil => rfl
  | .name _ => rfl
  | .bin _ a b | .index a b | .cons a b => by simp [renameExpr, freeVars, freeVars_rename ren a, freeVars_rename ren b]
  | .ifx c a b | .slice c a b => by simp [renameExpr, freeVars, freeVars_rename ren c, freeVars_rename ren a, freeVars_rename ren b]
  | .call _ args | .list args => by simp [renameExpr, freeVars, freeVars_rename ren args]
  | .letx _ e rest => by simp [renameExpr, freeVars, freeVars_rename ren e, freeVars_rename ren rest]
  | .each b _ lo hi => by simp [renameExpr, freeVars, freeVars_rename ren b, freeVars_rename ren lo, freeVars_rename ren hi]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem noCapture_rename (ren : String → String) (fv : List String) :
    ∀ (e : SExpr), noCapture fv (renameExpr ren e) = noCapture fv e
  | .num _ | .name _ | .nil => rfl
  | .bin _ a b | .index a b | .cons a b => by simp [renameExpr, noCapture, noCapture_rename ren fv a, noCapture_rename ren fv b]
  | .ifx c a b | .slice c a b => by simp [renameExpr, noCapture, noCapture_rename ren fv c, noCapture_rename ren fv a, noCapture_rename ren fv b]
  | .call _ args | .list args => by simp [renameExpr, noCapture, noCapture_rename ren fv args]
  | .letx _ e rest => by simp [renameExpr, noCapture, noCapture_rename ren fv e, noCapture_rename ren fv rest]
  | .each b _ lo hi => by simp [renameExpr, noCapture, noCapture_rename ren fv b, noCapture_rename ren fv lo, noCapture_rename ren fv hi]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem renameExpr_subst (ren : String → String) (x : String) (e' : SExpr) :
    ∀ (t : SExpr), renameExpr ren (substExpr x e' t) = substExpr x (renameExpr ren e') (renameExpr ren t)
  | .num _ | .nil => rfl
  | .name y => by dsimp only [substExpr, renameExpr]; split <;> rfl
  | .bin _ a b | .index a b | .cons a b => by simp [substExpr, renameExpr, renameExpr_subst ren x e' a, renameExpr_subst ren x e' b]
  | .ifx c a b | .slice c a b => by simp [substExpr, renameExpr, renameExpr_subst ren x e' c, renameExpr_subst ren x e' a, renameExpr_subst ren x e' b]
  | .call _ args | .list args => by simp [substExpr, renameExpr, renameExpr_subst ren x e' args]
  | .letx y a b => by
    dsimp only [substExpr, renameExpr]
    rw [renameExpr_subst ren x e' a]
    split
    · rfl
    · rw [renameExpr_subst ren x e' b]
  | .each b y lo hi => by
    dsimp only [substExpr, renameExpr]
    rw [renameExpr_subst ren x e' lo, renameExpr_subst ren x e' hi]
    split
    · rfl
    · rw [renameExpr_subst ren x e' b]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem isCoreExpr_rename (ren : String → String) :
    ∀ (e : SExpr), isCoreExpr (renameExpr ren e) = isCoreExpr e
  | .num _ | .name _ | .nil => rfl
  | .bin _ a b | .index a b | .cons a b => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren a, isCoreExpr_rename ren b]
  | .ifx c a b | .slice c a b => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren c, isCoreExpr_rename ren a, isCoreExpr_rename ren b]
  | .call _ args | .list args => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren args]
  | .letx _ e rest => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren e, isCoreExpr_rename ren rest]
  | .each b _ lo hi => by simp [renameExpr, isCoreExpr, isCoreExpr_rename ren b, isCoreExpr_rename ren lo, isCoreExpr_rename ren hi]
  | .withx .. | .record .. | .field .. | .theNumber .. | .thePower .. => rfl

private theorem isCoreExpr_subst (x : String) {e' : SExpr} (he' : isCoreExpr e' = true) :
    ∀ (t : SExpr), isCoreExpr t = true → isCoreExpr (substExpr x e' t) = true
  | .num _, _ | .nil, _ => rfl
  | .name y, _ => by dsimp only [substExpr]; split; exact he'; rfl
  | .bin _ a b, h | .index a b, h | .cons a b, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCoreExpr_subst x he' a h.1, isCoreExpr_subst x he' b h.2⟩
  | .ifx c a b, h | .slice c a b, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isCoreExpr_subst x he' c h.1.1, isCoreExpr_subst x he' a h.1.2⟩, isCoreExpr_subst x he' b h.2⟩
  | .call _ args, h | .list args, h => by
    simp only [substExpr, isCoreExpr] at h ⊢; exact isCoreExpr_subst x he' args h
  | .letx y a b, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    refine ⟨isCoreExpr_subst x he' a h.1, ?_⟩
    split; exact h.2; exact isCoreExpr_subst x he' b h.2
  | .each b y lo hi, h => by
    simp only [substExpr, isCoreExpr, Bool.and_eq_true] at h ⊢
    refine ⟨⟨isCoreExpr_subst x he' lo h.1.1, isCoreExpr_subst x he' hi h.1.2⟩, ?_⟩
    split; exact h.2; exact isCoreExpr_subst x he' b h.2
  | .withx .., h | .record .., h | .field .., h | .theNumber .., h | .thePower .., h => by
    simp [isCoreExpr] at h

private theorem isCoreExpr_unlet :
    ∀ (e : SExpr), isCoreExpr e = true → isCoreExpr (unletExpr e) = true
  | .num _, _ | .name _, _ | .nil, _ => rfl
  | .bin _ a b, h | .index a b, h | .cons a b, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact ⟨isCoreExpr_unlet a h.1, isCoreExpr_unlet b h.2⟩
  | .ifx c a b, h | .slice c a b, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isCoreExpr_unlet c h.1.1, isCoreExpr_unlet a h.1.2⟩, isCoreExpr_unlet b h.2⟩
  | .call _ args, h | .list args, h => by
    simp only [isCoreExpr, unletExpr] at h ⊢; exact isCoreExpr_unlet args h
  | .letx x e rest, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact isCoreExpr_subst x (isCoreExpr_unlet e h.1) (unletExpr rest) (isCoreExpr_unlet rest h.2)
  | .each b _ lo hi, h => by
    simp only [isCoreExpr, unletExpr, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isCoreExpr_unlet lo h.1.1, isCoreExpr_unlet hi h.1.2⟩, isCoreExpr_unlet b h.2⟩
  | .withx .., h | .record .., h | .field .., h | .theNumber .., h | .thePower .., h => by
    simp [isCoreExpr] at h

private theorem evalList_env_agree {ev1 ev2 : SExpr → Option Val} {env1 env2 : List (String × Val)}
    (h : ∀ e, isCoreExpr e = true → (∀ z ∈ freeVars e, env1.lookup z = env2.lookup z) → ev1 e = ev2 e) :
    ∀ args, isCoreExpr args = true → (∀ z ∈ freeVars args, env1.lookup z = env2.lookup z) →
      evalList ev1 args = evalList ev2 args
  | .nil, _, _ => rfl
  | .cons a rest, hc, hag => by
    simp only [isCoreExpr, Bool.and_eq_true] at hc
    have ha := h a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
    have hr := evalList_env_agree h rest hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
    simp only [evalList, ha, hr]
  | .num _, _, _ | .name _, _, _ | .bin _ _ _, _, _ | .ifx _ _ _, _, _ | .index _ _, _, _ | .call _ _, _, _
  | .list _, _, _ | .letx _ _ _, _, _ | .each _ _ _ _, _, _ | .slice _ _ _, _, _ | .withx _ _, _, _
  | .record _ _, _, _ | .field _ _, _, _ | .theNumber _ _ _ _ _, _, _ | .thePower _ _ _, _, _ => rfl

private theorem evalEach_env_agree {f1 f2 : Int → Option Val} (h : ∀ i, f1 i = f2 i) :
    ∀ k lo, evalEach f1 k lo = evalEach f2 k lo
  | 0, _ => rfl
  | k + 1, lo => by simp only [evalEach, h lo, evalEach_env_agree h k (lo + 1)]

private theorem evalSpec_env_agree (ds : List Def) :
    ∀ (fuel : Nat) (env1 env2 : List (String × Val)) (e : SExpr),
      isCoreExpr e = true →
      (∀ z ∈ freeVars e, env1.lookup z = env2.lookup z) →
      evalSpec ds fuel env1 e = evalSpec ds fuel env2 e
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, env1, env2, e, hc, hag => by
    have ih := evalSpec_env_agree ds fuel
    cases e with
    | num n => rfl
    | name x => exact hag x (by simp [freeVars])
    | bin op a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have ha := ih env1 env2 a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have hb := ih env1 env2 b hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, ha, hb]
    | ifx c a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have h1 := ih env1 env2 c hc.1.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have h2 := ih env1 env2 a hc.1.2 (fun z hz => hag z (by simp [freeVars, hz]))
      have h3 := ih env1 env2 b hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, h1, h2, h3]
    | index a i =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have ha := ih env1 env2 a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have hi := ih env1 env2 i hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, ha, hi]
    | call f args =>
      simp only [isCoreExpr] at hc
      have hargs := evalList_env_agree (ih env1 env2) args hc (fun z hz => hag z (by simpa [freeVars] using hz))
      simp only [evalSpec, hargs]
    | list items =>
      simp only [isCoreExpr] at hc
      have hargs := evalList_env_agree (ih env1 env2) items hc (fun z hz => hag z (by simpa [freeVars] using hz))
      simp only [evalSpec, hargs]
    | nil => rfl
    | cons _ _ => rfl
    | letx x a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have ha := ih env1 env2 a hc.1 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, ha]
      cases evalSpec ds fuel env2 a with
      | none => rfl
      | some va =>
        refine ih ((x, va) :: env1) ((x, va) :: env2) b hc.2 ?_
        intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [List.lookup]
        · have hne : (z == x) = false := beq_false_of_ne hzx
          have hne' : (z != x) = true := by simp [bne, hne]
          simp only [List.lookup, hne]
          exact hag z (by simp [freeVars, hz, hne'])
    | each b x lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have hlo := ih env1 env2 lo hc.1.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have hhi := ih env1 env2 hi hc.1.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, hlo, hhi]
      cases evalSpec ds fuel env2 lo with
      | none => rfl
      | some vlo =>
        cases evalSpec ds fuel env2 hi with
        | none => cases vlo <;> rfl
        | some vhi =>
          cases vlo with
          | int li =>
            cases vhi with
            | int hi' =>
              dsimp only
              congr 1
              refine evalEach_env_agree (fun i => ?_) _ _
              refine ih ((x, .int i) :: env1) ((x, .int i) :: env2) b hc.2 ?_
              intro z hz
              by_cases hzx : z = x
              · subst hzx; simp [List.lookup]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have hne' : (z != x) = true := by simp [bne, hne]
                simp only [List.lookup, hne]
                exact hag z (by simp [freeVars, hz, hne'])
            | _ => rfl
          | _ => rfl
    | slice a lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      have h1 := ih env1 env2 a hc.1.1 (fun z hz => hag z (by simp [freeVars, hz]))
      have h2 := ih env1 env2 lo hc.1.2 (fun z hz => hag z (by simp [freeVars, hz]))
      have h3 := ih env1 env2 hi hc.2 (fun z hz => hag z (by simp [freeVars, hz]))
      simp only [evalSpec, h1, h2, h3]
    | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp [isCoreExpr] at hc

private theorem evalList_mono_all (ds : List Def) (env : List (String × Val)) {f1 f2 : Nat} (hle : f1 ≤ f2) :
    ∀ {args vs}, evalList (evalSpec ds f1 env) args = some vs → evalList (evalSpec ds f2 env) args = some vs
  | .nil, _, h => h
  | .cons a rest, _, h => by
    simp only [evalList] at h ⊢
    cases ha : evalSpec ds f1 env a with
    | none => rw [ha] at h; contradiction
    | some va =>
      rw [ha] at h
      cases hr : evalList (evalSpec ds f1 env) rest with
      | none => rw [hr] at h; contradiction
      | some vr =>
        rw [hr] at h
        rw [evalSpec_mono ds f1 ha f2 hle, evalList_mono_all ds env hle hr]
        exact h
  | .num _, _, h | .name _, _, h | .bin _ _ _, _, h | .ifx _ _ _, _, h | .index _ _, _, h | .call _ _, _, h
  | .list _, _, h | .letx _ _ _, _, h | .each _ _ _ _, _, h | .slice _ _ _, _, h | .withx _ _, _, h
  | .record _ _, _, h | .field _ _, _, h | .theNumber _ _ _ _ _, _, h | .thePower _ _ _, _, h => by
    simp [evalList] at h

private theorem evalEach_mono_all (ds : List Def) (env : List (String × Val)) (x : String) (b : SExpr)
    {f1 f2 : Nat} (hle : f1 ≤ f2) :
    ∀ k lo vs, evalEach (fun i => evalSpec ds f1 ((x, .int i) :: env) b) k lo = some vs →
      evalEach (fun i => evalSpec ds f2 ((x, .int i) :: env) b) k lo = some vs
  | 0, _, _, h => h
  | k + 1, lo, _, h => by
    simp only [evalEach] at h ⊢
    cases h1 : evalSpec ds f1 ((x, .int lo) :: env) b with
    | none => rw [h1] at h; contradiction
    | some v =>
      rw [h1] at h
      cases h2 : evalEach (fun i => evalSpec ds f1 ((x, .int i) :: env) b) k (lo + 1) with
      | none => rw [h2] at h; contradiction
      | some vr =>
        rw [h2] at h
        rw [evalSpec_mono ds f1 h1 f2 hle, evalEach_mono_all ds env x b hle k (lo + 1) vr h2]
        exact h

private theorem evalEach_lift_Value {ds : List Def} {env : List (String × Val)} {x : String} {b' : SExpr}
    {ev1 : Int → Option Val}
    (h : ∀ i vi, ev1 i = some vi → Value ds ((x, .int i) :: env) b' vi) :
    ∀ k lo vs, evalEach ev1 k lo = some vs →
      ∃ f, evalEach (fun i => evalSpec ds f ((x, .int i) :: env) b') k lo = some vs
  | 0, _, _, hs => ⟨0, hs⟩
  | k + 1, lo, _, hs => by
    simp only [evalEach] at hs
    cases h1 : ev1 lo with
    | none => rw [h1] at hs; contradiction
    | some v =>
      rw [h1] at hs
      cases h2 : evalEach ev1 k (lo + 1) with
      | none => rw [h2] at hs; contradiction
      | some vr =>
        rw [h2] at hs
        obtain ⟨f1, hf1⟩ := h lo v h1
        obtain ⟨f2, hf2⟩ := evalEach_lift_Value h k (lo + 1) vr h2
        refine ⟨max f1 f2, ?_⟩
        simp only [evalEach]
        rw [evalSpec_mono ds f1 hf1 (max f1 f2) (Nat.le_max_left _ _),
            evalEach_mono_all ds env x b' (Nat.le_max_right _ _) k (lo + 1) vr hf2]
        exact hs

private theorem evalSpec_subst_env (ds : List Def) (x : String) (e' : SExpr) (heCore : isCoreExpr e' = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (ve : Val) (t : SExpr) (v : Val),
      Value ds env e' ve →
      isCoreExpr t = true →
      noCapture (freeVars e') t = true →
      evalSpec ds fuel ((x, ve) :: env) t = some v →
      Value ds env (substExpr x e' t) v
  | 0, _, _, _, _, _, _, _, hs => by simp [evalSpec] at hs
  | fuel + 1, env, ve, t, v, he, hc, hnc, hs => by
    have ih := evalSpec_subst_env ds x e' heCore fuel
    cases t with
    | num n => exact ⟨1, by simpa [substExpr, evalSpec] using hs⟩
    | name y =>
      dsimp only [substExpr]
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [evalSpec, List.lookup, beq_self_eq_true] at hs
        injection hs with hv; subst hv; exact he
      · have hne : (y == x) = false := beq_false_of_ne hyx
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [evalSpec, List.lookup, hne] at hs
        exact ⟨1, by simpa [evalSpec] using hs⟩
    | bin op a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec ds fuel ((x, ve) :: env) b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
          obtain ⟨fb, hfb⟩ := ih env ve b vb he hc.2 hnc.2 hb
          refine ⟨max fa fb + 1, ?_⟩
          simp only [substExpr, evalSpec,
            evalSpec_mono ds fa hfa (max fa fb) (Nat.le_max_left _ _),
            evalSpec_mono ds fb hfb (max fa fb) (Nat.le_max_right _ _)]
          exact hs
    | ifx c a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases hcv : evalSpec ds fuel ((x, ve) :: env) c with
      | none => rw [hcv] at hs; simp at hs
      | some vc =>
        rw [hcv] at hs
        obtain ⟨fc, hfc⟩ := ih env ve c vc he hc.1.1 hnc.1.1 hcv
        cases vc with
        | bool bv =>
          cases bv with
          | true =>
            obtain ⟨fa, hfa⟩ := ih env ve a v he hc.1.2 hnc.1.2 hs
            refine ⟨max fc fa + 1, ?_⟩
            simp only [substExpr, evalSpec,
              evalSpec_mono ds fc hfc (max fc fa) (Nat.le_max_left _ _),
              evalSpec_mono ds fa hfa (max fc fa) (Nat.le_max_right _ _)]
          | false =>
            obtain ⟨fb, hfb⟩ := ih env ve b v he hc.2 hnc.2 hs
            refine ⟨max fc fb + 1, ?_⟩
            simp only [substExpr, evalSpec,
              evalSpec_mono ds fc hfc (max fc fb) (Nat.le_max_left _ _),
              evalSpec_mono ds fb hfb (max fc fb) (Nat.le_max_right _ _)]
        | _ => simp at hs
    | index a i =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hi : evalSpec ds fuel ((x, ve) :: env) i with
        | none => rw [hi] at hs; simp at hs
        | some vi =>
          rw [hi] at hs
          obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
          obtain ⟨fi, hfi⟩ := ih env ve i vi he hc.2 hnc.2 hi
          refine ⟨max fa fi + 1, ?_⟩
          simp only [substExpr, evalSpec,
            evalSpec_mono ds fa hfa (max fa fi) (Nat.le_max_left _ _),
            evalSpec_mono ds fi hfi (max fa fi) (Nat.le_max_right _ _)]
          exact hs
    | call f args =>
      simp only [isCoreExpr] at hc
      simp only [noCapture] at hnc
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec ds fuel ((x, ve) :: env)) args with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec ds fa env) (substExpr x e' args) = some vs := by
          clear hs
          induction args generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [substExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noCapture, Bool.and_eq_true] at hnc
            simp only [evalList] at hargs
            cases ha : evalSpec ds fuel ((x, ve) :: env) a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec ds fuel ((x, ve) :: env)) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnc.2 vr hr
                refine ⟨max fa fr, ?_⟩
                simp only [substExpr, evalList,
                  evalSpec_mono ds fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all ds env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        refine ⟨max fa fuel + 1, ?_⟩
        simp only [substExpr, evalSpec, evalList_mono_all ds env (Nat.le_max_left _ _) hfa]
        by_cases hlen : f == "len"
        · simp only [hlen, ↓reduceIte] at hs ⊢; exact hs
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          by_cases hown : own.contains f
          · simp only [hown, ↓reduceIte] at hs ⊢; exact hs
          · simp only [hown, Bool.false_eq_true, ↓reduceIte] at hs ⊢
            cases hfd : findDef ds f with
            | none => rw [hfd] at hs; simp at hs
            | some d =>
              rw [hfd] at hs
              by_cases hplen : d.params.length == vs.length
              · simp only [hplen, ↓reduceIte] at hs ⊢
                exact evalSpec_mono ds fuel hs (max fa fuel) (Nat.le_max_right _ _)
              · simp only [hplen, Bool.false_eq_true, ↓reduceIte] at hs; simp at hs
    | list items =>
      simp only [isCoreExpr] at hc
      simp only [noCapture] at hnc
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec ds fuel ((x, ve) :: env)) items with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec ds fa env) (substExpr x e' items) = some vs := by
          clear hs
          induction items generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [substExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noCapture, Bool.and_eq_true] at hnc
            simp only [evalList] at hargs
            cases ha : evalSpec ds fuel ((x, ve) :: env) a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec ds fuel ((x, ve) :: env)) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnc.2 vr hr
                refine ⟨max fa fr, ?_⟩
                simp only [substExpr, evalList,
                  evalSpec_mono ds fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all ds env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        exact ⟨fa + 1, by simp only [substExpr, evalSpec, hfa]; exact hs⟩
    | nil => simp [evalSpec] at hs
    | cons _ _ => simp [evalSpec] at hs
    | letx y a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true, Bool.not_eq_true'] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1 hnc.1.2 ha
        by_cases hyx : y = x
        · subst hyx
          have hb_ag : evalSpec ds fuel ((y, va) :: env) b = some v := by
            rw [← hs]
            refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
            intro z _; by_cases hzy : z = y
            · subst hzy; simp [List.lookup]
            · simp [List.lookup, beq_false_of_ne hzy]
          refine ⟨max fa fuel + 1, ?_⟩
          simp only [substExpr, beq_self_eq_true, ↓reduceIte, evalSpec,
            evalSpec_mono ds fa hfa (max fa fuel) (Nat.le_max_left _ _),
            evalSpec_mono ds fuel hb_ag (max fa fuel) (Nat.le_max_right _ _)]
        · have hne : (y == x) = false := beq_false_of_ne hyx
          have he' : Value ds ((y, va) :: env) e' ve := by
            obtain ⟨fe, hfe⟩ := he
            refine ⟨fe, ?_⟩
            rw [← hfe]
            refine evalSpec_env_agree ds fe _ _ e' heCore ?_
            intro z hz
            have hzy : z ≠ y := fun hEq => by
              subst hEq; have : (freeVars e').contains z = true := List.contains_iff_mem.mpr hz
              rw [this] at hnc; exact Bool.noConfusion hnc.1.1
            simp [List.lookup, beq_false_of_ne hzy]
          have hs' : evalSpec ds fuel ((x, ve) :: (y, va) :: env) b = some v := by
            rw [← hs]
            refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
            intro z _
            by_cases hzx : z = x
            · subst hzx
              simp [List.lookup, beq_false_of_ne (Ne.symm hyx)]
            · have hzx' : (z == x) = false := beq_false_of_ne hzx
              by_cases hzy : z = y
              · subst hzy; simp [List.lookup, hzx']
              · simp [List.lookup, hzx', beq_false_of_ne hzy]
          obtain ⟨fb, hfb⟩ := ih ((y, va) :: env) ve b v he' hc.2 hnc.2 hs'
          refine ⟨max fa fb + 1, ?_⟩
          simp only [substExpr, hne, Bool.false_eq_true, ↓reduceIte, evalSpec,
            evalSpec_mono ds fa hfa (max fa fb) (Nat.le_max_left _ _),
            evalSpec_mono ds fb hfb (max fa fb) (Nat.le_max_right _ _)]
    | each b y lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true, Bool.not_eq_true'] at hnc
      simp only [evalSpec] at hs
      cases hlo : evalSpec ds fuel ((x, ve) :: env) lo with
      | none => rw [hlo] at hs; simp at hs
      | some vlo =>
        rw [hlo] at hs
        cases hhi : evalSpec ds fuel ((x, ve) :: env) hi with
        | none => rw [hhi] at hs; simp at hs
        | some vhi =>
          rw [hhi] at hs
          cases vlo with
          | int li =>
            cases vhi with
            | int hi' =>
              dsimp only at hs
              obtain ⟨flo, hflo⟩ := ih env ve lo (.int li) he hc.1.1 hnc.1.1.2 hlo
              obtain ⟨fhi, hfhi⟩ := ih env ve hi (.int hi') he hc.1.2 hnc.1.2 hhi
              cases hev : evalEach (fun i => evalSpec ds fuel ((y, .int i) :: (x, ve) :: env) b) (hi' - li).toNat li with
              | none => rw [hev] at hs; simp at hs
              | some vs =>
                rw [hev] at hs
                have hbody : ∀ i vi, evalSpec ds fuel ((y, .int i) :: (x, ve) :: env) b = some vi →
                    Value ds ((y, .int i) :: env) (if y == x then b else substExpr x e' b) vi := by
                  intro i vi hbi
                  by_cases hyx : y = x
                  · subst hyx
                    simp only [beq_self_eq_true, ↓reduceIte]
                    refine ⟨fuel, ?_⟩
                    rw [← hbi]
                    refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
                    intro z _; by_cases hzy : z = y
                    · subst hzy; simp [List.lookup]
                    · simp [List.lookup, beq_false_of_ne hzy]
                  · have hne : (y == x) = false := beq_false_of_ne hyx
                    simp only [hne, Bool.false_eq_true, ↓reduceIte]
                    have he' : Value ds ((y, .int i) :: env) e' ve := by
                      obtain ⟨fe, hfe⟩ := he
                      refine ⟨fe, ?_⟩
                      rw [← hfe]
                      refine evalSpec_env_agree ds fe _ _ e' heCore ?_
                      intro z hz
                      have hzy : z ≠ y := fun hEq => by
                        subst hEq; have : (freeVars e').contains z = true := List.contains_iff_mem.mpr hz
                        rw [this] at hnc; exact Bool.noConfusion hnc.1.1.1
                      simp [List.lookup, beq_false_of_ne hzy]
                    have hbi' : evalSpec ds fuel ((x, ve) :: (y, .int i) :: env) b = some vi := by
                      rw [← hbi]
                      refine evalSpec_env_agree ds fuel _ _ b hc.2 ?_
                      intro z _
                      by_cases hzx : z = x
                      · subst hzx; simp [List.lookup, beq_false_of_ne (Ne.symm hyx)]
                      · have hzx' : (z == x) = false := beq_false_of_ne hzx
                        by_cases hzy : z = y
                        · subst hzy; simp [List.lookup, hzx']
                        · simp [List.lookup, hzx', beq_false_of_ne hzy]
                    exact ih ((y, .int i) :: env) ve b vi he' hc.2 hnc.2 hbi'
                obtain ⟨fb, hfb⟩ := evalEach_lift_Value hbody (hi' - li).toNat li vs hev
                let F := max (max flo fhi) fb
                refine ⟨F + 1, ?_⟩
                simp only [substExpr, evalSpec,
                  evalSpec_mono ds flo hflo F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
                  evalSpec_mono ds fhi hfhi F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))]
                have hEm := evalEach_mono_all ds env y (if y == x then b else substExpr x e' b) (Nat.le_max_right (max flo fhi) fb) (hi' - li).toNat li vs hfb
                rw [hEm]; exact hs
            | _ => simp at hs
          | _ => simp at hs
    | slice a lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noCapture, Bool.and_eq_true] at hnc
      simp only [evalSpec] at hs
      cases ha : evalSpec ds fuel ((x, ve) :: env) a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hlo : evalSpec ds fuel ((x, ve) :: env) lo with
        | none => rw [hlo] at hs; simp at hs
        | some vlo =>
          rw [hlo] at hs
          cases hhi : evalSpec ds fuel ((x, ve) :: env) hi with
          | none => rw [hhi] at hs; simp at hs
          | some vhi =>
            rw [hhi] at hs
            obtain ⟨fa, hfa⟩ := ih env ve a va he hc.1.1 hnc.1.1 ha
            obtain ⟨flo, hflo⟩ := ih env ve lo vlo he hc.1.2 hnc.1.2 hlo
            obtain ⟨fhi, hfhi⟩ := ih env ve hi vhi he hc.2 hnc.2 hhi
            let F := max (max fa flo) fhi
            refine ⟨F + 1, ?_⟩
            simp only [substExpr, evalSpec,
              evalSpec_mono ds fa hfa F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
              evalSpec_mono ds flo hflo F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
              evalSpec_mono ds fhi hfhi F (Nat.le_max_right _ _)]
            exact hs
    | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp [isCoreExpr] at hc

private theorem evalSpec_unlet_rename {dsNew dsOld : List Def} {names : List String} {ren : String → String}
    (hsafe : ∀ f, f ≠ "len" → !own.contains f → ren f ≠ "len" ∧ !own.contains (ren f))
    (hsub : ∀ f, names.contains f = true → f ≠ "len" → !own.contains f →
      ∃ dNew dOld, findDef dsNew f = some dNew ∧ findDef dsOld (ren f) = some dOld ∧
        dOld.params = dNew.params ∧
        dOld.body = renameExpr ren (unletExpr dNew.body) ∧
        isCoreExpr dNew.body = true ∧ noLetShadow dNew.body = true ∧ callsIn names dNew.body = true) :
    ∀ (fuel : Nat) (env : List (String × Val)) (e : SExpr) (v : Val),
      isCoreExpr e = true → noLetShadow e = true → callsIn names e = true →
      evalSpec dsNew fuel env e = some v →
      Value dsOld env (renameExpr ren (unletExpr e)) v
  | 0, _, _, _, _, _, _, hs => by simp [evalSpec] at hs
  | fuel + 1, env, e, v, hc, hnl, hci, hs => by
    have ih := evalSpec_unlet_rename hsafe hsub fuel
    cases e with
    | num n => exact ⟨1, by simpa [unletExpr, renameExpr, evalSpec] using hs⟩
    | name x => exact ⟨1, by simpa [unletExpr, renameExpr, evalSpec] using hs⟩
    | bin op a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hb : evalSpec dsNew fuel env b with
        | none => rw [hb] at hs; simp at hs
        | some vb =>
          rw [hb] at hs
          obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hci.1 ha
          obtain ⟨fb, hfb⟩ := ih env b vb hc.2 hnl.2 hci.2 hb
          refine ⟨max fa fb + 1, ?_⟩
          simp only [unletExpr, renameExpr, evalSpec,
            evalSpec_mono dsOld fa hfa (max fa fb) (Nat.le_max_left _ _),
            evalSpec_mono dsOld fb hfb (max fa fb) (Nat.le_max_right _ _)]
          exact hs
    | ifx c a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases hcv : evalSpec dsNew fuel env c with
      | none => rw [hcv] at hs; simp at hs
      | some vc =>
        rw [hcv] at hs
        obtain ⟨fc, hfc⟩ := ih env c vc hc.1.1 hnl.1.1 hci.1.1 hcv
        cases vc with
        | bool bv =>
          cases bv with
          | true =>
            obtain ⟨fa, hfa⟩ := ih env a v hc.1.2 hnl.1.2 hci.1.2 hs
            refine ⟨max fc fa + 1, ?_⟩
            simp only [unletExpr, renameExpr, evalSpec,
              evalSpec_mono dsOld fc hfc (max fc fa) (Nat.le_max_left _ _),
              evalSpec_mono dsOld fa hfa (max fc fa) (Nat.le_max_right _ _)]
          | false =>
            obtain ⟨fb, hfb⟩ := ih env b v hc.2 hnl.2 hci.2 hs
            refine ⟨max fc fb + 1, ?_⟩
            simp only [unletExpr, renameExpr, evalSpec,
              evalSpec_mono dsOld fc hfc (max fc fb) (Nat.le_max_left _ _),
              evalSpec_mono dsOld fb hfb (max fc fb) (Nat.le_max_right _ _)]
        | _ => simp at hs
    | index a i =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hi : evalSpec dsNew fuel env i with
        | none => rw [hi] at hs; simp at hs
        | some vi =>
          rw [hi] at hs
          obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hci.1 ha
          obtain ⟨fi, hfi⟩ := ih env i vi hc.2 hnl.2 hci.2 hi
          refine ⟨max fa fi + 1, ?_⟩
          simp only [unletExpr, renameExpr, evalSpec,
            evalSpec_mono dsOld fa hfa (max fa fi) (Nat.le_max_left _ _),
            evalSpec_mono dsOld fi hfi (max fa fi) (Nat.le_max_right _ _)]
          exact hs
    | call f args =>
      simp only [isCoreExpr] at hc
      simp only [noLetShadow] at hnl
      simp only [callsIn, Bool.and_eq_true, Bool.or_eq_true] at hci
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec dsNew fuel env) args with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec dsOld fa env) (renameExpr ren (unletExpr args)) = some vs := by
          have hcia := hci.2
          clear hs hci
          induction args generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [unletExpr, renameExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noLetShadow, Bool.and_eq_true] at hnl
            simp only [callsIn, Bool.and_eq_true] at hcia
            simp only [evalList] at hargs
            cases ha : evalSpec dsNew fuel env a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec dsNew fuel env) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hcia.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnl.2 vr hr hcia.2
                refine ⟨max fa fr, ?_⟩
                simp only [unletExpr, renameExpr, evalList,
                  evalSpec_mono dsOld fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all dsOld env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        cases hlen : (f == "len") with
        | true =>
          refine ⟨fa + 1, ?_⟩
          simp only [unletExpr, renameExpr, hlen, Bool.true_or, ↓reduceIte, evalSpec, hfa]
          simp only [hlen, ↓reduceIte] at hs; exact hs
        | false =>
          cases hown : own.contains f with
          | true =>
            refine ⟨fa + 1, ?_⟩
            simp only [unletExpr, renameExpr, hlen, hown, Bool.or_true, ↓reduceIte, evalSpec, hfa]
            simp only [hlen, hown, Bool.false_eq_true, ↓reduceIte] at hs; exact hs
          | false =>
            have hfnm : names.contains f = true := by
              rcases hci.1 with (h1 | h2) | h3
              · rw [hlen] at h1; exact Bool.noConfusion h1
              · rw [hown] at h2; exact Bool.noConfusion h2
              · exact h3
            have hneLen : f ≠ "len" := fun hEq => by rw [hEq] at hlen; exact Bool.noConfusion hlen
            have hnotOwn : (!own.contains f) = true := by rw [hown]; rfl
            obtain ⟨dNew, dOld, hfdNew, hfdOld, hpEq, hbEq, hdC, hdNL, hdCI⟩ := hsub f hfnm hneLen hnotOwn
            have ⟨hrLen, hrOwn⟩ := hsafe f hneLen hnotOwn
            simp only [hlen, hown, Bool.false_eq_true, ↓reduceIte, hfdNew] at hs
            by_cases hplen : dNew.params.length == vs.length
            · simp only [hplen, ↓reduceIte] at hs
              obtain ⟨fb, hfb⟩ := ih (dNew.params.zip vs) dNew.body v hdC hdNL hdCI hs
              refine ⟨max fa fb + 1, ?_⟩
              have hlenR : (ren f == "len") = false := beq_false_of_ne hrLen
              have hownR : own.contains (ren f) = false := by cases h : own.contains (ren f) <;> simp_all
              simp only [unletExpr, renameExpr, hlen, hown, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                evalSpec, evalList_mono_all dsOld env (Nat.le_max_left _ _) hfa, hlenR, hownR, hfdOld, hpEq,
                hplen, hbEq]
              exact evalSpec_mono dsOld fb hfb (max fa fb) (Nat.le_max_right _ _)
            · simp only [hplen, Bool.false_eq_true, ↓reduceIte] at hs; simp at hs
    | list items =>
      simp only [isCoreExpr] at hc
      simp only [noLetShadow] at hnl
      simp only [callsIn] at hci
      simp only [evalSpec] at hs
      cases hargs : evalList (evalSpec dsNew fuel env) items with
      | none => rw [hargs] at hs; simp at hs
      | some vs =>
        rw [hargs] at hs
        have hlift : ∃ fa, evalList (evalSpec dsOld fa env) (renameExpr ren (unletExpr items)) = some vs := by
          clear hs
          induction items generalizing vs with
          | nil => simp only [evalList] at hargs; exact ⟨0, by simpa [unletExpr, renameExpr, evalList] using hargs⟩
          | cons a rest iha ihr =>
            simp only [isCoreExpr, Bool.and_eq_true] at hc
            simp only [noLetShadow, Bool.and_eq_true] at hnl
            simp only [callsIn, Bool.and_eq_true] at hci
            simp only [evalList] at hargs
            cases ha : evalSpec dsNew fuel env a with
            | none => rw [ha] at hargs; contradiction
            | some va =>
              rw [ha] at hargs
              cases hr : evalList (evalSpec dsNew fuel env) rest with
              | none => rw [hr] at hargs; contradiction
              | some vr =>
                rw [hr] at hargs
                obtain ⟨fa, hfa⟩ := ih env a va hc.1 hnl.1 hci.1 ha
                obtain ⟨fr, hfr⟩ := ihr hc.2 hnl.2 hci.2 vr hr
                refine ⟨max fa fr, ?_⟩
                simp only [unletExpr, renameExpr, evalList,
                  evalSpec_mono dsOld fa hfa (max fa fr) (Nat.le_max_left _ _),
                  evalList_mono_all dsOld env (Nat.le_max_right _ _) hfr]
                exact hargs
          | _ => simp [evalList] at hargs
        obtain ⟨fa, hfa⟩ := hlift
        exact ⟨fa + 1, by simp only [unletExpr, renameExpr, evalSpec, hfa]; exact hs⟩
    | nil => simp [evalSpec] at hs
    | cons _ _ => simp [evalSpec] at hs
    | letx x a b =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        have hva := ih env a va hc.1 hnl.1.1 hci.1 ha
        obtain ⟨fb, hfb⟩ := ih ((x, va) :: env) b v hc.2 hnl.1.2 hci.2 hs
        have heCore : isCoreExpr (renameExpr ren (unletExpr a)) = true := by
          rw [isCoreExpr_rename]; exact isCoreExpr_unlet a hc.1
        have htCore : isCoreExpr (renameExpr ren (unletExpr b)) = true := by
          rw [isCoreExpr_rename]; exact isCoreExpr_unlet b hc.2
        have hnc : noCapture (freeVars (renameExpr ren (unletExpr a))) (renameExpr ren (unletExpr b)) = true := by
          rw [freeVars_rename, noCapture_rename]; exact hnl.2
        have hsubV := evalSpec_subst_env dsOld x (renameExpr ren (unletExpr a)) heCore fb env va
          (renameExpr ren (unletExpr b)) v hva htCore hnc hfb
        simpa [unletExpr, renameExpr_subst] using hsubV
    | each b x lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases hlo : evalSpec dsNew fuel env lo with
      | none => rw [hlo] at hs; simp at hs
      | some vlo =>
        rw [hlo] at hs
        cases hhi : evalSpec dsNew fuel env hi with
        | none => rw [hhi] at hs; simp at hs
        | some vhi =>
          rw [hhi] at hs
          cases vlo with
          | int li =>
            cases vhi with
            | int hi' =>
              dsimp only at hs
              obtain ⟨flo, hflo⟩ := ih env lo (.int li) hc.1.1 hnl.1.1 hci.1.1 hlo
              obtain ⟨fhi, hfhi⟩ := ih env hi (.int hi') hc.1.2 hnl.1.2 hci.1.2 hhi
              cases hev : evalEach (fun i => evalSpec dsNew fuel ((x, .int i) :: env) b) (hi' - li).toNat li with
              | none => rw [hev] at hs; simp at hs
              | some vs =>
                rw [hev] at hs
                have hbody : ∀ i vi, evalSpec dsNew fuel ((x, .int i) :: env) b = some vi →
                    Value dsOld ((x, .int i) :: env) (renameExpr ren (unletExpr b)) vi :=
                  fun i vi hbi => ih ((x, .int i) :: env) b vi hc.2 hnl.2 hci.2 hbi
                obtain ⟨fb, hfb⟩ := evalEach_lift_Value hbody (hi' - li).toNat li vs hev
                let F := max (max flo fhi) fb
                refine ⟨F + 1, ?_⟩
                simp only [unletExpr, renameExpr, evalSpec,
                  evalSpec_mono dsOld flo hflo F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
                  evalSpec_mono dsOld fhi hfhi F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))]
                have hEm := evalEach_mono_all dsOld env x (renameExpr ren (unletExpr b)) (Nat.le_max_right (max flo fhi) fb) (hi' - li).toNat li vs hfb
                rw [hEm]; exact hs
            | _ => simp at hs
          | _ => simp at hs
    | slice a lo hi =>
      simp only [isCoreExpr, Bool.and_eq_true] at hc
      simp only [noLetShadow, Bool.and_eq_true] at hnl
      simp only [callsIn, Bool.and_eq_true] at hci
      simp only [evalSpec] at hs
      cases ha : evalSpec dsNew fuel env a with
      | none => rw [ha] at hs; simp at hs
      | some va =>
        rw [ha] at hs
        cases hlo : evalSpec dsNew fuel env lo with
        | none => rw [hlo] at hs; simp at hs
        | some vlo =>
          rw [hlo] at hs
          cases hhi : evalSpec dsNew fuel env hi with
          | none => rw [hhi] at hs; simp at hs
          | some vhi =>
            rw [hhi] at hs
            obtain ⟨fa, hfa⟩ := ih env a va hc.1.1 hnl.1.1 hci.1.1 ha
            obtain ⟨flo, hflo⟩ := ih env lo vlo hc.1.2 hnl.1.2 hci.1.2 hlo
            obtain ⟨fhi, hfhi⟩ := ih env hi vhi hc.2 hnl.2 hci.2 hhi
            let F := max (max fa flo) fhi
            refine ⟨F + 1, ?_⟩
            simp only [unletExpr, renameExpr, evalSpec,
              evalSpec_mono dsOld fa hfa F (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
              evalSpec_mono dsOld flo hflo F (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)),
              evalSpec_mono dsOld fhi hfhi F (Nat.le_max_right _ _)]
            exact hs
    | withx _ _ | record _ _ | field _ _ | theNumber _ _ _ _ _ | thePower _ _ _ =>
      simp [isCoreExpr] at hc

/-- Lift `Value dsNew env e v` to `Value dsOld env (renameExpr ren (unletExpr e)) v`,
checked against finite expected-definition tables via decidable structural equivalence. -/
theorem Value_unlet_rename {dsNew dsOld expectedNew : List Def} {ren : String → String}
    (hShapeNew : ∀ d ∈ expectedNew, findDef dsNew d.name = some d)
    (hsafe : ∀ f, f ≠ "len" → !own.contains f → ren f ≠ "len" ∧ !own.contains (ren f))
    (hCheck : expectedNew.all (fun dNew =>
      match findDef dsOld (ren dNew.name) with
      | some dOld =>
        decide (dOld.params = dNew.params) &&
        decide (dOld.body = renameExpr ren (unletExpr dNew.body)) &&
        isCoreExpr dNew.body && noLetShadow dNew.body &&
        callsIn (expectedNew.map Def.name) dNew.body
      | none => false) = true)
    {env : List (String × Val)} {e : SExpr} {v : Val}
    (hc : isCoreExpr e = true) (hnl : noLetShadow e = true)
    (hci : callsIn (expectedNew.map Def.name) e = true)
    (hv : Value dsNew env e v) :
    Value dsOld env (renameExpr ren (unletExpr e)) v := by
  have hall := List.all_eq_true.mp hCheck
  have hsub : ∀ f, (expectedNew.map Def.name).contains f = true → f ≠ "len" → !own.contains f →
      ∃ dNew dOld, findDef dsNew f = some dNew ∧ findDef dsOld (ren f) = some dOld ∧
        dOld.params = dNew.params ∧
        dOld.body = renameExpr ren (unletExpr dNew.body) ∧
        isCoreExpr dNew.body = true ∧ noLetShadow dNew.body = true ∧
        callsIn (expectedNew.map Def.name) dNew.body = true := by
    intro f hmem _ _
    have hm : f ∈ expectedNew.map Def.name := List.contains_iff_mem.mp hmem
    obtain ⟨dNew, hdMem, hdNm⟩ := List.mem_map.mp hm
    subst hdNm
    have hc1 := hall dNew hdMem
    cases hfdOld : findDef dsOld (ren dNew.name) with
    | none => simp only [hfdOld] at hc1; exact absurd hc1 (by decide)
    | some dOld =>
      simp only [hfdOld, Bool.and_eq_true, decide_eq_true_eq] at hc1
      exact ⟨dNew, dOld, hShapeNew dNew hdMem, rfl, hc1.1.1.1.1, hc1.1.1.1.2, hc1.1.1.2, hc1.1.2, hc1.2⟩
  obtain ⟨fuel, hf⟩ := hv
  exact evalSpec_unlet_rename hsafe hsub fuel env e v hc hnl hci hf

end DecodeEval
