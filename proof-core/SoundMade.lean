import SoundState
/-!
# Lists made thing by thing

A definition whose body is `[b for x in 0..n]`, or the bytes of such numbers, gives a list of which each element can be spoken of
by itself. Here: that the list has a value exactly where all its elements have one, and what its bytes then are.
-/
namespace Ode
open Arithmetic

/-! ## A number and its bytes -/

theorem load_add (mem : Nat → Byte) : ∀ (m a n : Nat), load mem a (m + n) = load mem a m + 256 ^ m * load mem (a + m) n
  | 0, a, n => by simp [load]
  | m + 1, a, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [load]
    rw [load_add mem m (a + 1) n, show a + 1 + m = a + (m + 1) by omega, Nat.mul_add, Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc]

/-- Bytes that are those of a number, the lowest first, are the number without what lies above them. -/
theorem load_bytes (mem : Nat → Byte) : ∀ (n a x : Nat), (∀ k, k < n → (mem (a + k)).val = x / 256 ^ k % 256) → load mem a n = x % 256 ^ n
  | 0, _, _, _ => by simp [load, Nat.mod_one]
  | n + 1, a, x, h => by
    have h0 := h 0 (Nat.succ_pos _)
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    have ih := load_bytes mem n (a + 1) (x / 256) fun k hk => by
      have := h (k + 1) (by omega)
      rw [show a + 1 + k = a + (k + 1) by omega, this, Nat.div_div_eq_div_mul, Nat.pow_succ']
    simp only [load]
    rw [ih, h0, Nat.pow_succ', Nat.mod_mul]

/-! ## Words and their bytes -/

theorem map_range_succ {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

theorem map_range_add4 {α : Type} (f : Nat → α) (n : Nat) :
    (List.range (n + 4)).map f = f 0 :: f 1 :: f 2 :: f 3 :: (List.range n).map (fun i => f (i + 4)) := by
  rw [show n + 4 = n + 1 + 1 + 1 + 1 from rfl, map_range_succ, map_range_succ, map_range_succ, map_range_succ]

theorem toWords_mem (mem : Nat → Byte) : ∀ (count a : Nat),
    toWords ((List.range (4 * count)).map fun k => Val.int ((mem (a + k)).val : Nat)) =
      some ((List.range count).map fun i => Val.word (load mem (a + 4 * i) 4))
  | 0, _ => rfl
  | count + 1, a => by
    have b := fun k => (mem k).isLt
    have b0 := b (a + 0); have b1 := b (a + 1); have b2 := b (a + 2); have b3 := b (a + 3)
    rw [show 4 * (count + 1) = 4 * count + 4 from rfl, map_range_add4, map_range_succ]
    simp only [toWords]
    rw [if_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
      show (fun i => Val.int ((mem (a + (i + 4))).val : Nat)) = fun k => Val.int ((mem (a + 4 + k)).val : Nat) from
        funext fun i => by rw [show a + (i + 4) = a + 4 + i by omega],
      toWords_mem mem count (a + 4)]
    simp only [Option.map_some, Option.some.injEq, List.cons.injEq, Val.word.injEq, Int.toNat_natCast]
    refine ⟨?_, List.map_congr_left fun i _ => by rw [show a + 4 + 4 * i = a + 4 * (i + 1) by omega]⟩
    simp only [load, Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at b0 ⊢
    omega

theorem toWords_length : ∀ {l ws : List Val}, toWords l = some ws → l.length = 4 * ws.length
  | [], _, h => by simp only [toWords, Option.some.injEq] at h; subst h; rfl
  | v0 :: rest0, ws, h => by
    unfold toWords at h
    split at h
    · next hl => cases hl
    · next a b c d rest hl =>
      injection hl with e1 e2; subst e1 e2
      split at h
      · cases hw : toWords rest with
        | none => simp [hw] at h
        | some ws' =>
          simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
          have := toWords_length hw
          simp only [List.length_cons]; omega
      · cases h
    · cases h

/-- The bytes of the words that bytes are, are those bytes. -/
theorem ofWords_toWords : ∀ {l ws : List Val}, toWords l = some ws → ofWords ws = some l
  | [], _, h => by simp only [toWords, Option.some.injEq] at h; subst h; rfl
  | v0 :: rest0, ws, h => by
    unfold toWords at h
    split at h
    · next hl => cases hl
    · next a b c d rest hl =>
      injection hl with e1 e2; subst e1 e2
      split at h
      · next hr =>
        cases hw : toWords rest with
        | none => simp [hw] at h
        | some ws' =>
          simp only [hw, Option.map_some, Option.some.injEq] at h; subst h
          simp only [ofWords, ofWords_toWords hw, Option.map_some]
          rw [if_pos (by unfold W32; omega)]
          simp only [Option.some.injEq, List.cons.injEq, Val.int.injEq, and_true]
          omega
      · cases h
    · cases h

/-- And the words of the bytes of words are those words. -/
theorem toWords_ofWords : ∀ {ws l : List Val}, ofWords ws = some l → toWords l = some ws
  | [], _, h => by simp only [ofWords, Option.some.injEq] at h; subst h; rfl
  | v :: rest, l, h => by
    cases v with
    | word w =>
      simp only [ofWords] at h
      split at h
      · next lt =>
        cases hr : ofWords rest with
        | none => simp [hr] at h
        | some bs =>
          simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
          simp only [toWords, toWords_ofWords hr, Option.map_some]
          rw [if_pos (by omega)]
          simp only [Int.toNat_natCast, Option.some.injEq, List.cons.injEq, Val.word.injEq, and_true]
          unfold W32 at lt; omega
      · cases h
    | _ => simp [ofWords] at h

/-- The bytes that a list is: of words theirs, and else the list itself. -/
def asBytes (words : Bool) (l : List Val) : Option (List Val) := if words then ofWords l else some l

/-! ## A list made thing by thing -/

/-- Where each thing of a list made thing by thing has a value, the list has: those values in order. -/
theorem evalEach_of {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (g : Nat → Val) :
    ∀ (n start : Nat), (∀ j, start ≤ j → j < start + n → Value defs ((x, .int (j : Int)) :: env) b (g j)) →
      ∃ fuel, evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) b) n (start : Int) = some ((List.range' start n).map g)
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, start, h => by
    obtain ⟨f1, h1⟩ := h start (Nat.le_refl _) (by omega)
    obtain ⟨f2, h2⟩ := evalEach_of g n (start + 1) (fun j lo hj => h j (by omega) (by omega))
    refine ⟨max f1 f2, ?_⟩
    simp only [evalEach]
    rw [evalSpec_mono defs f1 h1 _ (Nat.le_max_left _ _)]
    have h2' := evalEach_mono (ev' := fun i => evalSpec defs (max f1 f2) ((x, .int i) :: env) b)
      (fun i v hv => evalSpec_mono defs f2 hv _ (Nat.le_max_right _ _)) n _ h2
    have e : ((start + 1 : Nat) : Int) = (start : Int) + 1 := by omega
    rw [e] at h2'
    rw [h2']
    rfl

/-- The list `[b for x in 0..hi]` has a value where each of its things has: the list of those. -/
theorem Value.each_of {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (g : Nat → Val) (hi : Nat)
    (h : ∀ j, j < hi → Value defs ((x, .int (j : Int)) :: env) b (g j)) :
    Value defs env (.each b x (.num 0) (.num (hi : Int))) (.list ((List.range hi).map g)) := by
  obtain ⟨f, hf⟩ := evalEach_of (defs := defs) (env := env) (x := x) (b := b) g hi 0 (fun j _ hj => h j (by omega))
  have key : ∀ g, 1 ≤ g → evalSpec defs (g + 1) env (.each b x (.num 0) (.num (hi : Int))) =
      (evalEach (fun i => evalSpec defs g ((x, .int i) :: env) b) hi 0).map .list := by
    intro g hg
    have n0 : evalSpec defs g env (.num 0) = some (.int 0) := evalSpec_mono defs 1 (by simp [evalSpec]) g hg
    have nh : evalSpec defs g env (.num (hi : Int)) = some (.int (hi : Int)) := evalSpec_mono defs 1 (by simp [evalSpec]) g hg
    simp only [evalSpec, n0, nh, Int.sub_zero, Int.toNat_natCast]
  refine ⟨f + 1 + 1, ?_⟩
  have hf' := evalEach_mono (ev' := fun i => evalSpec defs (f + 1) ((x, .int i) :: env) b)
    (fun i v hv => evalSpec_mono defs f hv _ (Nat.le_succ _)) hi _ hf
  rw [key (f + 1) (by omega)]
  have z : ((0 : Nat) : Int) = 0 := rfl
  rw [z] at hf'
  rw [hf', List.range_eq_range']; rfl

theorem Value.each_bytes {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} (m : Nat → Nat) (hi : Nat)
    (h : ∀ j, j < hi → Value defs ((x, .int (j : Int)) :: env) b (.int (m j))) :
    Value defs env (.each b x (.num 0) (.num (hi : Int))) (.bytes ((List.range hi).map m)) := by
  have := Value.each_of (fun j => .int (m j)) hi h
  simpa [Val.bytes, List.map_map, Function.comp_def] using this

/-- A name of the language's own, used with one thing. -/
theorem Value.own_one {defs : List Def} {env : List (String × Val)} {f : String} {a : SExpr} {r : Val} (ho : own.contains f = true) (hl : (f == "len") = false) :
    Value defs env (.call f (.cons a .nil)) r ↔ ∃ v, Value defs env a v ∧ builtin f [v] = some r := by
  constructor
  · rintro ⟨g, h⟩
    cases g with
    | zero => simp [evalSpec] at h
    | succ g =>
      simp only [evalSpec, evalList] at h
      cases hx : evalSpec defs g env a with
      | none => simp [hx] at h
      | some v =>
        simp only [hx, ho, hl, Bool.false_eq_true, if_false, if_true] at h
        exact ⟨v, ⟨g, hx⟩, h⟩
  · rintro ⟨v, ⟨g, hx⟩, h⟩
    refine ⟨g + 1, ?_⟩
    simp only [evalSpec, evalList, hx, ho, hl, Bool.false_eq_true, if_false, if_true]
    exact h

/-- `number.of(b >> 0)` has a value only where `b` is a word, and it is that word's number. -/
theorem Value.numberOf {defs : List Def} {env : List (String × Val)} {b : SExpr} {v : Int} :
    Value defs env (Ode.numberOf b) (.int v) ↔ ∃ w : Nat, v = w ∧ Value defs env b (.word w) := by
  have t1 : (">>" == ">>>") = false := by decide
  have t2 : ("number.of" == "word") = false := by decide
  have shift : ∀ {w}, Value defs env (.bin ">>" b (.num 0)) w ↔ ∃ x : Nat, w = .word x ∧ Value defs env b (.word x) := fun {w} => by
    constructor
    · rintro ⟨g, hx⟩
      cases g with
      | zero => simp [evalSpec] at hx
      | succ g =>
      simp only [evalSpec] at hx
      cases hb : evalSpec defs g env b with
      | none => simp [hb] at hx
      | some y =>
      cases g with
      | zero => simp [evalSpec] at hb
      | succ g =>
      have h0 : evalSpec defs (g + 1) env (.num 0) = some (.int 0) := rfl
      simp only [hb, h0] at hx
      cases y with
      | word x =>
        simp only [binop, t1, beq_self_eq_true, Bool.false_eq_true, if_false, if_true] at hx
        rw [if_pos ⟨Int.le_refl _, by decide⟩] at hx
        simp only [Int.toNat_zero, Nat.shiftRight_zero, Option.some.injEq] at hx
        exact ⟨x, hx.symm, g + 1, hb⟩
      | int n => simp [binop] at hx
      | _ => simp [binop] at hx
    · rintro ⟨x, rfl, g, hb⟩
      refine ⟨g + 2, ?_⟩
      have hb := evalSpec_mono defs g hb (g + 1) (Nat.le_succ _)
      have h0 : evalSpec defs (g + 1) env (.num 0) = some (.int 0) := rfl
      show (match evalSpec defs (g + 1) env b, evalSpec defs (g + 1) env (.num 0) with | some x, some y => binop ">>" x y | _, _ => none) = _
      rw [hb, h0]
      simp only [binop, t1, beq_self_eq_true, Bool.false_eq_true, if_false, if_true]
      rw [if_pos ⟨Int.le_refl _, by decide⟩]
      simp only [Int.toNat_zero, Nat.shiftRight_zero]
  unfold Ode.numberOf
  rw [Value.own_one (by decide) (by decide)]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨x, rfl, hb⟩ := shift.mp hw
    simp only [builtin, t2, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, Option.some.injEq, Val.int.injEq] at h
    exact ⟨x, h.symm, hb⟩
  · rintro ⟨x, rfl, hb⟩
    exact ⟨_, shift.mpr ⟨x, rfl, hb⟩, by simp only [builtin, t2, beq_self_eq_true, Bool.false_eq_true, if_false, if_true]⟩

/-- What such a text is: numbers, one byte each or by their bytes; or words, given, or by their bytes. -/
theorem thingByThing_spec {w : Bool} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat} (h : thingByThing w body = some (x, b, n, eb)) :
    (w = false ∧ (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧ ((eb = 1 ∧ body = .each b x (.num 0) (.num (n : Int))) ∨
      body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (n : Int))) .nil)))) ∨
    (eb = 4 ∧ ∃ b0, b = numberOf b0 ∧ ((w = true ∧ body = .each b0 x (.num 0) (.num (n : Int))) ∨
      (w = false ∧ body = .call "bytes_of" (.cons (.each b0 x (.num 0) (.num (n : Int))) .nil)))) := by
  unfold thingByThing at h
  split at h
  · split at h
    · next hge => cases h; exact Or.inr ⟨rfl, _, rfl, Or.inl ⟨rfl, by rw [Int.toNat_of_nonneg hge]⟩⟩
    · cases h
  · split at h
    · next hge => cases h; exact Or.inl ⟨rfl, Or.inl rfl, Or.inl ⟨rfl, by rw [Int.toNat_of_nonneg hge]⟩⟩
    · cases h
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      cases h
      refine Or.inl ⟨rfl, by omega, Or.inr ?_⟩
      rw [Int.toNat_of_nonneg hc.2, Int.toNat_of_nonneg (by omega)]
    · cases h
  · split at h
    · next hge => cases h; exact Or.inr ⟨rfl, _, rfl, Or.inr ⟨rfl, by rw [Int.toNat_of_nonneg hge]⟩⟩
    · cases h
  · cases h

theorem numbers_value {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr}
    {hi eb : Nat} (mem : Nat → Byte) (base : Nat)
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbody : (eb = 1 ∧ body = .each b x (.num 0) (.num (hi : Int))) ∨
             body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    (hpt : ∀ j : Nat, j < hi → Value defs ((x, .int j) :: env) b (.int (load mem (base + j * eb) eb))) :
    Value defs env body (.bytes ((List.range (hi * eb)).map fun j => (mem (base + j)).val)) := by
  rcases hbody with ⟨rfl, hbd⟩ | hbd
  · rw [hbd, Nat.mul_one]
    refine Value.each_bytes (fun j => (mem (base + j)).val) hi fun j hj => ?_
    have h := hpt j hj
    simpa [load] using h
  · rw [hbd]
    have heach : Value defs env (.each b x (.num 0) (.num (hi : Int)))
        (.list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))) := by
      simpa only [Val.bytes, List.map_map, Function.comp_def] using Value.each_bytes (fun j => load mem (base + j * eb) eb) hi hpt
    obtain ⟨f1, hf1⟩ := heach
    refine ⟨f1 + 2, ?_⟩
    have hown : own.contains "le_bytes" = true := by decide
    have hlen : ("le_bytes" == "len") = false := by decide
    have hbi : builtin "le_bytes" [.int (eb : Int), .list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))] =
        some (.bytes ((List.range (hi * eb)).map fun j => (mem (base + j)).val)) := by
      have heb_cond : (((eb : Int) == 1 || (eb : Int) == 2 || (eb : Int) == 4 || (eb : Int) == 8)) = true := by
        rcases heb with rfl | rfl | rfl | rfl <;> decide
      simp only [builtin, beq_self_eq_true, heb_cond, Bool.and_self, ↓reduceIte, Int.toNat_natCast]
      rw [ofIntsLE_load_range mem eb hi base]
      simp only [Option.map_some, Val.bytes, List.map_map, Function.comp_def]
    have hev1 : evalSpec defs (f1 + 1) env (.each b x (.num 0) (.num (hi : Int))) =
        some (.list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))) :=
      evalSpec_mono defs f1 hf1 (f1 + 1) (Nat.le_succ _)
    have hevL : evalList (evalSpec defs (f1 + 1) env) (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)) =
        some [.int (eb : Int), .list ((List.range hi).map fun j => Val.int (load mem (base + j * eb) eb))] := by
      unfold evalList
      rw [show evalSpec defs (f1 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) from rfl]
      unfold evalList
      rw [hev1]
      rfl
    show evalSpec defs (f1 + 2) env (.call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil))) = _
    unfold evalSpec
    simp only [hlen, Bool.false_eq_true, ↓reduceIte, hevL, hown]
    exact hbi

/-- Extracting each element from a successful `evalEach` evaluation. -/
theorem evalEach_inv {ev : Int → Option Val} : ∀ (n : Nat) (start : Int) (xs : List Val),
    evalEach ev n start = some xs → ∃ (hlen : xs.length = n), ∀ k : Nat, (hk : k < n) → ev (start + k) = some (xs.get ⟨k, by omega⟩)
  | 0, _, xs, h => by
    simp only [evalEach, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, start, xs, h => by
    simp only [evalEach] at h
    cases hv : ev start with
    | none => simp only [hv] at h; cases h
    | some v =>
      simp only [hv] at h
      cases hr : evalEach ev n (start + 1) with
      | none => simp only [hr] at h; cases h
      | some rest =>
        simp only [hr, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hrest⟩ := evalEach_inv n (start + 1) rest hr
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => simpa using hv
        | succ k' =>
          have e : start + ((k' + 1 : Nat) : Int) = (start + 1) + (k' : Int) := by omega
          rw [e]
          exact hrest k' (by omega)

theorem numbers_inv {defs : List Def} {env : List (String × Val)} {body : SExpr}
    {x : String} {b : SExpr} {hi eb : Nat} (mem : Nat → Byte) (base : Nat)
    (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8)
    (hbody : (eb = 1 ∧ body = .each b x (.num 0) (.num (hi : Int))) ∨
             body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    (hv : Value defs env body (.list ((List.range (hi * eb)).map fun j => Val.int (mem (base + j))))) :
    ∀ k : Nat, k < hi → Value defs ((x, .int k) :: env) b (.int (load mem (base + k * eb) eb)) := by
  obtain ⟨fuel, hfev⟩ := hv
  rcases hbody with ⟨rfl, hbd⟩ | hbd
  · rw [hbd, Nat.mul_one] at hfev
    cases fuel with
    | zero => simp [evalSpec] at hfev
    | succ f1 =>
      simp only [evalSpec] at hfev
      have hz : evalSpec defs f1 env (.num 0) = some (.int 0) := by
        cases f1 with | zero => simp [evalSpec] at hfev | succ _ => simp [evalSpec]
      have hn : evalSpec defs f1 env (.num (hi : Int)) = some (.int (hi : Int)) := by
        cases f1 with | zero => simp [evalSpec] at hfev | succ _ => simp [evalSpec]
      rw [hz, hn] at hfev
      simp only [Int.sub_zero, Int.toNat_natCast] at hfev
      cases hev : evalEach (fun i => evalSpec defs f1 ((x, .int i) :: env) b) hi 0 with
      | none => simp only [hev] at hfev; cases hfev
      | some xs =>
        simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at hfev
        obtain ⟨hxlen, hxget⟩ := evalEach_inv hi 0 xs hev
        intro k hk
        have hxk := hxget k hk
        rw [Int.zero_add] at hxk
        have hxval : xs.get ⟨k, by omega⟩ = Val.int (mem (base + k)) := by
          have hget_eq : xs[k]'(by omega) = ((List.range hi).map fun j => Val.int (mem (base + j)))[k]'(by simp [hk]) := by
            simp only [hfev]
          simpa [List.getElem_map, List.getElem_range] using hget_eq
        rw [hxval] at hxk
        simp only [Nat.mul_one, load, Nat.mul_zero, Nat.add_zero]
        exact ⟨f1, hxk⟩
  · rw [hbd] at hfev
    cases fuel with
    | zero => simp [evalSpec] at hfev
    | succ f1 =>
      have hlen_ne : ("le_bytes" == "len") = false := by decide
      have hown_le : own.contains "le_bytes" = true := by decide
      simp only [evalSpec, hlen_ne, Bool.false_eq_true, ↓reduceIte, evalList] at hfev
      cases f1 with
      | zero => simp [evalSpec] at hfev
      | succ f2 =>
        have hnum : evalSpec defs (f2 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) := rfl
        rw [hnum] at hfev
        cases heachv : evalSpec defs (f2 + 1) env (.each b x (.num 0) (.num (hi : Int))) with
        | none => simp [heachv] at hfev
        | some evlist =>
          rw [heachv] at hfev
          simp only [hown_le, ↓reduceIte] at hfev
          cases evlist with
          | list xs =>
            simp only [builtin] at hfev
            split at hfev
            · simp only [Int.toNat_natCast] at hfev
              cases ho : ofIntsLE eb xs with
              | none => simp only [ho, Option.map_none] at hfev; cases hfev
              | some bs =>
                simp only [ho, Option.map_some, Option.some.injEq, Val.list.injEq] at hfev
                obtain ⟨ns, hxs, hns_lt, hbs_len, hbs_get⟩ := ofIntsLE_spec eb ho
                have hns_len : ns.length = hi := by
                  have hbl : bs.length = hi * eb := by
                    have := congrArg List.length hfev; simpa using this
                  have heb_pos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> omega
                  exact Nat.eq_of_mul_eq_mul_right heb_pos (hbs_len.symm.trans hbl)
                simp only [evalSpec] at heachv
                have hz : evalSpec defs f2 env (.num 0) = some (.int 0) := by
                  cases f2 with | zero => simp [evalSpec] at heachv | succ _ => simp [evalSpec]
                have hn : evalSpec defs f2 env (.num (hi : Int)) = some (.int (hi : Int)) := by
                  cases f2 with | zero => simp [evalSpec] at heachv | succ _ => simp [evalSpec]
                rw [hz, hn] at heachv
                simp only [Int.sub_zero, Int.toNat_natCast] at heachv
                cases hev : evalEach (fun i => evalSpec defs f2 ((x, .int i) :: env) b) hi 0 with
                | none => simp only [hev] at heachv; cases heachv
                | some xs' =>
                  simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at heachv
                  subst xs'
                  obtain ⟨hxlen, hxget⟩ := evalEach_inv hi 0 xs hev
                  intro k hk
                  have hxk := hxget k hk
                  rw [Int.zero_add] at hxk
                  have hk_ns : k < ns.length := hns_len ▸ hk
                  have hx_eq : xs.get ⟨k, by omega⟩ = Val.int (ns[k]'hk_ns) := by
                    show xs[k]'(by omega) = _
                    simp only [hxs, List.getElem_map]
                  have hns_eq : ns[k]'hk_ns = load mem (base + k * eb) eb := by
                    symm
                    apply load_of_bytesLE eb (base + k * eb) (ns[k]'hk_ns) mem (hns_lt _ (List.getElem_mem hk_ns))
                    intro bb hbb
                    have hb1 := hbs_get k hk_ns bb hbb
                    have hidx_lt : k * eb + bb < hi * eb := by
                      have := Nat.mul_le_mul_right eb (Nat.succ_le_of_lt hk)
                      rw [Nat.succ_mul] at this; omega
                    rw [hfev, List.getElem?_eq_getElem (by simp [hidx_lt]), List.getElem_map, List.getElem_range] at hb1
                    injection hb1 with hb1; injection hb1 with hb1
                    have haddr : base + (k * eb + bb) = base + k * eb + bb := by omega
                    rw [← haddr]; exact Int.ofNat.inj hb1
                  rw [hx_eq, hns_eq] at hxk
                  exact ⟨f2, hxk⟩
            · cases hfev
          | _ => simp [builtin] at hfev

theorem each_length {defs : List Def} {env : List (String × Val)} {b : SExpr} {x : String} {hi fuel : Nat} {l : List Val}
    (h : evalSpec defs fuel env (.each b x (.num 0) (.num (hi : Int))) = some (.list l)) : l.length = hi := by
  cases fuel with
  | zero => simp [evalSpec] at h
  | succ f =>
    simp only [evalSpec] at h
    have hz : evalSpec defs f env (.num 0) = some (.int 0) := by cases f with | zero => simp [evalSpec] at h | succ _ => simp [evalSpec]
    have hn : evalSpec defs f env (.num (hi : Int)) = some (.int (hi : Int)) := by cases f with | zero => simp [evalSpec] at h | succ _ => simp [evalSpec]
    rw [hz, hn] at h
    simp only [Int.sub_zero, Int.toNat_natCast] at h
    cases hev : evalEach (fun i => evalSpec defs f ((x, .int i) :: env) b) hi 0 with
    | none => simp only [hev] at h; cases h
    | some xs =>
      simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at h
      rw [← h]; exact (evalEach_inv hi 0 xs hev).1

/-- A list made thing by thing has as many bytes as its definition says. -/
theorem numbers_length {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr} {hi eb : Nat}
    (hbody : (eb = 1 ∧ body = .each b x (.num 0) (.num (hi : Int))) ∨
             body = .call "le_bytes" (.cons (.num (eb : Int)) (.cons (.each b x (.num 0) (.num (hi : Int))) .nil)))
    {l : List Val} (hv : Value defs env body (.list l)) : l.length = hi * eb := by
  obtain ⟨fuel, h⟩ := hv
  rcases hbody with ⟨rfl, hb⟩ | hb
  · rw [hb] at h; rw [each_length h, Nat.mul_one]
  · rw [hb] at h
    cases fuel with
    | zero => simp [evalSpec] at h
    | succ f1 =>
      have hlen_ne : ("le_bytes" == "len") = false := by decide
      have hown_le : own.contains "le_bytes" = true := by decide
      simp only [evalSpec, hlen_ne, Bool.false_eq_true, ↓reduceIte, evalList] at h
      cases f1 with
      | zero => simp [evalSpec] at h
      | succ f2 =>
        have hnum : evalSpec defs (f2 + 1) env (.num (eb : Int)) = some (.int (eb : Int)) := rfl
        rw [hnum] at h
        cases heach : evalSpec defs (f2 + 1) env (.each b x (.num 0) (.num (hi : Int))) with
        | none => simp [heach] at h
        | some v =>
          rw [heach] at h
          simp only [hown_le, ↓reduceIte] at h
          cases v with
          | list xs =>
            simp only [builtin] at h
            split at h
            · simp only [Int.toNat_natCast] at h
              cases ho : ofIntsLE eb xs with
              | none => simp only [ho, Option.map_none] at h; cases h
              | some bs =>
                simp only [ho, Option.map_some, Option.some.injEq, Val.list.injEq] at h
                obtain ⟨ns, hxs, _, hbs, _⟩ := ofIntsLE_spec eb ho
                have := each_length heach
                rw [hxs, List.length_map] at this
                rw [← h, hbs, this]
            · cases h
          | _ => simp [builtin] at h

/-- The bytes of a list of numbers, the lowest first. -/
def bytesOf (val : Nat → Nat) (eb : Nat) : Nat → Byte := fun k => ⟨val (k / eb) / 256 ^ (k % eb) % 256, Nat.mod_lt _ (by decide)⟩

theorem load_bytesOf {val : Nat → Nat} {eb : Nat} (pos : 0 < eb) (j : Nat) (small : val j < 256 ^ eb) : load (bytesOf val eb) (0 + j * eb) eb = val j := by
  rw [load_bytes (bytesOf val eb) eb _ (val j) fun k hk => ?_, Nat.mod_eq_of_lt small]
  show val ((0 + j * eb + k) / eb) / 256 ^ ((0 + j * eb + k) % eb) % 256 = _
  rw [Nat.zero_add, Nat.mul_comm j eb, Nat.mul_add_div pos, Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

variable {ctx : Ctx} {s0 : State}

/-- The things of a list made thing by thing that has a value: as many as it says, and each has the value that stands in the list. -/
theorem Value.each_inv {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} {n : Nat} {l : List Val}
    (h : Value defs env (.each b x (.num 0) (.num (n : Int))) (.list l)) :
    l.length = n ∧ ∀ (k : Nat) (hk : k < l.length), Value defs ((x, .int (k : Int)) :: env) b l[k] := by
  obtain ⟨fuel, h⟩ := h
  have len := each_length h
  refine ⟨len, fun k hk => ?_⟩
  cases fuel with
  | zero => simp [evalSpec] at h
  | succ f =>
    simp only [evalSpec] at h
    have hz : evalSpec defs f env (.num 0) = some (.int 0) := by cases f with | zero => simp [evalSpec] at h | succ _ => simp [evalSpec]
    have hn : evalSpec defs f env (.num (n : Int)) = some (.int (n : Int)) := by cases f with | zero => simp [evalSpec] at h | succ _ => simp [evalSpec]
    rw [hz, hn] at h
    simp only [Int.sub_zero, Int.toNat_natCast] at h
    cases hev : evalEach (fun i => evalSpec defs f ((x, .int i) :: env) b) n 0 with
    | none => simp only [hev] at h; cases h
    | some xs =>
      simp only [hev, Option.map_some, Option.some.injEq, Val.list.injEq] at h
      subst h
      obtain ⟨_, get⟩ := evalEach_inv n 0 xs hev
      have := get k (by omega)
      rw [Int.zero_add] at this
      exact ⟨f, this⟩

/-- Where each thing of such a text is the number that stands at its place in memory, the text's value is the bytes there (or the words whose bytes they are). -/
theorem thingByThing_value {defs : List Def} {env : List (String × Val)} {w : Bool} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : thingByThing w body = some (x, b, n, eb)) (mem : Nat → Byte) (base : Nat)
    (all : ∀ j : Nat, j < n → Value defs ((x, .int (j : Int)) :: env) b (.int (load mem (base + j * eb) eb))) :
    ∃ l, Value defs env body (.list l) ∧ asBytes w l = some ((List.range (n * eb)).map fun j => Val.int (mem (base + j)).val) := by
  rcases thingByThing_spec h with ⟨rfl, heb, hb⟩ | ⟨rfl, b0, rfl, hb⟩
  · refine ⟨_, ?_, rfl⟩
    simpa only [Val.bytes, List.map_map, Function.comp_def] using numbers_value mem base heb hb all
  · have ws : Value defs env (.each b0 x (.num 0) (.num (n : Int))) (.list ((List.range n).map fun j => .word (load mem (base + 4 * j) 4))) :=
      Value.each_of _ n fun j hj => by
        obtain ⟨w, e, v⟩ := Value.numberOf.mp (all j hj)
        rw [Nat.mul_comm 4 j, Int.ofNat.inj e]; exact v
    have bytes := ofWords_toWords (toWords_mem mem n base)
    rw [Nat.mul_comm n 4]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, ws, bytes⟩
    · have t : ("bytes_of" == "words") = false := by decide
      exact ⟨_, (Value.own_one (by decide) (by decide)).mpr ⟨_, ws, by
        simp only [builtin, t, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, bytes, Option.map_some]⟩, rfl⟩

/-- The other way round, for a text that gives bytes: it has as many as it says, and where they stand in memory each thing is the number there. -/
theorem thingByThing_parts {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : thingByThing false body = some (x, b, n, eb)) {l : List Val} (hv : Value defs env body (.list l)) :
    l.length = n * eb ∧ ∀ (mem : Nat → Byte) (base : Nat), l = (List.range (n * eb)).map (fun j => Val.int (mem (base + j)).val) →
      ∀ k : Nat, k < n → Value defs ((x, .int (k : Int)) :: env) b (.int (load mem (base + k * eb) eb)) := by
  rcases thingByThing_spec h with ⟨_, heb, hb⟩ | ⟨rfl, b0, rfl, ⟨hf, _⟩ | ⟨_, rfl⟩⟩
  · exact ⟨numbers_length hb hv, fun mem base hl => numbers_inv mem base heb hb (hl ▸ hv)⟩
  · cases hf
  · obtain ⟨v, hx, hw⟩ := (Value.own_one (by decide) (by decide)).mp hv
    have t : ("bytes_of" == "words") = false := by decide
    cases v with
    | list xs =>
      simp only [builtin, t, beq_self_eq_true, Bool.false_eq_true, if_false, if_true] at hw
      cases ho : ofWords xs with
      | none => simp [ho] at hw
      | some bs =>
        simp only [ho, Option.map_some, Option.some.injEq, Val.list.injEq] at hw; subst hw
        have back := toWords_ofWords ho
        obtain ⟨hn, each⟩ := Value.each_inv hx
        refine ⟨by rw [toWords_length back, hn, Nat.mul_comm], fun mem base hl k hk => ?_⟩
        rw [Nat.mul_comm n 4] at hl
        rw [hl, toWords_mem mem n base, Option.some.injEq] at back
        have := each k (by omega)
        simp only [← back, List.getElem_map, List.getElem_range] at this
        exact Value.numberOf.mpr ⟨_, rfl, by rw [Nat.mul_comm k 4]; exact this⟩
    | _ => simp [builtin] at hw

theorem thingByThing_eb {w : Bool} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat} (h : thingByThing w body = some (x, b, n, eb)) : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8 := by
  rcases thingByThing_spec h with ⟨_, heb, _⟩ | ⟨rfl, _⟩
  · exact heb
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem madeBy_eb {f : String} {args : List SVal} {w : Bool} {l : Each} (h : madeBy ctx f args w = some l) : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, rfl⟩ := madeBy_spec h
  exact thingByThing_eb ht

theorem madeBy_pos {f : String} {args : List SVal} {w : Bool} {l : Each} (h : madeBy ctx f args w = some l) : 0 < l.eb := by
  have := madeBy_eb h; omega

/-- What a definition was used with is what its list's names stand for. -/
theorem madeBy_args {f : String} {args : List SVal} {w : Bool} {l : Each} {ρ : Nat → Int} (h : madeBy ctx f args w = some l) (ve : EnvV ctx s0 ρ l.env) :
    ∀ v ∈ args, v.valid ctx s0 ρ := fun v hv => by
  obtain ⟨_, d, _, _, _, _, _, hlen, _, rfl⟩ := madeBy_spec h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact ve (d.params[k]'(by omega), args[k]) (List.mem_iff_getElem.mpr ⟨k, by rw [List.length_zip]; omega, List.getElem_zip ..⟩)

/-- A list of which every element has a value has one itself: the bytes of those. -/
theorem made_whole {ρ : Nat → Int} {f : String} {args : List SVal} {l : Each} (he : madeBy ctx f args false = some l) (va : ∀ v ∈ args, v.valid ctx s0 ρ)
    (all : ∀ j, j < l.n → ∃ v, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) :
    (SVal.mutCall (l.n * l.eb) f args).valid ctx s0 ρ ∧ ∀ bs, semv ctx s0 ρ (.mutCall (l.n * l.eb) f args) = .bytes bs →
      bs.length = l.n * l.eb ∧ ∀ j r v, j < l.n → r < l.eb → l.elem ctx s0 ρ j v → bs[l.eb * j + r]? = some (v / 256 ^ r % 256) := by
  have pos := madeBy_pos he
  obtain ⟨_, d, x, b, n, eb, hd, hlen, ht, rfl⟩ := madeBy_spec he
  dsimp only at all pos ⊢
  let val : Nat → Nat := fun j => if h : j < n then Classical.choose (all j h) else 0
  have hval : ∀ j, j < n → val j < 256 ^ eb ∧ Each.elem ctx s0 ρ ⟨d.params.zip args, x, b, n, eb⟩ j (val j) := fun j hj => by
    have := Classical.choose_spec (all j hj); simp only [val, dif_pos hj]; exact this
  obtain ⟨l, body, hl⟩ := thingByThing_value (defs := ctx.defs) (env := d.params.zip (args.map (semv ctx s0 ρ))) ht (bytesOf val eb) 0 fun j hj => by
    rw [load_bytesOf pos j (hval j hj).1]; have := (hval j hj).2; unfold Each.elem at this; rwa [semEnv_zip] at this
  injection hl with hl
  have body : Value ctx.defs (d.params.zip (args.map (semv ctx s0 ρ))) d.body (.bytes ((List.range (n * eb)).map fun k => (bytesOf val eb (0 + k)).val)) := by
    rw [hl] at body; simpa only [Val.bytes, List.map_map, Function.comp_def] using body
  refine ⟨?_, fun bs hs => ?_⟩
  · simp only [SVal.valid, hd]
    refine ⟨SVal.validList_iff.mpr va, hlen, _, ?_, ?_, by rw [semvList_eq]; exact body⟩
    · rw [List.length_map, List.length_range]
    · intro c hc; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact (bytesOf val eb _).isLt
  · simp only [semv, semvList_eq, mutCallBytes_eq hd body] at hs
    have := Val.bytes_inj hs; subst this
    refine ⟨by rw [List.length_map, List.length_range], fun j r v hj hr hv => ?_⟩
    have lt : eb * j + r < n * eb := by
      have : eb * (j + 1) ≤ eb * n := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ, Nat.mul_comm eb n] at this; omega
    have same : val j = v := by have := Value.unique (hval j hj).2 hv; injection this with this; exact Int.ofNat.inj this
    rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, Nat.zero_add]
    show some (val ((eb * j + r) / eb) / 256 ^ ((eb * j + r) % eb) % 256) = _
    rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, same]

/-- The other way round: where the list has a value, each element has one, and the list's bytes are those of its elements. -/
theorem made_parts {ρ : Nat → Int} {f : String} {args : List SVal} {l : Each} {len : Nat} (he : madeBy ctx f args false = some l) (v : (SVal.mutCall len f args).valid ctx s0 ρ) :
    len = l.n * l.eb ∧ ∀ j, j < l.n → ∃ v, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v := by
  obtain ⟨_, d, x, b, n, eb, hd, _, ht, rfl⟩ := madeBy_spec he
  simp only [SVal.valid, hd] at v
  obtain ⟨_, _, bs, hlen, small, body⟩ := v
  obtain ⟨hl, parts⟩ := thingByThing_parts ht body
  rw [List.length_map, hlen] at hl
  let mem : Nat → Byte := fun k => if h : k < bs.length then ⟨bs[k], small _ (List.getElem_mem h)⟩ else 0
  have same : (bs.map fun (b : Nat) => Val.int b) = (List.range (n * eb)).map fun j => Val.int (mem (0 + j)).val := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range, hlen, hl]
    · intro k h1 h2
      have h1 : k < bs.length := by simpa using h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, Nat.zero_add]
      simp only [mem, dif_pos h1]
  exact ⟨hl, fun j hj => ⟨_, load_lt_pow256 mem eb _, by unfold Each.elem; dsimp only; rw [semEnv_zip, ← semvList_eq]; exact parts mem 0 same j hj⟩⟩

/-- The values that a piece says: they are values of the contract, and what the piece says of a byte is so of it by them. -/
theorem Piece.values_sound {facts : List Row} {p : Piece} {v : SVal} {st : Row} (m : (v, st) ∈ p.values facts) {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ)
    (good : p.good ctx s0 ρ) :
    p.says ≠ [] ∧ v.valid ctx s0 ρ ∧ (∀ {n t}, p.wf n t → v.bounded n ∧ bounded n st) ∧
      ∀ {T : List Node} {lo x : Int} {c : Nat}, (∀ y ∈ p.says, y.so ctx s0 ρ T lo x c) → (Says.value v st).so ctx s0 ρ T lo x c := by
  obtain ⟨y, my, hy⟩ := List.mem_filterMap.mp m
  cases y with
  | num _ | words _ => cases hy
  | value v' st' =>
    injection hy with hy; injection hy with h1 h2; subst h1 h2
    exact ⟨List.ne_nil_of_mem my, good _ my, fun w => w.says _ my, fun so => so _ my⟩
  | made l by_ st' =>
    cases by_ with
    | none => cases hy
    | some fa =>
    obtain ⟨f, args⟩ := fa
    dsimp only at hy
    split at hy
    · next hc =>
      injection hy with hy; injection hy with h1 h2; subst h1 h2
      have c1 := atOnce_sound (Bool.and_eq_true .. ▸ hc).1 hf; have c2 := atOnce_sound (Bool.and_eq_true .. ▸ hc).2 hf
      rw [ev_sub] at c1 c2; rw [ev_add, ev_const] at c2
      obtain ⟨ve, _, by_, elems⟩ := good _ my
      have he := by_ f args rfl
      have va := madeBy_args he ve
      have pos := madeBy_pos he
      have all : ∀ j, j < l.n → ∃ v, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v := fun j hj => elems j hj ⟨0, pos, by omega, by
        have : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at this; omega⟩
      obtain ⟨valid, bytes⟩ := made_whole he va all
      refine ⟨List.ne_nil_of_mem my, valid, fun w => ⟨SVal.boundedList_iff.mpr ((w.says _ my).2.1 f args rfl), (w.says _ my).2.2⟩, fun {T lo x c} so bs hs k hk c' hc' => ?_⟩
      obtain ⟨hlen, bytes⟩ := bytes bs hs
      have lt : k < l.n * l.eb := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hc').1
      have hj : k / l.eb < l.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt)
      have hr := Nat.mod_lt k pos
      have hd := Nat.div_add_mod k l.eb
      obtain ⟨v, _, hv⟩ := all _ hj
      have b1 := bytes _ _ v hj hr hv
      rw [hd, hc'] at b1; injection b1 with b1
      rw [b1]
      exact so _ my _ _ v hj hr (by rw [hd]; omega) hv
    · cases hy

/-- An array of bytes as a list made thing by thing. -/
theorem itself_sound {ρ : Nat → Int} {v : SVal} {l : Each} (h : itself ctx v = some l) :
    l = ⟨[("a", v)], "x", .index (.name "a") (.name "x"), l.n, 1⟩ ∧ ∃ bs : List Nat, semv ctx s0 ρ v = .bytes bs ∧ bs.length = l.n ∧ ∀ b ∈ bs, b < 256 := by
  have small : ∀ {n : Nat} {g : Nat → Byte}, ∀ b ∈ (List.range n).map fun k => (g k).val, b < 256 := fun b hb => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (_ : Byte).isLt
  unfold itself at h
  dsimp only at h
  split at h
  · split at h
    · next base n hr => injection h with h; subst h; exact ⟨rfl, runBytes s0 base (.const n), by simp only [semv, hr], by simp [runBytes, RegionLen.val], small⟩
    · cases h
  · next off len =>
    split at h
    · next b n hr hn =>
      injection h with h; subst h
      exact ⟨rfl, sliceBytes s0.mem (s0.reg b.1) (ev ρ off).toNat (ev ρ len).toNat, by simp only [semv, hr], by simp [sliceBytes, ev_isConst (ρ := ρ) hn], small⟩
    · cases h
  · obtain ⟨⟨x, r, n⟩, hw, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    exact ⟨rfl, (List.range n).map fun k => (s0.mem (s0.reg r + k)).val, by simp only [semv, hw], by simp, small⟩
  · cases h

/-- Its number `j` is its byte `j`. -/
theorem index_value {defs : List Def} {bs : List Nat} {j v : Nat} (h : bs[j]? = some v) :
    Value defs [("x", .int (j : Int)), ("a", .bytes bs)] (.index (.name "a") (.name "x")) (.int v) := by
  have e : (("a" : String) == "x") = false := by decide
  refine ⟨2, ?_⟩
  simp only [evalSpec, List.lookup, e, beq_self_eq_true, Val.bytes]
  rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast, List.getElem?_map, h]; rfl

theorem itself_elem {ρ : Nat → Int} {v : SVal} {l : Each} (h : itself ctx v = some l) {bs : List Nat} (hs : semv ctx s0 ρ v = .bytes bs) {j c : Nat} (hc : bs[j]? = some c) :
    l.elem ctx s0 ρ j c := by
  rw [(itself_sound (s0 := s0) (ρ := ρ) h).1]
  unfold Each.elem semEnv
  simp only [List.map_cons, List.map_nil, hs]
  exact index_value hc

/-- The list that a piece says its bytes are of: each of its elements that has a byte in the piece has a value, and the bytes there are those of it. -/
theorem Says.list?_sound {p : Piece} {y : Says} {l : Each} {st : Row} (my : y ∈ p.says) (h : y.list? ctx = some (l, st)) {ρ : Nat → Int} (good : p.good ctx s0 ρ) :
    (l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) ∧ EnvV ctx s0 ρ l.env ∧ (∀ {n t}, p.wf n t → EnvB n l.env ∧ bounded n st) ∧
      ∀ j : Nat, j < l.n → (∃ r : Nat, r < l.eb ∧ ev ρ p.lo ≤ ev ρ st + (l.eb * j + r : Nat) ∧ ev ρ st + (l.eb * j + r : Nat) < ev ρ p.hi) →
        ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧
          ∀ {T : List Node} {lo z : Int} {c r : Nat}, r < l.eb → z = ev ρ st + (l.eb * j + r : Nat) → (∀ y ∈ p.says, y.so ctx s0 ρ T lo z c) → c = v / 256 ^ r % 256 := by
  cases y with
  | num _ | words _ => cases h
  | made l' by_ st' =>
    injection h with h; injection h with h1 h2; subst h1 h2
    obtain ⟨ve, heb, _, elems⟩ := good _ my
    refine ⟨heb, ve, fun w => ⟨(w.says _ my).1, (w.says _ my).2.2⟩, fun j hj hr => ?_⟩
    obtain ⟨v, small, hv⟩ := elems j hj hr
    exact ⟨v, small, hv, fun hr hz so => so _ my j _ v hj hr hz hv⟩
  | value v' st' =>
    cases v' with
    | mutCall len f args =>
      simp only [Says.list?] at h
      obtain ⟨l', he, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · injection h with h; injection h with h1 h2; subst h1 h2
        have valid := good _ my
        have valid' := valid
        simp only [Says.good, SVal.valid] at valid'
        have va := SVal.validList_iff.mp valid'.1
        refine ⟨madeBy_eb he, madeBy_valid he va, fun w => ⟨madeBy_bounded he (SVal.boundedList_iff.mp (w.says _ my).1), (w.says _ my).2⟩, fun j hj _ => ?_⟩
        obtain ⟨rfl, all⟩ := made_parts he valid
        obtain ⟨v, small, hv⟩ := all j hj
        obtain ⟨_, bytes⟩ := made_whole he va all
        refine ⟨v, small, hv, fun {T lo z c r} hr hz so => ?_⟩
        obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes (mv := .mutCall (l'.n * l'.eb) f args) rfl valid
        exact so _ my bs hs _ (by rw [hz]; omega) _ ((bytes bs hs).2 j r v hj hr hv)
      · cases h
    | lin _ | bool _ | seq _ _ _ _ | put _ _ _ | word _ | words _ => cases h
    | region _ | slice _ _ _ | inRun _ =>
      simp only [Says.list?] at h
      obtain ⟨l', he, h⟩ := Option.map_eq_some_iff.mp h
      injection h with h1 h2; subst h1 h2
      obtain ⟨el, bs, hs, hlen, small⟩ := itself_sound (s0 := s0) (ρ := ρ) he
      have eb1 : l'.eb = 1 := by rw [el]
      have env : ∀ nv ∈ l'.env, Says.value nv.2 st' ∈ p.says := fun nv m => by rw [el] at m; rw [List.mem_singleton.mp m]; exact my
      refine ⟨Or.inl eb1, fun nv m => good _ (env nv m), fun w => ⟨fun nv m => (w.says _ (env nv m)).1, (w.says _ my).2⟩, fun j hj _ => ?_⟩
      · have hb : bs[j]? = some (bs[j]'(by omega)) := List.getElem?_eq_getElem _
        have lt := small _ (List.getElem_mem (by omega : j < bs.length))
        refine ⟨bs[j]'(by omega), by rw [eb1]; exact lt, itself_elem he hs hb, fun {T lo z c r} hr hz so => ?_⟩
        rw [eb1] at hr hz
        have r0 : r = 0 := by omega
        subst r0
        rw [so _ my bs hs j (by omega) _ hb, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt lt]

end Ode
