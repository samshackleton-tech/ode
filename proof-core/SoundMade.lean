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

/-- The bytes of a list of such things. -/
def Things.bytes : Things → List Val → Option (List Val)
  | .words => ofWords
  | .numbers size => ofIntsLE size

/-- Bytes are their own. -/
theorem Things.bytes_one {l bs : List Val} (h : (Things.numbers 1).bytes l = some bs) : l = bs := by
  obtain ⟨ns, rfl, small, hlen, get⟩ := ofIntsLE_spec 1 h
  apply List.ext_getElem?
  intro k
  by_cases hk : k < ns.length
  · have := get k hk 0 (by decide)
    rw [Nat.mul_one, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by simpa using small _ (List.getElem_mem hk))] at this
    rw [this, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  · rw [List.getElem?_eq_none (by simpa using hk), List.getElem?_eq_none (by omega)]

theorem Things.one_bytes (mem : Nat → Byte) (base n : Nat) :
    (Things.numbers 1).bytes ((List.range n).map fun j => Val.int (mem (base + j)).val) = some ((List.range n).map fun j => Val.int (mem (base + j)).val) := by
  have := ofIntsLE_load_range mem 1 n base
  simp only [Nat.mul_one, load, Nat.mul_zero, Nat.add_zero] at this; exact this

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

/-- A name of the language's own, used with these. -/
theorem Value.own_iff {defs : List Def} {env : List (String × Val)} {f : String} {args : SExpr} {r : Val} (ho : own.contains f = true) (hl : (f == "len") = false) :
    Value defs env (.call f args) r ↔ ∃ vs, Values defs env args vs ∧ builtin f vs = some r := by
  constructor
  · rintro ⟨g, h⟩
    cases g with
    | zero => simp [evalSpec] at h
    | succ g =>
      simp only [evalSpec, hl, Bool.false_eq_true, if_false] at h
      cases hx : evalList (evalSpec defs g env) args with
      | none => simp [hx] at h
      | some vs =>
        simp only [hx, ho, if_true] at h
        exact ⟨vs, ⟨g, hx⟩, h⟩
  · rintro ⟨vs, h, hb⟩; exact Value.of_own ho h hb

/-- The same of one thing. -/
theorem Value.own_one {defs : List Def} {env : List (String × Val)} {f : String} {a : SExpr} {r : Val} (ho : own.contains f = true) (hl : (f == "len") = false) :
    Value defs env (.call f (.cons a .nil)) r ↔ ∃ v, Value defs env a v ∧ builtin f [v] = some r := by
  rw [Value.own_iff ho hl]
  constructor
  · rintro ⟨vs, h, hb⟩
    obtain ⟨v, rest, rfl, hv, hr⟩ := Values.cons_inv h
    cases Values.nil_inv hr
    exact ⟨v, hv, hb⟩
  · rintro ⟨v, hv, hb⟩; exact ⟨_, Values.cons hv Values.nil, hb⟩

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

/-- A thing by its number. -/
def Things.thing : Things → Nat → Val
  | .words, v => .word v
  | .numbers _, v => .int v

theorem Things.number_value {of : Things} {defs : List Def} {env : List (String × Val)} {b : SExpr} {v : Nat} : Value defs env (of.number b) (.int v) ↔ Value defs env b (of.thing v) := by
  cases of with
  | words => exact Value.numberOf.trans ⟨fun ⟨w, e, h⟩ => by rw [Int.ofNat.inj e]; exact h, fun h => ⟨v, rfl, h⟩⟩
  | numbers _ => exact Iff.rfl

/-- The things that stand in memory one after the other have the bytes there; -/
theorem Things.bytes_load (of : Things) (mem : Nat → Byte) (n base : Nat) :
    of.bytes ((List.range n).map fun j => of.thing (load mem (base + j * of.size) of.size)) = some ((List.range (n * of.size)).map fun j => Val.int (mem (base + j)).val) := by
  cases of with
  | words =>
    have := ofWords_toWords (toWords_mem mem n base)
    simp only [Nat.mul_comm 4] at this; exact this
  | numbers size => exact ofIntsLE_load_range mem size n base

/-- and where the bytes of a list stand in memory, its things are those there. -/
theorem Things.load_bytes {of : Things} {l bs : List Val} (h : of.bytes l = some bs) :
    bs.length = l.length * of.size ∧ ∀ (mem : Nat → Byte) (base : Nat), bs = (List.range (l.length * of.size)).map (fun j => Val.int (mem (base + j)).val) →
      ∀ (k : Nat) (hk : k < l.length), l[k] = of.thing (load mem (base + k * of.size) of.size) := by
  cases of with
  | words =>
    have back := toWords_ofWords h
    refine ⟨by rw [toWords_length back, Nat.mul_comm]; rfl, fun mem base hl k hk => ?_⟩
    rw [hl, Things.size, Nat.mul_comm l.length 4, toWords_mem mem l.length base, Option.some.injEq] at back
    have : l[k]? = some (.word (load mem (base + 4 * k) 4)) := by rw [← back, List.getElem?_map, List.getElem?_range hk]; rfl
    rw [List.getElem?_eq_getElem hk] at this
    rw [Option.some.inj this, Things.size, Nat.mul_comm k 4]; rfl
  | numbers size =>
    obtain ⟨ns, rfl, small, hlen, get⟩ := ofIntsLE_spec size h
    refine ⟨by rw [hlen, List.length_map]; rfl, fun mem base hl k hk => ?_⟩
    have hk' : k < ns.length := by simpa using hk
    rw [List.getElem_map]
    show Val.int _ = Val.int _
    rw [show load mem (base + k * (Things.numbers size).size) (Things.numbers size).size = ns[k] from
      load_of_bytesLE size (base + k * size) ns[k] mem (small _ (List.getElem_mem hk')) fun b hb => ?_]
    have g := get k hk' b hb
    have lt : k * size + b < (ns.map fun (n : Nat) => Val.int n).length * size := by
      have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this; omega
    rw [hl, List.getElem?_map, List.getElem?_range (show _ < _ * (Things.numbers size).size from lt), Option.map_some] at g
    injection g with g; injection g with g
    rw [Nat.add_assoc]; exact Int.ofNat.inj g

theorem Things.made_spec {of : Things} {e : SExpr} {x : String} {b : SExpr} {n eb : Nat} (h : of.made e = some (x, b, n, eb)) :
    ∃ b0, e = .each b0 x (.num 0) (.num (n : Int)) ∧ b = of.number b0 ∧ eb = of.size := by
  unfold Things.made at h
  split at h
  · split at h
    · next hge => cases h; exact ⟨_, by rw [Int.toNat_of_nonneg hge], rfl, rfl⟩
    · cases h
  · cases h

/-- Where each thing of a list made thing by thing is the number that stands at its place in memory, the list has a value, and its bytes are those there. -/
theorem Things.made_value {of : Things} {defs : List Def} {env : List (String × Val)} {e : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : of.made e = some (x, b, n, eb)) (mem : Nat → Byte) (base : Nat)
    (all : ∀ j : Nat, j < n → Value defs ((x, .int (j : Int)) :: env) b (.int (load mem (base + j * eb) eb))) :
    ∃ l, Value defs env e (.list l) ∧ of.bytes l = some ((List.range (n * eb)).map fun j => Val.int (mem (base + j)).val) := by
  obtain ⟨b0, rfl, rfl, rfl⟩ := Things.made_spec h
  exact ⟨_, Value.each_of _ n fun j hj => Things.number_value.mp (all j hj), of.bytes_load mem n base⟩

/-- The other way round: it has as many bytes as it says, and where they stand in memory each thing is the number there. -/
theorem Things.made_parts {of : Things} {defs : List Def} {env : List (String × Val)} {e : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : of.made e = some (x, b, n, eb)) {l bs : List Val} (hv : Value defs env e (.list l)) (hb : of.bytes l = some bs) :
    bs.length = n * eb ∧ ∀ (mem : Nat → Byte) (base : Nat), bs = (List.range (n * eb)).map (fun j => Val.int (mem (base + j)).val) →
      ∀ k : Nat, k < n → Value defs ((x, .int (k : Int)) :: env) b (.int (load mem (base + k * eb) eb)) := by
  obtain ⟨b0, rfl, rfl, rfl⟩ := Things.made_spec h
  obtain ⟨rfl, each⟩ := Value.each_inv hv
  obtain ⟨hlen, back⟩ := Things.load_bytes hb
  exact ⟨hlen, fun mem base hl k hk => Things.number_value.mpr (by rw [← back mem base hl k hk]; exact each k hk)⟩

private theorem evalList_env_eq {defs : List Def} {fuel : Nat} {env1 env2 : List (String × Val)}
    (ih : ∀ e, (∀ y, e.hasName y = true → env1.lookup y = env2.lookup y) →
      evalSpec defs fuel env1 e = evalSpec defs fuel env2 e) :
    ∀ {xs : SExpr}, (∀ y, xs.hasName y = true → env1.lookup y = env2.lookup y) →
      evalList (evalSpec defs fuel env1) xs = evalList (evalSpec defs fuel env2) xs
  | .nil, _ => rfl
  | .cons a rest, h => by
    simp only [evalList]
    rw [ih a (fun y hy => h y (by simp [SExpr.hasName, hy])),
        evalList_env_eq ih (fun y hy => h y (by simp [SExpr.hasName, hy]))]
  | .num _, _ | .name _, _ | .bin _ _ _, _ | .ifx _ _ _, _ | .index _ _, _ | .call _ _, _
  | .list _, _ | .letx _ _ _, _ | .each _ _ _ _, _ | .slice _ _ _, _ | .withx _ _, _ => rfl

private theorem evalSpec_env_eq {defs : List Def} :
    ∀ (fuel : Nat) {env1 env2 : List (String × Val)} {e : SExpr},
      (∀ y, e.hasName y = true → env1.lookup y = env2.lookup y) →
      evalSpec defs fuel env1 e = evalSpec defs fuel env2 e
  | 0, _, _, _, _ => rfl
  | fuel + 1, env1, env2, e, h => by
    have ih : ∀ e', (∀ y, e'.hasName y = true → env1.lookup y = env2.lookup y) →
        evalSpec defs fuel env1 e' = evalSpec defs fuel env2 e' := fun e' h' => evalSpec_env_eq fuel h'
    cases e with
    | num _ | nil | cons _ _ => rfl
    | name z => exact h z (by simp [SExpr.hasName])
    | bin op a b =>
      simp only [evalSpec]
      rw [ih a (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih b (fun y hy => h y (by simp [SExpr.hasName, hy]))]
    | ifx c a b =>
      simp only [evalSpec]
      rw [ih c (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih a (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih b (fun y hy => h y (by simp [SExpr.hasName, hy]))]
    | index a b =>
      simp only [evalSpec]
      rw [ih a (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih b (fun y hy => h y (by simp [SExpr.hasName, hy]))]
    | call f args =>
      simp only [evalSpec]
      rw [evalList_env_eq ih (fun y hy => h y (by simp [SExpr.hasName, hy]))]
    | list xs =>
      simp only [evalSpec]
      rw [evalList_env_eq ih (fun y hy => h y (by simp [SExpr.hasName, hy]))]
    | letx z e r =>
      simp only [evalSpec]
      rw [ih e (fun y hy => h y (by simp [SExpr.hasName, hy]))]
      cases evalSpec defs fuel env2 e with
      | none => rfl
      | some v =>
        exact evalSpec_env_eq fuel fun y hy => by
          by_cases hyz : y = z
          · subst hyz; simp [List.lookup]
          · simp only [List.lookup, beq_false_of_ne hyz]
            exact h y (by simp [SExpr.hasName, hy, bne_iff_ne.mpr (Ne.symm hyz)])
    | each b z lo hi =>
      simp only [evalSpec]
      rw [ih lo (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih hi (fun y hy => h y (by simp [SExpr.hasName, hy]))]
      cases evalSpec defs fuel env2 lo with
      | none => rfl
      | some vlo =>
        cases vlo with
        | int a =>
          cases evalSpec defs fuel env2 hi with
          | none => rfl
          | some vhi =>
            cases vhi with
            | int b' =>
              have hfun : (fun i => evalSpec defs fuel ((z, .int i) :: env1) b) =
                          (fun i => evalSpec defs fuel ((z, .int i) :: env2) b) := funext fun i =>
                evalSpec_env_eq fuel fun y hy => by
                  by_cases hyz : y = z
                  · subst hyz; simp [List.lookup]
                  · simp only [List.lookup, beq_false_of_ne hyz]
                    exact h y (by simp [SExpr.hasName, hy, bne_iff_ne.mpr (Ne.symm hyz)])
              rw [hfun]
            | _ => rfl
        | _ => rfl
    | slice a lo hi =>
      simp only [evalSpec]
      rw [ih a (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih lo (fun y hy => h y (by simp [SExpr.hasName, hy])),
          ih hi (fun y hy => h y (by simp [SExpr.hasName, hy]))]
    | withx a ps =>
      simp only [evalSpec]
      rw [ih a (fun y hy => h y (by simp [SExpr.hasName, hy])),
          evalList_env_eq ih (fun y hy => h y (by simp [SExpr.hasName, hy]))]

private theorem Value.noName {defs : List Def} {env : List (String × Val)} {x : String} {v w : Val} {e : SExpr}
    (hx : e.hasName x = false) : Value defs ((x, v) :: env) e w ↔ Value defs env e w := by
  have heq : ∀ fuel, evalSpec defs fuel ((x, v) :: env) e = evalSpec defs fuel env e := fun fuel =>
    evalSpec_env_eq fuel fun y hy => by
      have hne : y ≠ x := fun h => by subst h; simp [hx] at hy
      simp [List.lookup, beq_false_of_ne hne]
  simp [Value, heq]

private theorem freshIdx_not_hasName {e : SExpr} : ∀ {n : Nat} {x : String}, freshIdx e n = some x → e.hasName x = false
  | 0, _, h => by cases h
  | n + 1, x, h => by
    unfold freshIdx at h
    dsimp only at h
    split at h
    · exact freshIdx_not_hasName h
    · next hf => cases h; simpa using hf

private theorem Value.ifx_eq_int {defs : List Def} {env : List (String × Val)} {x : String} {m k : Nat} {a b : SExpr} {v : Val} :
    Value defs ((x, .int (m : Int)) :: env) (.ifx (.bin "==" (.name x) (.num (k : Int))) a b) v ↔
      (if m = k then Value defs ((x, .int (m : Int)) :: env) a v else Value defs ((x, .int (m : Int)) :: env) b v) := by
  have hcond : ∀ fuel, evalSpec defs (fuel + 2) ((x, .int (m : Int)) :: env) (.bin "==" (.name x) (.num (k : Int))) =
      some (.bool (decide (m = k))) := fun fuel => by
    simp only [evalSpec, List.lookup, beq_self_eq_true, show (0 : Int) ≤ (k : Int) by omega, ↓reduceIte, binop]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, beq_false_of_ne (by omega : (m : Int) ≠ (k : Int))]
  constructor
  · rintro ⟨fuel, hf⟩
    cases fuel with
    | zero => simp [evalSpec] at hf
    | succ fuel' =>
      cases fuel' with
      | zero => simp [evalSpec] at hf
      | succ fuel'' =>
        cases fuel'' with
        | zero => simp [evalSpec] at hf
        | succ f =>
          change (match evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) (.bin "==" (.name x) (.num (k : Int))) with
            | some (.bool true) => evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) a
            | some (.bool false) => evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) b
            | _ => none) = some v at hf
          rw [hcond f] at hf
          by_cases hmk : m = k
          · simp only [hmk, decide_true, ↓reduceIte] at hf ⊢; exact ⟨f + 2, hf⟩
          · simp only [hmk, decide_false, ↓reduceIte] at hf ⊢; exact ⟨f + 2, hf⟩
  · intro hv
    by_cases hmk : m = k
    · simp only [hmk, ↓reduceIte] at hv
      obtain ⟨f, hf⟩ := hv
      refine ⟨f + 3, ?_⟩
      change (match evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) (.bin "==" (.name x) (.num (k : Int))) with
        | some (.bool true) => evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) a
        | some (.bool false) => evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) b
        | _ => none) = some v
      rw [hcond f, hmk, decide_eq_true rfl]
      exact evalSpec_mono defs f hf (f + 2) (by omega)
    · simp only [hmk, ↓reduceIte] at hv
      obtain ⟨f, hf⟩ := hv
      refine ⟨f + 3, ?_⟩
      change (match evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) (.bin "==" (.name x) (.num (k : Int))) with
        | some (.bool true) => evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) a
        | some (.bool false) => evalSpec defs (f + 2) ((x, .int (m : Int)) :: env) b
        | _ => none) = some v
      rw [hcond f, decide_eq_false hmk]
      exact evalSpec_mono defs f hf (f + 2) (by omega)

private theorem values_to_listIf {defs : List Def} {env : List (String × Val)} {x : String} :
    ∀ {xs : SExpr} {k n : Nat} {b : SExpr} {l : List Val},
      xs.consLen = some n → listIf x k xs = some b → xs.hasName x = false → Values defs env xs l →
      l.length = n ∧ ∀ j (hj : j < l.length), Value defs ((x, .int ((k + j : Nat) : Int)) :: env) b l[j]
  | .cons e .nil, k, n, b, l, hlen, hif, hno, hvs => by
    simp only [SExpr.consLen, Option.map_some, Option.some.injEq] at hlen; subst hlen
    simp only [listIf, Option.some.injEq] at hif; subst hif
    simp only [SExpr.hasName, Bool.or_eq_false_iff] at hno
    obtain ⟨v, vs, rfl, hv, hrest⟩ := Values.cons_inv hvs
    cases Values.nil_inv hrest
    refine ⟨rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact (Value.noName hno.1).mpr hv
  | .cons e (.cons e2 rest), k, n, b, l, hlen, hif, hno, hvs => by
    have hlen' : ((SExpr.cons e2 rest).consLen).map (· + 1) = some n := hlen
    obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.mp hlen'
    have hif' : (listIf x (k + 1) (.cons e2 rest)).map (fun r => .ifx (.bin "==" (.name x) (.num k)) e r) = some b := hif
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hif'
    have hno' : e.hasName x = false ∧ (SExpr.cons e2 rest).hasName x = false := Bool.or_eq_false_iff.mp hno
    obtain ⟨v, vs, rfl, hv, hrest⟩ := Values.cons_inv hvs
    obtain ⟨hlen'', ih⟩ := values_to_listIf (xs := .cons e2 rest) (k := k + 1) hn' hr hno'.2 hrest
    refine ⟨by simp [hlen''], fun j hj => ?_⟩
    cases j with
    | zero =>
      apply Value.ifx_eq_int.mpr
      simp only [Nat.add_zero, ↓reduceIte]
      exact (Value.noName hno'.1).mpr hv
    | succ j' =>
      apply Value.ifx_eq_int.mpr
      have hne : k + (j' + 1) ≠ k := by omega
      simp only [hne, ↓reduceIte]
      have hj' : j' < vs.length := by simp at hj; omega
      have hsub := ih j' hj'
      rwa [show k + (j' + 1) = k + 1 + j' by omega]
  | .nil, _, _, _, _, _, hif, _, _ | .num _, _, _, _, _, _, hif, _, _ | .name _, _, _, _, _, _, hif, _, _
  | .bin _ _ _, _, _, _, _, _, hif, _, _ | .ifx _ _ _, _, _, _, _, _, hif, _, _ | .index _ _, _, _, _, _, _, hif, _, _
  | .call _ _, _, _, _, _, _, hif, _, _ | .list _, _, _, _, _, _, hif, _, _ | .letx _ _ _, _, _, _, _, _, hif, _, _
  | .each _ _ _ _, _, _, _, _, _, hif, _, _ | .slice _ _ _, _, _, _, _, _, hif, _, _ | .withx _ _, _, _, _, _, _, hif, _, _ => by
    cases hif
  | .cons _ (.num _), _, _, _, _, _, hif, _, _ | .cons _ (.name _), _, _, _, _, _, hif, _, _
  | .cons _ (.bin _ _ _), _, _, _, _, _, hif, _, _ | .cons _ (.ifx _ _ _), _, _, _, _, _, hif, _, _
  | .cons _ (.index _ _), _, _, _, _, _, hif, _, _ | .cons _ (.call _ _), _, _, _, _, _, hif, _, _
  | .cons _ (.list _), _, _, _, _, _, hif, _, _ | .cons _ (.letx _ _ _), _, _, _, _, _, hif, _, _
  | .cons _ (.each _ _ _ _), _, _, _, _, _, hif, _, _ | .cons _ (.slice _ _ _), _, _, _, _, _, hif, _, _
  | .cons _ (.withx _ _), _, _, _, _, _, hif, _, _ => by
    simp [listIf] at hif

private theorem Things.madeList_size {of : Things} {e : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : of.madeList e = some (x, b, n, eb)) : eb = of.size := by
  unfold Things.madeList at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h'⟩ := h; cases h'; rfl
  · obtain ⟨_, _, _, rfl⟩ := Things.made_spec h; rfl

theorem Things.madeList_parts {of : Things} {defs : List Def} {env : List (String × Val)} {e : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : of.madeList e = some (x, b, n, eb)) {l bs : List Val} (hv : Value defs env e (.list l)) (hb : of.bytes l = some bs) :
    bs.length = n * eb ∧ ∀ (mem : Nat → Byte) (base : Nat), bs = (List.range (n * eb)).map (fun j => Val.int (mem (base + j)).val) →
      ∀ k : Nat, k < n → Value defs ((x, .int (k : Int)) :: env) b (.int (load mem (base + k * eb) eb)) := by
  unfold Things.madeList at h
  split at h
  · next xs =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at h
    obtain ⟨n', ⟨hlen, _⟩, x', hfresh, b0, hif, heq⟩ := h
    cases heq
    have hno := freshIdx_not_hasName hfresh
    obtain ⟨fuel, hf⟩ := hv
    cases fuel with
    | zero => simp [evalSpec] at hf
    | succ f =>
      simp only [evalSpec, Option.map_eq_some_iff] at hf
      obtain ⟨l', hl', hl'eq⟩ := hf; cases hl'eq
      obtain ⟨rfl, each⟩ := values_to_listIf (k := 0) hlen hif hno ⟨f, hl'⟩
      obtain ⟨hlenb, back⟩ := Things.load_bytes hb
      exact ⟨hlenb, fun mem base hl k hk => Things.number_value.mpr (by rw [← back mem base hl k hk]; simpa [Nat.zero_add] using each k hk)⟩
  · exact Things.made_parts h hv hb

/-- What the language's own functions give has the bytes of what they are given. -/
theorem Things.given_spec {of given : Things} {f : String} {args e : SExpr} (h : of.given f args = some (given, e)) :
    (∃ size : Nat, of = .numbers 1 ∧ given = .numbers size ∧ (size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8) ∧ f = "le_bytes" ∧ args = .cons (.num (size : Int)) (.cons e .nil)) ∨
    (of = .numbers 1 ∧ given = .words ∧ f = "bytes_of" ∧ args = .cons e .nil) ∨ (of = .words ∧ given = .numbers 1 ∧ f = "words" ∧ args = .cons e .nil) := by
  unfold Things.given at h
  split at h
  · split at h
    · next size _ hc =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      cases h
      exact Or.inl ⟨size.toNat, rfl, rfl, by omega, hc.1, by rw [Int.toNat_of_nonneg (by omega)]⟩
    · cases h
  · split at h
    · next hc => cases h; exact Or.inr (Or.inl ⟨rfl, rfl, by simpa using hc, rfl⟩)
    · cases h
  · split at h
    · next hc => cases h; exact Or.inr (Or.inr ⟨rfl, rfl, by simpa using hc, rfl⟩)
    · cases h
  · cases h

theorem Things.given_value {of given : Things} {defs : List Def} {env : List (String × Val)} {f : String} {args e : SExpr} (h : of.given f args = some (given, e))
    {l : List Val} (hv : Value defs env e (.list l)) (mem : Nat → Byte) (base t : Nat) (hb : given.bytes l = some ((List.range t).map fun j => Val.int (mem (base + j)).val))
    (whole : t % of.size = 0) : ∃ l', Value defs env (.call f args) (.list l') ∧ of.bytes l' = some ((List.range t).map fun j => Val.int (mem (base + j)).val) := by
  rcases Things.given_spec h with ⟨size, rfl, rfl, hs, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨_, Value.of_own (by decide) (Values.cons (Value.num (by omega)) (Values.cons hv Values.nil)) ?_, Things.one_bytes mem base t⟩
    have cond : ((size : Int) == 1 || (size : Int) == 2 || (size : Int) == 4 || (size : Int) == 8) = true := by rcases hs with rfl | rfl | rfl | rfl <;> decide
    simp only [builtin, beq_self_eq_true, cond, Bool.and_self, if_true, Int.toNat_natCast, show ofIntsLE size l = _ from hb, Option.map_some]
  · have n : ("bytes_of" == "words") = false := by decide
    exact ⟨_, (Value.own_one (by decide) (by decide)).mpr ⟨_, hv, by
      simp only [builtin, n, beq_self_eq_true, Bool.false_eq_true, if_false, if_true, show ofWords l = _ from hb, Option.map_some]⟩, Things.one_bytes mem base t⟩
  · cases Things.bytes_one hb
    obtain ⟨c, rfl⟩ : ∃ c, t = 4 * c := ⟨t / 4, by simp only [Things.size] at whole; omega⟩
    have w := toWords_mem mem c base
    exact ⟨_, (Value.own_one (by decide) (by decide)).mpr ⟨_, hv, by simp only [builtin, beq_self_eq_true, if_true, w, Option.map_some]⟩, ofWords_toWords w⟩

theorem Things.given_inv {given : Things} {defs : List Def} {env : List (String × Val)} {f : String} {args e : SExpr} (h : (Things.numbers 1).given f args = some (given, e))
    {l : List Val} (hv : Value defs env (.call f args) (.list l)) : ∃ l', Value defs env e (.list l') ∧ given.bytes l' = some l := by
  rcases Things.given_spec h with ⟨size, _, rfl, hs, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨no, _⟩
  · obtain ⟨_, h, hb⟩ := (Value.own_iff (by decide) (by decide)).mp hv
    obtain ⟨n, _, rfl, hn, h⟩ := Values.cons_inv h
    obtain ⟨v, _, rfl, he, h⟩ := Values.cons_inv h
    cases Values.nil_inv h
    cases Value.unique hn (Value.num (Int.natCast_nonneg _))
    have cond : ((size : Int) == 1 || (size : Int) == 2 || (size : Int) == 4 || (size : Int) == 8) = true := by rcases hs with rfl | rfl | rfl | rfl <;> decide
    cases v with
    | list l' =>
      simp only [builtin, beq_self_eq_true, cond, Bool.and_self, if_true, Int.toNat_natCast] at hb
      obtain ⟨bs, same, e⟩ := Option.map_eq_some_iff.mp hb
      injection e with e; subst e; exact ⟨l', he, same⟩
    | _ => simp [builtin] at hb
  · obtain ⟨v, he, hb⟩ := (Value.own_one (by decide) (by decide)).mp hv
    have n : ("bytes_of" == "words") = false := by decide
    cases v with
    | list l' =>
      simp only [builtin, n, beq_self_eq_true, Bool.false_eq_true, if_false, if_true] at hb
      obtain ⟨bs, same, e⟩ := Option.map_eq_some_iff.mp hb
      injection e with e; subst e; exact ⟨l', he, same⟩
    | _ => simp [builtin] at hb
  · cases no

/-- The same, the bytes standing in memory, whatever the function gives. -/
theorem Things.given_back {of given : Things} {defs : List Def} {env : List (String × Val)} {f : String} {args e : SExpr} (h : of.given f args = some (given, e))
    {l : List Val} (hv : Value defs env (.call f args) (.list l)) (mem : Nat → Byte) (base t : Nat) (hb : of.bytes l = some ((List.range t).map fun j => Val.int (mem (base + j)).val)) :
    ∃ l', Value defs env e (.list l') ∧ given.bytes l' = some ((List.range t).map fun j => Val.int (mem (base + j)).val) := by
  rcases Things.given_spec h with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · cases Things.bytes_one hb; exact Things.given_inv h hv
  · cases Things.bytes_one hb; exact Things.given_inv h hv
  · obtain ⟨v, he, hw⟩ := (Value.own_one (by decide) (by decide)).mp hv
    cases v with
    | list l' =>
      simp only [builtin, beq_self_eq_true, if_true] at hw
      obtain ⟨ws, same, e⟩ := Option.map_eq_some_iff.mp hw
      injection e with e; subst e
      have back := ofWords_toWords same
      rw [show ofWords ws = _ from hb] at back; injection back with back; subst back
      exact ⟨_, he, Things.one_bytes mem base t⟩
    | _ => simp [builtin] at hw

/-- The same of a text of bytes. -/
theorem thingByThing_value {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : thingByThing body = some (x, b, n, eb)) (mem : Nat → Byte) (base : Nat)
    (all : ∀ j : Nat, j < n → Value defs ((x, .int (j : Int)) :: env) b (.int (load mem (base + j * eb) eb))) :
    Value defs env body (.bytes ((List.range (n * eb)).map fun j => (mem (base + j)).val)) := by
  rw [Val.bytes, List.map_map]
  unfold thingByThing at h
  split at h
  · obtain ⟨⟨of, e⟩, hg, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hv, hb⟩ := Things.made_value hm mem base all
    obtain ⟨l', hv', hb'⟩ := Things.given_value hg hv mem base _ hb (Nat.mod_one _)
    cases Things.bytes_one hb'; exact hv'
  · obtain ⟨l, hv, hb⟩ := Things.made_value h mem base all
    cases Things.bytes_one hb; exact hv

/-- The other way round: it has as many as it says, and where they stand in memory each thing is the number there. -/
theorem thingByThing_parts {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : thingByThing body = some (x, b, n, eb)) {l : List Val} (hv : Value defs env body (.list l)) :
    l.length = n * eb ∧ ∀ (mem : Nat → Byte) (base : Nat), l = (List.range (n * eb)).map (fun j => Val.int (mem (base + j)).val) →
      ∀ k : Nat, k < n → Value defs ((x, .int (k : Int)) :: env) b (.int (load mem (base + k * eb) eb)) := by
  unfold thingByThing at h
  split at h
  · obtain ⟨⟨of, e⟩, hg, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', hv', hb⟩ := Things.given_inv hg hv
    exact Things.made_parts hm hv' hb
  · refine ⟨?_, fun mem base hl => (Things.made_parts h hv (by rw [hl]; exact Things.one_bytes mem base _)).2 mem base hl⟩
    obtain ⟨_, rfl, _, rfl⟩ := Things.made_spec h
    rw [(Value.each_inv hv).1]; exact (Nat.mul_one _).symm

theorem Things.given_size {of given : Things} {f : String} {args e : SExpr} (h : of.given f args = some (given, e)) : given.size = 1 ∨ given.size = 2 ∨ given.size = 4 ∨ given.size = 8 := by
  rcases Things.given_spec h with ⟨size, rfl, rfl, hs, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact hs
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl rfl

theorem thingByThing_eb {body : SExpr} {x : String} {b : SExpr} {n eb : Nat} (h : thingByThing body = some (x, b, n, eb)) : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8 := by
  unfold thingByThing at h
  split at h
  · obtain ⟨⟨of, e⟩, hg, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, _, rfl⟩ := Things.made_spec hm; exact Things.given_size hg
  · obtain ⟨_, _, _, rfl⟩ := Things.made_spec h; exact Or.inl rfl

theorem thingByThingList_parts {defs : List Def} {env : List (String × Val)} {body : SExpr} {x : String} {b : SExpr} {n eb : Nat}
    (h : thingByThingList body = some (x, b, n, eb)) {l : List Val} (hv : Value defs env body (.list l)) :
    ∀ (mem : Nat → Byte) (base : Nat), l = (List.range (n * eb)).map (fun j => Val.int (mem (base + j)).val) →
      ∀ k : Nat, k < n → Value defs ((x, .int (k : Int)) :: env) b (.int (load mem (base + k * eb) eb)) := by
  unfold thingByThingList at h
  split at h
  · obtain ⟨⟨of, e⟩, hg, hm⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', hv', hb⟩ := Things.given_inv hg hv
    exact (Things.madeList_parts hm hv' hb).2
  · have heb : eb = 1 := Things.madeList_size h
    subst heb
    intro mem base hl
    exact (Things.madeList_parts h hv (by rw [hl]; exact Things.one_bytes mem base _)).2 mem base hl

theorem thingByThingList_eb {body : SExpr} {x : String} {b : SExpr} {n eb : Nat} (h : thingByThingList body = some (x, b, n, eb)) : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8 := by
  unfold thingByThingList at h
  split at h
  · obtain ⟨⟨of, e⟩, hg, hm⟩ := Option.bind_eq_some_iff.mp h
    rw [Things.madeList_size hm]; exact Things.given_size hg
  · rw [Things.madeList_size h]; exact Or.inl rfl

theorem madeBy_eb {f : String} {args : List SVal} {l : Each} (h : madeBy ctx f args = some l) : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, rfl⟩ := madeBy_spec h
  exact thingByThing_eb ht

theorem madeBy_pos {f : String} {args : List SVal} {l : Each} (h : madeBy ctx f args = some l) : 0 < l.eb := by
  have := madeBy_eb h; omega

/-- What a definition was used with is what its list's names stand for. -/
theorem madeBy_args {f : String} {args : List SVal} {l : Each} {ρ : Nat → Int} (h : madeBy ctx f args = some l) (ve : EnvV ctx s0 ρ l.env) :
    ∀ v ∈ args, v.valid ctx s0 ρ := fun v hv => by
  obtain ⟨_, d, _, _, _, _, _, hlen, _, rfl⟩ := madeBy_spec h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact ve (d.params[k]'(by omega), args[k]) (List.mem_iff_getElem.mpr ⟨k, by rw [List.length_zip]; omega, List.getElem_zip ..⟩)

/-- A list of which every element has a value has one itself: the bytes of those. -/
theorem made_whole {ρ : Nat → Int} {f : String} {args : List SVal} {l : Each} (he : madeBy ctx f args = some l) (va : ∀ v ∈ args, v.valid ctx s0 ρ)
    (all : ∀ j, j < l.n → ∃ v, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) :
    (SVal.mutCall (l.n * l.eb) f args).valid ctx s0 ρ ∧ ∀ bs, semv ctx s0 ρ (.mutCall (l.n * l.eb) f args) = .bytes bs →
      bs.length = l.n * l.eb ∧ ∀ j r v, j < l.n → r < l.eb → l.elem ctx s0 ρ j v → bs[l.eb * j + r]? = some (v / 256 ^ r % 256) := by
  have pos := madeBy_pos he
  obtain ⟨_, d, x, b, n, eb, hd, hlen, ht, rfl⟩ := madeBy_spec he
  dsimp only at all pos ⊢
  let val : Nat → Nat := fun j => if h : j < n then Classical.choose (all j h) else 0
  have hval : ∀ j, j < n → val j < 256 ^ eb ∧ Each.elem ctx s0 ρ ⟨d.params.zip args, x, b, n, eb⟩ j (val j) := fun j hj => by
    have := Classical.choose_spec (all j hj); simp only [val, dif_pos hj]; exact this
  have body := thingByThing_value (defs := ctx.defs) (env := d.params.zip (args.map (semv ctx s0 ρ))) ht (bytesOf val eb) 0 fun j hj => by
    rw [load_bytesOf pos j (hval j hj).1]; have := (hval j hj).2; unfold Each.elem at this; rwa [semEnv_zip] at this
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
theorem made_parts {ρ : Nat → Int} {f : String} {args : List SVal} {l : Each} {len : Nat} (he : madeBy ctx f args = some l) (v : (SVal.mutCall len f args).valid ctx s0 ρ) :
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

/-- Thing `q` of a list made thing by thing that is a value: a number of its many bytes, which are the bytes of the list there. -/
theorem SVal.made_thing {ρ : Nat → Int} {names : List String} {vals : List SVal} {x : String} {b : SExpr} {n eb : Nat} (hv : (SVal.made names vals x b n eb).valid ctx s0 ρ) {q : Nat} (lt : q < n) :
    ∃ v : Nat, v < 256 ^ eb ∧ Each.elem ctx s0 ρ ⟨names.zip vals, x, b, n, eb⟩ q v ∧
      ∀ bs, semv ctx s0 ρ (.made names vals x b n eb) = .bytes bs → ∀ j, j < eb → bs[eb * q + j]? = some (v / 256 ^ j % 256) := by
  simp only [SVal.valid] at hv
  obtain ⟨v, small, val⟩ := hv.2.2 q lt
  refine ⟨v, small, by unfold Each.elem; rw [semEnv_zip, ← semvList_eq]; exact val, fun bs hs j hj => ?_⟩
  simp only [semv] at hs
  have := Val.bytes_inj hs; subst this
  exact madeBytes_get val lt hj

/-- The list that the bytes of a value are, by the text of the definition that gives them or as such: each of its things is a number of its many bytes, and
those are the bytes. -/
theorem SVal.list?_sound {v : SVal} {l : Each} (h : v.list? ctx = some l) {ρ : Nat → Int} (valid : v.valid ctx s0 ρ) :
    (l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) ∧ EnvV ctx s0 ρ l.env ∧ (∀ {n}, v.bounded n → EnvB n l.env) ∧ mutValLen ctx v = some (l.n * l.eb) ∧
      ∀ j : Nat, j < l.n → ∃ w : Nat, w < 256 ^ l.eb ∧ l.elem ctx s0 ρ j w ∧
        ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ r, r < l.eb → bs[l.eb * j + r]? = some (w / 256 ^ r % 256) := by
  cases v with
  | made names vals x b n eb =>
    injection h with h; subst h
    have valid' := valid
    simp only [SVal.valid] at valid'
    exact ⟨valid'.1, EnvV.zip names vals (SVal.validList_iff.mp valid'.2.1), fun hb => EnvB.zip names vals (SVal.boundedList_iff.mp hb), rfl, fun j hj => SVal.made_thing valid hj⟩
  | mutCall len f args =>
    obtain ⟨he, hlen⟩ := Option.filter_eq_some_iff.mp h
    have hlen : l.n * l.eb = len := by simpa using hlen
    subst hlen
    have valid' := valid
    simp only [SVal.valid] at valid'
    have va := SVal.validList_iff.mp valid'.1
    obtain ⟨_, all⟩ := made_parts he valid
    refine ⟨madeBy_eb he, madeBy_valid he va, fun hb => madeBy_bounded he (SVal.boundedList_iff.mp hb), rfl, fun j hj => ?_⟩
    obtain ⟨w, small, hw⟩ := all j hj
    exact ⟨w, small, hw, fun bs hs r hr => ((made_whole he va all).2 bs hs).2 j r w hj hr hw⟩
  | _ => cases h

theorem zip_fst_snd {α β : Type} : ∀ l : List (α × β), (l.map (·.1)).zip (l.map (·.2)) = l
  | [] => rfl
  | _ :: more => by simp only [List.map_cons, List.zip_cons_cons, zip_fst_snd more]

/-- A list each of whose things is a number of its many bytes is a value. -/
theorem Each.value_sound {l : Each} {ρ : Nat → Int} (heb : l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) (ve : EnvV ctx s0 ρ l.env)
    (all : ∀ j, j < l.n → ∃ v, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v) :
    l.value.list? ctx = some l ∧ l.value.valid ctx s0 ρ ∧ ∀ {n}, EnvB n l.env → l.value.bounded n := by
  refine ⟨by simp only [Each.value, SVal.list?, zip_fst_snd], ?_, fun hb => SVal.boundedList_iff.mpr fun v m => by obtain ⟨nv, mn, rfl⟩ := List.mem_map.mp m; exact hb nv mn⟩
  simp only [Each.value, SVal.valid]
  refine ⟨heb, SVal.validList_iff.mpr fun v m => by obtain ⟨nv, mn, rfl⟩ := List.mem_map.mp m; exact ve nv mn, fun k hk => ?_⟩
  obtain ⟨v, small, hv⟩ := all k hk
  refine ⟨v, small, ?_⟩
  unfold Each.elem at hv
  rwa [semvList_eq, ← semEnv_zip, zip_fst_snd]

theorem Piece.hasAll_sound {facts : List Row} {p : Piece} {st : Row} {len : Nat} (h : p.hasAll facts st len = true) {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) :
    ev ρ p.lo ≤ ev ρ st ∧ ev ρ st + (len : Int) ≤ ev ρ p.hi := by
  unfold Piece.hasAll at h
  rcases Bool.or_eq_true .. ▸ h with h1 | h2
  · obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ h1
    rw [Lin.same_iff.mp c1, Piece.ev_hi, ev_isConst (beq_iff_eq.mp c2)]; omega
  · obtain ⟨c1, c2⟩ := Bool.and_eq_true .. ▸ h2
    have a1 := atOnce_sound c1 hf; have a2 := atOnce_sound c2 hf
    rw [ev_sub] at a1 a2; rw [ev_add, ev_const] at a2; omega

/-- The values that a piece says: they are values of the contract, and what the piece says of a byte is so of it by them. -/
theorem Piece.values_sound {facts : List Row} {p : Piece} {all : Bool} {v : SVal} {st : Row} (m : (v, st) ∈ p.values facts all) {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ)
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
    obtain ⟨ve, heb, gives, elems⟩ := good _ my
    have pos : 0 < l.eb := by omega
    have fromAll : p.hasAll facts st' (l.n * l.eb) = true → ∀ j, j < l.n → ∃ v, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v := fun hc j hj => by
      obtain ⟨c1, c2⟩ := Piece.hasAll_sound hc hf
      exact elems j hj ⟨0, pos, by omega, by
        have : l.eb * (j + 1) ≤ l.eb * l.n := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ, Nat.mul_comm l.eb l.n] at this; omega⟩
    have is : v.list? ctx = some l ∧ v.valid ctx s0 ρ ∧ (∀ {n t}, p.wf n t → v.bounded n) ∧ st = st' ∧ p.hasAll facts st' (l.n * l.eb) = true := by
      cases by_ with
      | none =>
        dsimp only at hy
        split at hy
        · next hc =>
          injection hy with hy; injection hy with h1 h2; subst h1 h2
          have hc' := (Bool.and_eq_true .. ▸ hc).2
          obtain ⟨a, b, c⟩ := Each.value_sound heb ve (fromAll hc')
          exact ⟨a, b, fun w => c (w.says _ my).1, rfl, hc'⟩
        · cases hy
      | some fa =>
        obtain ⟨f, args⟩ := fa
        dsimp only at hy
        split at hy
        · next hc =>
          injection hy with hy; injection hy with h1 h2; subst h1 h2
          have he := gives f args rfl
          exact ⟨by simp [SVal.list?, he, Option.filter], (made_whole he (madeBy_args he ve) (fromAll hc)).1, fun w => SVal.boundedList_iff.mpr ((w.says _ my).2.1 f args rfl), rfl, hc⟩
        · cases hy
    obtain ⟨is, valid, bv, rfl, hc⟩ := is
    have all := fromAll hc
    obtain ⟨c1, c2⟩ := Piece.hasAll_sound hc hf
    obtain ⟨_, _, _, hn, things⟩ := SVal.list?_sound is valid
    refine ⟨List.ne_nil_of_mem my, valid, fun w => ⟨bv w, (w.says _ my).2.2⟩, fun {T lo x c} so bs hs k hk c' hc' => ?_⟩
    obtain ⟨bs', hlen, _, hs'⟩ := SVal.mut_bytes hn valid
    have := Val.bytes_inj (hs.symm.trans hs'); subst this
    have lt : k < l.n * l.eb := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hc').1
    have hj : k / l.eb < l.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt)
    have hr := Nat.mod_lt k pos
    have hd := Nat.div_add_mod k l.eb
    obtain ⟨v, _, hv, bytes⟩ := things _ hj
    have b1 := bytes bs hs _ hr
    rw [hd, hc'] at b1; injection b1 with b1
    rw [b1]
    exact so _ my _ _ v hj hr (by rw [hd]; omega) hv

/-- An array is a list of so many things, and so is a list written out. -/
theorem SVal.count?_sound {ρ : Nat → Int} : ∀ {v : SVal} {n : Nat}, v.count? ctx = some n → v.valid ctx s0 ρ → ∃ things : List Val, semv ctx s0 ρ v = .list things ∧ things.length = n
  | .words v, n, h, valid => by
    obtain ⟨m, hm, h⟩ := Option.map_eq_some_iff.mp h; subst h
    simp only [SVal.valid] at valid
    obtain ⟨vv, l, ws, el, ew⟩ := valid
    obtain ⟨things, et, hlen⟩ := @SVal.count?_sound ρ v m hm vv
    have : l = things := by rw [el] at et; injection et
    subst this
    exact ⟨ws, by simp only [semv, el, ew, Option.getD_some], by have := toWords_length ew; omega⟩
  | .items l, n, h, _ => by injection h with h; subst h; exact ⟨semvList ctx s0 ρ l, by simp only [semv], by rw [semvList_eq, List.length_map]⟩
  | .region r, n, h, valid | .slice r _ _, n, h, valid | .inRun r, n, h, valid | .made _ _ _ _ _ _, n, h, valid | .put _ _ _, n, h, valid | .mutCall _ _ _, n, h, valid => by
    obtain ⟨bs, hlen, _, hs⟩ := SVal.mut_bytes h valid
    exact ⟨_, hs, by rw [List.length_map]; exact hlen⟩
  | .lin _, _, h, _ | .bool _, _, h, _ | .word _, _, h, _ | .counter _, _, h, _ => by cases h

/-- Such a value as a list made thing by thing. -/
theorem itself_sound {ρ : Nat → Int} {of : Things} {v : SVal} {l : Each} (h : itself ctx of v = some l) (valid : v.valid ctx s0 ρ) :
    ∃ things : List Val, semv ctx s0 ρ v = .list things ∧ l = ⟨[("a", v)], "x", of.number (.index (.name "a") (.name "x")), things.length, of.size⟩ := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨things, e, rfl⟩ := SVal.count?_sound hn valid
  exact ⟨things, e, rfl⟩

/-- Thing `x` of a list. -/
theorem thing_value {defs : List Def} {things : List Val} {j : Nat} {v : Val} :
    Value defs [("x", .int (j : Int)), ("a", .list things)] (.index (.name "a") (.name "x")) v ↔ things[j]? = some v := by
  have e : (("a" : String) == "x") = false := by decide
  have at_ : ∀ g, evalSpec defs (g + 2) [("x", .int (j : Int)), ("a", .list things)] (.index (.name "a") (.name "x")) = things[j]? := fun g => by
    simp only [evalSpec, List.lookup, e, beq_self_eq_true]
    rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  exact ⟨fun ⟨g, h⟩ => by rw [← at_ g]; exact evalSpec_mono defs g h _ (by omega), fun h => ⟨2, by rw [at_ 0]; exact h⟩⟩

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
    -- an array is the list of its bytes
    have array : (v'.count? ctx = mutValLen ctx v') → (itself ctx (.numbers 1) v').map (·, st') = some (l, st) →
        (l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) ∧ EnvV ctx s0 ρ l.env ∧ (∀ {n t}, p.wf n t → EnvB n l.env ∧ bounded n st) ∧
        ∀ j : Nat, j < l.n → (∃ r : Nat, r < l.eb ∧ ev ρ p.lo ≤ ev ρ st + (l.eb * j + r : Nat) ∧ ev ρ st + (l.eb * j + r : Nat) < ev ρ p.hi) →
          ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧
            ∀ {T : List Node} {lo z : Int} {c r : Nat}, r < l.eb → z = ev ρ st + (l.eb * j + r : Nat) → (∀ y ∈ p.says, y.so ctx s0 ρ T lo z c) → c = v / 256 ^ r % 256 := fun hc h => by
      obtain ⟨l', he, h⟩ := Option.map_eq_some_iff.mp h
      injection h with h1 h2; subst h1 h2
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨bs, hlen, small, hs⟩ := SVal.mut_bytes (hc ▸ hn) (good _ my)
      refine ⟨Or.inl rfl, fun nv m => ?_, fun w => ⟨fun nv m => ?_, (w.says _ my).2⟩, fun j hj _ => ?_⟩
      · rw [List.mem_singleton.mp m]; exact good _ my
      · rw [List.mem_singleton.mp m]; exact (w.says _ my).1
      · dsimp only at hj
        have hj' : j < bs.length := by omega
        have lt := small _ (List.getElem_mem hj')
        refine ⟨bs[j], by show bs[j] < 256 ^ 1; omega, ?_, fun {T lo z c r} hr hz so => ?_⟩
        · unfold Each.elem semEnv
          simp only [List.map_cons, List.map_nil, hs, Val.bytes]
          exact thing_value.mpr (by rw [List.getElem?_map, List.getElem?_eq_getElem hj']; rfl)
        · have r0 : r = 0 := by have : r < 1 := hr; omega
          subst r0
          rw [so _ my bs hs j (by rw [hz]; show (j : Int) = ev ρ st' + ((1 * j + 0 : Nat) : Int) - ev ρ st'; omega) _ (List.getElem?_eq_getElem hj'), Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt lt]
    -- a list made thing by thing, by the text of a definition or as such
    have list : (v'.list? ctx).map (·, st') = some (l, st) →
        (l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) ∧ EnvV ctx s0 ρ l.env ∧ (∀ {n t}, p.wf n t → EnvB n l.env ∧ bounded n st) ∧
        ∀ j : Nat, j < l.n → (∃ r : Nat, r < l.eb ∧ ev ρ p.lo ≤ ev ρ st + (l.eb * j + r : Nat) ∧ ev ρ st + (l.eb * j + r : Nat) < ev ρ p.hi) →
          ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v ∧
            ∀ {T : List Node} {lo z : Int} {c r : Nat}, r < l.eb → z = ev ρ st + (l.eb * j + r : Nat) → (∀ y ∈ p.says, y.so ctx s0 ρ T lo z c) → c = v / 256 ^ r % 256 := fun h => by
      obtain ⟨l', is, h⟩ := Option.map_eq_some_iff.mp h
      injection h with h1 h2; subst h1 h2
      obtain ⟨heb, ve, be, hn, things⟩ := SVal.list?_sound is (good _ my)
      refine ⟨heb, ve, fun w => ⟨be (w.says _ my).1, (w.says _ my).2⟩, fun j hj _ => ?_⟩
      obtain ⟨v, small, hv, bytes⟩ := things j hj
      obtain ⟨bs, _, _, hs⟩ := SVal.mut_bytes hn (good _ my)
      exact ⟨v, small, hv, fun hr hz so => so _ my bs hs _ (by rw [hz]; omega) _ (bytes bs hs _ hr)⟩
    cases v' with
    | mutCall _ _ _ | made _ _ _ _ _ _ => exact list h
    | lin _ | bool _ | word _ | counter _ | words _ | items _ => cases h
    | region _ | slice _ _ _ | inRun _ | put _ _ _ => exact array rfl h

/-- Where a piece says of an array what it could say of the list of its bytes, that is so of a byte where what the list says of it is. -/
theorem Says.array_so {l : Each} {v : SVal} {x : String} {st : Row} (he : l.env = [(x, v)]) (h : (Says.value v st).list? ctx = some (l, st)) {ρ : Nat → Int} (valid : v.valid ctx s0 ρ)
    {T : List Node} {lo z : Int} {c : Nat} (all : ∀ j r w : Nat, j < l.n → r < l.eb → z = ev ρ st + (l.eb * j + r : Nat) → l.elem ctx s0 ρ j w → c = w / 256 ^ r % 256) :
    (Says.value v st).so ctx s0 ρ T lo z c := by
  have array : v.count? ctx = mutValLen ctx v → (itself ctx (.numbers 1) v).map (·, st) = some (l, st) → (Says.value v st).so ctx s0 ρ T lo z c := fun hc h => by
    obtain ⟨l', he', h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1 _; subst h1
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp he'
    obtain ⟨bs', hlen, small, hs'⟩ := SVal.mut_bytes (hc ▸ hn) valid
    intro bs hs k hk c' hc'
    have := Val.bytes_inj (hs.symm.trans hs'); subst this
    have lt : k < bs.length := (List.getElem?_eq_some_iff.mp hc').1
    have e := all k 0 c' (by dsimp only; omega) (show 0 < 1 by omega) (show z = ev ρ st + ((1 * k + 0 : Nat) : Int) by omega) (by
      unfold Each.elem semEnv
      simp only [List.map_cons, List.map_nil, hs, Val.bytes]
      exact thing_value.mpr (by rw [List.getElem?_map, hc']; rfl))
    rw [e, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (small _ (List.mem_of_getElem? hc'))]
  cases v with
  | mutCall len f args =>
    -- (a value is no argument of itself)
    simp only [Says.list?, SVal.list?] at h
    obtain ⟨l', h1, h⟩ := Option.map_eq_some_iff.mp h
    injection h with h1' _; subst h1'
    obtain ⟨hm, _⟩ := Option.filter_eq_some_iff.mp h1
    obtain ⟨_, d, x', b, n, eb, _, _, _, rfl⟩ := madeBy_spec hm
    dsimp only at he
    have m : (x, SVal.mutCall len f args) ∈ d.params.zip args := by rw [he]; exact List.mem_singleton_self _
    have := List.sizeOf_lt_of_mem (List.of_mem_zip m).2
    simp only [SVal.mutCall.sizeOf_spec] at this; omega
  | made names vals x' b n eb =>
    simp only [Says.list?] at h
    injection h with h; injection h with h1' _; subst h1'
    dsimp only at he
    have m : (x, SVal.made names vals x' b n eb) ∈ names.zip vals := by rw [he]; exact List.mem_singleton_self _
    have := List.sizeOf_lt_of_mem (List.of_mem_zip m).2
    simp only [SVal.made.sizeOf_spec] at this; omega
  | lin _ | bool _ | word _ | counter _ | words _ | items _ => cases h
  | region _ | slice _ _ _ | inRun _ | put _ _ _ => exact array rfl h

end Ode
