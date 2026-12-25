import Read
/-!
# The instructions of x86-64

For each form that `fn_code` knows: the row of `core/x86.tab` whose instance the bytes are.
-/

namespace OdeVerify

open Ode (Sexp Bind Instr TRow Expr Stmt unify unifyList unifyAtom regOf)
open Ode.Enc (Inst Code)

section
variable {calls : Ode.Decode.Calls} {callee : String} {code : ByteArray} {pos : Nat}

local macro "bytes" "[" hs:term,* "]" : tactic => do
  let hs ← hs.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(tactic| (simp [Ode.Enc.Way.write, Code.write, Code.register, Ode.Enc.fieldOf, Code.operand, Code.head, List.lookup, Ode.Enc.isVector, Ode.Enc.bytesOf, $hs,*]))

/-- Is no row before x its equal? (`before` asks this.) -/
abbrev Alone (x : Nat × TRow) (m : String) : Prop := ((table false).rows.toList.take x.1).all (fun q => firstWord q.pattern != m || clash q.pattern x.2.pattern) = true

/-! ## Two registers: `REX.W OP /r ; rm=D reg=S` -/

theorem rr {op o d s : Nat} {m : String} (x : Nat × TRow) (hx : (table false).rows.toList[x.1]? = some x.2)
    (pat : x.2.pattern = [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".reg", .atom ".S"]]) (hm : letters'.contains m = false)
    (way : x.2.ways[0]? = some { form := .code { wide := true, opcode := op, modrm := true, reg := [.hole "S"], rm := [.hole "D"] } })
    (first' : ∀ w : Ode.Enc.Way, w.callee = none → ∀ q ∈ (table false).rows.toList.take x.1, unifyList q.pattern (w.fillAll false [("D", d), ("S", s)] "" x.2.pattern) [] = none)
    (hd : d < 16) (hs : s < 16) (ho : o < 20 ∨ o = 27 ∨ o = 28)
    (b0 : B code pos = 72 + s / 8 * 4 + d / 8) (b1 : B code (pos + 1) = op) (b2 : B code (pos + 2) = 192 + s % 8 * 8 + d % 8) {a b c : Nat} (ha : a < 256) (hb : b < 256) (hz : c < 16)
    (is : Is false id callee [("S", gen false s), ("D", gen false d)] o a b c x.2.effect) : Fine false calls callee code pos (fn_code.ins 3 o a b c) := by
  refine fine_ins (by decide) (by omega) fun h0 fits hc _ => ?_
  rw [ite_eq_right (by omega)] at hc
  refine stands x 0 hx way hc rfl h0 fits ?_ (first' _ rfl) (by rw [pat]; exact own_64rr rfl hm hd hs) (raw (by omega) ha hb (by omega) (by omega) is) (by omega)
  have e : d / 16 = 0 := by omega
  show _ = some [B code pos, B code (pos + 1), B code (pos + 2)]
  rw [b0, b1, b2]
  bytes [hd, hs, e]
  omega

/-- `xor` of a register with itself has a row of its own. -/
theorem xor_same {d : Nat} (hd : d < 16) (h4 : d ≠ 4) (b0 : B code pos = 72 + d / 8 * 4 + d / 8) (b1 : B code (pos + 1) = 49) (b2 : B code (pos + 2) = 192 + d % 8 * 8 + d % 8) :
    Fine false calls callee code pos (fn_code.ins 3 6 d d d) := by
  refine fine_ins (by decide) (by omega) fun h0 fits hc _ => ?_
  refine stands (x86% "xor64_same") 0 rfl rfl hc rfl h0 fits ?_ (before rfl (by decide +kernel) rfl (by simp) rfl) (own_64same rfl rfl hd)
    (raw (by omega) (by omega) (by omega) (by omega) (by omega) (.zero (isReg (.inl rfl) hd (by simp [num]; omega) rfl) (by omega) (.inr rfl))) (by omega)
  have e : d / 16 = 0 := by omega
  show _ = some [B code pos, B code (pos + 1), B code (pos + 2)]
  rw [b0, b1, b2]
  bytes [hd, e]
  omega

theorem rr_fine {op d s : Nat} (hd : d < 16) (hs : s < 16) (b0 : B code pos = 72 + s / 8 * 4 + d / 8) (b1 : B code (pos + 1) = op) (b2 : B code (pos + 2) = 192 + s % 8 * 8 + d % 8) :
    Fine false calls callee code pos (fn_code.x86_rr op d s) := by
  unfold fn_code.x86_rr
  split
  · exact fine_zero
  next h4 =>
  have D : Reg false [("S", gen false s), ("D", gen false d)] "D" d := isReg (.inl rfl) hd (by simp [num]; omega) rfl
  have S : Reg false [("S", gen false s), ("D", gen false d)] "S" s := isReg (.inr (.inl rfl)) hs (by simp [num]; omega) rfl
  have alone : ∀ {x : Nat × TRow} {m : String} {rest : List Sexp}, x.2.pattern = .atom m :: rest → Alone x m → letters'.contains m = false → ∀ w : Ode.Enc.Way, w.callee = none →
      ∀ q ∈ (table false).rows.toList.take x.1, unifyList q.pattern (w.fillAll false [("D", d), ("S", s)] "" x.2.pattern) [] = none :=
    fun pat h hm w cn => before pat h hm (by simp [cn]) rfl
  split
  next h => subst h; exact rr (x86% "add64_rr") rfl rfl rfl rfl (alone rfl (by decide +kernel) rfl) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.bin (by simp) D D S (.inr rfl))
  split
  next h => subst h; exact rr (x86% "sub64_rr") rfl rfl rfl rfl (alone rfl (by decide +kernel) rfl) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.bin (by simp) D D S (.inr rfl))
  split
  next h => subst h; exact rr (x86% "and64_rr") rfl rfl rfl rfl (alone rfl (by decide +kernel) rfl) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.bin (by simp) D D S (.inr rfl))
  split
  next h => subst h; exact rr (x86% "or64_rr") rfl rfl rfl rfl (alone rfl (by decide +kernel) rfl) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.bin (by simp) D D S (.inr rfl))
  split
  next h =>
    subst h
    by_cases e : d = s
    · subst e; exact xor_same hd (by omega) b0 b1 b2
    · refine rr (x86% "xor64_rr") rfl rfl rfl rfl (fun w cn q hq => ?_) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.bin (by simp) D D S (.inr rfl))
      rw [show (x86% "xor64_rr").1 = (x86% "xor64_same").1 + 1 from rfl, List.take_add_one, List.mem_append, show (table false).rows.toList[(x86% "xor64_same").1]? = some (x86% "xor64_same").2 from rfl] at hq
      rcases hq with hq | hq
      · exact alone (x := ((x86% "xor64_same").1, (x86% "xor64_rr").2)) rfl (by decide +kernel) rfl w cn q hq
      · cases List.mem_singleton.mp hq; exact other_64same cn rfl hd hs e
  split
  next h => subst h; exact rr (x86% "cmp64_rr") rfl rfl rfl rfl (alone rfl (by decide +kernel) rfl) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.cmp D S)
  split
  next h => subst h; exact rr (x86% "mov64_rr") rfl rfl rfl rfl (alone rfl (by decide +kernel) rfl) hd hs (by decide) b0 b1 b2 (by omega) (by omega) (by omega) (.mov D S)
  · exact fine_zero

/-! ## A register and a number -/

/-- How `op d, im` is written in n bytes. `op`: 0 add, 5 sub, 7 cmp, 8 mov. -/
def wayOf (op n : Nat) : Ode.Enc.Way :=
  if n = 4 then { form := .code { wide := true, opcode := 131, modrm := true, digit := some op, size := 1, signed := true, rm := [.hole "D"], number := [.hole "I"] } }
  else if n = 6 then { form := .code { wide := true, opcode := 8 * op + 5, size := 4, signed := true, number := [.hole "I"], fixed := [("D", 0)] } }
  else if op = 8 then { form := .code { wide := true, opcode := 199, modrm := true, digit := some 0, size := 4, signed := true, rm := [.hole "D"], number := [.hole "I"] } }
  else { form := .code { wide := true, opcode := 129, modrm := true, digit := some op, size := 4, signed := true, rm := [.hole "D"], number := [.hole "I"] } }

theorem wayOf_plain (op n : Nat) : (wayOf op n).callee = none ∧ (wayOf op n).decimal = [] := by
  unfold wayOf; repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem ri {op n o d im : Nat} {m : String} (x : Nat × TRow) (hx : (table false).rows.toList[x.1]? = some x.2)
    (pat : x.2.pattern = [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".imm", .atom "I"]]) (hm : letters'.contains m = false)
    (way : ∃ j : Nat, x.2.ways[j]? = some (wayOf op n)) (alone : Alone x m) (hd : d < 16) (hn : n < 16)
    (wr : (wayOf op n).write [("D", d), ("I", im)] pos = some ((List.range n).map fun j => B code (pos + j))) (ho : o < 20 ∨ o = 24 ∨ o = 25 ∨ o = 26) {a b c : Nat} (ha : a < 256) (hb : b < 256) (hz : c < 4294967296)
    (is : Is false id callee [("I", Ode.Enc.hex im), ("D", gen false d)] o a b c x.2.effect) : Fine false calls callee code pos (fn_code.ins n o a b c) := by
  obtain ⟨j, way⟩ := way
  obtain ⟨cn, dn⟩ := wayOf_plain op n
  refine fine_ins hn (by omega) fun h0 fits hc _ => ?_
  rw [ite_eq_right (by omega)] at hc
  exact stands x j hx way hc (by rw [cn]) h0 fits wr (before pat alone hm (by simp [cn]) rfl) (by rw [pat]; exact own_64ri cn dn hm hd) (raw (by omega) ha hb (by omega) (by omega) is) (by omega)

theorem ri_fine {op n d im : Nat} (hd : d < 16) (hn : (n = 4 ∨ n = 6 ∨ n = 7) ∧ op < 8 ∨ n = 7 ∧ op = 8)
    (wr : im < 2147483648 → (wayOf op n).write [("D", d), ("I", im)] pos = some ((List.range n).map fun j => B code (pos + j))) :
    Fine false calls callee code pos (fn_code.x86_ri n op d im) := by
  have n16 : n < 16 := by omega
  unfold fn_code.x86_ri
  split
  · exact fine_zero
  next hi =>
  have wr := wr (by omega)
  have I : ∀ z, z = im → Num [("I", Ode.Enc.hex im), ("D", gen false d)] "I" z := fun z e => e ▸ isNum (.inl rfl) (by omega) rfl
  have way0 : op = 0 → ∃ j : Nat, (x86% "add64_ri").2.ways[j]? = some (wayOf op n) := fun e => by
    subst e; rcases hn with ⟨h | h | h, -⟩ | ⟨-, h⟩
    · subst h; exact ⟨0, rfl⟩
    · subst h; exact ⟨2, rfl⟩
    · subst h; exact ⟨1, rfl⟩
    · cases h
  have way5 : op = 5 → ∃ j : Nat, (x86% "sub64_ri").2.ways[j]? = some (wayOf op n) := fun e => by
    subst e; rcases hn with ⟨h | h | h, -⟩ | ⟨-, h⟩
    · subst h; exact ⟨0, rfl⟩
    · subst h; exact ⟨2, rfl⟩
    · subst h; exact ⟨1, rfl⟩
    · cases h
  split
  next h4 =>
    split
    · exact fine_zero
    next h8 =>
    have sp : regOf [("I", Ode.Enc.hex im), ("D", gen false d)] "D" = some 4 := by subst h4; exact (gen_is (arm := false) (r := 4) (by simp [Gen])).1
    split
    next h => exact ri (x86% "add64_ri") rfl rfl rfl (way0 h) (by decide +kernel) hd n16 wr (by decide) (by omega) (by omega) (by omega) (.up (.inl rfl) sp (I _ (by omega)) (by simp) (.inr rfl))
    split
    next h => exact ri (x86% "sub64_ri") rfl rfl rfl (way5 h) (by decide +kernel) hd n16 wr (by decide) (by omega) (by omega) (by omega) (.down (.inl rfl) sp (I _ (by omega)) (by simp) (.inr rfl))
    · exact fine_zero
  next h4 =>
  have D : Reg false [("I", Ode.Enc.hex im), ("D", gen false d)] "D" d := isReg (.inl rfl) hd (by simp [num]; omega) rfl
  split
  next h => exact ri (x86% "add64_ri") rfl rfl rfl (way0 h) (by decide +kernel) hd n16 wr (by decide) (by omega) (by omega) (by omega) (.binI (by simp) D D (I _ rfl) (.inr rfl))
  split
  next h => exact ri (x86% "sub64_ri") rfl rfl rfl (way5 h) (by decide +kernel) hd n16 wr (by decide) (by omega) (by omega) (by omega) (.binI (by simp) D D (I _ rfl) (.inr rfl))
  split
  next h =>
    refine ri (x86% "cmp64_ri") rfl rfl rfl ?_ (by decide +kernel) hd n16 wr (by decide) (by omega) (by omega) (by omega) (.cmpI D (I _ rfl))
    subst h; rcases hn with ⟨h | h | h, -⟩ | ⟨-, h⟩
    · subst h; exact ⟨0, rfl⟩
    · subst h; exact ⟨2, rfl⟩
    · subst h; exact ⟨1, rfl⟩
    · cases h
  split
  next h =>
    refine ri (x86% "mov64_ri") rfl rfl rfl ?_ (by decide +kernel) hd n16 wr (by decide) (by omega) (by omega) (by omega) (.movI D (I _ rfl))
    subst h; have : n = 7 := by omega
    subst this; exact ⟨0, rfl⟩
  · exact fine_zero

theorem signed_small {im : Nat} (hi : im < 2147483648) : Ode.Enc.signed64 im = im := by unfold Ode.Enc.signed64; rw [ite_eq_left (by omega)]

/-- An encoding that ends in a number. -/
theorem write_number {c : Ode.Enc.Code} {inst : Inst} {at_ dg x b im : Nat} {tail : List Nat} (hf : c.fixed.all (fun (h, v) => inst.lookup h == some v) = true) (h1 : c.digit = some dg ∨ c.digit = none ∧ c.register inst c.reg = some dg)
    (h0 : c.vvvv = [] ∧ c.mask = [] ∧ c.added = [] ∧ c.reg8 = false ∧ c.rm8 = false ∧ c.signed = true ∧ c.below = 18446744073709551616) (ho : c.operand inst dg = some (tail, x, b)) (hr : (Ode.Enc.fieldOf inst c.rm).isSome = true)
    (hn : Ode.Enc.fieldOf inst c.number = some (some im)) (hi : im < 2147483648) (fits : c.size = 4 ∨ c.size = 1 ∧ im < 128) :
    c.write inst at_ = some (c.head dg 0 0 x b false ++ [c.opcode] ++ tail ++ Ode.Enc.bytesOf c.size im) := by
  obtain ⟨v, m, a, r8, m8, sg, bl⟩ := h0
  have none' : c.register inst [] = some 0 := rfl
  obtain ⟨rm, hr⟩ := Option.isSome_iff_exists.mp hr
  unfold Ode.Enc.Code.write
  have big : ¬ 18446744073709551616 ≤ im := by omega
  have small : ¬ (Ode.Enc.signed64 im < -(256 ^ c.size / 2) ∨ 256 ^ c.size / 2 ≤ Ode.Enc.signed64 im) := by
    rw [signed_small hi]
    rcases fits with h | ⟨h, h'⟩ <;> rw [h] <;> simp <;> omega
  simp only [hf, v, m, a, none', hr, r8, m8, sg, bl, hn]
  rcases h1 with h | ⟨h, h'⟩
  · simp [h, ho, big, small]
  · simp [h, h', ho, big, small]

/-- The four bytes of a number. -/
theorem four {k im : Nat} (h : im = B code k + 256 * B code (k + 1) + 65536 * B code (k + 2) + 16777216 * B code (k + 3)) :
    [B code k, B code (k + 1), B code (k + 2), B code (k + 3)] = Ode.Enc.bytesOf 4 im := by
  have l0 := B_lt code k; have l1 := B_lt code (k + 1); have l2 := B_lt code (k + 2); have l3 := B_lt code (k + 3)
  simp only [Ode.Enc.bytesOf, List.cons.injEq, and_true]
  omega

section
variable {op d im : Nat}

theorem write_digit {w : Ode.Enc.Way} {o dg sz : Nat} (hw : w.form = .code { wide := true, opcode := o, modrm := true, digit := some dg, size := sz, signed := true, rm := [.hole "D"], number := [.hole "I"] })
    (hd : d < 16) (hi : im < 2147483648) (fits : sz = 4 ∨ sz = 1 ∧ im < 128) (ho : dg < 8) (b0 : B code pos = 72 + d / 8) (b1 : B code (pos + 1) = o) (b2 : B code (pos + 2) = 192 + dg * 8 + d % 8)
    (rest : (List.range sz).map (fun j => B code (pos + 3 + j)) = Ode.Enc.bytesOf sz im) : w.write [("D", d), ("I", im)] pos = some ((List.range (3 + sz)).map fun j => B code (pos + j)) := by
  have cut : (List.range (3 + sz)).map (fun j => B code (pos + j)) = [B code pos, B code (pos + 1), B code (pos + 2)] ++ (List.range sz).map (fun j => B code (pos + 3 + j)) := by
    rcases fits with h | ⟨h, -⟩ <;> subst h <;> rfl
  rw [cut, rest, b0, b1, b2]
  unfold Ode.Enc.Way.write
  rw [hw]
  dsimp only
  rw [write_number (dg := dg) (x := 0) (b := d / 8 % 2) (tail := [192 + dg % 8 * 8 + d % 8]) rfl (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp [Code.operand, Code.register, Ode.Enc.fieldOf, List.lookup, hd, show d / 16 = 0 by omega]) rfl rfl hi fits]
  simp [Code.head]
  omega

theorem write4 (hd : d < 16) (ho : op < 8) (hi : im < 128) (b0 : B code pos = 72 + d / 8) (b1 : B code (pos + 1) = 131) (b2 : B code (pos + 2) = 192 + op * 8 + d % 8) (b3 : B code (pos + 3) = im) :
    (wayOf op 4).write [("D", d), ("I", im)] pos = some ((List.range 4).map fun j => B code (pos + j)) :=
  write_digit (sz := 1) rfl hd (by omega) (.inr ⟨rfl, hi⟩) ho b0 b1 b2 (by show [B code (pos + 3)] = [im % 256]; rw [b3, Nat.mod_eq_of_lt (by omega)])

theorem write6 (hi : im < 2147483648) (b0 : B code pos = 72) (b1 : B code (pos + 1) = 8 * op + 5)
    (b2 : im = B code (pos + 2) + 256 * B code (pos + 3) + 65536 * B code (pos + 4) + 16777216 * B code (pos + 5)) :
    (wayOf op 6).write [("D", 0), ("I", im)] pos = some ((List.range 6).map fun j => B code (pos + j)) := by
  show _ = some ([B code pos, B code (pos + 1)] ++ [B code (pos + 2), B code (pos + 3), B code (pos + 4), B code (pos + 5)])
  rw [four b2, b0, b1]
  unfold Ode.Enc.Way.write
  rw [show (wayOf op 6).form = .code { wide := true, opcode := 8 * op + 5, size := 4, signed := true, number := [.hole "I"], fixed := [("D", 0)] } from rfl]
  dsimp only
  rw [write_number (dg := 0) (x := 0) (b := 0) (tail := []) rfl (.inr ⟨rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl hi (.inl rfl)]
  rfl
end

/-! ## `cmov`, `push`, `pop` -/

theorem sel {c d s k : Nat} {m f : String} (x : Nat × TRow) (hx : (table false).rows.toList[x.1]? = some x.2) (pat : x.2.pattern = [.atom m, .atom ".D", .atom ".S"]) (hm : letters'.contains m = false)
    (way : x.2.ways[0]? = some { form := .code { wide := true, map := 1, opcode := c, modrm := true, reg := [.hole "D"], rm := [.hole "S"] } }) (alone : Alone x m)
    (hd : d < 16) (hs : s < 16) (hd4 : d ≠ 4) (hs4 : s ≠ 4) (b0 : B code pos = 72 + d / 8 * 4 + s / 8) (b1 : B code (pos + 1) = 15) (b2 : B code (pos + 2) = c) (b3 : B code (pos + 3) = 192 + d % 8 * 8 + s % 8)
    (kf : k = 1 ∧ f = "zf" ∨ k = 2 ∧ f = "nzf" ∨ k = 3 ∧ f = "cf" ∨ k = 4 ∧ f = "nhi" ∨ k = 5 ∧ f = "hi" ∨ k = 6 ∧ f = "ncf") (eff : x.2.effect = [.set (n "D") (.call "select" [n f, n "S", n "D"])]) :
    Fine false calls callee code pos (fn_code.ins 4 9 d s (k + d * 256)) := by
  refine fine_ins (by decide) (by omega) fun h0 fits hc _ => ?_
  have D : Reg false [("S", gen false s), ("D", gen false d)] "D" d := isReg (.inl rfl) hd (by simp [num]; omega) rfl
  have S : Reg false [("S", gen false s), ("D", gen false d)] "S" s := isReg (.inr (.inl rfl)) hs (by simp [num]; omega) rfl
  refine stands x 0 hx way hc rfl h0 fits ?_ (before pat alone hm (by simp) rfl) (by rw [pat]; exact own_rr rfl hm hd hs)
    (raw (by omega) (by omega) (by omega) (by omega) (by omega) (by
      show Is _ _ _ _ _ _ _ _ x.2.effect
      rw [eff]
      exact .select (by rwa [show (k + d * 256) % 256 = k by omega]) D S (by rw [show (k + d * 256) / 256 = d by omega]; exact D))) (by omega)
  have e : s / 16 = 0 := by omega
  show _ = some [B code pos, B code (pos + 1), B code (pos + 2), B code (pos + 3)]
  rw [b0, b1, b2, b3]
  bytes [hd, hs, e]
  omega

theorem sel_fine {c d s : Nat} (hd : d < 16) (hs : s < 16) (b0 : B code pos = 72 + d / 8 * 4 + s / 8) (b1 : B code (pos + 1) = 15) (b2 : B code (pos + 2) = c) (b3 : B code (pos + 3) = 192 + d % 8 * 8 + s % 8) :
    Fine false calls callee code pos (fn_code.x86_sel c d s) := by
  unfold fn_code.x86_sel
  split
  · exact fine_zero
  next h =>
  have : c = 66 ∨ c = 67 ∨ c = 68 ∨ c = 69 ∨ c = 70 ∨ c = 71 := by omega
  rcases this with e | e | e | e | e | e <;> subst e
  · exact sel (x86% "cmovb64_rr") rfl rfl rfl rfl (by decide +kernel) hd hs (by omega) (by omega) b0 b1 b2 b3 (f := "cf") (by decide) rfl
  · exact sel (x86% "cmovae64_rr") rfl rfl rfl rfl (by decide +kernel) hd hs (by omega) (by omega) b0 b1 b2 b3 (f := "ncf") (by decide) rfl
  · exact sel (x86% "cmove64_rr") rfl rfl rfl rfl (by decide +kernel) hd hs (by omega) (by omega) b0 b1 b2 b3 (f := "zf") (by decide) rfl
  · exact sel (x86% "cmovne64_rr") rfl rfl rfl rfl (by decide +kernel) hd hs (by omega) (by omega) b0 b1 b2 b3 (f := "nzf") (by decide) rfl
  · exact sel (x86% "cmovbe64_rr") rfl rfl rfl rfl (by decide +kernel) hd hs (by omega) (by omega) b0 b1 b2 b3 (f := "nhi") (by decide) rfl
  · exact sel (x86% "cmova64_rr") rfl rfl rfl rfl (by decide +kernel) hd hs (by omega) (by omega) b0 b1 b2 b3 (f := "hi") (by decide) rfl

theorem write_stack {o r : Nat} (hr : r < 16) (at_ : Nat) : Ode.Enc.Way.write { form := .code { opcode := o, added := [.hole "P"] } } [("P", r)] at_ = some ((if r < 8 then [] else [65]) ++ [o + r % 8]) := by
  bytes [hr]
  split
  · rw [ite_eq_right (by omega), show r / 8 = 1 by omega]
  · rw [ite_eq_left (by omega)]

theorem onStack {n r o k : Nat} {m : String} (x : Nat × TRow) (hx : (table false).rows.toList[x.1]? = some x.2) (pat : x.2.pattern = [.atom m, .atom ".P"]) (hm : letters'.contains m = false)
    (way : x.2.ways[0]? = some { form := .code { opcode := o, added := [.hole "P"] } }) (alone : Alone x m) (hr : r < 16) (h4 : num false r ≠ 4) (hn : n < 16) (hk : k = 12 ∨ k = 13)
    (wr : Ode.Enc.Way.write { form := .code { opcode := o, added := [.hole "P"] } } [("P", r)] pos = some ((List.range n).map fun j => B code (pos + j)))
    (is : Is false id callee [("P", gen false r)] k r 0 0 x.2.effect) : Fine false calls callee code pos (fn_code.ins n k r 0 0) := by
  refine fine_ins hn (by omega) fun h0 fits hc _ => ?_
  rw [ite_eq_right (by omega)] at hc
  exact stands x 0 hx way hc rfl h0 fits wr (before pat alone hm (by simp) rfl) (by rw [pat]; exact own_p rfl hm hr h4) (raw (by omega) (by omega) (by omega) (by omega) (by omega) is) (by omega)

theorem stack_fine {n b hi : Nat} (h : n = 1 ∧ hi = 0 ∧ B code pos = b ∨ n = 2 ∧ hi = 8 ∧ B code pos = 65 ∧ B code (pos + 1) = b) (hb : b / 16 = 5) :
    Fine false calls callee code pos (fn_code.x86_stack n b hi) := by
  unfold fn_code.x86_stack
  dsimp only
  split
  · exact fine_zero
  next h4 =>
  have hr : b % 8 + hi < 16 := by omega
  have P : Reg false [("P", gen false (b % 8 + hi))] "P" (b % 8 + hi) := isReg (.inr (.inr rfl)) hr (by simp [num]; omega) rfl
  have wr : ∀ o, b = o + b % 8 → Ode.Enc.Way.write { form := .code { opcode := o, added := [.hole "P"] } } [("P", b % 8 + hi)] pos = some ((List.range n).map fun j => B code (pos + j)) := fun o e => by
    rw [write_stack hr]
    rcases h with ⟨rfl, rfl, b0⟩ | ⟨rfl, rfl, b0, b1⟩
    · rw [ite_eq_left (by omega), show o + (b % 8 + 0) % 8 = b by omega]; show _ = some [B code pos]; rw [b0]; rfl
    · rw [ite_eq_right (by omega), show o + (b % 8 + 8) % 8 = b by omega]; show _ = some [B code pos, B code (pos + 1)]; rw [b0, b1]; rfl
  split
  next h8 => exact onStack (x86% "push") rfl rfl rfl rfl (by decide +kernel) hr P.free (by omega) (.inl rfl) (wr 80 (by omega)) (.push rfl P)
  next h8 => exact onStack (x86% "pop") rfl rfl rfl rfl (by decide +kernel) hr P.free (by omega) (.inr rfl) (wr 88 (by omega)) (.pop rfl P)

/-! ## Jumps, calls and returns -/

/-- A jump's distance is what `hop` read. -/
theorem hop_is {at_ b half : Nat} (hh : half = 128 ∨ half = 2147483648) (hb : b < 2 * half) (ne : fn_code.hop at_ b half ≠ 4294967295) :
    -(half : Int) ≤ (fn_code.hop at_ b half : Int) - at_ ∧ (fn_code.hop at_ b half : Int) - at_ < half ∧ (((fn_code.hop at_ b half : Int) - at_) % ((2 * half : Nat) : Int)).toNat = b ∧
      fn_code.hop at_ b half ≤ at_ + half := by
  unfold fn_code.hop at *
  rcases hh with rfl | rfl <;> (repeat' split at ne) <;> (repeat' split) <;> omega

/-- An encoding that ends in the distance to a target. -/
theorem write_target {c : Ode.Enc.Code} {inst : Inst} {at_ to : Nat} {d : Int}
    (h0 : c.fixed = [] ∧ c.digit = none ∧ c.reg = [] ∧ c.vvvv = [] ∧ c.mask = [] ∧ c.added = [] ∧ c.reg8 = false ∧ c.rm8 = false ∧ c.rm = [] ∧ c.base = [] ∧ c.modrm = false ∧ c.number = [])
    (ht : Ode.Enc.fieldOf inst c.target = some (some to)) (hd : (to : Int) - (at_ + (c.head 0 0 0 0 0 false ++ [c.opcode]).length + c.size : Nat) = d)
    (fits : -((256 ^ c.size / 2 : Nat) : Int) ≤ d ∧ d < ((256 ^ c.size / 2 : Nat) : Int)) :
    c.write inst at_ = some (c.head 0 0 0 0 0 false ++ [c.opcode] ++ Ode.Enc.bytesOf c.size (d % ((256 ^ c.size : Nat) : Int)).toNat) := by
  obtain ⟨f, dg, r, v, m, a, r8, m8, rm, bs, mr, nm⟩ := h0
  have none' : c.register inst [] = some 0 := rfl
  have op : c.operand inst 0 = some ([], 0, 0) := by unfold Ode.Enc.Code.operand; simp [bs, mr, a, none']
  have nothing : Ode.Enc.fieldOf inst [] = some none := rfl
  have out : ¬ (d < -((256 ^ c.size / 2 : Nat) : Int) ∨ ((256 ^ c.size / 2 : Nat) : Int) ≤ d) := by omega
  unfold Ode.Enc.Code.write
  simp only [f, dg, r, v, m, a, none', rm, r8, m8, nm, nothing, ht, op, List.all_nil, Option.bind_eq_bind, Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil, Bool.false_and, Nat.zero_mod, Nat.add_zero,
    List.append_nil, Bool.or_self, hd, Bool.or_eq_true, decide_eq_true_eq, out, pure]

theorem write_jump {o mp sz n b half : Nat} (hm : mp = 0 ∨ mp = 1) (hs : sz = 1 ∧ half = 128 ∨ sz = 4 ∧ half = 2147483648) (hn : n = 1 + mp + sz) (hb : b < 2 * half) (ne : fn_code.hop (pos + n) b half ≠ 4294967295)
    (b0 : (List.range (1 + mp)).map (fun j => B code (pos + j)) = (if mp = 0 then [] else [15]) ++ [o]) (b1 : (List.range sz).map (fun j => B code (pos + (1 + mp) + j)) = Ode.Enc.bytesOf sz b) :
    Ode.Enc.Way.write { form := .code { map := mp, opcode := o, size := sz, signed := true, target := [.hole "I"] } } [("I", fn_code.hop (pos + n) b half)] pos = some ((List.range n).map fun j => B code (pos + j)) := by
  have cut : (List.range n).map (fun j => B code (pos + j)) = (List.range (1 + mp)).map (fun j => B code (pos + j)) ++ (List.range sz).map (fun j => B code (pos + (1 + mp) + j)) := by
    subst hn; rcases hm with rfl | rfl <;> rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨h1, h2, h3, -⟩ := hop_is (at_ := pos + n) (by omega) hb ne
  rw [cut, b0, b1]
  generalize fn_code.hop (pos + n) b half = t at *
  unfold Ode.Enc.Way.write
  dsimp only
  have k : (256 ^ sz : Nat) = 2 * half := by rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine (write_target (c := { map := mp, opcode := o, size := sz, signed := true, target := [.hole "I"] }) (to := t) (d := (t : Int) - (pos + n : Nat))
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ ?_).trans ?_
  · subst hn; rcases hm with rfl | rfl
    · show (t : Int) - ((pos + 1 + sz : Nat) : Int) = _; omega
    · show (t : Int) - ((pos + 2 + sz : Nat) : Int) = _; omega
  · dsimp only; rw [k, Nat.mul_div_cancel_left _ (by decide)]; exact ⟨h1, h2⟩
  · dsimp only; rw [k, h3]; rcases hm with rfl | rfl <;> rfl

theorem go {n t v : Nat} {m : String} {w : Ode.Enc.Way} (x : Nat × TRow) (j : Nat) (hx : (table false).rows.toList[x.1]? = some x.2) (pat : x.2.pattern = [.atom m, .atom "I"]) (hm : letters'.contains m = false)
    (way : x.2.ways[j]? = some w) (cn : w.callee = none) (dn : w.decimal = []) (alone : Alone x m) (h0 : 0 < n) (fits : pos + n ≤ code.size) (hc : calls (pos + n - 4) = none)
    (wr : w.write [("I", t)] pos = some ((List.range n).map fun j => B code (pos + j))) (r : Raw false callee ⟨x.2.effect, [("I", Ode.Enc.hex t)], pos + n, w.need⟩ v) (hv : v < W64) : Stands false calls callee code pos n v :=
  stands x j hx way hc (by rw [cn]) h0 fits wr (before pat alone hm (by simp [cn]) rfl) (by rw [pat]; exact own_i cn dn hm) r hv

theorem jump_fine {j o sz n b half : Nat} (small : code.size < 4294967296) (way : (x86% "jmp").2.ways[j]? = some { form := .code { opcode := o, size := sz, signed := true, target := [.hole "I"] } })
    (hs : sz = 1 ∧ half = 128 ∨ sz = 4 ∧ half = 2147483648) (hn : n = 1 + sz) (hb : b < 2 * half) (b0 : B code pos = o) (b1 : (List.range sz).map (fun j => B code (pos + 1 + j)) = Ode.Enc.bytesOf sz b) :
    Fine false calls callee code pos (fn_code.ins n 22 0 0 (fn_code.hop (pos + n) b half)) := by
  refine fine_ins (by omega) (by omega) fun h0 fits hc ne => ?_
  have ne := ne (.inr rfl) (by omega) (by omega)
  refine go (x86% "jmp") j rfl rfl rfl way rfl rfl (by decide +kernel) h0 fits hc (write_jump (.inl rfl) hs hn hb ne (by show [B code pos] = _; rw [b0]; rfl) b1) (raw_jump (.jump (isNum (.inl rfl) ?_ rfl))) ?_
  all_goals have := (hop_is (at_ := pos + n) (by omega) hb ne).2.2.2
  · show fn_code.hop (pos + n) b half < _; omega
  · omega

theorem branch_fine {c mp o sz n b half : Nat} (small : code.size < 4294967296) (hc : 2 ≤ c ∧ c ≤ 7) (hm : mp = 0 ∧ o = 112 + c ∧ sz = 1 ∧ half = 128 ∨ mp = 1 ∧ o = 128 + c ∧ sz = 4 ∧ half = 2147483648)
    (hn : n = 1 + mp + sz) (hb : b < 2 * half) (b0 : (List.range (1 + mp)).map (fun j => B code (pos + j)) = (if mp = 0 then [] else [15]) ++ [o])
    (b1 : (List.range sz).map (fun j => B code (pos + (1 + mp) + j)) = Ode.Enc.bytesOf sz b) : Fine false calls callee code pos (fn_code.ins n 20 (fn_code.x86_cond c) 0 (fn_code.hop (pos + n) b half)) := by
  refine fine_ins (by omega) (by omega) fun h0 fits hl ne => ?_
  have cond : fn_code.x86_cond c < 256 := by unfold fn_code.x86_cond; repeat' split
                                             all_goals omega
  have ne := ne (.inl rfl) cond (by omega)
  have wr := write_jump (by omega) (by omega) hn hb ne b0 b1
  have near : fn_code.hop (pos + n) b half < 8589934592 := by have := (hop_is (at_ := pos + n) (by omega) hb ne).2.2.2; omega
  have I : Num [("I", Ode.Enc.hex (fn_code.hop (pos + n) b half))] "I" (id (fn_code.hop (pos + n) b half)) := isNum (.inl rfl) (by show fn_code.hop (pos + n) b half < _; omega) rfl
  have fits' : 20 + fn_code.x86_cond c * 256 + 0 * 65536 + fn_code.hop (pos + n) b half * 16777216 < W64 := by omega
  have : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact go (x86% "jb") 0 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "cf") (want := true) (by decide) I)) fits'
  · exact go (x86% "jae") 0 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "cf") (want := false) (by decide) I)) fits'
  · exact go (x86% "je") 0 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "zf") (want := true) (by decide) I)) fits'
  · exact go (x86% "jne") 0 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "zf") (want := false) (by decide) I)) fits'
  · exact go (x86% "jbe") 0 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "hi") (want := false) (by decide) I)) fits'
  · exact go (x86% "ja") 0 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "hi") (want := true) (by decide) I)) fits'
  · exact go (x86% "jb") 1 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "cf") (want := true) (by decide) I)) fits'
  · exact go (x86% "jae") 1 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "cf") (want := false) (by decide) I)) fits'
  · exact go (x86% "je") 1 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "zf") (want := true) (by decide) I)) fits'
  · exact go (x86% "jne") 1 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "zf") (want := false) (by decide) I)) fits'
  · exact go (x86% "jbe") 1 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "hi") (want := false) (by decide) I)) fits'
  · exact go (x86% "ja") 1 rfl rfl rfl rfl rfl rfl (by decide +kernel) h0 fits hl wr (raw_branch (by omega) (.branch (f := "hi") (want := true) (by decide) I)) fits'

theorem ret_fine (b0 : B code pos = 195) : Fine false calls callee code pos (fn_code.ins 1 18 0 0 0) :=
  fine_ins (by decide) (by decide) fun h0 fits hc _ => stands (x86% "ret") 0 (inst := []) rfl rfl hc rfl h0 fits (by show some [195] = some [B code pos]; rw [b0]) (before rfl (by decide +kernel) rfl (by simp) rfl)
    (own_0 rfl rfl) (raw (by decide) (by decide) (by decide) (by decide) (by decide) (.ret rfl)) (by decide)

theorem nop_fine (b0 : B code pos = 144) : Fine false calls callee code pos (fn_code.ins 1 29 0 0 0) :=
  fine_ins (by decide) (by decide) fun h0 fits hc _ => stands (x86% "nop") 0 (inst := []) rfl rfl hc rfl h0 fits (by show some [144] = some [B code pos]; rw [b0]) (before rfl (by decide +kernel) rfl (by simp) rfl)
    (own_0 rfl rfl) (raw (by decide) (by decide) (by decide) (by decide) (by decide) .nop) (by decide)

theorem call_fine (b0 : B code pos = 232) (b1 : B code (pos + 1) = 0) (b2 : B code (pos + 2) = 0) (b3 : B code (pos + 3) = 0) (b4 : B code (pos + 4) = 0) : Fine false calls callee code pos (fn_code.ins 5 23 0 0 0) :=
  fine_ins (by decide) (by decide) fun h0 fits hc _ => stands (x86% "call") 0 (inst := []) rfl rfl hc rfl h0 fits
    (by show some [232, 0, 0, 0, 0] = some [B code pos, B code (pos + 1), B code (pos + 2), B code (pos + 3), B code (pos + 4)]; rw [b0, b1, b2, b3, b4]) (before rfl (by decide +kernel) rfl (by simp [letters']) rfl)
    (own_call rfl rfl) (raw (by decide) (by decide) (by decide) (by decide) (by decide) (.call rfl rfl)) (by decide)

/-! ## All of them -/

theorem wide_fine {hr hb w : Nat} (h1 : hr = 0 ∨ hr = 8) (h2 : hb = 0 ∨ hb = 8) (b0 : B code pos = 72 + hr / 8 * 4 + hb / 8)
    (hw : w = B code (pos + 1) + B code (pos + 2) * 256 + B code (pos + 3) * 65536 + B code (pos + 4) * 16777216 + B code (pos + 5) * 4294967296 + B code (pos + 6) * 1099511627776 + B code (pos + 7) * 281474976710656) :
    Fine false calls callee code pos (fn_code.x86_wide w hr hb) := by
  have l1 := B_lt code (pos + 1); have l2 := B_lt code (pos + 2); have l3 := B_lt code (pos + 3); have l4 := B_lt code (pos + 4)
  have l5 := B_lt code (pos + 5); have l6 := B_lt code (pos + 6); have l7 := B_lt code (pos + 7)
  have e1 : w % 256 = B code (pos + 1) := by omega
  have e2 : w / 256 % 256 = B code (pos + 2) := by omega
  have e3 : w / 65536 % 256 = B code (pos + 3) := by omega
  have e5 : w / 256 % 4294967296 = B code (pos + 2) + 256 * B code (pos + 3) + 65536 * B code (pos + 4) + 16777216 * B code (pos + 5) := by omega
  have e6 : w / 65536 % 4294967296 = B code (pos + 3) + 256 * B code (pos + 4) + 65536 * B code (pos + 5) + 16777216 * B code (pos + 6) := by omega
  unfold fn_code.x86_wide
  dsimp only
  rw [e1, e2, e3]
  generalize w / 256 % 4294967296 = i5 at e5 ⊢
  generalize w / 65536 % 4294967296 = i6 at e6 ⊢
  clear hw e1 e2 e3 l7
  split
  next h =>
    split
    · exact fine_zero
    · refine ri_fine (by decide) (.inl ⟨by simp, by omega⟩) fun hi => write6 hi (by omega) (by omega) e5
  split
  next h =>
    split
    · exact fine_zero
    · exact sel_fine (by omega) (by omega) (by omega) h rfl (by omega)
  split
  · exact fine_zero
  split
  next h =>
    split
    · exact fine_zero
    next hr0 =>
    have hd : B code (pos + 2) % 8 + hb < 16 := by omega
    unfold fn_code.x86_num
    split
    next h' =>
      split
      · exact fine_zero
      · refine ri_fine hd (.inl ⟨by simp, by omega⟩) fun hi => write4 hd (by omega) (by omega) (by omega) h' (by omega) (by omega)
    split
    next h' =>
      refine ri_fine hd (.inl ⟨by simp, by omega⟩) fun hi => write_digit (sz := 4) (o := 129) (dg := B code (pos + 2) / 8 % 8) ?_ hd hi (.inl rfl) (by omega) (by omega) h' (by omega) (four e6)
      unfold wayOf; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by omega)]
    split
    next h' h0 => exact ri_fine hd (.inr ⟨rfl, rfl⟩) fun hi => write_digit (sz := 4) (o := 199) (dg := 0) rfl hd hi (.inl rfl) (by decide) (by omega) (by omega) (by omega) (four e6)
    · exact fine_zero
  · exact rr_fine (by omega) (by omega) (by omega) rfl (by omega)

/-- **What `fn_code` takes for an instruction of x86-64 is one by the table, and does what `fn_code` says.** -/
theorem x86_fine (small : code.size < 4294967296) : Fine false calls callee code pos (fn_code.x86_ins (fn_prog.bytes_at (nums code) pos) pos) := by
  have l0 := B_lt code pos; have l1 := B_lt code (pos + 1); have l2 := B_lt code (pos + 2); have l3 := B_lt code (pos + 3); have l4 := B_lt code (pos + 4)
  have l5 := B_lt code (pos + 5); have l6 := B_lt code (pos + 6); have l7 := B_lt code (pos + 7)
  obtain ⟨w, hw⟩ : ∃ w, w = fn_prog.bytes_at (nums code) pos := ⟨_, rfl⟩
  have e : w = B code pos + B code (pos + 1) * 256 + B code (pos + 2) * 65536 + B code (pos + 3) * 16777216 + B code (pos + 4) * 4294967296 + B code (pos + 5) * 1099511627776 + B code (pos + 6) * 281474976710656 +
    B code (pos + 7) * 72057594037927936 := hw
  rw [← hw]
  have e0 : w % 256 = B code pos := by omega
  have e1 : w / 256 % 256 = B code (pos + 1) := by omega
  have e4 : w / 256 % 4294967296 = B code (pos + 1) + 256 * B code (pos + 2) + 65536 * B code (pos + 3) + 16777216 * B code (pos + 4) := by omega
  have e5 : w / 65536 % 4294967296 = B code (pos + 2) + 256 * B code (pos + 3) + 65536 * B code (pos + 4) + 16777216 * B code (pos + 5) := by omega
  have ew : w / 256 = B code (pos + 1) + B code (pos + 2) * 256 + B code (pos + 3) * 65536 + B code (pos + 4) * 16777216 + B code (pos + 5) * 4294967296 + B code (pos + 6) * 1099511627776 +
    B code (pos + 7) * 281474976710656 := by omega
  have ec : w % 1099511627776 = 232 → B code pos = 232 ∧ B code (pos + 1) = 0 ∧ B code (pos + 2) = 0 ∧ B code (pos + 3) = 0 ∧ B code (pos + 4) = 0 := by omega
  unfold fn_code.x86_ins
  dsimp only
  rw [e0, e1]
  generalize w % 1099511627776 = c5 at ec ⊢
  generalize w / 256 % 4294967296 = i4 at e4 ⊢
  generalize w / 65536 % 4294967296 = i5 at e5 ⊢
  generalize w / 256 = v at ew ⊢
  clear hw e e0 e1
  split
  next h => exact ret_fine h
  split
  next h => exact nop_fine h
  split
  next h => exact stack_fine (.inl ⟨rfl, rfl, rfl⟩) h
  split
  next h => exact stack_fine (.inr ⟨rfl, rfl, h.1, rfl⟩) h.2
  split
  next h => obtain ⟨h0, h1, h2, h3, h4⟩ := ec h; exact call_fine h0 h1 h2 h3 h4
  clear ec
  split
  next h => exact jump_fine (j := 0) (sz := 1) small rfl (.inl ⟨rfl, rfl⟩) rfl (by omega) h (by show [B code (pos + 1)] = [B code (pos + 1) % 256]; rw [Nat.mod_eq_of_lt l1])
  split
  next h => exact jump_fine (j := 1) (sz := 4) small rfl (.inr ⟨rfl, rfl⟩) rfl (by omega) h (four e4)
  split
  next h => exact branch_fine (mp := 0) (o := B code pos) (sz := 1) small (by omega) (.inl ⟨rfl, by omega, rfl, rfl⟩) rfl (by omega) rfl (by show [B code (pos + 1)] = [B code (pos + 1) % 256]; rw [Nat.mod_eq_of_lt l1])
  split
  next h => exact branch_fine (mp := 1) (o := B code (pos + 1)) (sz := 4) small (by omega) (.inr ⟨rfl, by omega, rfl, rfl⟩) rfl (by omega) (by show [B code pos, _] = [15, _]; rw [h.1.1]) (four e5)
  split
  next h => clear e4 e5; exact wide_fine (by omega) (by omega) (by omega) ew
  · exact fine_zero

end
end OdeVerify
