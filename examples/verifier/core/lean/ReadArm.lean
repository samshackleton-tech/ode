import Read
/-!
# The instructions of AArch64

For each form that `fn_code` knows: the row of `arm64/arm64.tab` whose instance the word is.
-/

namespace OdeVerify

open Ode (Sexp Bind Instr TRow Expr Stmt unify unifyList unifyAtom regOf)
open Ode.Enc (Inst Field Word)

section
variable {calls : Ode.Decode.Calls} {callee : String} {code : ByteArray} {pos : Nat}

/-- Is no row before x its equal? (`before` asks this.) -/
abbrev AloneArm (x : Nat × TRow) (m : String) : Prop := ((table true).rows.toList.take x.1).all (fun q => firstWord q.pattern != m || clash q.pattern x.2.pattern) = true

/-! ## The fields of a word -/

section
variable {inst : Inst} {h : String} {low width v at_ : Nat}

theorem field_reg (hh : Ode.Enc.isGeneral h = true) (look : inst.lookup h = some v) (g : Gen true v) : Field.write { hole := h, low, width := 5 } inst at_ = some (v * 2 ^ low) := by
  obtain ⟨g1, g2⟩ : v < 31 ∧ v ≠ 18 := g
  simp [Field.write, look, hh, g2, show ¬ 31 ≤ v by omega, show v < 32 by omega]

theorem field_number (hh : Ode.Enc.isGeneral h = false) (look : inst.lookup h = some v) (lt : v < 2 ^ width) : Field.write { hole := h, low, width } inst at_ = some (v * 2 ^ low) := by
  simp [Field.write, look, hh, lt]

theorem field_slots (hh : Ode.Enc.isGeneral h = false) (look : inst.lookup h = some (8 * v)) (lt : v < 2 ^ width) : Field.write { hole := h, low, width, how := .times 8 } inst at_ = some (v * 2 ^ low) := by
  simp [Field.write, look, hh, lt]

theorem field_target {b half : Nat} (hh : Ode.Enc.isGeneral h = false) (look : inst.lookup h = some (fn_code.hop at_ (b * 4) half)) (hw : half = 134217728 ∧ width = 26 ∨ half = 1048576 ∧ width = 19) (hb : 4 * b < 2 * half)
    (ne : fn_code.hop at_ (b * 4) half ≠ 4294967295) : Field.write { hole := h, low, width, how := .target } inst at_ = some (b * 2 ^ low) := by
  have key : ((fn_code.hop at_ (b * 4) half : Nat) : Int) - at_ = 4 * (b : Int) ∧ 4 * b < half ∨ ((fn_code.hop at_ (b * 4) half : Nat) : Int) - at_ = 4 * (b : Int) - 2 * half ∧ half ≤ 4 * b := by
    unfold fn_code.hop at *
    split at ne
    · rw [ite_eq_left (by assumption)]; omega
    · split at ne
      · rw [ite_eq_right (by assumption), ite_eq_left (by assumption)]; omega
      · exact absurd rfl ne
  generalize fn_code.hop at_ (b * 4) half = t at *
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e1 : ((t : Int) - at_) % 4 = 0 := by omega
    have e2 : -33554432 ≤ ((t : Int) - at_) / 4 := by omega
    have e3 : ((t : Int) - at_) / 4 < 33554432 := by omega
    have e4 : (((t : Int) - at_) / 4 % 67108864).toNat = b := by omega
    simp [Field.write, look, hh, e1, e2, e3, e4]; omega
  · have e1 : ((t : Int) - at_) % 4 = 0 := by omega
    have e2 : -262144 ≤ ((t : Int) - at_) / 4 := by omega
    have e3 : ((t : Int) - at_) / 4 < 262144 := by omega
    have e4 : (((t : Int) - at_) / 4 % 524288).toNat = b := by omega
    simp [Field.write, look, hh, e1, e2, e3, e4]; omega
end

section
variable {inst : Inst} {f g h : Field} {a b c at_ : Nat}
theorem fields1 (h1 : f.write inst at_ = some a) : [f].mapM (fun g : Field => g.write inst at_) = some [a] := by simp [h1]
theorem fields2 (h1 : f.write inst at_ = some a) (h2 : g.write inst at_ = some b) : [f, g].mapM (fun g : Field => g.write inst at_) = some [a, b] := by simp [h1, h2]
theorem fields3 (h1 : f.write inst at_ = some a) (h2 : g.write inst at_ = some b) (h3 : h.write inst at_ = some c) : [f, g, h].mapM (fun g : Field => g.write inst at_) = some [a, b, c] := by simp [h1, h2, h3]
end

/-- The word that is written, if its fields are these. -/
theorem write_word {f : Word} {inst : Inst} {fs : List Nat} {w : Nat} (hf : f.fields.mapM (fun g : Field => g.write inst pos) = some fs) (sum : fs.foldl (· + ·) f.value = w)
    (hw : w = B code pos + 256 * B code (pos + 1) + 65536 * B code (pos + 2) + 16777216 * B code (pos + 3)) (c : Option String) :
    Ode.Enc.Way.write { form := .word f, callee := c } inst pos = some ((List.range 4).map fun j => B code (pos + j)) := by
  have l0 := B_lt code pos; have l1 := B_lt code (pos + 1); have l2 := B_lt code (pos + 2); have l3 := B_lt code (pos + 3)
  show (f.fields.mapM (fun g : Field => g.write inst pos)).bind _ = some [B code pos, B code (pos + 1), B code (pos + 2), B code (pos + 3)]
  rw [hf]
  show some (Ode.Enc.bytesOf 4 (fs.foldl (· + ·) f.value)) = _
  rw [sum]
  simp only [Ode.Enc.bytesOf, Option.some.injEq, List.cons.injEq, and_true]
  omega

/-- The word at `pos`. -/
def Word' (code : ByteArray) (pos w : Nat) : Prop := w = B code pos + 256 * B code (pos + 1) + 65536 * B code (pos + 2) + 16777216 * B code (pos + 3)

/-- An instruction that neither jumps nor calls. -/
theorem word {o a b c w : Nat} {m : String} {rest : List Sexp} {f : Word} {inst : Inst} {fs : List Nat} {bind : Bind} (x : Nat × TRow) (hx : (table true).rows.toList[x.1]? = some x.2) (pat : x.2.pattern = .atom m :: rest)
    (hm : letters'.contains m = false) (way : x.2.ways[0]? = some { form := .word f }) (alone : AloneArm x m) (hi : inst.all (fun x => letters'.contains x.1) = true)
    (self : ∀ w : Ode.Enc.Way, w.callee = none → w.decimal = [] → unifyList (.atom m :: rest) (w.fillAll true inst "" (.atom m :: rest)) [] = some bind)
    (hw : Word' code pos w) (hf : f.fields.mapM (fun g : Field => g.write inst pos) = some fs) (sum : fs.foldl (· + ·) f.value = w)
    (ho : o < 20 ∨ 24 ≤ o ∧ o < 30) (ha : a < 256) (hb : b < 256) (hz : c < 65536) (is : Is true id callee bind o a b c x.2.effect) : Fine true calls callee code pos (fn_code.ins 4 o a b c) := by
  refine fine_ins (by decide) (by omega) fun h0 fits hc _ => ?_
  rw [ite_eq_right (by omega)] at hc
  exact stands x 0 hx way hc rfl h0 fits (write_word hf sum hw _) (before pat alone hm (by simp) hi) (by rw [pat]; exact self _ rfl rfl) (raw (by omega) ha hb (by omega) (by omega) is) (by omega)

theorem reg_is {r : Nat} (h : ¬ fn_code.arm64_reg r ≥ 32) : Gen true r ∧ fn_code.arm64_reg r = r := by
  unfold fn_code.arm64_reg at *
  split at h
  next g => rw [ite_eq_left g]; exact ⟨g, rfl⟩
  · omega

theorem armFree {r : Nat} (hr : Gen true r) : num true r ≠ 4 := by
  obtain ⟨h1, -⟩ : r < 31 ∧ r ≠ 18 := hr
  unfold num
  rw [ite_eq_left rfl]
  split
  · decide
  · rw [ite_eq_right (by omega)]; assumption

theorem armReg {b : Bind} {l : String} {r : Nat} (hl : l = "D" ∨ l = "S" ∨ l = "P") (hr : Gen true r) (h : b.lookup l = some (gen true r)) : Reg true b l r := isReg hl hr (armFree hr) h

theorem rrr_fine {op d s q w : Nat} (hd : d < 32) (hs : s < 32) (hw : Word' code pos w) (e : w = op * 2097152 + q * 65536 + s * 32 + d) : Fine true calls callee code pos (fn_code.arm64_rrr op d s q) := by
  unfold fn_code.arm64_rrr
  dsimp only
  split
  · exact fine_zero
  next h =>
  obtain ⟨gq, eq⟩ := reg_is h
  have nq := armFree gq
  rw [eq]
  split
  next h =>
    subst h
    split
    · exact fine_zero
    next h =>
    obtain ⟨gs, es⟩ := reg_is (r := s) (by omega)
    rw [es]
    exact word (arm% "cmp_rr") (inst := [("S", s), ("P", q)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn _ => own_sp cn rfl gs gq nq) hw
      (fields2 (field_reg rfl rfl gq) (field_reg rfl rfl gs)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.cmp (armReg (.inr (.inl rfl)) gs rfl) (armReg (.inr (.inr rfl)) gq rfl))
  split
  · exact fine_zero
  next h' =>
  obtain ⟨gd, ed⟩ := reg_is h'
  rw [ed]
  split
  next h'' =>
    obtain ⟨rfl, rfl⟩ := h''
    exact word (arm% "mov_rr") (inst := [("D", d), ("S", q)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn _ => own_rr cn rfl gd gq) hw
      (fields2 (field_reg rfl rfl gq) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.mov (armReg (.inl rfl) gd rfl) (armReg (.inr (.inl rfl)) gq rfl))
  split
  · exact fine_zero
  next h'' =>
  obtain ⟨gs, es⟩ := reg_is h''
  rw [es]
  have D' : Reg true [("P", gen true q), ("S", gen true s), ("D", gen true d)] "D" d := armReg (.inl rfl) gd rfl
  have S' : Reg true [("P", gen true q), ("S", gen true s), ("D", gen true d)] "S" s := armReg (.inr (.inl rfl)) gs rfl
  have P' : Reg true [("P", gen true q), ("S", gen true s), ("D", gen true d)] "P" q := armReg (.inr (.inr rfl)) gq rfl
  have own : ∀ {m : String}, letters'.contains m = false → ∀ w : Ode.Enc.Way, w.callee = none → w.decimal = [] → unifyList [.atom m, .atom ".D", .atom ".S", .atom ".P"] (w.fillAll true [("D", d), ("S", s), ("P", q)] ""
    [.atom m, .atom ".D", .atom ".S", .atom ".P"]) [] = some [("P", gen true q), ("S", gen true s), ("D", gen true d)] := fun hm w cn _ => own_rrr cn hm gd gs gq nq
  split
  next h => subst h; exact word (arm% "add_rrr") rfl rfl rfl rfl (by decide +kernel) rfl (own rfl) hw (fields3 (field_reg rfl rfl gq) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.bin (by simp) D' S' P' (.inl rfl))
  split
  next h => subst h; exact word (arm% "sub_rrr") rfl rfl rfl rfl (by decide +kernel) rfl (own rfl) hw (fields3 (field_reg rfl rfl gq) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.bin (by simp) D' S' P' (.inl rfl))
  split
  next h => subst h; exact word (arm% "orr_rrr") rfl rfl rfl rfl (by decide +kernel) rfl (own rfl) hw (fields3 (field_reg rfl rfl gq) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.bin (by simp) D' S' P' (.inl rfl))
  split
  next h => subst h; exact word (arm% "and_rrr") rfl rfl rfl rfl (by decide +kernel) rfl (own rfl) hw (fields3 (field_reg rfl rfl gq) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.bin (by simp) D' S' P' (.inl rfl))
  split
  next h => subst h; exact word (arm% "eor_rrr") rfl rfl rfl rfl (by decide +kernel) rfl (own rfl) hw (fields3 (field_reg rfl rfl gq) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.bin (by simp) D' S' P' (.inl rfl))
  · exact fine_zero

theorem sp_fine {op d im w : Nat} (hi : im < 4096) (hw : Word' code pos w) (e : w = op * 4194304 + im * 1024 + 31 * 32 + d) : Fine true calls callee code pos (fn_code.arm64_sp op d im) := by
  have sp : ∀ {b : Bind}, regOf b "sp" = some 4 := by intro b; unfold regOf; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  unfold fn_code.arm64_sp
  dsimp only
  split
  next h =>
    split
    · exact fine_zero
    next h' =>
    obtain ⟨gd, ed⟩ := reg_is (r := d) (by omega)
    rw [ed]
    split
    next h => subst h; exact word (arm% "ldr64_sp") (inst := [("D", d), ("N", 8 * im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_dn cn dn rfl gd) hw
                        (fields2 (field_reg rfl rfl gd) (field_slots rfl rfl (by simp; omega))) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.load rfl (armReg (.inl rfl) gd rfl) (isNum (.inr rfl) (by omega) rfl))
    next h' =>
      have h : op = 996 := by omega
      subst h; exact word (arm% "str64_sp") (inst := [("S", d), ("N", 8 * im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_sn cn dn rfl gd) hw
                        (fields2 (field_reg rfl rfl gd) (field_slots rfl rfl (by simp; omega))) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.store rfl (armReg (.inr (.inl rfl)) gd rfl) (isNum (.inr rfl) (by omega) rfl))
  split
  · exact fine_zero
  next h =>
  have I : Num [("I", Ode.Enc.hex im)] "I" (8 * (im / 8)) := by rw [show 8 * (im / 8) = im by omega]; exact isNum (.inl rfl) (by omega) rfl
  split
  next h => subst h; exact word (arm% "add_sp") (inst := [("I", im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_i cn dn rfl) hw (fields1 (field_number rfl rfl hi)) (by simp; omega) (by decide) (by omega) (by omega) (by omega)
                      (.up (.inr rfl) sp I (by omega) (.inl rfl))
  split
  next h => subst h; exact word (arm% "sub_sp") (inst := [("I", im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_i cn dn rfl) hw (fields1 (field_number rfl rfl hi)) (by simp; omega) (by decide) (by omega) (by omega) (by omega)
                      (.down (.inr rfl) sp I (by omega) (.inl rfl))
  · exact fine_zero

theorem rri_fine {op d s im w : Nat} (hi : im < 4096) (hw : Word' code pos w) (e : w = op * 4194304 + im * 1024 + s * 32 + d) : Fine true calls callee code pos (fn_code.arm64_rri op d s im) := by
  unfold fn_code.arm64_rri
  dsimp only
  split
  next h => subst h; exact sp_fine hi hw e
  split
  · exact fine_zero
  next h' =>
  obtain ⟨gs, es⟩ := reg_is h'
  have hs : s < 31 := gs.1
  rw [es]
  split
  next h =>
    split
    · exact fine_zero
    · subst h; exact word (arm% "cmp_ri") (inst := [("S", s), ("I", im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_si cn dn rfl gs) hw (fields2 (field_number rfl rfl hi) (field_reg rfl rfl gs)) (by simp; omega)
                 (by decide) (by omega) (by omega) (by omega) (.cmpI (armReg (.inr (.inl rfl)) gs rfl) (isNum (.inl rfl) (by omega) rfl))
  split
  · exact fine_zero
  next h' =>
  obtain ⟨gd, ed⟩ := reg_is h'
  have hd : d < 31 := gd.1
  rw [ed]
  have D' : Reg true [("I", Ode.Enc.hex im), ("S", gen true s), ("D", gen true d)] "D" d := armReg (.inl rfl) gd rfl
  have S' : Reg true [("I", Ode.Enc.hex im), ("S", gen true s), ("D", gen true d)] "S" s := armReg (.inr (.inl rfl)) gs rfl
  split
  next h => subst h; exact word (arm% "add_rri") (inst := [("D", d), ("S", s), ("I", im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_rri cn dn rfl gd gs) hw
                      (fields3 (field_number rfl rfl hi) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.binI (by simp) D' S' (isNum (.inl rfl) (by omega) rfl) (.inl rfl))
  split
  next h => subst h; exact word (arm% "sub_rri") (inst := [("D", d), ("S", s), ("I", im)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_rri cn dn rfl gd gs) hw
                      (fields3 (field_number rfl rfl hi) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.binI (by simp) D' S' (isNum (.inl rfl) (by omega) rfl) (.inl rfl))
  · exact fine_zero

theorem sel_word {d s q k c w : Nat} {m f : String} (x : Nat × TRow) (hx : (table true).rows.toList[x.1]? = some x.2) (pat : x.2.pattern = [.atom m, .atom ".D", .atom ".S", .atom ".P"]) (hm : letters'.contains m = false)
    (way : x.2.ways[0]? = some { form := .word { value := 2592079872 + c * 4096, mask := 4292934656, fields := [{ hole := "P", low := 16, width := 5 }, { hole := "S", low := 5, width := 5 }, { hole := "D", low := 0, width := 5 }] } })
    (alone : AloneArm x m) (gd : Gen true d) (gs : Gen true s) (gq : Gen true q) (hw : Word' code pos w) (e : w = 1236 * 2097152 + q * 65536 + c * 4096 + s * 32 + d)
    (kf : k = 1 ∧ f = "zf" ∨ k = 2 ∧ f = "nzf" ∨ k = 3 ∧ f = "cf" ∨ k = 4 ∧ f = "nhi" ∨ k = 5 ∧ f = "hi" ∨ k = 6 ∧ f = "ncf") (eff : x.2.effect = [.set (n "D") (.call "select" [n f, n "S", n "P"])]) :
    Fine true calls callee code pos (fn_code.ins 4 9 d s (k + q * 256)) := by
  have hd : d < 31 := gd.1; have hs : s < 31 := gs.1; have hq : q < 31 := gq.1
  refine word x (inst := [("D", d), ("S", s), ("P", q)]) hx pat hm way alone rfl (fun w cn _ => own_rrr cn hm gd gs gq (armFree gq)) hw (fields3 (field_reg rfl rfl gq) (field_reg rfl rfl gs) (field_reg rfl rfl gd)) (by simp; omega)
    (by decide) (by omega) (by omega) (by omega) ?_
  rw [eff]
  refine .select (l := "P") (by rwa [show (k + q * 256) % 256 = k by omega]) (armReg (.inl rfl) gd rfl) (armReg (.inr (.inl rfl)) gs rfl) ?_
  rw [show (k + q * 256) / 256 = q by omega]; exact armReg (.inr (.inr rfl)) gq rfl

theorem sel_fine' {c d s q w : Nat} (hw : Word' code pos w) (e : w = 1236 * 2097152 + q * 65536 + c * 4096 + s * 32 + d) : Fine true calls callee code pos (fn_code.arm64_sel c d s q) := by
  unfold fn_code.arm64_sel
  dsimp only
  split
  · exact fine_zero
  next h =>
  obtain ⟨gd, ed⟩ := reg_is (r := d) (by omega); obtain ⟨gs, es⟩ := reg_is (r := s) (by omega); obtain ⟨gq, eq⟩ := reg_is (r := q) (by omega)
  rw [ed, es, eq]
  have h0 : fn_code.arm64_cond c ≠ 0 := by omega
  clear h
  unfold fn_code.arm64_cond at *
  split
  next h => subst h; exact sel_word (arm% "csel_eq") rfl rfl rfl rfl (by decide +kernel) gd gs gq hw e (f := "zf") (by decide) rfl
  split
  next h => subst h; exact sel_word (arm% "csel_ne") rfl rfl rfl rfl (by decide +kernel) gd gs gq hw e (f := "nzf") (by decide) rfl
  split
  next h => subst h; exact sel_word (arm% "csel_hs") rfl rfl rfl rfl (by decide +kernel) gd gs gq hw e (f := "ncf") (by decide) rfl
  split
  next h => subst h; exact sel_word (arm% "csel_lo") rfl rfl rfl rfl (by decide +kernel) gd gs gq hw e (f := "cf") (by decide) rfl
  split
  next h => subst h; exact sel_word (arm% "csel_hi") rfl rfl rfl rfl (by decide +kernel) gd gs gq hw e (f := "hi") (by decide) rfl
  split
  next h => subst h; exact sel_word (arm% "csel_ls") rfl rfl rfl rfl (by decide +kernel) gd gs gq hw e (f := "nhi") (by decide) rfl
  next h1 h2 h3 h4 h5 h6 => exact absurd (by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]) h0

/-! ## Jumps, calls and returns -/

theorem hop_le {at_ b half : Nat} (hb : b < 2 * half) (ne : fn_code.hop at_ b half ≠ 4294967295) : fn_code.hop at_ b half ≤ at_ + half := by
  unfold fn_code.hop at *; repeat' split at ne
  all_goals (repeat' split) <;> omega

theorem jumps {v b half w : Nat} {m : String} {f : Word} {width low : Nat} (x : Nat × TRow) (hx : (table true).rows.toList[x.1]? = some x.2) (pat : x.2.pattern = [.atom m, .atom "I"]) (hm : letters'.contains m = false)
    (way : x.2.ways[0]? = some { form := .word f }) (ff : f.fields = [{ hole := "I", low, width, how := .target }]) (alone : AloneArm x m) (fits : pos + 4 ≤ code.size) (hc : calls (pos + 4 - 4) = none)
    (hw : Word' code pos w) (hh : half = 134217728 ∧ width = 26 ∨ half = 1048576 ∧ width = 19) (hb : 4 * b < 2 * half) (ne : fn_code.hop pos (b * 4) half ≠ 4294967295) (sum : f.value + b * 2 ^ low = w)
    (r : Raw true callee ⟨x.2.effect, [("I", Ode.Enc.hex (fn_code.hop pos (b * 4) half))], pos + 4, none⟩ v) (hv : v < W64) : Stands true calls callee code pos 4 v :=
  stands x 0 (inst := [("I", fn_code.hop pos (b * 4) half)]) hx way hc rfl (by decide) fits (write_word (fs := [b * 2 ^ low]) (by rw [ff]; exact fields1 (field_target rfl rfl hh hb ne)) sum hw _)
    (before pat alone hm (by simp) rfl) (by rw [pat]; exact own_i rfl rfl hm) r hv

theorem b_fine {b w : Nat} (small : code.size < 4294967296) (hw : Word' code pos w) (e : w = 5 * 67108864 + b) (hb : b < 67108864) :
    Fine true calls callee code pos (fn_code.ins 4 22 0 0 (fn_code.hop pos (b * 4) 134217728)) := by
  refine fine_ins (by decide) (by decide) fun h0 fits hc ne => ?_
  have ne := ne (.inr rfl) (by decide) (by decide)
  have := hop_le (by omega) ne
  exact jumps (arm% "b") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inl ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_jump (.jump (isNum (.inl rfl) (by show fn_code.hop pos (b * 4) 134217728 < _; omega) rfl))) (by omega)

theorem bc_fine {c b w : Nat} (small : code.size < 4294967296) (hw : Word' code pos w) (e : w = 84 * 16777216 + b * 32 + c) (hb : b < 524288) (h0 : fn_code.arm64_cond c ≠ 0) :
    Fine true calls callee code pos (fn_code.ins 4 20 (fn_code.arm64_cond c) 0 (fn_code.hop pos (b * 4) 1048576)) := by
  refine fine_ins (by decide) (by decide) fun _ fits hc jump => ?_
  have ne := jump (.inl rfl) (by unfold fn_code.arm64_cond; repeat' split
                                 all_goals omega) (by decide)
  clear jump
  have := hop_le (by omega) ne
  have I : Num [("I", Ode.Enc.hex (fn_code.hop pos (b * 4) 1048576))] "I" (id (fn_code.hop pos (b * 4) 1048576)) := isNum (.inl rfl) (by show fn_code.hop pos (b * 4) 1048576 < _; omega) rfl
  unfold fn_code.arm64_cond at *
  split
  next h => subst h; exact jumps (arm% "b_eq") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inr ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_branch (x := 1) (by decide) (.branch (f := "zf") (want := true) (by decide) I)) (by omega)
  split
  next h => subst h; exact jumps (arm% "b_ne") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inr ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_branch (x := 2) (by decide) (.branch (f := "zf") (want := false) (by decide) I)) (by omega)
  split
  next h => subst h; exact jumps (arm% "b_hs") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inr ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_branch (x := 6) (by decide) (.branch (f := "cf") (want := false) (by decide) I)) (by omega)
  split
  next h => subst h; exact jumps (arm% "b_lo") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inr ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_branch (x := 3) (by decide) (.branch (f := "cf") (want := true) (by decide) I)) (by omega)
  split
  next h => subst h; exact jumps (arm% "b_hi") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inr ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_branch (x := 5) (by decide) (.branch (f := "hi") (want := true) (by decide) I)) (by omega)
  split
  next h => subst h; exact jumps (arm% "b_ls") rfl rfl rfl rfl rfl (by decide +kernel) fits hc hw (.inr ⟨rfl, rfl⟩) (by omega) ne (by simp; omega) (raw_branch (x := 4) (by decide) (.branch (f := "hi") (want := false) (by decide) I)) (by omega)
  next h1 h2 h3 h4 h5 h6 => exact absurd (by rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]) h0

/-! ## All of them -/

/-- **What `fn_code` takes for an instruction of AArch64 is one by the table, and does what `fn_code` says.** -/
theorem arm_fine (small : code.size < 4294967296) : Fine true calls callee code pos (fn_code.arm64_ins (fn_prog.bytes_at (nums code) pos % 4294967296) pos) := by
  have l0 := B_lt code pos; have l1 := B_lt code (pos + 1); have l2 := B_lt code (pos + 2); have l3 := B_lt code (pos + 3)
  obtain ⟨w, hw⟩ : ∃ w, w = fn_prog.bytes_at (nums code) pos % 4294967296 := ⟨_, rfl⟩
  have e : w = (B code pos + B code (pos + 1) * 256 + B code (pos + 2) * 65536 + B code (pos + 3) * 16777216 + B code (pos + 4) * 4294967296 + B code (pos + 5) * 1099511627776 + B code (pos + 6) * 281474976710656 +
    B code (pos + 7) * 72057594037927936) % 4294967296 := hw
  rw [← hw]
  have W : Word' code pos w := by unfold Word'; omega
  have small' : w < 4294967296 := by omega
  clear hw e l0 l1 l2 l3
  have nothing : ∀ {f : Word}, f.fields = [] → f.fields.mapM (fun g : Field => g.write [] pos) = some [] := fun h => by rw [h]; rfl
  unfold fn_code.arm64_ins
  dsimp only
  split
  next h => exact word (arm% "ret") (inst := []) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn _ => own_0 cn rfl) W (nothing rfl) h.symm (by decide) (by decide) (by decide) (by decide) (.retLink rfl)
  split
  next h => exact word (arm% "nop") (inst := []) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn _ => own_0 cn rfl) W (nothing rfl) h.symm (by decide) (by decide) (by decide) (by decide) .nop
  split
  next h =>
    exact fine_ins (by decide) (by decide) fun h0 fits hc _ => stands (arm% "bl") 0 (inst := []) rfl rfl hc rfl h0 fits (write_word (f := { value := 2483027968, mask := 4227858432, fields := [] }) (nothing rfl) h.symm W _)
      (before rfl (by decide +kernel) rfl (by simp [letters']) rfl) (own_call rfl rfl) (raw (by decide) (by decide) (by decide) (by decide) (by decide) (.callLink rfl rfl)) (by decide)
  split
  next h => exact b_fine small W (by omega) (by omega)
  split
  next h =>
    split
    · exact fine_zero
    · exact bc_fine small W (by omega) (by omega) (by omega)
  split
  next h =>
    split
    · exact fine_zero
    next h' =>
    obtain ⟨gd, ed⟩ := reg_is h'
    rw [ed]
    have hd : w % 32 < 32 := by omega
    exact word (arm% "mov_ri") (inst := [("D", w % 32), ("I", w / 32 % 65536)]) rfl rfl rfl rfl (by decide +kernel) rfl (fun w cn dn => own_di cn dn rfl gd) W
      (fields2 (field_number rfl rfl (by omega)) (field_reg rfl rfl gd)) (by simp; omega) (by decide) (by omega) (by omega) (by omega) (.movI (armReg (.inl rfl) gd rfl) (isNum (.inl rfl) (by omega) rfl))
  split
  next h =>
    split
    · exact fine_zero
    · exact sel_fine' W (by omega)
  split
  next h => exact rri_fine (by omega) W (by omega)
  split
  · exact fine_zero
  · exact rrr_fine (by omega) (by omega) W (by omega)

end
end OdeVerify
