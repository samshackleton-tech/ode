import Meets
import SoundObject
import Lean
/-!
# Which instruction stands somewhere in the code

`accord-verify-lean` finds the instructions of a function in a table, `core/x86.tab` or `arm64/arm64.tab`: some row of it, in one of the ways to write it, gives the bytes
that are there. `fn_code` reads the same bytes with a few comparisons. Here is what a proof that both find the same needs, whatever the instruction is.
-/

namespace OdeVerify

open Ode (Sexp Bind Instr MachineTable TRow Expr Stmt unify unifyList unifyAtom findRow regOf regIndex readInt)
open Ode.Enc (Inst)

/-! ## The tables -/

section
open Lean
deriving instance ToExpr for Ode.Enc.Val
deriving instance ToExpr for Ode.Enc.How
deriving instance ToExpr for Ode.Enc.Field
deriving instance ToExpr for Ode.Enc.Word
deriving instance ToExpr for Ode.Enc.Code
deriving instance ToExpr for Ode.Enc.Form
deriving instance ToExpr for Ode.Enc.Way
deriving instance ToExpr for Ode.Sexp
deriving instance ToExpr for Ode.Expr
deriving instance ToExpr for Ode.Stmt
deriving instance ToExpr for Ode.TRow
deriving instance ToExpr for Ode.MachineTable

/-- `table% TEXT`: what `readTable` reads in the text, as a term. `table% TEXT NAME`: the place and the row of that name in it. -/
elab "table% " text:term:max name:(str)? : term => do
  let .lit (.strVal text) ← Elab.Term.elabTerm text (some (mkConst ``String)) | throwError "no text"
  let t ← ofExcept (Ode.readTable text)
  let some name := name | return toExpr t
  let some k := t.rows.findIdx? (·.name == name.getString) | throwError "no such row"
  return toExpr (k, t.rows[k]!)
end

/-- The instructions of the two processors, as `accord-verify-lean` reads them in its tables. -/
def x86 : MachineTable := table% (include_str "../../../../core/x86.tab")
def arm64 : MachineTable := table% (include_str "../../../../arm64/arm64.tab")
def table (arm : Bool) : MachineTable := if arm then arm64 else x86

macro "x86% " name:str : term => `(table% (include_str "../../../../core/x86.tab") $name)
macro "arm% " name:str : term => `(table% (include_str "../../../../arm64/arm64.tab") $name)

/-! ## A word of a row -/

/-- The words that stand for something else in an instance. -/
def letters' : List String := [".D", ".S", ".B", ".P", "D", "S", "B", "P", "X", "Y", "Z", "M", "I", "K", "N"]

theorem unify_word {p : String} (h : p ∉ letters') (i : String) (b : Bind) : unifyAtom p i b = if p = i then some b else none := by
  simp only [letters', List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [unifyAtom, Ode.isNumberLetter, h]

theorem fill_word {w : Ode.Enc.Way} {arm : Bool} {inst : Inst} {callee t : String} (hw : ∀ c, w.callee = some c → c ∈ letters') (hi : ∀ x ∈ inst, x.1 ∈ letters') (h : t ∉ letters') :
    w.fillAtom arm inst callee t = t := by
  have look : inst.lookup t = none := by
    rw [List.lookup_eq_none_iff]; intro x hx; exact bne_iff_ne.mpr fun e => h (e ▸ hi x hx)
  have name : ¬(t.startsWith "." && Ode.Enc.isGeneral (String.ofList (t.toList.drop 1))) = true := by
    intro c
    rw [Bool.and_eq_true] at c
    obtain ⟨c1, c2⟩ := c
    have c1 : ∃ l, t.toList = '.' :: l := by
      rw [String.startsWith_string_iff] at c1
      obtain ⟨l, e⟩ := c1
      exact ⟨l, e.symm⟩
    obtain ⟨l, e⟩ := c1
    have te : t = String.ofList ('.' :: l) := by rw [← e, String.ofList_toList]
    rw [e] at c2
    simp only [Ode.Enc.isGeneral, List.drop_succ_cons, List.drop_zero, Bool.or_eq_true, beq_iff_eq] at c2
    apply h; rw [te]
    rcases c2 with ((c | c) | c) | c <;> (have c := congrArg String.toList c; rw [String.toList_ofList] at c; subst c; decide)
  have call : (w.callee == some t) = false := by
    cases hc : w.callee with
    | none => rfl
    | some c => simp; intro e; exact h (e ▸ hw c hc)
  unfold Ode.Enc.Way.fillAtom
  dsimp only
  rw [ite_eq_right name, call]
  simp [look]

mutual
  /-- No instance of the second pattern is one of the first: somewhere they have two words, or are of two forms. -/
  def clash1 : Sexp → Sexp → Bool
    | .atom a, .atom b => a != b && !letters'.contains a && !letters'.contains b
    | .list ps, .list qs => clash ps qs
    | _, _ => true
  def clash : List Sexp → List Sexp → Bool
    | p :: ps, q :: qs => clash1 p q || clash ps qs
    | [], [] => false
    | _, _ => true
end

section
variable {w : Ode.Enc.Way} {arm : Bool} {inst : Inst} {callee : String}

mutual
  theorem clash1_none (hw : ∀ c, w.callee = some c → c ∈ letters') (hi : ∀ x ∈ inst, x.1 ∈ letters') :
      ∀ {p q : Sexp}, clash1 p q = true → ∀ b, unify p (w.fill arm inst callee q) b = none
    | .atom a, .atom c, h, b => by
      simp only [clash1, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      simp only [Ode.Enc.Way.fill, unify]
      rw [fill_word hw hi h.2, unify_word h.1.2, ite_eq_right h.1.1]
    | .list ps, .list qs, h, b => by simp only [Ode.Enc.Way.fill, unify]; exact clash_none hw hi h b
    | .atom _, .list _, _, _ => by simp only [Ode.Enc.Way.fill, unify]
    | .list _, .atom _, _, _ => by simp only [Ode.Enc.Way.fill, unify]
  theorem clash_none (hw : ∀ c, w.callee = some c → c ∈ letters') (hi : ∀ x ∈ inst, x.1 ∈ letters') :
      ∀ {p q : List Sexp}, clash p q = true → ∀ b, unifyList p (w.fillAll arm inst callee q) b = none
    | p :: ps, q :: qs, h, b => by
      simp only [clash, Bool.or_eq_true] at h
      simp only [Ode.Enc.Way.fillAll, unifyList]
      rcases h with h | h
      · rw [clash1_none hw hi h b]; rfl
      · cases unify p (w.fill arm inst callee q) b with
        | none => rfl
        | some b' => exact clash_none hw hi h b'
    | [], [], h, _ => by simp [clash] at h
    | [], _ :: _, _, _ => by simp only [Ode.Enc.Way.fillAll, unifyList]
    | _ :: _, [], _, _ => by simp only [Ode.Enc.Way.fillAll, unifyList]
end
end

/-- The word that a row begins with. -/
def firstWord : List Sexp → String
  | .atom a :: _ => a
  | _ => ""

theorem words_first (arm : Bool) : ∀ r ∈ (table arm).rows.toList, firstWord r.pattern ∉ letters' := by
  have : ∀ arm, (table arm).rows.toList.all (fun r => !letters'.contains (firstWord r.pattern)) = true := by decide +kernel
  intro r hr; simpa using List.all_eq_true.mp (this arm) r hr

theorem first_none {p rest : List Sexp} {m : String} (hp : firstWord p ∉ letters') (h : firstWord p ≠ m) (b : Bind) : unifyList p (.atom m :: rest) b = none := by
  match p with
  | [] => rfl
  | .list _ :: _ => rfl
  | .atom a :: ps => simp only [unifyList, unify]; rw [unify_word (p := a) hp, ite_eq_right (c := a = m) h]; rfl

/-- The first row that the instruction is an instance of. -/
theorem findRow_at {rows : Array TRow} {ins : List Sexp} {k : Nat} {r : TRow} {b : Bind} (hr : rows.toList[k]? = some r)
    (before : ∀ q ∈ rows.toList.take k, unifyList q.pattern ins [] = none) (self : unifyList r.pattern ins [] = some b) : findRow rows ins = some (r, b) := by
  have cut : rows.toList = rows.toList.take k ++ r :: rows.toList.drop (k + 1) := by
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp hr
    rw [← e, List.getElem_cons_drop, List.take_append_drop]
  unfold findRow
  rw [cut, List.findSome?_append, List.findSome?_eq_none_iff.mpr fun q hq => by rw [before q hq]; rfl]
  simp [self]

/-! ## The names of registers, and numbers -/

/-- A general register that a row's letter may stand for. (18 is the platform's.) -/
def Gen (arm : Bool) (r : Nat) : Prop := if arm then r < 31 ∧ r ≠ 18 else r < 16

def gen (arm : Bool) (r : Nat) : String := if arm then s!"x{r}" else Ode.regNames.getD r ""

theorem gen_is {arm : Bool} {r : Nat} (h : Gen arm r) : regIndex (gen arm r) = some (num arm r) ∧ "." ++ gen arm r ≠ ".sp" ∧ (num arm r ≠ 4 → "." ++ gen arm r ≠ ".rsp") := by
  have a : ∀ r < 31, r ≠ 18 → regIndex (gen true r) = some (num true r) ∧ "." ++ gen true r ≠ ".sp" ∧ (num true r ≠ 4 → "." ++ gen true r ≠ ".rsp") := by decide +kernel
  have b : ∀ r < 16, regIndex (gen false r) = some (num false r) ∧ "." ++ gen false r ≠ ".sp" ∧ (num false r ≠ 4 → "." ++ gen false r ≠ ".rsp") := by decide +kernel
  cases arm
  · exact b r h
  · exact a r h.1 h.2

theorem gen_inj {arm : Bool} {r s : Nat} (hr : Gen arm r) (hs : Gen arm s) (h : gen arm r = gen arm s) : r = s :=
  num_inj (Option.some.inj ((gen_is hr).1.symm.trans (h ▸ (gen_is hs).1)))

/-- A letter becomes this word, if it is not another already. -/
def put (b : Bind) (l s : String) : Option Bind := match b.lookup l with
  | some old => if old = s then some b else none
  | none => some ((l, s) :: b)

/-- A row's letter for a register becomes the register's name. -/
theorem unify_gen {arm : Bool} {r : Nat} (h : Gen arm r) (b : Bind) : ∀ l ∈ ["D", "S", "P"], (l = "P" → num arm r ≠ 4) →
    unifyAtom ("." ++ l) ("." ++ gen arm r) b = put b l (gen arm r) := by
  obtain ⟨-, h1, h2⟩ := gen_is h
  have e : ("." ++ gen arm r).toList = '.' :: (gen arm r).toList := by rw [String.toList_append]; rfl
  intro l hl hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  unfold put
  rcases hl with rfl | rfl | rfl
  · simp [unifyAtom, e, h1]; rfl
  · simp [unifyAtom, e, h1]; rfl
  · simp [unifyAtom, e, h1, h2 (hp rfl)]; rfl

theorem unify_number {l : String} (h : l = "I" ∨ l = "N") (s : String) (b : Bind) : unifyAtom l s b = put b l s := by
  unfold put; rcases h with rfl | rfl <;> simp [unifyAtom, Ode.isNumberLetter] <;> rfl

theorem digits_snoc (base : Nat) (c : Char) : ∀ (l : List Char) (a : Nat), Ode.readDigits base (l ++ [c]) a = (Ode.readDigits base l a).bind fun m => Ode.readDigits base [c] m
  | [], a => by simp [Ode.readDigits]
  | x :: l, a => by
    simp only [List.cons_append, Ode.readDigits]
    cases Ode.hexDigit x with
    | none => rfl
    | some d => dsimp only; split; exact digits_snoc base c l _; rfl

theorem digit_read {base d : Nat} (hb : base ≤ 16) (h : d < base) (m : Nat) : Ode.readDigits base [Nat.digitChar d] m = some (m * base + d) := by
  have : ∀ d < 16, Ode.hexDigit (Nat.digitChar d) = some d := by decide +kernel
  simp [Ode.readDigits, this d (by omega), h]

/-- A number is read back from its digits. -/
theorem digits_read {base : Nat} (h1 : 1 < base) (h16 : base ≤ 16) (n : Nat) : Ode.readDigits base (Nat.toDigits base n) 0 = some n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite h1]
    split
    next h => rw [digit_read h16 h]; simp
    next h =>
      rw [digits_snoc, ih _ (Nat.div_lt_self (by omega) h1)]
      show Ode.readDigits base [_] _ = _
      rw [digit_read h16 (Nat.mod_lt _ (by omega)), Nat.mul_comm, Nat.div_add_mod]

theorem hex_read (n : Nat) : readInt (Ode.Enc.hex n) = some (n : Int) := by
  have e : (Ode.Enc.hex n).toList = '0' :: 'x' :: Nat.toDigits 16 n := by unfold Ode.Enc.hex; rw [String.toList_append, String.toList_ofList, String.toList_ofList]; rfl
  unfold readInt; rw [e]
  cases h : Nat.toDigits 16 n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons d ds => have := digits_read (by decide) (by decide) (base := 16) n; rw [h] at this; simp [this]

section
variable {w : Ode.Enc.Way} {arm : Bool} {inst : Inst} {callee : String}

/-! ### A row and its own instance -/

theorem word_own {t : String} (cn : w.callee = none) (hi : inst.all (fun x => letters'.contains x.1) = true) (h : letters'.contains t = false) (b : Bind) :
    unifyAtom t (w.fillAtom arm inst callee t) b = some b := by
  have h : t ∉ letters' := by simpa using h
  rw [fill_word (by simp [cn]) (fun x hx => by simpa using List.all_eq_true.mp hi x hx) h, unify_word h, ite_eq_left rfl]

theorem fill_D {r : Nat} (h : inst.lookup "D" = some r) : w.fillAtom arm inst callee ".D" = "." ++ gen arm r := by simp [Ode.Enc.Way.fillAtom, Ode.Enc.isGeneral, h]; rfl
theorem fill_S {r : Nat} (h : inst.lookup "S" = some r) : w.fillAtom arm inst callee ".S" = "." ++ gen arm r := by simp [Ode.Enc.Way.fillAtom, Ode.Enc.isGeneral, h]; rfl
theorem fill_P {r : Nat} (h : inst.lookup "P" = some r) : w.fillAtom arm inst callee ".P" = "." ++ gen arm r := by simp [Ode.Enc.Way.fillAtom, Ode.Enc.isGeneral, h]; rfl

theorem D_own {r : Nat} (h : inst.lookup "D" = some r) (g : Gen arm r) (b : Bind) : unifyAtom ".D" (w.fillAtom arm inst callee ".D") b = put b "D" (gen arm r) := by
  rw [fill_D h]; exact unify_gen g b "D" (by decide) (by simp)
theorem S_own {r : Nat} (h : inst.lookup "S" = some r) (g : Gen arm r) (b : Bind) : unifyAtom ".S" (w.fillAtom arm inst callee ".S") b = put b "S" (gen arm r) := by
  rw [fill_S h]; exact unify_gen g b "S" (by decide) (by simp)
theorem P_own {r : Nat} (h : inst.lookup "P" = some r) (g : Gen arm r) (n4 : num arm r ≠ 4) (b : Bind) : unifyAtom ".P" (w.fillAtom arm inst callee ".P") b = put b "P" (gen arm r) := by
  rw [fill_P h]; exact unify_gen g b "P" (by decide) fun _ => n4

theorem I_own {z : Nat} (cn : w.callee = none) (dn : w.decimal = []) (h : inst.lookup "I" = some z) (b : Bind) :
    unifyAtom "I" (w.fillAtom arm inst callee "I") b = put b "I" (Ode.Enc.hex z) := by
  rw [show w.fillAtom arm inst callee "I" = Ode.Enc.hex z by simp [Ode.Enc.Way.fillAtom, cn, dn, h, Ode.Enc.isVector]]; exact unify_number (.inl rfl) _ b

theorem N_own {z : Nat} (cn : w.callee = none) (dn : w.decimal = []) (h : inst.lookup "N" = some z) (b : Bind) :
    unifyAtom "N" (w.fillAtom arm inst callee "N") b = put b "N" (Ode.Enc.hex z) := by
  rw [show w.fillAtom arm inst callee "N" = Ode.Enc.hex z by simp [Ode.Enc.Way.fillAtom, cn, dn, h, Ode.Enc.isVector]]; exact unify_number (.inr rfl) _ b

/-- The instance's words matched with its row's: `own cn i [facts about its letters]`. -/
macro "own" cn:term:max i:term:max "[" ts:term,* "]" : tactic => do
  let ts ← ts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(tactic| (simp only [Ode.Enc.Way.fillAll, Ode.Enc.Way.fill, unifyList, unify, word_own (inst := $i) $cn rfl (t := "64") rfl, word_own (inst := $i) $cn rfl (t := ".reg") rfl,
      word_own (inst := $i) $cn rfl (t := ".imm") rfl, $ts,*]; simp [put, List.lookup]))

section
variable {m : String} {d s q z : Nat}

theorem own_64rr (cn : w.callee = none) (hm : letters'.contains m = false) (hd : Gen arm d) (hs : Gen arm s) :
    let p := [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".reg", .atom ".S"]]
    unifyList p (w.fillAll arm [("D", d), ("S", s)] callee p) [] = some [("S", gen arm s), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("S", s)] [word_own (inst := [("D", d), ("S", s)]) cn rfl hm, D_own (inst := [("D", d), ("S", s)]) rfl hd, S_own (inst := [("D", d), ("S", s)]) rfl hs]

theorem own_64ri (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) (hd : Gen arm d) :
    let p := [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".imm", .atom "I"]]
    unifyList p (w.fillAll arm [("D", d), ("I", z)] callee p) [] = some [("I", Ode.Enc.hex z), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("I", z)] [word_own (inst := [("D", d), ("I", z)]) cn rfl hm, D_own (inst := [("D", d), ("I", z)]) rfl hd, I_own (inst := [("D", d), ("I", z)]) cn dn rfl]

theorem own_rr (cn : w.callee = none) (hm : letters'.contains m = false) (hd : Gen arm d) (hs : Gen arm s) :
    let p := [.atom m, .atom ".D", .atom ".S"]
    unifyList p (w.fillAll arm [("D", d), ("S", s)] callee p) [] = some [("S", gen arm s), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("S", s)] [word_own (inst := [("D", d), ("S", s)]) cn rfl hm, D_own (inst := [("D", d), ("S", s)]) rfl hd, S_own (inst := [("D", d), ("S", s)]) rfl hs]

theorem own_rrr (cn : w.callee = none) (hm : letters'.contains m = false) (hd : Gen arm d) (hs : Gen arm s) (hq : Gen arm q) (n4 : num arm q ≠ 4) :
    let p := [.atom m, .atom ".D", .atom ".S", .atom ".P"]
    unifyList p (w.fillAll arm [("D", d), ("S", s), ("P", q)] callee p) [] = some [("P", gen arm q), ("S", gen arm s), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("S", s), ("P", q)] [word_own (inst := [("D", d), ("S", s), ("P", q)]) cn rfl hm, D_own (inst := [("D", d), ("S", s), ("P", q)]) rfl hd, S_own (inst := [("D", d), ("S", s), ("P", q)]) rfl hs, P_own (inst := [("D", d), ("S", s), ("P", q)]) rfl hq n4]

theorem own_rri (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) (hd : Gen arm d) (hs : Gen arm s) :
    let p := [.atom m, .atom ".D", .atom ".S", .atom "I"]
    unifyList p (w.fillAll arm [("D", d), ("S", s), ("I", z)] callee p) [] = some [("I", Ode.Enc.hex z), ("S", gen arm s), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("S", s), ("I", z)] [word_own (inst := [("D", d), ("S", s), ("I", z)]) cn rfl hm, D_own (inst := [("D", d), ("S", s), ("I", z)]) rfl hd, S_own (inst := [("D", d), ("S", s), ("I", z)]) rfl hs, I_own (inst := [("D", d), ("S", s), ("I", z)]) cn dn rfl]

theorem own_di (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) (hd : Gen arm d) :
    let p := [.atom m, .atom ".D", .atom "I"]
    unifyList p (w.fillAll arm [("D", d), ("I", z)] callee p) [] = some [("I", Ode.Enc.hex z), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("I", z)] [word_own (inst := [("D", d), ("I", z)]) cn rfl hm, D_own (inst := [("D", d), ("I", z)]) rfl hd, I_own (inst := [("D", d), ("I", z)]) cn dn rfl]

theorem own_si (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) (hs : Gen arm s) :
    let p := [.atom m, .atom ".S", .atom "I"]
    unifyList p (w.fillAll arm [("S", s), ("I", z)] callee p) [] = some [("I", Ode.Enc.hex z), ("S", gen arm s)] := by
  dsimp only; own cn [("S", s), ("I", z)] [word_own (inst := [("S", s), ("I", z)]) cn rfl hm, S_own (inst := [("S", s), ("I", z)]) rfl hs, I_own (inst := [("S", s), ("I", z)]) cn dn rfl]

theorem own_dn (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) (hd : Gen arm d) :
    let p := [.atom m, .atom ".D", .atom "N"]
    unifyList p (w.fillAll arm [("D", d), ("N", z)] callee p) [] = some [("N", Ode.Enc.hex z), ("D", gen arm d)] := by
  dsimp only; own cn [("D", d), ("N", z)] [word_own (inst := [("D", d), ("N", z)]) cn rfl hm, D_own (inst := [("D", d), ("N", z)]) rfl hd, N_own (inst := [("D", d), ("N", z)]) cn dn rfl]

theorem own_sn (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) (hs : Gen arm s) :
    let p := [.atom m, .atom ".S", .atom "N"]
    unifyList p (w.fillAll arm [("S", s), ("N", z)] callee p) [] = some [("N", Ode.Enc.hex z), ("S", gen arm s)] := by
  dsimp only; own cn [("S", s), ("N", z)] [word_own (inst := [("S", s), ("N", z)]) cn rfl hm, S_own (inst := [("S", s), ("N", z)]) rfl hs, N_own (inst := [("S", s), ("N", z)]) cn dn rfl]

theorem own_sp (cn : w.callee = none) (hm : letters'.contains m = false) (hs : Gen arm s) (hq : Gen arm q) (n4 : num arm q ≠ 4) :
    let p := [.atom m, .atom ".S", .atom ".P"]
    unifyList p (w.fillAll arm [("S", s), ("P", q)] callee p) [] = some [("P", gen arm q), ("S", gen arm s)] := by
  dsimp only; own cn [("S", s), ("P", q)] [word_own (inst := [("S", s), ("P", q)]) cn rfl hm, S_own (inst := [("S", s), ("P", q)]) rfl hs, P_own (inst := [("S", s), ("P", q)]) rfl hq n4]

theorem own_p (cn : w.callee = none) (hm : letters'.contains m = false) (hq : Gen arm q) (n4 : num arm q ≠ 4) :
    let p := [.atom m, .atom ".P"]
    unifyList p (w.fillAll arm [("P", q)] callee p) [] = some [("P", gen arm q)] := by
  dsimp only; own cn [("P", q)] [word_own (inst := [("P", q)]) cn rfl hm, P_own (inst := [("P", q)]) rfl hq n4]

theorem own_0 (cn : w.callee = none) (hm : letters'.contains m = false) :
    let p := [.atom m]
    unifyList p (w.fillAll arm [] callee p) [] = some [] := by
  dsimp only; own cn [] [word_own (inst := []) cn rfl hm]

/-- (`xor` of a register with itself has a row of its own, which no other is an instance of.) -/
theorem own_64same (cn : w.callee = none) (hm : letters'.contains m = false) (hd : Gen arm d) :
    let p := [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".reg", .atom ".D"]]
    unifyList p (w.fillAll arm [("D", d)] callee p) [] = some [("D", gen arm d)] := by
  dsimp only; own cn [("D", d)] [word_own (inst := [("D", d)]) cn rfl hm, D_own (inst := [("D", d)]) rfl hd]

theorem other_64same (cn : w.callee = none) (hm : letters'.contains m = false) (hd : Gen arm d) (hs : Gen arm s) (ne : d ≠ s) :
    unifyList [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".reg", .atom ".D"]]
      (w.fillAll arm [("D", d), ("S", s)] callee [.atom m, .atom "64", .list [.atom ".reg", .atom ".D"], .list [.atom ".reg", .atom ".S"]]) [] = none := by
  have other : ∀ b, unifyAtom ".D" (w.fillAtom arm [("D", d), ("S", s)] callee ".S") b = put b "D" (gen arm s) := fun b => by
    rw [fill_S rfl]; exact unify_gen hs b "D" (by decide) (by simp)
  own cn [("D", d), ("S", s)] [word_own (inst := [("D", d), ("S", s)]) cn rfl hm, D_own (inst := [("D", d), ("S", s)]) rfl hd, other]
  exact fun e => ne (gen_inj hd hs e)

theorem own_call (cn : w.callee = some "I") (hm : letters'.contains m = false) :
    let p := [.atom m, .atom "I"]
    unifyList p (w.fillAll arm [] callee p) [] = some [("I", callee)] := by
  have own : unifyAtom m (w.fillAtom arm [] callee m) [] = some [] := by
    have h : m ∉ letters' := by simpa using hm
    rw [fill_word (by simp [cn, letters']) (by simp) h, unify_word h, ite_eq_left rfl]
  have i : w.fillAtom arm [] callee "I" = callee := by simp [Ode.Enc.Way.fillAtom, cn]
  simp only [Ode.Enc.Way.fillAll, Ode.Enc.Way.fill, unifyList, unify, own, i, unify_number (.inl rfl)]
  simp [put, List.lookup]

theorem own_i (cn : w.callee = none) (dn : w.decimal = []) (hm : letters'.contains m = false) :
    let p := [.atom m, .atom "I"]
    unifyList p (w.fillAll arm [("I", z)] callee p) [] = some [("I", Ode.Enc.hex z)] := by
  dsimp only; own cn [("I", z)] [word_own (inst := [("I", z)]) cn rfl hm, I_own (inst := [("I", z)]) cn dn rfl]
end
end

/-! ## Bytes -/

/-- The bytes of a file, as numbers. -/
def nums (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

theorem nums_length (b : ByteArray) : (nums b).length = b.size := by unfold nums; rw [List.length_map]; rfl

/-- Byte i, and 0 after the last. -/
def B (b : ByteArray) (i : Nat) : Nat := fn_prog.byte_at (nums b) i

theorem B_is {b : ByteArray} {i : Nat} (h : i < b.size) : B b i = b[i].toNat := by
  have h' : i < b.data.toList.length := h
  unfold B fn_prog.byte_at
  rw [nums_length, ite_eq_left h]
  unfold nums
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h']
  rfl

theorem B_lt (b : ByteArray) (i : Nat) : B b i < 256 := by
  by_cases h : i < b.size
  · rw [B_is h]; exact UInt8.toNat_lt _
  · unfold B fn_prog.byte_at; rw [nums_length, ite_eq_right h]; omega

theorem toList_is (b : ByteArray) : b.toList = b.data.toList := by
  have go : ∀ k i r, b.size - i = k → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero => intro i r h; unfold ByteArray.toList.loop; rw [ite_eq_right (by omega), List.drop_eq_nil_of_le (by show b.size ≤ i; omega), List.append_nil]
    | succ k ih =>
      intro i r h
      have hi : i < b.data.toList.length := by show i < b.size; omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left (by omega), ih _ _ (by omega), List.reverse_cons, List.append_assoc, List.drop_eq_getElem_cons hi]
      have e : b.get! i = b.data.toList[i] := by
        show b.data[i]! = _
        rw [getElem!_pos b.data i hi, Array.getElem_toList]
      rw [e]; rfl
  exact go _ 0 [] rfl

theorem extract_is {b : ByteArray} {s n : Nat} (h : s + n ≤ b.size) : (b.extract s (s + n)).toList.map UInt8.toNat = (List.range n).map fun j => B b (s + j) := by
  have size : (b.extract s (s + n)).data.toList.length = n := by show (b.extract s (s + n)).size = n; rw [ByteArray.size_extract]; omega
  rw [toList_is]
  refine List.ext_getElem (by simp only [List.length_map, List.length_range]; exact size) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, B_is (by omega), ← ByteArray.getElem_extract (b := b) (start := s) (stop := s + n) (h := by show i < (b.extract s (s + n)).data.toList.length; omega)]
  rfl

/-! ## An instruction -/

/-- The operation v = op + 2^8 x + 2^16 y + 2^24 z stands for this instruction; of a jump, z is the byte that it goes to. -/
def Raw (arm : Bool) (callee : String) (i : Instr) (v : Nat) : Prop :=
  if v % 256 = 22 then Is arm id callee i.bind 22 (v / 16777216) 0 0 i.effect
  else if v % 256 = 20 then Is arm id callee i.bind 20 (v / 256 % 256) (v / 16777216) 0 i.effect
  else Is arm id callee i.bind (v % 256) (v / 256 % 256) (v / 65536 % 256) (v / 16777216) i.effect

/-- The n bytes at `pos` are an instruction by the table, and the operation v, which has room in 64 bits, stands for it. -/
def Stands (arm : Bool) (calls : Ode.Decode.Calls) (callee : String) (code : ByteArray) (pos n v : Nat) : Prop :=
  v < W64 ∧ ∃ i, Ode.SoundObject.Writes (table arm) arm calls code pos i n ∧ i.next = pos + n ∧ Raw arm callee i v

variable {arm : Bool} {calls : Ode.Decode.Calls} {callee : String} {code : ByteArray} {pos n v : Nat}

/-- What there is to show of an instruction: its row, the way it is written, and what its letters are. -/
theorem stands (x : Nat × TRow) (j : Nat) {w : Ode.Enc.Way} {inst : Inst} {b : Bind} {given : Option String}
    (hx : (table arm).rows.toList[x.1]? = some x.2) (hw : x.2.ways[j]? = some w) (hg : calls (pos + n - 4) = given) (hc : w.callee.isSome = given.isSome)
    (hn : 0 < n) (fits : pos + n ≤ code.size) (writes : w.write inst pos = some ((List.range n).map fun j => B code (pos + j)))
    (before : ∀ q ∈ (table arm).rows.toList.take x.1, unifyList q.pattern (w.fillAll arm inst (given.getD "") x.2.pattern) [] = none)
    (self : unifyList x.2.pattern (w.fillAll arm inst (given.getD "") x.2.pattern) [] = some b) (raw : Raw arm callee ⟨x.2.effect, b, pos + n, w.need⟩ v) (hv : v < W64) :
    Stands arm calls callee code pos n v := by
  refine ⟨hv, _, ⟨x.2, List.mem_of_getElem? hx, w, List.mem_of_getElem? hw, inst, ?_⟩, rfl, raw⟩
  have wr : Ode.Decode.written arm calls code pos x.2 w inst n = some (w, w.fillAll arm inst (given.getD "") x.2.pattern) := by
    unfold Ode.Decode.written
    dsimp only
    rw [hg, hc]
    simp [show ¬ n = 0 by omega, show ¬ code.size < pos + n by omega, writes, extract_is fits]
  unfold Ode.Decode.reading
  rw [wr]
  dsimp only
  rw [findRow_at hx before self]
  simp

/-- No row before it has the same instance, if this can be seen from the words of the rows. -/
theorem before {x : Nat × TRow} {m : String} {rest : List Sexp} {w : Ode.Enc.Way} {inst : Inst} {given : String} (pat : x.2.pattern = .atom m :: rest)
    (h : ((table arm).rows.toList.take x.1).all (fun q => firstWord q.pattern != m || clash q.pattern x.2.pattern) = true) (hm : letters'.contains m = false)
    (hw : ∀ c, w.callee = some c → c ∈ letters') (hi : inst.all (fun x => letters'.contains x.1) = true) :
    ∀ q ∈ (table arm).rows.toList.take x.1, unifyList q.pattern (w.fillAll arm inst given x.2.pattern) [] = none := by
  intro q hq
  have hi : ∀ x ∈ inst, x.1 ∈ letters' := fun x hx => by simpa using List.all_eq_true.mp hi x hx
  have h := List.all_eq_true.mp h q hq
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [pat]
    simp only [Ode.Enc.Way.fillAll, Ode.Enc.Way.fill]
    rw [fill_word hw hi (by simpa using hm)]
    exact first_none (words_first arm q (List.mem_of_mem_take hq)) (by simpa using h) _
  · exact clash_none hw hi h _

/-! ## What `fn_code` says of an instruction -/

/-- What there is to show of the number u = n + 16 v that `fn_code` gives for the bytes at `pos`: they are an instruction of n bytes, and v stands for it.
(A relocation names the last four bytes of a call. `hop` says 2^32 - 1 of a jump to a place before the code.) -/
def Fine (arm : Bool) (calls : Ode.Decode.Calls) (callee : String) (code : ByteArray) (pos u : Nat) : Prop :=
  (u / 16 % 256 = 23 → u % 16 = if arm then 4 else 5) ∧ (u % 16 ≠ 0 → pos + u % 16 ≤ code.size → calls (pos + u % 16 - 4) = (if u / 16 % 256 = 23 then some callee else none) →
    (u / 16 % 256 = 20 ∨ u / 16 % 256 = 22 → u / 16 / 16777216 ≠ 4294967295) → Stands arm calls callee code pos (u % 16) (u / 16))

theorem fine_zero : Fine arm calls callee code pos 0 := ⟨fun h => absurd h (by decide), fun h => absurd rfl h⟩

theorem fine_ins {n op x y z : Nat} (hn : n < 16) (hop : op < 256 ∧ (op = 23 → n = if arm then 4 else 5))
    (h : 0 < n → pos + n ≤ code.size → calls (pos + n - 4) = (if op = 23 then some callee else none) → (op = 20 ∨ op = 22 → x < 256 → y < 256 → z ≠ 4294967295) →
      Stands arm calls callee code pos n (op + x * 256 + y * 65536 + z * 16777216)) : Fine arm calls callee code pos (fn_code.ins n op x y z) := by
  obtain ⟨hop, hc⟩ := hop
  unfold fn_code.ins
  have a : (n + 16 * (op + x * 256 + y * 65536 + z * 16777216)) % 16 = n := by omega
  have b : (n + 16 * (op + x * 256 + y * 65536 + z * 16777216)) / 16 = op + x * 256 + y * 65536 + z * 16777216 := by omega
  have c : (op + x * 256 + y * 65536 + z * 16777216) % 256 = op := by omega
  unfold Fine
  rw [a, b, c]
  exact ⟨hc, fun h1 h2 h3 h4 => h (by omega) h2 h3 fun j hx hy e => h4 j (by omega)⟩

section
variable {i : Instr} {op x y z : Nat}

theorem raw (hop : op < 256) (hx : x < 256) (hy : y < 256) (h1 : op ≠ 20) (h2 : op ≠ 22) (h : Is arm id callee i.bind op x y z i.effect) :
    Raw arm callee i (op + x * 256 + y * 65536 + z * 16777216) := by
  unfold Raw
  rw [show (op + x * 256 + y * 65536 + z * 16777216) % 256 = op by omega, show (op + x * 256 + y * 65536 + z * 16777216) / 256 % 256 = x by omega,
    show (op + x * 256 + y * 65536 + z * 16777216) / 65536 % 256 = y by omega, show (op + x * 256 + y * 65536 + z * 16777216) / 16777216 = z by omega, ite_eq_right h2, ite_eq_right h1]
  exact h

theorem raw_jump (h : Is arm id callee i.bind 22 z 0 0 i.effect) : Raw arm callee i (22 + 0 * 256 + 0 * 65536 + z * 16777216) := by
  unfold Raw
  rw [ite_eq_left (by omega), show (22 + 0 * 256 + 0 * 65536 + z * 16777216) / 16777216 = z by omega]
  exact h

theorem raw_branch (hx : x < 256) (h : Is arm id callee i.bind 20 x z 0 i.effect) : Raw arm callee i (20 + x * 256 + 0 * 65536 + z * 16777216) := by
  unfold Raw
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (20 + x * 256 + 0 * 65536 + z * 16777216) / 256 % 256 = x by omega, show (20 + x * 256 + 0 * 65536 + z * 16777216) / 16777216 = z by omega]
  exact h
end

section
variable {b : Bind} {l : String}

theorem isReg {r : Nat} (hl : l = "D" ∨ l = "S" ∨ l = "P") (hr : Gen arm r) (h4 : num arm r ≠ 4) (h : b.lookup l = some (gen arm r)) : Reg arm b l r := by
  refine ⟨hl, ?_, h4, ?_⟩
  · cases arm
    · exact Nat.lt_of_lt_of_le hr (by decide)
    · exact Nat.lt_of_lt_of_le hr.1 (by decide)
  · unfold regOf
    rw [h]
    rcases hl with rfl | rfl | rfl <;> exact (gen_is hr).1

theorem isNum {z : Nat} (hl : l = "I" ∨ l = "N") (hz : z < W64) (h : b.lookup l = some (Ode.Enc.hex z)) : Num b l z :=
  ⟨hl, by rw [h]; exact hex_read z, hz⟩
end

end OdeVerify
