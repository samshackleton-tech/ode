import SoundWord
import SoundCode
/-!
# Why the verifier's yes is right, 2: what a state on symbols says of a state of the machine

`Holds` is the tie between what the verifier holds at a point of a path (`Sym`) and a state of the machine
there, the unknowns being the whole numbers `ρ`. `WF` says that the verifier's state speaks only of unknowns
in use, so that an unknown brought into use later can be given any value.
-/
namespace Ode
open Arithmetic

/-! ## Unknowns in use -/

def bounded (n : Nat) (r : Row) : Prop := r.coeff.length ≤ n

theorem dot_agree (cs : List Int) (ρ ρ' : Nat → Int) (h : ∀ k, k < cs.length → ρ k = ρ' k) : dot cs ρ = dot cs ρ' := by
  induction cs generalizing ρ ρ' with
  | nil => rfl
  | cons c cs ih =>
    simp only [dot]
    rw [h 0 (by simp), ih (fun n => ρ (n + 1)) (fun n => ρ' (n + 1)) (fun k hk => h (k + 1) (by simp; omega))]

theorem ev_agree {n : Nat} {r : Row} {ρ ρ' : Nat → Int} (hb : bounded n r) (h : ∀ k, k < n → ρ k = ρ' k) : ev ρ r = ev ρ' r := by
  unfold ev
  rw [dot_agree r.coeff ρ ρ' (fun k hk => h k (Nat.lt_of_lt_of_le hk hb))]

theorem stripGo_length (cs : List Int) : (Lin.stripGo cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [Lin.stripGo]
  | cons c cs ih =>
    unfold Lin.stripGo
    split
    next => split <;> simp
    next d ds h => rw [h] at ih; simp at ih ⊢; omega

theorem strip_length (cs : List Int) : (Lin.strip cs).length ≤ cs.length := by
  unfold Lin.strip
  split
  · exact stripGo_length cs
  · exact Nat.le_refl _

theorem sum_length (xs ys : List Int) (n : Nat) (hx : xs.length ≤ n) (hy : ys.length ≤ n) : (sum xs ys).length ≤ n := by
  induction xs generalizing ys n with
  | nil => simpa [sum] using hy
  | cons x xs ih =>
    cases ys with
    | nil => simpa [sum] using hx
    | cons y ys =>
      simp only [sum, List.length_cons] at hx hy ⊢
      have := ih ys (n - 1) (by omega) (by omega)
      omega

theorem scale_length (k : Int) (cs : List Int) : (scale k cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [scale, ih]

theorem diffCoeff_length (xs ys : List Int) (n : Nat) (hx : xs.length ≤ n) (hy : ys.length ≤ n) : (Lin.diffCoeff xs ys).length ≤ n := by
  induction xs generalizing ys n with
  | nil => simp only [Lin.diffCoeff, scale_length]; exact hy
  | cons x xs ih =>
    cases ys with
    | nil => simpa [Lin.diffCoeff] using hx
    | cons y ys =>
      simp only [Lin.diffCoeff, List.length_cons] at hx hy ⊢
      have := ih ys (n - 1) (by omega) (by omega)
      omega

theorem bounded_const (n : Nat) (k : Int) : bounded n (Lin.const k) := by simp [bounded, Lin.const]
theorem bounded_var {n x : Nat} (h : x < n) : bounded n (Lin.var x) := by simp [bounded, Lin.var]; omega
theorem bounded_add {n : Nat} {a b : Row} (ha : bounded n a) (hb : bounded n b) : bounded n (Lin.add a b) := by
  unfold Lin.add
  split
  · exact hb
  · split
    · exact ha
    · exact Nat.le_trans (strip_length _) (sum_length _ _ n ha hb)
theorem bounded_scale {n : Nat} {a : Row} (k : Int) (ha : bounded n a) : bounded n (Lin.scale k a) := by
  unfold Lin.scale
  split
  · exact bounded_const n 0
  · split
    · exact ha
    · split
      · simp [bounded]
      · exact Nat.le_trans (strip_length _) (by rw [scale_length]; exact ha)
theorem bounded_sub {n : Nat} {a b : Row} (ha : bounded n a) (hb : bounded n b) : bounded n (Lin.sub a b) := by
  unfold Lin.sub
  split
  · exact ha
  · exact Nat.le_trans (strip_length _) (diffCoeff_length _ _ n ha hb)
theorem bounded_mono {n m : Nat} {a : Row} (h : n ≤ m) (ha : bounded n a) : bounded m a := Nat.le_trans ha h

theorem bounded_tightenRow {n : Nat} {r : Row} (ha : bounded n r) : bounded n (tightenRow r) := by
  unfold tightenRow; dsimp only; split
  · simp [bounded, List.length_map]; exact ha
  · exact ha

theorem bounded_primNeqRow {n : Nat} {r : Row} (ha : bounded n r) : bounded n (primNeqRow r) := by
  unfold primNeqRow; dsimp only; split
  · simp [bounded, List.length_map]; exact ha
  · exact ha

theorem bounded_signed {n : Nat} {a : Row} (ha : bounded n a) : bounded n (signed a) := by
  unfold signed
  split
  next => split
          · exact bounded_const _ _
          · exact ha
  next => exact ha

def Flag.bounded (n : Nat) : Flag → Prop
  | .unknown => True
  | .equal a b => Ode.bounded n a ∧ Ode.bounded n b
  | .below a b => Ode.bounded n a ∧ Ode.bounded n b

mutual
def SVal.bounded (n : Nat) : SVal → Prop
  | .lin r => Ode.bounded n r
  | .slice _ off len => Ode.bounded n off ∧ Ode.bounded n len
  | .seq _ _ args _ => SVal.boundedArgs n args
  | .put base o v _ => base.bounded n ∧ Ode.bounded n o ∧ Ode.bounded n v
  | .mutCall _ _ args => SVal.boundedList n args
  | _ => True

def SVal.boundedArgs (n : Nat) : List (Option SVal) → Prop
  | [] => True
  | none :: rest => SVal.boundedArgs n rest
  | some v :: rest => v.bounded n ∧ SVal.boundedArgs n rest

def SVal.boundedList (n : Nat) : List SVal → Prop
  | [] => True
  | v :: rest => v.bounded n ∧ SVal.boundedList n rest
end

theorem SVal.boundedList_iff {n : Nat} : ∀ {args : List SVal},
    SVal.boundedList n args ↔ ∀ v ∈ args, v.bounded n
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => trivial)⟩
  | v :: rest => by
    simp only [SVal.boundedList, List.mem_cons, SVal.boundedList_iff]
    exact ⟨fun ⟨h1, h2⟩ w hw => by rcases hw with rfl | hw; exact h1; exact h2 w hw,
           fun h => ⟨h v (Or.inl rfl), fun w hw => h w (Or.inr hw)⟩⟩

theorem SVal.boundedArgs_iff {n : Nat} : ∀ {args : List (Option SVal)},
    SVal.boundedArgs n args ↔ ∀ v, some v ∈ args → v.bounded n
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => trivial)⟩
  | none :: rest => by
    simp only [SVal.boundedArgs, List.mem_cons, reduceCtorEq, false_or]
    exact SVal.boundedArgs_iff
  | some v :: rest => by
    simp only [SVal.boundedArgs, List.mem_cons, Option.some.injEq, SVal.boundedArgs_iff]
    exact ⟨fun ⟨h1, h2⟩ w hw => by rcases hw with rfl | hw; exact h1; exact h2 w hw,
           fun h => ⟨h v (Or.inl rfl), fun w hw => h w (Or.inr hw)⟩⟩

def SCall.bounded (n : Nat) (c : SCall) : Prop := ∀ v ∈ c.args, v.bounded n

def FrameRun.bounded (n : Nat) (fr : FrameRun) : Prop := ∀ v, some v ∈ fr.args → v.bounded n

def SFact.bounded (n : Nat) : SFact → Prop
  | .same a b => a.bounded n ∧ b.bounded n
  | .value c v => c.bounded n ∧ Ode.bounded n v
  | .neq r => Ode.bounded n r
  | .definedNat c _ => c.bounded n

def Key.wf (n t : Nat) : Key → Prop
  | .num r => bounded n r
  | .counter r => bounded n r
  | .words ids => ∀ i ∈ ids, i < t
  | .wbytes ids => ∀ i ∈ ids, i < t
  | .lane _ _ _ => True
  | .span _ off len => bounded n off ∧ bounded n len
  | .use h => h < n

theorem Tab.size_eq_length (t : Tab) : t.size = t.list.length := by
  simp [Tab.size, Tab.list]

/-- A serialized record layout matches `fvs` against the word values `ws`: each `.words` field has `n`
words, each `.bytes` field has `n` bytes (`n % 4 = 0`) equal to `wordBytes` of `n / 4` words, and each
`.u64` field is an integer `< bd` split into low/high 32-bit words `lo + 2^32 * hi`. -/
def RecFieldsHolds : List RecField → List Nat → List (String × Val) → Prop
  | [], [], [] => True
  | .words fn n :: fs, ws, (x, .list vs) :: rest =>
    x = fn ∧ n ≤ ws.length ∧ vs = (ws.take n).map Val.word ∧ RecFieldsHolds fs (ws.drop n) rest
  | .bytes fn n :: fs, ws, (x, .list vs) :: rest =>
    x = fn ∧ n % 4 = 0 ∧ n / 4 ≤ ws.length ∧ vs = (ws.take (n / 4)).flatMap (fun w =>
      [.int (w % 256 : Nat), .int (w / 256 % 256 : Nat), .int (w / 65536 % 256 : Nat), .int (w / 16777216 % 256 : Nat)]) ∧
    RecFieldsHolds fs (ws.drop (n / 4)) rest
  | .u64 fn bd :: fs, lo :: hi :: ws, (x, .int v) :: rest =>
    x = fn ∧ 0 ≤ v ∧ v < (bd : Int) ∧ bd ≤ M64 ∧ v = (lo : Int) + W32i * (hi : Int) ∧
    lo < W32 ∧ hi < W32 ∧ RecFieldsHolds fs ws rest
  | _, _, _ => False

/-- What is known of a number that is no row speaks only of unknowns in use (`n` of them) and of terms of
the table (`t` of them). -/
def Known.wf (n t : Nat) : Known → Prop
  | .load v _ _ => v < n
  | .or v x y => v < n ∧ bounded n x ∧ bounded n y
  | .and v x y => v < n ∧ bounded n x ∧ bounded n y
  | .xor v x y => v < n ∧ bounded n x ∧ bounded n y
  | .mul64 v x y => v < n ∧ bounded n x ∧ bounded n y
  | .held _ keys ids => (∀ k ∈ keys, k.wf n t) ∧ ∀ i ∈ ids, i < t
  | .heldB _ keys ids => (∀ k ∈ keys, k.wf n t) ∧ ∀ i ∈ ids, i < t
  | .div x _ q => bounded n x ∧ q + 1 < n
  | .block _ _ off vs => bounded n off ∧ ∀ v ∈ vs, v < n
  | .use _ keys h => (∀ k ∈ keys, k.wf n t) ∧ h < n
  | .record u _ ids => u < n ∧ ∀ i ∈ ids, i < t
  | .word32 _ hi => hi ≤ n
  | .termVal v id => v < n ∧ id < t

/-- The table of words is in order: a term stands after the terms it is made of; the rows of its terms
speak of unknowns in use; each known vector register has four or sixteen lanes in the table. -/
structure WordsWF (s : Sym) : Prop where
  table : WFT s.terms
  atoms : ∀ (j : Nat) (r : Row), s.terms[j]? = some (Node.atom r) → bounded s.nvars r
  vec : ∀ x ids, s.vec.lookup x = some ids → (ids.length = 4 ∨ ids.length = 16) ∧ ∀ i ∈ ids, i < s.terms.length
  rotrs : ∀ (j a n : Nat), s.terms[j]? = some (Node.rotr a n) → n ≤ 32
  wrote : ∀ w j i, (w, j, i) ∈ s.wroteW → i < s.terms.length
  spill : ∀ off ids, (off, ids) ∈ s.spill → bounded s.nvars off ∧ ids.length = 16 ∧ ∀ i ∈ ids, i < s.terms.length

/-- A machine has sixteen general registers at least. -/
theorem Ctx.nreg_ge (ctx : Ctx) : 16 ≤ ctx.nreg := by
  unfold Ctx.nreg Contract.regs
  split <;> decide

/-- A register of the first sixteen is a register of the function's machine. -/
theorem Ctx.lt_nreg (ctx : Ctx) {r : Nat} (h : r < 16) : r < ctx.nreg := Nat.lt_of_lt_of_le h ctx.nreg_ge

theorem Ctx.rsp_lt (ctx : Ctx) : RSP < ctx.nreg := ctx.lt_nreg (by decide)

/-- The verifier's state speaks only of unknowns in use. (`ctx` is here for the count of the machine's
registers alone.) -/
structure WF (ctx : Ctx) (s : Sym) : Prop where
  base : ctx.nreg + 1 ≤ s.nvars           -- (the registers at entry, and where the file's data lies)
  reg : ∀ r, r < ctx.nreg → bounded s.nvars (s.reg r)
  zf : s.zf.bounded s.nvars
  cf : s.cf.bounded s.nvars
  frame : ∀ o v, (o, v) ∈ s.frame → bounded s.nvars v
  frameW : ∀ o i, (o, i) ∈ s.frameW → i < s.terms.length
  frameB : ∀ o v, (o, v) ∈ s.frameB → bounded s.nvars v
  frameRuns : ∀ fr ∈ s.frameRuns, fr.bounded s.nvars
  facts : ∀ f ∈ s.facts, bounded s.nvars f
  bytes : ∀ v r o, (v, r, o) ∈ s.bytes → v < s.nvars ∧ bounded s.nvars o
  spec : ∀ f ∈ s.spec, f.bounded s.nvars
  wrote : ∀ w o x, (w, o, x) ∈ s.wrote → bounded s.nvars o ∧ bounded s.nvars x
  words : WordsWF s
  known : ∀ k ∈ s.known, k.wf s.nvars s.terms.length
  range : ∀ rg, s.range = some rg → bounded s.nvars rg.lo ∧ ∀ v ∈ rg.args, v.bounded s.nvars
  muts : ∀ w mv bc, (w, (mv, bc)) ∈ s.muts → mv.bounded s.nvars
  mutBytes : ∀ v mv o, (v, mv, o) ∈ s.mutBytes → v < s.nvars ∧ mv.bounded s.nvars ∧ bounded s.nvars o
  noMutWrote : ∀ w o x, (w, o, x) ∈ s.wrote → mutRun ctx w = false
  noMutWroteW : ∀ w j i, (w, j, i) ∈ s.wroteW → mutRun ctx w = false
  noMutRange : ∀ rg, s.range = some rg → mutRun ctx rg.w = false

/-- The unknowns of the registers at entry are in use. -/
theorem WF.regs {ctx : Ctx} {s : Sym} (wf : WF ctx s) : ctx.nreg ≤ s.nvars := Nat.le_of_succ_le wf.base

/-! ## A contract with no table of addresses -/

theorem tableAt_none {c : Contract} (h : c.lanes = []) (j : Nat) : c.tableAt j = none := by
  unfold Contract.tableAt
  rw [h]
  cases c.fixeds[j]? with
  | none => rfl
  | some x => rfl

theorem tables_nil {c : Contract} (h : c.lanes = []) : c.tables = [] := by
  unfold Contract.tables
  exact List.filterMap_eq_nil_iff.mpr fun j _ => tableAt_none h j

theorem inLane_false {c : Contract} (h : c.lanes = []) (s : State) (a : Nat) : c.inLane s a = false := by
  simp [Contract.inLane, tables_nil h]

/-- An address is in the read-only data of a file: the file's number, and where in its data the address is. -/
theorem inPieces_iff {pieces : List Piece} {s : State} {a : Nat} :
    inPieces pieces s a = true ↔ ∃ k pc, pieces[k]? = some pc ∧ s.data k ≤ a ∧ a < s.data k + pc.bytes.length := by
  unfold inPieces
  rw [List.any_eq_true]
  constructor
  · intro h
    obtain ⟨⟨pc, k⟩, m, h⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k, pc, List.mem_zipIdx_iff_getElem?.mp m, h.1, h.2⟩
  · intro h
    obtain ⟨k, pc, e, h1, h2⟩ := h
    exact ⟨(pc, k), List.mem_zipIdx_iff_getElem?.mpr e, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩⟩

/-- Where the files' data lies is all that `inPieces` reads of a state. -/
theorem inPieces_data {pieces : List Piece} {s s' : State} (h : s'.data = s.data) (a : Nat) : inPieces pieces s' a = inPieces pieces s a := by
  unfold inPieces
  rw [h]

theorem inPieces_nil (s : State) (a : Nat) : inPieces [] s a = false := rfl

/-- What a function may read: what its contract lets it read whatever the program's read-only data is, and
that data. -/
theorem perm_read_split {c : Contract} {pieces : List Piece} {s : State} {a : Nat} :
    (c.perm pieces s).read a = ((c.perm [] s).read a || inPieces pieces s a) := by
  simp only [Contract.perm, inPieces_nil, Bool.or_false]

theorem perm_read_pieces {c : Contract} {pieces : List Piece} {s : State} {a : Nat} (h : inPieces pieces s a = true) :
    (c.perm pieces s).read a = true := by
  simp only [Contract.perm, h, Bool.or_true]

theorem lanesEnv_nil {c : Contract} (h : c.lanes = []) (s : State) : c.lanesEnv s = [] := by
  simp [Contract.lanesEnv, tables_nil h]

theorem envW_plain {c : Contract} (h : c.lanes = []) (s : State) : c.envW s = envWIn c s c.args c.argRegs := by
  simp [Contract.envW, lanesEnv_nil h]

/-- A table of the contract is one of its tables. -/
theorem tableAt_mem {c : Contract} {j : Nat} {t : String × Nat × Nat × Nat} (h : c.tableAt j = some t) : t ∈ c.tables := by
  unfold Contract.tables
  refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr ?_, h⟩
  unfold Contract.tableAt at h
  cases hj : c.fixeds[j]? with
  | none => rw [hj] at h; cases h
  | some x => exact (List.getElem?_eq_some_iff.mp hj).1

/-- A table is the fixed run of its number: its register, and an eighth of its bytes as its count. -/
theorem tableAt_fixed {c : Contract} {j : Nat} {x : String} {r count l : Nat} (h : c.tableAt j = some (x, r, count, l)) :
    ∃ n, c.fixeds[j]? = some (x, r, n) ∧ count = n / 8 := by
  unfold Contract.tableAt at h
  cases hj : c.fixeds[j]? with
  | none => rw [hj] at h; cases h
  | some t =>
    obtain ⟨x', r', n⟩ := t
    rw [hj] at h
    simp only at h
    cases hl : c.lanes.lookup x' with
    | none => rw [hl] at h; cases h
    | some y =>
      rw [hl] at h
      simp only at h
      cases hr : c.regOf y with
      | none => rw [hr] at h; cases h
      | some l' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨n, rfl, rfl⟩

/-! ## What the verifier's state says -/

/-- Word `k` of the run of words of number `j` (the runs of a fixed count given to read, then those given to
read and to write, then the runs of bytes with a length), as memory held it at entry. -/
def inpOf (ctx : Ctx) (s0 : State) (j k : Nat) : Nat :=
  match ctx.contract.wordRuns[j]? with
  | some (_, r, _) => load s0.mem (s0.reg r + 4 * k) 4
  | none => 0

/-- A run of a fixed count, or one given to read and write, has among the runs of words the number it has
among those two. -/
theorem wordRuns_of {c : Contract} {j : Nat} {x : String × Nat × Nat} (h : (c.fixeds ++ c.inouts)[j]? = some x) :
    c.wordRuns[j]? = some x := by
  unfold Contract.wordRuns
  have hj := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; simp only [List.length_append] at hj; omega)]
  rw [List.getElem?_append_left hj]
  exact h

theorem wordRuns_of_region {c : Contract} {k r : Nat} {l : RegionLen} (h : c.regions[k]? = some (r, l)) :
    c.wordRuns[c.fixeds.length + c.inouts.length + k]? = some ("", r, 0) := by
  unfold Contract.wordRuns
  have hk := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_map]; omega)]
  rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
  simp only [List.length_append, Nat.add_sub_cancel_left, List.getElem?_map, h, Option.map_some]

theorem wordRuns_of_valArray {c : Contract} {k : Nat} {x : String} {r l ch el : Nat}
    (h : c.valArrays[k]? = some (x, r, l, ch, el)) :
    c.wordRuns[c.fixeds.length + c.inouts.length + c.regions.length + k]? = some (x, r, 0) := by
  unfold Contract.wordRuns
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_map]; omega)]
  simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, h, Option.map_some]

/-- Known words agree with the machine's vector registers and memory. -/
structure WordFacts (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (terms : List Node)
    (vectors : List (Nat × List Nat)) (untouched : List Nat) (written : List (Nat × Nat × Nat))
    (saved : List (Row × List Nat)) (reg : Nat → Nat → Nat) (mem : Nat → Byte) : Prop where
  vec : ∀ x ids, vectors.lookup x = some ids → ∀ k, k < ids.length → reg x k = den (inpOf ctx s0) ρ terms (ids.getD k 0)
  intact : ∀ w ∈ untouched, ∀ x r n, ctx.contract.outs[w]? = some (x, r, n) → ∀ k, k < n → mem (s0.reg r + k) = s0.mem (s0.reg r + k)
  wrote : ∀ w j i, (w, j, i) ∈ written → ∀ x r n, ctx.contract.outs[w]? = some (x, r, n) →
    4 * j + 4 ≤ n ∧ ∀ b, b < 4 → mem (s0.reg r + 4 * j + b) = den (inpOf ctx s0) ρ terms i / 256 ^ b % 256
  spill : ∀ off ids, (off, ids) ∈ saved → 0 ≤ (s0.reg RSP : Int) + ev ρ off ∧ ∀ k, k < ids.length →
    load mem (((s0.reg RSP : Int) + ev ρ off).toNat + 4 * k) 4 = den (inpOf ctx s0) ρ terms (ids.getD k 0)

abbrev VecOk (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) : Prop :=
  WordFacts ctx s0 ρ s.terms s.vec s.intact s.wroteW s.spill st.vec st.mem

/-- The four bytes of each word, the lowest first (as `ofWords` of the account gives them). -/
def wordBytes : List Nat → List Val
  | [] => []
  | w :: rest => .int (w % 256 : Nat) :: .int (w / 256 % 256 : Nat) :: .int (w / 65536 % 256 : Nat) :: .int (w / 16777216 % 256 : Nat) :: wordBytes rest

/-- What a thing a definition is used with stands for: a value of the account. -/
noncomputable def Key.val (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : Key → Val
  | .num r => .int (ev ρ r)
  | .counter r => .counter ((ev ρ r).toNat % 2 ^ 64)
  | .words ids => .list (ids.map fun i => Val.word (den (inpOf ctx s0) ρ T i))
  | .wbytes ids => .list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ T i))
  | .lane j c l =>
    match ctx.contract.tableAt j with
    | some (_, r, _, _) => laneBlocks s0.mem (lanePtr s0 r (c / 8)) (s0.reg l)
    | none => .list []
  | .span r off len => .list ((List.range (ev ρ len).toNat).map fun k => Val.int (s0.mem (s0.reg r + (ev ρ off).toNat + k)))
  | .use h => Val.decode (ρ h).toNat      -- (the unknown of the use's number stands for what the use gives: SoundCode.lean)

/-- What is known of a number that is no row is so. -/
def Known.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : Known → Prop
  | .load v j c => ∃ x r n, ctx.contract.fixeds[j]? = some (x, r, n) ∧ c + 8 ≤ n ∧ ρ v = (Ode.load s0.mem (s0.reg r + c) 8 : Nat)
  | .or v x y => 0 ≤ ev ρ x ∧ 0 ≤ ev ρ y ∧ ρ v = (((ev ρ x).toNat ||| (ev ρ y).toNat : Nat) : Int)
  | .and v x y => 0 ≤ ev ρ x ∧ 0 ≤ ev ρ y ∧ ρ v = (((ev ρ x).toNat &&& (ev ρ y).toNat : Nat) : Int)
  | .xor v x y => 0 ≤ ev ρ x ∧ 0 ≤ ev ρ y ∧ ρ v = (((ev ρ x).toNat ^^^ (ev ρ y).toNat : Nat) : Int)
  | .mul64 v x y => 0 ≤ ev ρ x ∧ 0 ≤ ev ρ y ∧ ρ v = ((((ev ρ x).toNat * (ev ρ y).toNat) % M64 : Nat) : Int)
  | .held f keys ids => ctx.contract.preVals ctx.defs s0 → ∃ d, findDef ctx.defs f = some d ∧ d.params.length = keys.length ∧
      Value ctx.defs (d.params.zip (keys.map (Key.val ctx s0 ρ T))) d.body (.list (ids.map fun i => Val.word (den (inpOf ctx s0) ρ T i)))
  | .heldB f keys ids => ctx.contract.preVals ctx.defs s0 → ∃ d, findDef ctx.defs f = some d ∧ d.params.length = keys.length ∧
      Value ctx.defs (d.params.zip (keys.map (Key.val ctx s0 ρ T))) d.body (.list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ T i)))
  | .div x m q => 0 < m → ρ q = ev ρ x / m ∧ ρ (q + 1) = ev ρ x % m
  | .block j c off vs => ∃ x r count l, ctx.contract.tableAt j = some (x, r, count, l) ∧ c % 8 = 0 ∧ c / 8 < count ∧
      0 ≤ ev ρ off ∧ ev ρ off + 64 ≤ 64 * (s0.reg l : Int) ∧ vs.length = 16 ∧
      ∀ w, w < 16 → ρ (vs.getD w 0) = (Ode.load s0.mem (lanePtr s0 r (c / 8) + (ev ρ off).toNat + 4 * w) 4 : Nat)
  | .use f keys h => ctx.contract.preVals ctx.defs s0 → ∃ d, findDef ctx.defs f = some d ∧ d.params.length = keys.length ∧
      Value ctx.defs (d.params.zip (keys.map (Key.val ctx s0 ρ T))) d.body (Val.decode (ρ h).toNat)
  | .record u fields ids => ctx.contract.preVals ctx.defs s0 → ∃ fvs, Val.decode (ρ u).toNat = .record fvs ∧
      RecFieldsHolds fields (ids.map fun i => den (inpOf ctx s0) ρ T i) fvs
  | .word32 lo hi => ∀ v, lo ≤ v → v < hi → 0 ≤ ρ v ∧ ρ v < W32i
  | .termVal v id => ρ v = (den (inpOf ctx s0) ρ T id : Int)

/-- The bytes of a run given, as memory held them at entry. -/
def runBytes (s0 : State) (base : Nat) (len : RegionLen) : List Nat :=
  (List.range (len.val s0)).map fun k => s0.mem (s0.reg base + k)

theorem RegionLen.ev_row {ctx : Ctx} {s0 : State} {ρ : Nat → Int}
    (he : ∀ r, r < ctx.nreg → ρ r = s0.reg r) (l : RegionLen)
    (hr : ∀ r, l = .reg r → r < ctx.nreg) : ev ρ l.row = (l.val s0 : Int) := by
  cases l with
  | reg r => simp only [RegionLen.row, RegionLen.val, ev_var, he r (hr r rfl)]
  | const n => simp only [RegionLen.row, RegionLen.val, ev_const]

def RegionLen.symRow (s : Sym) : RegionLen → Row
  | .reg lr => s.reg lr
  | .const cnt => Lin.const cnt

/-- A contiguous sub-slice of bytes from memory starting at `base + off`, of length `len`. -/
def sliceBytes (mem : Nat → Byte) (base off len : Nat) : List Nat :=
  (List.range len).map fun k => mem (base + off + k)

/-- Byte value at index `k` of a pure specification-defined sequence `f(args[none := k])`. -/
noncomputable def seqByteVal (defs : List Def) (f : String) (args : List (Option Val)) (k : Nat) : Nat :=
  open Classical in
  match findDef defs f with
  | some d =>
    if h : ∃ b : Nat, Value defs (d.params.zip (args.map (·.getD (.int k)))) d.body (.int b)
    then h.choose
    else 0
  | none => 0

/-- Byte list value of a pure specification call `f(args)` returning a list of bytes. -/
noncomputable def mutCallBytes (defs : List Def) (f : String) (args : List Val) : List Nat :=
  open Classical in
  match findDef defs f with
  | some d =>
    if h : ∃ bs : List Nat, Value defs (d.params.zip args) d.body (.bytes bs)
    then h.choose
    else []
  | none => []

mutual
/-- A value of the specification on symbols, as a value. -/
noncomputable def semv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SVal → Val
  | .lin r => .int (ev ρ r)
  | .region k =>
    match ctx.contract.regions[k]? with
    | some (base, len) => .bytes (runBytes s0 base len)
    | none => .bytes []
  | .slice k off len =>
    match ctx.contract.regions[k]? with
    | some (base, _) => .bytes (sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat)
    | none => .bytes []
  | .bool b => .bool b
  | .seq len f args eb =>
    .bytes ((List.range (len * eb)).map fun k => (seqByteVal ctx.defs f (semvArgs ctx s0 ρ args) (k / eb) / (256 ^ (k % eb))) % 256)
  | .inRun w =>
    match ctx.contract.outs[w]? with
    | some (_, base, n) => .bytes ((List.range n).map fun k => (s0.mem (s0.reg base + k)).val)
    | none => .bytes []
  | .put base o v _ =>
    match semv ctx s0 ρ base with
    | .list l => .list (l.set (ev ρ o).toNat (.int (ev ρ v)))
    | _ => .bytes []
  | .mutCall _ f args =>
    .bytes (mutCallBytes ctx.defs f (semvList ctx s0 ρ args))

noncomputable def semvArgs (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : List (Option SVal) → List (Option Val)
  | [] => []
  | none :: rest => none :: semvArgs ctx s0 ρ rest
  | some v :: rest => some (semv ctx s0 ρ v) :: semvArgs ctx s0 ρ rest

noncomputable def semvList (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : List SVal → List Val
  | [] => []
  | v :: rest => semv ctx s0 ρ v :: semvList ctx s0 ρ rest
end

theorem semvList_eq (ctx : Ctx) (s0 : State) (ρ : Nat → Int) :
    ∀ args, semvList ctx s0 ρ args = args.map (semv ctx s0 ρ)
  | [] => rfl
  | v :: rest => by simp only [semvList, List.map, semvList_eq]

theorem semvArgs_eq (ctx : Ctx) (s0 : State) (ρ : Nat → Int) :
    ∀ args, semvArgs ctx s0 ρ args = args.map (Option.map (semv ctx s0 ρ))
  | [] => rfl
  | none :: rest => by simp only [semvArgs, List.map, Option.map, semvArgs_eq]
  | some v :: rest => by simp only [semvArgs, List.map, Option.map, semvArgs_eq]

/-- The use of a definition has the value `x`. -/
def CallValue (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (c : SCall) (x : Val) : Prop :=
  match findDef ctx.defs c.f with
  | some d => Value ctx.defs (d.params.zip (c.args.map (semv ctx s0 ρ))) d.body x
  | none => False

mutual
/-- Every `.seq` inside an `SVal` has width `eb ∈ {1,2,4,8}` and an `eb`-byte little-endian value (`< 2^(8*eb)`) at every in-bounds element index. -/
def SVal.valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SVal → Prop
  | .seq len f args eb =>
    (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧
    SVal.validArgs ctx s0 ρ args ∧
    ∀ k : Nat, k < len → ∃ b : Nat, b < 2 ^ (8 * eb) ∧
      match findDef ctx.defs f with
      | some d => Value ctx.defs (d.params.zip (args.map (fun a => match a with | some v => semv ctx s0 ρ v | none => .int k))) d.body (.int b)
      | none => False
  | .inRun w => (ctx.contract.outs[w]?).isSome
  | .put base o v _ =>
    base.valid ctx s0 ρ ∧
    match mutValLen ctx base with
    | some n => 0 ≤ ev ρ o ∧ ev ρ o < n ∧ 0 ≤ ev ρ v ∧ ev ρ v < 256
    | none => False
  | .mutCall len f args =>
    SVal.validList ctx s0 ρ args ∧
    match findDef ctx.defs f with
    | some d =>
      d.params.length = args.length ∧
      ∃ bs : List Nat, bs.length = len ∧ (∀ b ∈ bs, b < 256) ∧
        Value ctx.defs (d.params.zip (semvList ctx s0 ρ args)) d.body (.bytes bs)
    | none => False
  | _ => True

def SVal.validArgs (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : List (Option SVal) → Prop
  | [] => True
  | none :: rest => SVal.validArgs ctx s0 ρ rest
  | some v :: rest => v.valid ctx s0 ρ ∧ SVal.validArgs ctx s0 ρ rest

def SVal.validList (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : List SVal → Prop
  | [] => True
  | v :: rest => v.valid ctx s0 ρ ∧ SVal.validList ctx s0 ρ rest
end

theorem SVal.validList_iff {ctx : Ctx} {s0 : State} {ρ : Nat → Int} : ∀ {args : List SVal},
    SVal.validList ctx s0 ρ args ↔ ∀ v ∈ args, v.valid ctx s0 ρ
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => trivial)⟩
  | v :: rest => by
    simp only [SVal.validList, List.mem_cons, SVal.validList_iff]
    exact ⟨fun ⟨h1, h2⟩ w hw => by rcases hw with rfl | hw; exact h1; exact h2 w hw,
           fun h => ⟨h v (Or.inl rfl), fun w hw => h w (Or.inr hw)⟩⟩

theorem SVal.validArgs_iff {ctx : Ctx} {s0 : State} {ρ : Nat → Int} : ∀ {args : List (Option SVal)},
    SVal.validArgs ctx s0 ρ args ↔ ∀ v, some v ∈ args → v.valid ctx s0 ρ
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ => trivial)⟩
  | none :: rest => by
    simp only [SVal.validArgs, List.mem_cons, reduceCtorEq, false_or]
    exact SVal.validArgs_iff
  | some v :: rest => by
    simp only [SVal.validArgs, List.mem_cons, Option.some.injEq, SVal.validArgs_iff]
    exact ⟨fun ⟨h1, h2⟩ w hw => by rcases hw with rfl | hw; exact h1; exact h2 w hw,
           fun h => ⟨h v (Or.inl rfl), fun w hw => h w (Or.inr hw)⟩⟩

def SCall.valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (c : SCall) : Prop :=
  ∀ v ∈ c.args, v.valid ctx s0 ρ

def SFact.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SFact → Prop
  | .same a b => a.valid ctx s0 ρ ∧ b.valid ctx s0 ρ ∧ ∀ x, CallValue ctx s0 ρ a x ↔ CallValue ctx s0 ρ b x
  | .value c v => c.valid ctx s0 ρ ∧ CallValue ctx s0 ρ c (.int (ev ρ v))
  | .neq r => ev ρ r ≠ 0
  | .definedNat c hi =>
    c.valid ctx s0 ρ ∧ ∃ n : Nat, (∀ b, hi = some b → n < b) ∧ CallValue ctx s0 ρ c (.int (n : Int))

/-- `bytesLE w n` has length `w` and byte `b < w` is `(n / 256^b) % 256`. -/
theorem bytesLE_len : ∀ (w n : Nat), (bytesLE w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp [bytesLE, bytesLE_len w]

theorem bytesLE_getElem : ∀ (w n b : Nat) (h : b < (bytesLE w n).length),
    (bytesLE w n)[b] = .int ((n / 256 ^ b) % 256 : Nat)
  | 0, _, _, h => by simp [bytesLE] at h
  | w + 1, n, 0, _ => by simp [bytesLE]
  | w + 1, n, b + 1, h => by
    simp only [bytesLE, List.getElem_cons_succ]
    rw [bytesLE_getElem w (n / 256) b (by simpa [bytesLE] using h)]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- Little-endian reconstruction: if `v < 256^w` and each byte `b < w` at `a + b` equals `(v / 256^b) % 256`,
then `load mem a w = v`. -/
theorem load_of_bytesLE : ∀ (w a v : Nat) (mem : Nat → Byte),
    v < 256 ^ w → (∀ b, b < w → (mem (a + b)).val = (v / 256 ^ b) % 256) →
    load mem a w = v
  | 0, _, v, _, hlt, _ => by simp [load]; omega
  | w + 1, a, v, mem, hlt, hb => by
    have h0 := hb 0 (Nat.zero_lt_succ w)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    have hrest : load mem (a + 1) w = v / 256 := by
      apply load_of_bytesLE w (a + 1) (v / 256) mem
      · rw [Nat.pow_succ'] at hlt; omega
      · intro b hbw
        have := hb (b + 1) (Nat.succ_lt_succ hbw)
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simp only [load, h0, hrest]
    omega

/-- Byte extraction from `load mem a w`: byte `b < w` of `load mem a w` equals `(mem (a + b)).val`. -/
theorem load_byteAt_gen : ∀ (w a b : Nat) (mem : Nat → Byte),
    b < w → (load mem a w / 256 ^ b) % 256 = (mem (a + b)).val
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | w + 1, a, 0, mem, _ => by
    have hlt : (mem a).val < 256 := (mem a).isLt
    simp only [load, Nat.add_zero, Nat.pow_zero, Nat.div_one]
    omega
  | w + 1, a, b + 1, mem, h => by
    have hlt : (mem a).val < 256 := (mem a).isLt
    have hdiv : load mem a (w + 1) / 256 = load mem (a + 1) w := by
      simp only [load]; omega
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
    have ih := load_byteAt_gen w (a + 1) b mem (Nat.lt_of_succ_lt_succ h)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- `load mem a w < 256^w`. -/
theorem load_lt_pow256 (mem : Nat → Byte) : ∀ (w a : Nat), load mem a w < 256 ^ w
  | 0, _ => by simp [load]
  | w + 1, a => by
    have h0 := (mem a).isLt
    have hr := load_lt_pow256 mem w (a + 1)
    simp only [load, Nat.pow_succ']
    omega

/-- Reverse direction: constructing `ofIntsLE w` from `load mem (base + k * w) w` over `0 ≤ k < count`
reproduces the raw memory bytes `[mem(base), ..., mem(base + count * w - 1)]`. -/
theorem ofIntsLE_load_range (mem : Nat → Byte) (w : Nat) :
    ∀ (count base : Nat),
      ofIntsLE w ((List.range count).map fun k => Val.int (load mem (base + k * w) w)) =
        some ((List.range (count * w)).map fun j => Val.int (mem (base + j)).val)
  | 0, base => by simp [ofIntsLE]
  | count + 1, base => by
    have hshift : ((List.range (count + 1)).map fun k => Val.int (load mem (base + k * w) w)) =
        Val.int (load mem base w) :: (List.range count).map fun k => Val.int (load mem ((base + w) + k * w) w) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro k _
        show Val.int (load mem (base + (k + 1) * w) w) = Val.int (load mem (base + w + k * w) w)
        have hidx : base + (k + 1) * w = base + w + k * w := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hidx]
    rw [hshift, ofIntsLE]
    have hlt : load mem base w < 256 ^ w := load_lt_pow256 mem w base
    have hcond : 0 ≤ (load mem base w : Int) ∧ ((load mem base w : Int)).toNat < 256 ^ w :=
      ⟨Int.natCast_nonneg _, by simpa using hlt⟩
    rw [if_pos hcond, ofIntsLE_load_range mem w count (base + w), Option.map_some]
    congr 1
    apply List.ext_getElem
    · simp [bytesLE_len, Nat.add_mul, Nat.add_comm]
    · intro j h1 h2
      have hlen1 : (bytesLE w ((load mem base w : Int)).toNat).length = w := bytesLE_len w _
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < w
      · rw [List.getElem_append_left (by omega), bytesLE_getElem w _ j (by omega)]
        simp only [Int.toNat_natCast]
        rw [load_byteAt_gen w base j mem hj]
      · rw [List.getElem_append_right (by omega)]
        simp only [hlen1, List.getElem_map, List.getElem_range]
        have hidx : base + w + (j - w) = base + j := by omega
        rw [hidx]

/-- Forward direction: if `ofIntsLE w xs = some bs`, every element of `xs` is an unsigned integer `< 256^w`
and the bytes of `bs` are the `w`-byte little-endian encodings of those integers. -/
theorem ofIntsLE_spec (w : Nat) : ∀ {xs bs : List Val}, ofIntsLE w xs = some bs →
    ∃ ns : List Nat, xs = ns.map (fun (n : Nat) => Val.int n) ∧ (∀ n ∈ ns, n < 256 ^ w) ∧
      bs.length = ns.length * w ∧
      ∀ k (hk : k < ns.length) b (_hb : b < w),
        bs[k * w + b]? = some (.int ((ns[k] / 256 ^ b) % 256 : Nat))
  | [], bs, h => by
    simp only [ofIntsLE, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, fun _ m => by simp at m, by simp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | .int n :: rest, bs, h => by
    simp only [ofIntsLE] at h
    split at h
    · next hcond =>
      cases hr : ofIntsLE w rest with
      | none => simp [hr] at h
      | some bs' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨ns, hxs, hlt, hlen, hbytes⟩ := ofIntsLE_spec w hr
        refine ⟨n.toNat :: ns, by simp only [List.map_cons, Int.toNat_of_nonneg hcond.1, hxs], ?_, ?_, ?_⟩
        · intro x mx
          rcases List.mem_cons.mp mx with rfl | mx
          · exact hcond.2
          · exact hlt x mx
        · simp [bytesLE_len, hlen, Nat.add_mul, Nat.add_comm]
        · intro k hk b hb
          cases k with
          | zero =>
            have hlen0 : (bytesLE w n.toNat).length = w := bytesLE_len w n.toNat
            simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), bytesLE_getElem]
          | succ k' =>
            have hlen0 : (bytesLE w n.toNat).length = w := bytesLE_len w n.toNat
            rw [List.getElem?_append_right (by rw [hlen0, Nat.succ_mul]; omega)]
            simp only [hlen0, List.getElem_cons_succ]
            have heq : (k' + 1) * w + b - w = k' * w + b := by rw [Nat.add_mul, Nat.one_mul]; omega
            rw [heq]
            exact hbytes k' (by simpa using hk) b hb
    · cases h
  | .bool _ :: _, _, h | .word _ :: _, _, h | .counter _ :: _, _, h | .list _ :: _, _, h | .record _ :: _, _, h => by
    simp [ofIntsLE] at h

def FrameRun.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (fr : FrameRun) (mem : Nat → Byte) : Prop :=
  -(ctx.contract.stackAt s0 : Int) ≤ fr.off ∧ fr.off + (fr.byteLen : Int) ≤ 0 ∧
  (fr.elemBytes = 1 ∨ fr.elemBytes = 2 ∨ fr.elemBytes = 4 ∨ fr.elemBytes = 8) ∧
  (∀ v, some v ∈ fr.args → v.valid ctx s0 ρ) ∧
  (∀ k : Nat, k < fr.len →
    CallValue ctx s0 ρ (fr.callAt (Lin.const k)) (.int (load mem ((s0.reg RSP : Int) + fr.off + (k * fr.elemBytes : Nat)).toNat fr.elemBytes))) ∧
  (∀ o bd, (o, bd) ∈ fr.bounds → o + fr.elemBytes ≤ fr.byteLen →
    load mem ((s0.reg RSP : Int) + fr.off + (o : Int)).toNat fr.elemBytes < bd)

def Flag.holds (ρ : Nat → Int) (set : Bool) : Flag → Prop
  | .unknown => True
  | .equal a b => set = decide (ev ρ a = ev ρ b)
  | .below a b => set = decide (ev ρ a < ev ρ b)

/-- What a place has said a loop has written is so of memory: the run is one given to write; the definition
is a list made thing by thing (`[b for x in 0..hi]` or `le_bytes(eb, [b for x in 0..hi])`), of no more
bytes than the run has places; and each element in the prefix (`0..lo`) or suffix (`lo..hi`) holds the
list's value there (as `eb`-byte little-endian integer). -/
def RangeHolds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (rg : RangeF) (mem : Nat → Byte) : Prop :=
  ∃ name r n params x b hi, ctx.contract.outs[rg.w]? = some (name, r, n) ∧
    eachOfStrided ctx rg.f rg.args.length = some (params, x, b, hi, rg.elemBytes) ∧
    (rg.elemBytes = 1 ∨ rg.elemBytes = 2 ∨ rg.elemBytes = 4 ∨ rg.elemBytes = 8) ∧
    hi * rg.elemBytes ≤ n ∧ 0 ≤ ev ρ rg.lo ∧ (∀ v ∈ rg.args, v.valid ctx s0 ρ) ∧
    (∀ j : Nat, (if rg.fromStart then (j : Int) < ev ρ rg.lo else ev ρ rg.lo ≤ j) → j < hi →
      Value ctx.defs ((x, .int j) :: params.zip (rg.args.map (semv ctx s0 ρ))) b (.int (load mem (s0.reg r + j * rg.elemBytes) rg.elemBytes))) ∧
    (∀ o bd, (o, bd) ∈ rg.bounds → o + rg.elemBytes ≤ n → rg.fromStart = true → ((o + rg.elemBytes : Nat) : Int) ≤ (rg.elemBytes : Int) * ev ρ rg.lo →
      load mem (s0.reg r + o) rg.elemBytes < bd)

/-- Where the read-only data of the function's own file lies, `s0` being the state at entry. -/
def Ctx.own (ctx : Ctx) (s0 : State) : Nat := s0.data (ctx.piece.getD 0)

/-- Where the function's own file has read-only data: the file's number, and its data among the program's. -/
theorem Ctx.data_piece {ctx : Ctx} (hd : ctx.data ≠ []) :
    ∃ k pc, ctx.piece = some k ∧ ctx.pieces[k]? = some pc ∧ ctx.data = pc.bytes := by
  cases hp : ctx.piece with
  | none => exact absurd (by simp only [Ctx.data, hp]) hd
  | some k =>
    cases hq : ctx.pieces[k]? with
    | none => exact absurd (by simp only [Ctx.data, hp, hq]) hd
    | some pc => exact ⟨k, pc, rfl, hq, by simp only [Ctx.data, hp, hq]⟩

theorem Ctx.own_eq {ctx : Ctx} {k : Nat} (h : ctx.piece = some k) (s0 : State) : ctx.own s0 = s0.data k := by
  unfold Ctx.own
  rw [h]
  rfl

instance : LawfulBEq MutKey where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, instBEqMutKey.beq] at h
    · rw [h]
    · rw [h.1, h.2]
  rfl {a} := by
    cases a <;> simp [BEq.beq, instBEqMutKey.beq]

/-- Concrete memory span `[base, base + n)` and validity predicate for a tracked `MutKey`:
- `.out w`: external caller byte-mode mutable run `ctx.contract.outs[w]? = some (nm, r, n)`, `base = s0.reg r`.
- `.frame cw n`: live local stack arena `[s0.reg RSP + cw, s0.reg RSP + cw + n)` inside caller's stack frame. -/
def MutKey.loc (ctx : Ctx) (s0 : State) (k : MutKey) (base n : Nat) : Prop :=
  match k with
  | .out w => mutRun ctx w = true ∧ ∃ nm r, ctx.contract.outs[w]? = some (nm, r, n) ∧ base = s0.reg r
  | .frame cw n' =>
    n = n' ∧ 0 < n ∧ -(ctx.contract.stack : Int) ≤ cw ∧ cw + (n : Int) ≤ 0 ∧
    base = ((s0.reg RSP : Int) + cw).toNat

theorem MutKey.loc_det {ctx : Ctx} {s0 : State} {k : MutKey} {b1 n1 b2 n2 : Nat}
    (h1 : k.loc ctx s0 b1 n1) (h2 : k.loc ctx s0 b2 n2) : b1 = b2 ∧ n1 = n2 := by
  cases k with
  | out w =>
    obtain ⟨_, nm1, r1, ho1, rfl⟩ := h1
    obtain ⟨_, nm2, r2, ho2, rfl⟩ := h2
    rw [ho1] at ho2; injection ho2 with h; injection h with _ h; injection h with hr hn
    exact ⟨by rw [hr], hn⟩
  | frame cw n' =>
    obtain ⟨rfl, _, _, _, rfl⟩ := h1
    obtain ⟨hn, _, _, _, rfl⟩ := h2
    exact ⟨rfl, hn.symm⟩

theorem dropFrameMutsOverlap_mem {muts : List (MutKey × (SVal × Bool))} {lo : Int} {len : Nat}
    {k : MutKey} {mv : SVal} {bc : Bool}
    (h : (k, (mv, bc)) ∈ dropFrameMutsOverlap muts lo len) :
    (k, (mv, bc)) ∈ muts ∧ k.overlapsFrame lo len = false := by
  unfold dropFrameMutsOverlap at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  exact ⟨h1, by simpa using h2⟩

theorem pruneFrameMutsBelow_mem {muts : List (MutKey × (SVal × Bool))} {sp : Int}
    {k : MutKey} {mv : SVal} {bc : Bool}
    (h : (k, (mv, bc)) ∈ pruneFrameMutsBelow muts sp) :
    (k, (mv, bc)) ∈ muts ∧ k.survivesSp sp = true := by
  unfold pruneFrameMutsBelow at h
  exact List.mem_filter.mp h

theorem keepOutMuts_mem {muts : List (MutKey × (SVal × Bool))}
    {k : MutKey} {mv : SVal} {bc : Bool}
    (h : (k, (mv, bc)) ∈ keepOutMuts muts) :
    (k, (mv, bc)) ∈ muts ∧ ∃ w, k = .out w := by
  unfold keepOutMuts at h
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  cases k with
  | out w => exact ⟨h1, w, rfl⟩
  | frame _ _ => simp [MutKey.isOut] at h2

/-- What the verifier holds (`s`) is so of the machine's state `st`, the unknowns being `ρ`, and `s0` the
state at the function's entry. -/
structure Holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) : Prop where
  entry : ∀ r, r < ctx.nreg → ρ r = s0.reg r
  data : ρ (dataVar ctx) = ctx.own s0 ∧ st.data = s0.data      -- the unknown after the registers' is where the data of the function's own file lies; every file's lies where it did
  reg : ∀ r, r < ctx.nreg → (st.reg r : Int) = ev ρ (s.reg r)
  small : ∀ r, st.reg r < M64
  zf : s.zf.holds ρ st.zf
  cf : s.cf.holds ρ st.cf
  frame : ∀ o v, (o, v) ∈ s.frame →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 8 ≤ 0 ∧ (load st.mem ((s0.reg RSP : Int) + o).toNat 8 : Int) = ev ρ v
  frameW : ∀ o i, (o, i) ∈ s.frameW →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 4 ≤ 0 ∧
    load st.mem ((s0.reg RSP : Int) + o).toNat 4 = den (inpOf ctx s0) ρ s.terms i
  frameB : ∀ o v, (o, v) ∈ s.frameB →
    -(ctx.contract.stackAt s0 : Int) ≤ o ∧ o + 1 ≤ 0 ∧ (load st.mem ((s0.reg RSP : Int) + o).toNat 1 : Int) = ev ρ v
  frameRuns : ∀ fr ∈ s.frameRuns, fr.holds ctx s0 ρ st.mem
  facts : ∀ f ∈ s.facts, f.holds ρ
  bytes : ∀ v r o, (v, r, o) ∈ s.bytes → ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧
    0 ≤ ev ρ o ∧ ev ρ o < len.val s0 ∧ ρ v = s0.mem (s0.reg base + (ev ρ o).toNat)
  spec : ∀ f ∈ s.spec, f.holds ctx s0 ρ
  mem : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → st.mem a = s0.mem a
  wrote : ∀ w o x, (w, o, x) ∈ s.wrote → ∃ name r n, ctx.contract.outs[w]? = some (name, r, n) ∧
    0 ≤ ev ρ o ∧ ev ρ o < n ∧ (st.mem (s0.reg r + (ev ρ o).toNat) : Int) = ev ρ x
  words : VecOk ctx s0 ρ s st
  known : ∀ k ∈ s.known, k.holds ctx s0 ρ s.terms
  range : ∀ rg, s.range = some rg → RangeHolds ctx s0 ρ rg st.mem
  vecIntact : ∀ r ∈ s.vecIntact, st.vec r = s0.vec r
  muts : ∀ k mv bc, (k, (mv, bc)) ∈ s.muts → ∃ base n bs,
    k.loc ctx s0 base n ∧
    mutValLen ctx mv = some n ∧
    mv.valid ctx s0 ρ ∧
    semv ctx s0 ρ mv = .bytes bs ∧ bs.length = n ∧
    ∀ i (h : i < bs.length), (st.mem (base + i)).val = bs[i]
  mutBytes : ∀ v mv o, (v, mv, o) ∈ s.mutBytes → ∃ n bs,
    mutValLen ctx mv = some n ∧ mv.valid ctx s0 ρ ∧
    semv ctx s0 ρ mv = .bytes bs ∧ bs.length = n ∧
    0 ≤ ev ρ o ∧ ev ρ o < n ∧ ρ v = bs.getD (ev ρ o).toNat 0

/-- What a called function may read of the program's read-only data, its caller may read: the data lies at
the call where it lay at the caller's entry. -/
theorem read_pieces {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} (H : Holds ctx s0 ρ s st)
    (p q : Program) (i : Instr) {a : Nat} (h : inPieces ctx.pieces (afterCall p q i st) a = true) :
    (ctx.contract.perm ctx.pieces s0).read a = true := by
  rw [inPieces_data (show (afterCall p q i st).data = s0.data from (afterCall_data p q i st).trans H.data.2) a] at h
  exact perm_read_pieces h

/-- The unknowns in use keep their values. -/
def Agree (n : Nat) (ρ ρ' : Nat → Int) : Prop := ∀ k, k < n → ρ k = ρ' k

theorem Agree.refl (n : Nat) (ρ : Nat → Int) : Agree n ρ ρ := fun _ _ => rfl
theorem Agree.trans {n m : Nat} {ρ ρ' ρ'' : Nat → Int} (h : n ≤ m) (a : Agree n ρ ρ') (b : Agree m ρ' ρ'') : Agree n ρ ρ'' :=
  fun k hk => (a k hk).trans (b k (Nat.lt_of_lt_of_le hk h))
theorem Agree.mono {n m : Nat} {ρ ρ' : Nat → Int} (h : n ≤ m) (a : Agree m ρ ρ') : Agree n ρ ρ' :=
  fun k hk => a k (Nat.lt_of_lt_of_le hk h)

mutual
theorem semv_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} : ∀ {v : SVal}, v.bounded n → Agree n ρ ρ' →
    semv ctx s0 ρ v = semv ctx s0 ρ' v
  | .lin r, hb, a => by simp only [semv]; rw [ev_agree hb a]
  | .region k, _, _ => rfl
  | .slice k off len, hb, a => by simp only [semv]; rw [ev_agree hb.1 a, ev_agree hb.2 a]
  | .bool b, _, _ => rfl
  | .seq len f args eb, hb, a => by simp only [semv]; rw [@semvArgs_agree ctx s0 n ρ ρ' args hb a]
  | .inRun _, _, _ => rfl
  | .put base o v _, hb, a => by
    simp only [semv]
    rw [@semv_agree ctx s0 n ρ ρ' base hb.1 a, ev_agree hb.2.1 a, ev_agree hb.2.2 a]
  | .mutCall _ f args, hb, a => by
    simp only [semv]
    rw [@semvList_agree ctx s0 n ρ ρ' args hb a]

theorem semvArgs_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} : ∀ {args : List (Option SVal)},
    SVal.boundedArgs n args → Agree n ρ ρ' → semvArgs ctx s0 ρ args = semvArgs ctx s0 ρ' args
  | [], _, _ => rfl
  | none :: rest, hb, a => by simp only [semvArgs]; rw [@semvArgs_agree ctx s0 n ρ ρ' rest hb a]
  | some v :: rest, hb, a => by
    simp only [semvArgs]
    rw [@semv_agree ctx s0 n ρ ρ' v hb.1 a, @semvArgs_agree ctx s0 n ρ ρ' rest hb.2 a]

theorem semvList_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} : ∀ {args : List SVal},
    SVal.boundedList n args → Agree n ρ ρ' → semvList ctx s0 ρ args = semvList ctx s0 ρ' args
  | [], _, _ => rfl
  | v :: rest, hb, a => by
    simp only [semvList]
    rw [@semv_agree ctx s0 n ρ ρ' v hb.1 a, @semvList_agree ctx s0 n ρ ρ' rest hb.2 a]
end

mutual
theorem SVal.valid_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} : ∀ {v : SVal},
    v.bounded n → Agree n ρ ρ' → (v.valid ctx s0 ρ ↔ v.valid ctx s0 ρ')
  | .lin _, _, _ => Iff.rfl
  | .region _, _, _ => Iff.rfl
  | .slice _ _ _, _, _ => Iff.rfl
  | .bool _, _, _ => Iff.rfl
  | .seq len f args eb, hb, a => by
    simp only [SVal.valid]
    have h1 := @SVal.validArgs_agree ctx s0 n ρ ρ' args hb a
    have hmap : ∀ k : Nat, args.map (fun x => match x with | some v => semv ctx s0 ρ v | none => .int k) =
        args.map (fun x => match x with | some v => semv ctx s0 ρ' v | none => .int k) := fun k => by
      have hba := SVal.boundedArgs_iff.mp hb
      refine List.map_congr_left fun oa hoa => ?_
      cases oa with
      | none => rfl
      | some v => exact semv_agree (hba v hoa) a
    constructor
    · intro ⟨heb, hva, hkb⟩
      refine ⟨heb, h1.mp hva, fun k hk => ?_⟩
      obtain ⟨b, hblt, hb'⟩ := hkb k hk
      exact ⟨b, hblt, by rw [← hmap k]; exact hb'⟩
    · intro ⟨heb, hva, hkb⟩
      refine ⟨heb, h1.mpr hva, fun k hk => ?_⟩
      obtain ⟨b, hblt, hb'⟩ := hkb k hk
      exact ⟨b, hblt, by rw [hmap k]; exact hb'⟩

  | .inRun _, _, _ => Iff.rfl
  | .put base o v _, hb, a => by
    simp only [SVal.valid]
    rw [ev_agree hb.2.1 a, ev_agree hb.2.2 a]
    exact and_congr (@SVal.valid_agree ctx s0 n ρ ρ' base hb.1 a) Iff.rfl
  | .mutCall len f args, hb, a => by
    simp only [SVal.valid]
    rw [@semvList_agree ctx s0 n ρ ρ' args hb a]
    exact and_congr (@SVal.validList_agree ctx s0 n ρ ρ' args hb a) Iff.rfl

theorem SVal.validArgs_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} : ∀ {args : List (Option SVal)},
    SVal.boundedArgs n args → Agree n ρ ρ' → (SVal.validArgs ctx s0 ρ args ↔ SVal.validArgs ctx s0 ρ' args)
  | [], _, _ => Iff.rfl
  | none :: rest, hb, a => @SVal.validArgs_agree ctx s0 n ρ ρ' rest hb a
  | some v :: rest, hb, a =>
    and_congr (@SVal.valid_agree ctx s0 n ρ ρ' v hb.1 a) (@SVal.validArgs_agree ctx s0 n ρ ρ' rest hb.2 a)

theorem SVal.validList_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} : ∀ {args : List SVal},
    SVal.boundedList n args → Agree n ρ ρ' → (SVal.validList ctx s0 ρ args ↔ SVal.validList ctx s0 ρ' args)
  | [], _, _ => Iff.rfl
  | v :: rest, hb, a =>
    and_congr (@SVal.valid_agree ctx s0 n ρ ρ' v hb.1 a) (@SVal.validList_agree ctx s0 n ρ ρ' rest hb.2 a)
end

theorem SCall.valid_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {c : SCall}
    (hb : c.bounded n) (a : Agree n ρ ρ') : c.valid ctx s0 ρ ↔ c.valid ctx s0 ρ' :=
  forall_congr' fun v => imp_congr_right fun hv => SVal.valid_agree (hb v hv) a

theorem CallValue_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {c : SCall} (hb : c.bounded n) (a : Agree n ρ ρ') (x : Val) :
    CallValue ctx s0 ρ c x ↔ CallValue ctx s0 ρ' c x := by
  unfold CallValue
  have : c.args.map (semv ctx s0 ρ) = c.args.map (semv ctx s0 ρ') :=
    List.map_congr_left fun v hv => semv_agree (hb v hv) a
  rw [this]

theorem SFact.holds_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {f : SFact} (hb : f.bounded n) (a : Agree n ρ ρ')
    (h : f.holds ctx s0 ρ) : f.holds ctx s0 ρ' := by
  cases f with
  | same c c' =>
    refine ⟨(SCall.valid_agree hb.1 a).mp h.1, (SCall.valid_agree hb.2 a).mp h.2.1, fun x => ?_⟩
    rw [← CallValue_agree hb.1 a x, ← CallValue_agree hb.2 a x]
    exact h.2.2 x
  | value c v =>
    simp only [SFact.holds] at h ⊢
    refine ⟨(SCall.valid_agree hb.1 a).mp h.1, ?_⟩
    rw [← CallValue_agree hb.1 a, ← ev_agree hb.2 a]
    exact h.2
  | neq r =>
    simp only [SFact.holds] at h ⊢
    rw [← ev_agree hb a]
    exact h
  | definedNat c hi =>
    obtain ⟨hv, n, hlt, hcv⟩ := h
    exact ⟨(SCall.valid_agree hb a).mp hv, n, hlt, (CallValue_agree hb a _).mp hcv⟩

theorem Flag.holds_agree {n : Nat} {ρ ρ' : Nat → Int} {f : Flag} {set : Bool} (hb : f.bounded n) (a : Agree n ρ ρ')
    (h : f.holds ρ set) : f.holds ρ' set := by
  cases f with
  | unknown => trivial
  | equal x y => simp only [Flag.holds] at h ⊢; rw [← ev_agree hb.1 a, ← ev_agree hb.2 a]; exact h
  | below x y => simp only [Flag.holds] at h ⊢; rw [← ev_agree hb.1 a, ← ev_agree hb.2 a]; exact h

theorem WordsWF.mono {s s' : Sym} (W : WordsWF s) (ht : s'.terms = s.terms) (hv : s'.vec = s.vec) (hw : s'.wroteW = s.wroteW)
    (le : s.nvars ≤ s'.nvars)
    (hs : s'.spill = s.spill ∨ s'.spill = [] := by first | exact Or.inl rfl | exact Or.inr rfl) : WordsWF s' :=
  ⟨by rw [ht]; exact W.table, fun j r h => by rw [ht] at h; exact bounded_mono le (W.atoms j r h),
   fun x ids h => by rw [hv] at h; rw [ht]; exact W.vec x ids h, fun j a n h => by rw [ht] at h; exact W.rotrs j a n h,
   fun w j i h => by rw [hw] at h; rw [ht]; exact W.wrote w j i h,
   fun o ids h => by
     rcases hs with e | e
     · rw [e] at h
       obtain ⟨bound, len, lt⟩ := W.spill o ids h
       rw [ht]; exact ⟨bounded_mono le bound, len, lt⟩
     · rw [e] at h; cases h⟩

theorem VecOk.agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State}
    (W : WordsWF s) (a : Agree s.nvars ρ ρ') (h : VecOk ctx s0 ρ s st) : VecOk ctx s0 ρ' s st := by
  refine ⟨?_, h.intact, ?_, ?_⟩
  · intro x ids hx k hk
    obtain ⟨len, lt⟩ := W.vec x ids hx
    have hk' : k < ids.length := by omega
    have e : ids.getD k 0 = ids[k] := by simp [List.getD, List.getElem?_eq_getElem hk']
    rw [h.vec x ids hx k hk]
    refine (den_agree W.table (fun j r hj => (ev_agree (W.atoms j r hj) a).symm) ?_).symm
    rw [e]; exact lt _ (List.getElem_mem hk')
  · intro w j i m x r n ho
    obtain ⟨h1, h2⟩ := h.wrote w j i m x r n ho
    refine ⟨h1, fun b hb => ?_⟩
    rw [h2 b hb, den_agree W.table (fun j r hj => (ev_agree (W.atoms j r hj) a).symm) (W.wrote w j i m)]
  · intro o ids hs
    obtain ⟨bo, _, lt⟩ := W.spill o ids hs
    rw [← ev_agree bo a]
    refine ⟨(h.spill o ids hs).1, fun k hk => ?_⟩
    have eq : ids.getD k 0 = ids[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
    rw [(h.spill o ids hs).2 k hk, eq]
    exact (den_agree W.table (fun j r hj => (ev_agree (W.atoms j r hj) a).symm) (lt _ (List.getElem_mem hk))).symm

/-- A term of the table is the same word under other unknowns that agree on those in use, and in a table
with more terms after it. -/
theorem den_mono {inp : Nat → Nat → Nat} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (a : Agree n ρ ρ') (e : Ext T T') {i : Nat} (hi : i < T.length) :
    den inp ρ' T' i = den inp ρ T i := by
  rw [den_ext hw e hi]
  exact den_agree hw (fun j r hj => (ev_agree (ha j r hj) a).symm) hi

theorem Key.val_mono {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {k : Key}
    (wk : k.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T') :
    k.val ctx s0 ρ' T' = k.val ctx s0 ρ T := by
  cases k with
  | num r => simp only [Key.val]; rw [← ev_agree wk a]
  | counter r => simp only [Key.val]; rw [← ev_agree wk a]
  | words ids =>
    simp only [Key.val]
    congr 1
    exact List.map_congr_left fun i hi => by rw [den_mono hw ha a e (wk i hi)]
  | wbytes ids =>
    simp only [Key.val]
    congr 2
    exact List.map_congr_left fun i hi => by rw [den_mono hw ha a e (wk i hi)]
  | lane j c l => rfl
  | span r off len => simp only [Key.val]; rw [← ev_agree wk.1 a, ← ev_agree wk.2 a]
  | use h => simp only [Key.val]; rw [← a h wk]

/-- What is known of numbers that are no rows stays so under other unknowns that agree on those in use,
and in a table with more terms after it. -/
theorem Known.holds_mono {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {k : Known}
    (wk : k.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T')
    (h : k.holds ctx s0 ρ T) : k.holds ctx s0 ρ' T' := by
  cases k with
  | load v j c =>
    obtain ⟨x, r, m, h1, h2, h3⟩ := h
    exact ⟨x, r, m, h1, h2, by rw [← a v wk]; exact h3⟩
  | or v x y =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Known.holds]
    rw [← ev_agree wk.2.1 a, ← ev_agree wk.2.2 a, ← a v wk.1]
    exact ⟨h1, h2, h3⟩
  | and v x y =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Known.holds]
    rw [← ev_agree wk.2.1 a, ← ev_agree wk.2.2 a, ← a v wk.1]
    exact ⟨h1, h2, h3⟩
  | xor v x y =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Known.holds]
    rw [← ev_agree wk.2.1 a, ← ev_agree wk.2.2 a, ← a v wk.1]
    exact ⟨h1, h2, h3⟩
  | mul64 v x y =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Known.holds]
    rw [← ev_agree wk.2.1 a, ← ev_agree wk.2.2 a, ← a v wk.1]
    exact ⟨h1, h2, h3⟩
  | held f keys ids =>
    intro hpv
    obtain ⟨d, h1, h2, h3⟩ := h hpv
    refine ⟨d, h1, h2, ?_⟩
    have ek : keys.map (Key.val ctx s0 ρ' T') = keys.map (Key.val ctx s0 ρ T) :=
      List.map_congr_left fun k hk => Key.val_mono (wk.1 k hk) a hw ha e
    have ei : (ids.map fun i => Val.word (den (inpOf ctx s0) ρ' T' i)) = ids.map fun i => Val.word (den (inpOf ctx s0) ρ T i) :=
      List.map_congr_left fun i hi => by rw [den_mono hw ha a e (wk.2 i hi)]
    rw [ek, ei]; exact h3
  | heldB f keys ids =>
    intro hpv
    obtain ⟨d, h1, h2, h3⟩ := h hpv
    refine ⟨d, h1, h2, ?_⟩
    have ek : keys.map (Key.val ctx s0 ρ' T') = keys.map (Key.val ctx s0 ρ T) :=
      List.map_congr_left fun k hk => Key.val_mono (wk.1 k hk) a hw ha e
    have ei : (ids.map fun i => den (inpOf ctx s0) ρ' T' i) = ids.map fun i => den (inpOf ctx s0) ρ T i :=
      List.map_congr_left fun i hi => by rw [den_mono hw ha a e (wk.2 i hi)]
    rw [ek, ei]; exact h3
  | div x m q =>
    intro pos
    have hq := h pos
    simp only [Known.wf] at wk
    rw [← ev_agree wk.1 a, ← a q (by omega), ← a (q + 1) wk.2]
    exact hq
  | block j c off vs =>
    obtain ⟨x, r, count, l, h1, h2, h3, h4, h5, h6, h7⟩ := h
    have eo := ev_agree wk.1 a
    refine ⟨x, r, count, l, h1, h2, h3, by rw [← eo]; exact h4, by rw [← eo]; exact h5, h6, fun w hw => ?_⟩
    have hm : vs.getD w 0 ∈ vs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    rw [← eo, ← a _ (wk.2 _ hm)]; exact h7 w hw
  | use f keys u =>
    intro hpv
    obtain ⟨d, h1, h2, h3⟩ := h hpv
    refine ⟨d, h1, h2, ?_⟩
    have ek : keys.map (Key.val ctx s0 ρ' T') = keys.map (Key.val ctx s0 ρ T) :=
      List.map_congr_left fun k hk => Key.val_mono (wk.1 k hk) a hw ha e
    rw [ek, ← a u wk.2]; exact h3
  | record u fields ids =>
    intro hpv
    obtain ⟨fvs, h1, h2⟩ := h hpv
    refine ⟨fvs, by rw [← a u wk.1]; exact h1, ?_⟩
    have ei : (ids.map fun i => den (inpOf ctx s0) ρ' T' i) = ids.map fun i => den (inpOf ctx s0) ρ T i :=
      List.map_congr_left fun i hi => den_mono hw ha a e (wk.2 i hi)
    rw [ei]; exact h2
  | word32 lo hi =>
    intro v hv1 hv2
    rw [← a v (Nat.lt_of_lt_of_le hv2 wk)]
    exact h v hv1 hv2
  | termVal v id =>
    simp only [Known.holds] at h ⊢
    rw [← a v wk.1, den_mono hw ha a e wk.2]
    exact h

theorem Key.wf_mono {n n' t t' : Nat} {k : Key} (hn : n ≤ n') (ht : t ≤ t') (wk : k.wf n t) : k.wf n' t' := by
  cases k with
  | num r => exact bounded_mono hn wk
  | counter r => exact bounded_mono hn wk
  | words js => exact fun i hi => Nat.lt_of_lt_of_le (wk i hi) ht
  | wbytes js => exact fun i hi => Nat.lt_of_lt_of_le (wk i hi) ht
  | lane j c l => trivial
  | span r off len => exact ⟨bounded_mono hn wk.1, bounded_mono hn wk.2⟩
  | use h => exact Nat.lt_of_lt_of_le wk hn

theorem Known.wf_mono {n n' t t' : Nat} {k : Known} (hn : n ≤ n') (ht : t ≤ t') (wk : k.wf n t) : k.wf n' t' := by
  cases k with
  | load v j c => exact Nat.lt_of_lt_of_le wk hn
  | or v x y => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, bounded_mono hn wk.2.1, bounded_mono hn wk.2.2⟩
  | and v x y => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, bounded_mono hn wk.2.1, bounded_mono hn wk.2.2⟩
  | xor v x y => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, bounded_mono hn wk.2.1, bounded_mono hn wk.2.2⟩
  | mul64 v x y => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, bounded_mono hn wk.2.1, bounded_mono hn wk.2.2⟩
  | held f keys ids => exact ⟨fun k hk => Key.wf_mono hn ht (wk.1 k hk), fun i hi => Nat.lt_of_lt_of_le (wk.2 i hi) ht⟩
  | heldB f keys ids => exact ⟨fun k hk => Key.wf_mono hn ht (wk.1 k hk), fun i hi => Nat.lt_of_lt_of_le (wk.2 i hi) ht⟩
  | div x m q => exact ⟨bounded_mono hn wk.1, Nat.lt_of_lt_of_le wk.2 hn⟩
  | block j c off vs => exact ⟨bounded_mono hn wk.1, fun v hv => Nat.lt_of_lt_of_le (wk.2 v hv) hn⟩
  | use f keys h => exact ⟨fun k hk => Key.wf_mono hn ht (wk.1 k hk), Nat.lt_of_lt_of_le wk.2 hn⟩
  | record u fields ids => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, fun i hi => Nat.lt_of_lt_of_le (wk.2 i hi) ht⟩
  | word32 _ _ => exact Nat.le_trans wk hn
  | termVal _ _ => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, Nat.lt_of_lt_of_le wk.2 ht⟩

mutual
theorem SVal.bounded_mono {n m : Nat} (h : n ≤ m) : ∀ {v : SVal}, v.bounded n → v.bounded m
  | .lin _, hb => Ode.bounded_mono h hb
  | .region _, _ => trivial
  | .slice _ _ _, hb => ⟨Ode.bounded_mono h hb.1, Ode.bounded_mono h hb.2⟩
  | .bool _, _ => trivial
  | .seq _ _ args _, hb => @SVal.boundedArgs_mono n m h args hb
  | .inRun _, _ => trivial
  | .put base _ _ _, hb => ⟨@SVal.bounded_mono n m h base hb.1, Ode.bounded_mono h hb.2.1, Ode.bounded_mono h hb.2.2⟩
  | .mutCall _ _ args, hb => @SVal.boundedList_mono n m h args hb

theorem SVal.boundedArgs_mono {n m : Nat} (h : n ≤ m) : ∀ {args : List (Option SVal)}, SVal.boundedArgs n args → SVal.boundedArgs m args
  | [], _ => trivial
  | none :: rest, hb => @SVal.boundedArgs_mono n m h rest hb
  | some v :: rest, hb => ⟨@SVal.bounded_mono n m h v hb.1, @SVal.boundedArgs_mono n m h rest hb.2⟩

theorem SVal.boundedList_mono {n m : Nat} (h : n ≤ m) : ∀ {args : List SVal}, SVal.boundedList n args → SVal.boundedList m args
  | [], _ => trivial
  | v :: rest, hb => ⟨@SVal.bounded_mono n m h v hb.1, @SVal.boundedList_mono n m h rest hb.2⟩
end

theorem FrameRun.bounded_mono {n m : Nat} (h : n ≤ m) {fr : FrameRun} (hf : fr.bounded n) : fr.bounded m :=
  fun v mv => SVal.bounded_mono h (hf v mv)

theorem FrameRun.callAt_bounded {n : Nat} {fr : FrameRun} {idx : Row}
    (hfr : fr.bounded n) (hi : Ode.bounded n idx) : (fr.callAt idx).bounded n := by
  intro v mv
  obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mv
  cases a with
  | some sv => exact hfr sv ma
  | none => exact hi

theorem FrameRun.holds_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {fr : FrameRun} {mem : Nat → Byte}
    (hb : fr.bounded n) (a : Agree n ρ ρ') (h : fr.holds ctx s0 ρ mem) : fr.holds ctx s0 ρ' mem :=
  ⟨h.1, h.2.1, h.2.2.1,
   fun v mv => (SVal.valid_agree (hb v mv) a).mp (h.2.2.2.1 v mv),
   fun k hk => (CallValue_agree (FrameRun.callAt_bounded hb (bounded_const n k)) a _).mp (h.2.2.2.2.1 k hk),
   h.2.2.2.2.2⟩

/-- What holds, holds whatever values the unknowns not yet in use are given. -/
theorem RangeHolds.agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {rg : RangeF} {mem : Nat → Byte} {n : Nat}
    (bl : bounded n rg.lo) (ba : ∀ v ∈ rg.args, v.bounded n) (a : Agree n ρ ρ') (h : RangeHolds ctx s0 ρ rg mem) :
    RangeHolds ctx s0 ρ' rg mem := by
  obtain ⟨name, r, m, params, x, b, hi, h1, h2, heb, h3, h4, hvalid, h5, h6⟩ := h
  have el := ev_agree bl a
  have ea : rg.args.map (semv ctx s0 ρ') = rg.args.map (semv ctx s0 ρ) :=
    List.map_congr_left fun v hv => (semv_agree (ba v hv) a).symm
  refine ⟨name, r, m, params, x, b, hi, h1, h2, heb, h3, by rw [← el]; exact h4,
    fun v hv => (SVal.valid_agree (ba v hv) a).mp (hvalid v hv), ?_, fun o bd hm hon hfs hle => h6 o bd hm hon hfs (by rw [el]; exact hle)⟩
  intro j lo hj
  rw [ea]
  exact h5 j (by rw [el]; exact lo) hj

theorem Holds.agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State}
    (h : Holds ctx s0 ρ s st) (wf : WF ctx s) (a : Agree s.nvars ρ ρ') : Holds ctx s0 ρ' s st where
  entry r hr := (a r (Nat.lt_of_lt_of_le hr wf.regs)).symm.trans (h.entry r hr)
  data := ⟨(a (dataVar ctx) wf.base).symm.trans h.data.1, h.data.2⟩
  reg r hr := (h.reg r hr).trans (ev_agree (wf.reg r hr) a)
  small := h.small
  zf := Flag.holds_agree wf.zf a h.zf
  cf := Flag.holds_agree wf.cf a h.cf
  frame o v m := by
    obtain ⟨h1, h2, h3⟩ := h.frame o v m
    exact ⟨h1, h2, h3.trans (ev_agree (wf.frame o v m) a)⟩
  frameW o i m := by
    obtain ⟨h1, h2, h3⟩ := h.frameW o i m
    exact ⟨h1, h2, h3.trans (den_agree wf.words.table (fun j r hj => (ev_agree (wf.words.atoms j r hj) a).symm) (wf.frameW o i m)).symm⟩
  frameB o v m := by
    obtain ⟨h1, h2, h3⟩ := h.frameB o v m
    exact ⟨h1, h2, h3.trans (ev_agree (wf.frameB o v m) a)⟩
  frameRuns fr m := FrameRun.holds_agree (wf.frameRuns fr m) a (h.frameRuns fr m)
  facts f m := by
    have := h.facts f m
    rw [holds_iff] at this ⊢
    rw [← ev_agree (wf.facts f m) a]; exact this
  bytes v r o m := by
    obtain ⟨base, len, h1, h2, h3, h4⟩ := h.bytes v r o m
    have e := ev_agree (wf.bytes v r o m).2 a
    refine ⟨base, len, h1, ?_, ?_, ?_⟩
    · rw [← e]; exact h2
    · rw [← e]; exact h3
    · rw [← e, ← a v (wf.bytes v r o m).1]; exact h4
  spec f m := SFact.holds_agree (wf.spec f m) a (h.spec f m)
  mem := h.mem
  wrote w o x m := by
    obtain ⟨name, r, n, h1, h2, h3, h4⟩ := h.wrote w o x m
    have eo := ev_agree (wf.wrote w o x m).1 a
    have ex := ev_agree (wf.wrote w o x m).2 a
    exact ⟨name, r, n, h1, by rw [← eo]; exact h2, by rw [← eo]; exact h3, by rw [← eo, ← ex]; exact h4⟩
  words := VecOk.agree wf.words a h.words
  known k m := Known.holds_mono (wf.known k m) a wf.words.table wf.words.atoms (Ext.refl _) (h.known k m)
  range rg hr := RangeHolds.agree (wf.range rg hr).1 (wf.range rg hr).2 a (h.range rg hr)
  vecIntact := h.vecIntact
  muts k mv bc m := by
    obtain ⟨base, n, bs, hloc, hml, h2, h3, h4, h5⟩ := h.muts k mv bc m
    exact ⟨base, n, bs, hloc, hml, (SVal.valid_agree (wf.muts k mv bc m) a).mp h2,
      (semv_agree (wf.muts k mv bc m) a).symm.trans h3, h4, h5⟩
  mutBytes v mv o m := by
    obtain ⟨n, bs, hml, hv, hsem, hlen, ho0, holt, hrv⟩ := h.mutBytes v mv o m
    have hbw := wf.mutBytes v mv o m
    have e := ev_agree hbw.2.2 a
    exact ⟨n, bs, hml, (SVal.valid_agree hbw.2.1 a).mp hv,
      (semv_agree hbw.2.1 a).symm.trans hsem, hlen,
      by rw [← e]; exact ho0, by rw [← e]; exact holt, by rw [← e, ← a v hbw.1]; exact hrv⟩

/-- More unknowns in use: the verifier's state still speaks only of unknowns in use. -/
theorem Flag.bounded_mono {n m : Nat} {f : Flag} (h : n ≤ m) (hb : f.bounded n) : f.bounded m := by
  cases f with
  | unknown => trivial
  | equal x y => exact ⟨Ode.bounded_mono h hb.1, Ode.bounded_mono h hb.2⟩
  | below x y => exact ⟨Ode.bounded_mono h hb.1, Ode.bounded_mono h hb.2⟩

theorem SCall.bounded_mono {n m : Nat} {c : SCall} (h : n ≤ m) (hb : c.bounded n) : c.bounded m :=
  fun v hv => SVal.bounded_mono h (hb v hv)

theorem SFact.bounded_mono {n m : Nat} {f : SFact} (h : n ≤ m) (hb : f.bounded n) : f.bounded m := by
  cases f with
  | same a b => exact ⟨SCall.bounded_mono h hb.1, SCall.bounded_mono h hb.2⟩
  | value c v => exact ⟨SCall.bounded_mono h hb.1, Ode.bounded_mono h hb.2⟩
  | neq r => exact Ode.bounded_mono h hb
  | definedNat c _ => exact SCall.bounded_mono h hb

/-! ## Memory -/

theorem load_lt (mem : Nat → Byte) (a n : Nat) : load mem a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [load]
  | succ n ih =>
    simp only [load]
    have := ih (a + 1)
    have h256 : (mem a).val < 256 := (mem a).isLt
    rw [Nat.pow_succ]
    omega

theorem inpOf_lt (ctx : Ctx) (s0 : State) (j k : Nat) : inpOf ctx s0 j k < W32 := by
  unfold inpOf
  split
  · exact load_lt _ _ 4
  · decide

theorem store_other (mem : Nat → Byte) (a v n x : Nat) (h : x < a ∨ a + n ≤ x) : store mem a v n x = mem x := by
  induction n generalizing mem a v with
  | zero => rfl
  | succ n ih =>
    simp only [store]
    rw [ih _ _ _ (by omega)]
    split
    · omega
    · rfl

theorem load_congr (mem mem' : Nat → Byte) (a n : Nat) (h : ∀ x, a ≤ x → x < a + n → mem x = mem' x) : load mem a n = load mem' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [load]
    rw [h a (by omega) (by omega), ih (a + 1) (fun x h1 h2 => h x (by omega) (by omega))]

/-- A load of memory whose bytes are those of a list, from a place of the list on, is the load of the list. -/
theorem load_list (mem : Nat → Byte) (l : List Nat) : ∀ (n a c : Nat), (∀ k, k < n → mem (a + k) = l.getD (c + k) 0) →
    load mem a n = load (fun x => ⟨l.getD x 0 % 256, Nat.mod_lt _ (by decide)⟩) c n
  | 0, _, _, _ => rfl
  | n + 1, a, c, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hlt : l.getD c 0 < 256 := by rw [← h0]; exact (mem a).isLt
    simp only [load]
    rw [h0, load_list mem l n (a + 1) (c + 1) (fun k hk => by
      have := h (k + 1) (by omega)
      rw [show a + 1 + k = a + (k + 1) by omega, show c + 1 + k = c + (k + 1) by omega]
      exact this)]
    rw [Nat.mod_eq_of_lt hlt]

theorem load_store_other (mem : Nat → Byte) (a v n b k : Nat) (h : b + k ≤ a ∨ a + n ≤ b) : load (store mem a v n) b k = load mem b k :=
  load_congr _ _ _ _ fun x h1 h2 => store_other mem a v n x (by omega)

theorem load_store_same (mem : Nat → Byte) (a v n : Nat) (h : v < 256 ^ n) : load (store mem a v n) a n = v := by
  induction n generalizing mem a v with
  | zero => simp at h; simp [load, h]
  | succ n ih =>
    simp only [load, store]
    rw [store_other _ _ _ _ _ (by omega)]
    rw [ih _ _ _ (by rw [Nat.pow_succ] at h; omega)]
    simp only [ite_true]
    omega

theorem allowed_of (p : Nat → Bool) (a n : Nat) (h : ∀ x, a ≤ x → x < a + n → p x = true) : allowed p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [allowed, Bool.and_eq_true]
    exact ⟨h a (by omega) (by omega), ih (a + 1) fun x h1 h2 => h x (by omega) (by omega)⟩

theorem noDupB_nodup : ∀ (rs : List Nat), noDupB rs = true → rs.Nodup
  | [], _ => List.Pairwise.nil
  | r :: rs, h => by
    simp only [noDupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, noDupB_nodup rs h.2⟩
    have hc : rs.contains r = true := List.contains_iff_mem.mpr hm
    rw [h.1] at hc; cases hc

theorem validRegList_spec {nreg : Nat} {rs : List Nat} (hv : validRegList nreg rs = true) :
    (∀ r ∈ rs, r < nreg ∧ r ≠ RSP ∧ r ≠ LINK) ∧ rs.Nodup := by
  simp only [validRegList, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at hv
  exact ⟨fun r hr => by have := hv.1 r hr; exact ⟨this.1.1, this.1.2, this.2⟩, noDupB_nodup rs hv.2⟩

theorem retReg_spec (c : Contract) :
    c.retReg < c.regs ∧ c.retReg ≠ RSP ∧ c.retReg ≠ LINK ∧ (c.result.isSome = true → c.retReg = 0) := by
  have h0 : 0 < c.regs ∧ 0 ≠ RSP ∧ 0 ≠ LINK := by
    cases ha : c.arm64 <;> simp [Contract.regs, RSP, LINK, ha]
  unfold Contract.retReg
  cases hr : c.customRet with
  | none => exact ⟨h0.1, h0.2.1, h0.2.2, fun _ => rfl⟩
  | some r =>
    simp only
    by_cases hv : (decide (r < c.regs) && r != RSP && r != LINK && !c.result.isSome) = true
    · simp only [hv, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at hv
      exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, fun h => by rw [h] at hv; exact absurd hv.2 (by decide)⟩
    · simp only [hv]
      exact ⟨h0.1, h0.2.1, h0.2.2, fun _ => rfl⟩

theorem argRegs_spec {c : Contract} {r : Nat} (h : r ∈ c.argRegs) : r < c.regs ∧ r ≠ RSP ∧ r ≠ LINK := by
  have hdef : r ∈ (if c.arm64 then argRegsArm else argRegsX86) → r < c.regs ∧ r ≠ RSP ∧ r ≠ LINK := by
    cases ha : c.arm64
    · have all : ∀ r ∈ argRegsX86, r < 16 ∧ r ≠ RSP ∧ r ≠ LINK := by decide
      simp only [Contract.regs, ha, Bool.false_eq_true, ↓reduceIte]; exact all r
    · have all : ∀ r ∈ argRegsArm, r < 32 ∧ r ≠ RSP ∧ r ≠ LINK := by decide
      simp only [Contract.regs, ha, ↓reduceIte]; exact all r
  unfold Contract.argRegs at h
  cases hc : c.customArgs with
  | none => rw [hc] at h; exact hdef h
  | some rs =>
    rw [hc] at h; simp only at h
    by_cases hv : validRegList c.regs rs = true
    · simp only [hv, ↓reduceIte] at h; exact (validRegList_spec hv).1 r h
    · simp only [hv] at h; exact hdef h

theorem argRegs_nodup (c : Contract) : c.argRegs.Nodup := by
  have hdef : (if c.arm64 then argRegsArm else argRegsX86).Nodup := by
    cases c.arm64
    · have nd : argRegsX86.Nodup := by decide
      simp only [Bool.false_eq_true, ↓reduceIte]; exact nd
    · have nd : argRegsArm.Nodup := by decide
      simp only [↓reduceIte]; exact nd
  unfold Contract.argRegs
  cases hc : c.customArgs with
  | none => exact hdef
  | some rs =>
    simp only
    by_cases hv : validRegList c.regs rs = true
    · simp only [hv, ↓reduceIte]; exact (validRegList_spec hv).2
    · simp only [hv]; exact hdef

theorem keeps_spec {c : Contract} {r : Nat} (h : r ∈ c.keeps) : r < c.regs ∧ r ≠ RSP ∧ r ≠ LINK := by
  have hdef : r ∈ (if c.arm64 then calleeSavedArm else calleeSavedX86) → r < c.regs ∧ r ≠ RSP ∧ r ≠ LINK := by
    cases ha : c.arm64
    · have all : ∀ r ∈ calleeSavedX86, r < 16 ∧ r ≠ RSP ∧ r ≠ LINK := by decide
      simp only [Contract.regs, ha, Bool.false_eq_true, ↓reduceIte]; exact all r
    · have all : ∀ r ∈ calleeSavedArm, r < 32 ∧ r ≠ RSP ∧ r ≠ LINK := by decide
      simp only [Contract.regs, ha, ↓reduceIte]; exact all r
  unfold Contract.keeps at h
  have hraw : r ∈ (match c.customKeeps with
      | some rs => if validRegList c.regs rs then rs else if c.arm64 then calleeSavedArm else calleeSavedX86
      | none => if c.arm64 then calleeSavedArm else calleeSavedX86) := by
    cases hg : c.givesNumber with
    | false => simp only [hg, Bool.false_eq_true, ↓reduceIte] at h; exact h
    | true => simp only [hg, ↓reduceIte] at h; exact (List.mem_filter.mp h).1
  cases hc : c.customKeeps with
  | none => rw [hc] at hraw; exact hdef hraw
  | some rs =>
    rw [hc] at hraw; simp only at hraw
    by_cases hv : validRegList c.regs rs = true
    · simp only [hv, ↓reduceIte] at hraw; exact (validRegList_spec hv).1 r hraw
    · simp only [hv] at hraw; exact hdef hraw

theorem retReg_not_kept {c : Contract} (hg : c.givesNumber = true) : c.keeps.contains c.retReg = false := by
  cases hk : c.keeps.contains c.retReg with
  | false => rfl
  | true =>
    have hm : c.retReg ∈ c.keeps := List.contains_iff_mem.mp hk
    unfold Contract.keeps at hm
    simp only [hg, ↓reduceIte] at hm
    have hne := (List.mem_filter.mp hm).2
    simp only [bne_self_eq_false] at hne
    cases hne

theorem scratch_lt {c : Contract} {r : Nat} (h : r ∈ c.scratch) : r < c.regs := by
  unfold Contract.scratch at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem kept_of_not_scratch {c : Contract} {r : Nat} (hr : r < c.regs) (h4 : r ≠ RSP) (hc : c.scratch.contains r = false) :
    r ∈ c.keeps := by
  cases hk : c.keeps.contains r with
  | true => exact List.contains_iff_mem.mp hk
  | false =>
    have hmem : r ∈ c.scratch := by
      unfold Contract.scratch
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hr, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      exact ⟨h4, hk⟩
    have hct : c.scratch.contains r = true := List.contains_iff_mem.mpr hmem
    rw [hc] at hct; cases hct

theorem afterCall_vec (p q : Program) (i : Instr) (st : State) : (afterCall p q i st).vec = st.vec := by
  unfold afterCall
  cases callLink i <;> rfl

/-! ## A value, once had, is had with more fuel; so an expression has at most one value -/

theorem evalList_mono {ev ev' : SExpr → Option Val} (h : ∀ a v, ev a = some v → ev' a = some v) :
    ∀ (l : SExpr) {vs : List Val}, evalList ev l = some vs → evalList ev' l = some vs := by
  intro l
  induction l with
  | nil => intro vs h1; simpa [evalList] using h1
  | cons a rest _ ih =>
    intro vs h1
    simp only [evalList] at h1 ⊢
    cases hv : ev a with
    | none => simp [hv] at h1
    | some v =>
      cases hr : evalList ev rest with
      | none => simp [hv, hr] at h1
      | some vs' =>
        rw [h a v hv, ih hr]
        simpa [hv, hr] using h1
  | num _ => intro vs h1; simp [evalList] at h1
  | list _ _ => intro vs h1; simp [evalList] at h1
  | name _ => intro vs h1; simp [evalList] at h1
  | bin _ _ _ _ _ => intro vs h1; simp [evalList] at h1
  | ifx _ _ _ _ _ _ => intro vs h1; simp [evalList] at h1
  | index _ _ _ _ => intro vs h1; simp [evalList] at h1
  | call _ _ _ => intro vs h1; simp [evalList] at h1
  | letx _ _ _ _ _ => intro vs h1; simp [evalList] at h1
  | each _ _ _ _ _ _ _ => intro vs h1; simp [evalList] at h1
  | slice _ _ _ _ _ _ => intro vs h1; simp [evalList] at h1
  | withx _ _ _ _ => intro vs h1; simp [evalList] at h1
  | record _ _ _ => intro vs h1; simp [evalList] at h1
  | field _ _ _ => intro vs h1; simp [evalList] at h1
  | theNumber _ _ _ _ _ _ _ _ => intro vs h1; simp [evalList] at h1
  | thePower _ _ _ _ => intro vs h1; simp [evalList] at h1

theorem evalEach_mono {ev ev' : Int → Option Val} (h : ∀ i v, ev i = some v → ev' i = some v) :
    ∀ (n : Nat) (i : Int) {vs : List Val}, evalEach ev n i = some vs → evalEach ev' n i = some vs := by
  intro n
  induction n with
  | zero => intro i vs h1; simpa [evalEach] using h1
  | succ n ih =>
    intro i vs h1
    simp only [evalEach] at h1 ⊢
    cases hv : ev i with
    | none => simp [hv] at h1
    | some v =>
      cases hr : evalEach ev n (i + 1) with
      | none => simp [hv, hr] at h1
      | some vs' =>
        rw [h i v hv, ih (i + 1) hr]
        simpa [hv, hr] using h1

theorem firstWith_mono {ev ev' : Int → Option Val} (h : ∀ i v, ev i = some v → ev' i = some v) :
    ∀ (l : List Int) {v : Val}, firstWith ev l = some v → firstWith ev' l = some v := by
  intro l
  induction l with
  | nil => intro v h1; simp [firstWith] at h1
  | cons n rest ih =>
    intro v h1
    simp only [firstWith] at h1 ⊢
    cases hv : ev n with
    | none => simp [hv] at h1
    | some c =>
      rw [h n c hv]
      simp only [hv] at h1
      cases c with
      | bool t =>
        cases t with
        | true => simpa using h1
        | false => simp only at h1 ⊢; exact ih h1
      | _ => simp at h1

theorem evalSpec_mono (defs : List Def) : ∀ (fuel : Nat) {env : List (String × Val)} {e : SExpr} {v : Val},
    evalSpec defs fuel env e = some v → ∀ fuel', fuel ≤ fuel' → evalSpec defs fuel' env e = some v
  | 0, _, _, _, h, _, _ => by simp [evalSpec] at h
  | fuel + 1, env, e, v, h, fuel', le => by
    cases fuel' with
    | zero => omega
    | succ f' =>
      have ih : ∀ {env : List (String × Val)} {e : SExpr} {v : Val}, evalSpec defs fuel env e = some v → evalSpec defs f' env e = some v :=
        fun h => evalSpec_mono defs fuel h f' (by omega)
      cases e with
      | num n => simpa [evalSpec] using h
      | name x => simpa [evalSpec] using h
      | nil => simp [evalSpec] at h
      | cons _ _ => simp [evalSpec] at h
      | list items =>
        simp only [evalSpec] at h ⊢
        cases hl : evalList (evalSpec defs fuel env) items with
        | none => simp [hl] at h
        | some vs =>
          rw [evalList_mono (fun a v h => ih h) items hl]
          simpa [hl] using h
      | bin op a b =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs fuel env a with
        | none => simp [ha] at h
        | some x =>
          cases hb : evalSpec defs fuel env b with
          | none => simp [ha, hb] at h
          | some y => rw [ih ha, ih hb]; simpa [ha, hb] using h
      | index a i =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs fuel env a with
        | none => simp [ha] at h
        | some x =>
          cases hb : evalSpec defs fuel env i with
          | none => simp [ha, hb] at h
          | some y => rw [ih ha, ih hb]; simpa [ha, hb] using h
      | ifx c a b =>
        simp only [evalSpec] at h ⊢
        cases hc : evalSpec defs fuel env c with
        | none => simp [hc] at h
        | some cv =>
          rw [ih hc]
          simp only [hc] at h
          cases cv with
          | bool t =>
            cases t with
            | true => simp only at h ⊢; exact ih h
            | false => simp only at h ⊢; exact ih h
          | _ => simp at h
      | letx x e rest =>
        simp only [evalSpec] at h ⊢
        cases he : evalSpec defs fuel env e with
        | none => simp [he] at h
        | some v1 => rw [ih he]; simp only [he] at h; exact ih h
      | each e x a b =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs fuel env a with
        | none => simp [ha] at h
        | some va =>
          cases hb : evalSpec defs fuel env b with
          | none => simp [ha, hb] at h
          | some vb =>
            rw [ih ha, ih hb]
            simp only [ha, hb] at h
            cases va with
            | int lo =>
              cases vb with
              | int hi =>
                simp only at h ⊢
                cases hl : evalEach (fun i => evalSpec defs fuel ((x, .int i) :: env) e) (hi - lo).toNat lo with
                | none => simp [hl] at h
                | some vs => rw [evalEach_mono (fun i v h => ih h) _ _ hl]; simpa [hl] using h
              | _ => simp at h
            | _ => simp at h
      | slice a lo hi =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs fuel env a with
        | none => simp [ha] at h
        | some va =>
          cases hl : evalSpec defs fuel env lo with
          | none => simp [ha, hl] at h
          | some vl =>
            cases hh : evalSpec defs fuel env hi with
            | none => simp [ha, hl, hh] at h
            | some vh => rw [ih ha, ih hl, ih hh]; simpa [ha, hl, hh] using h
      | withx a puts =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs fuel env a with
        | none => simp [ha] at h
        | some va =>
          cases hp : evalList (evalSpec defs fuel env) puts with
          | none => simp [ha, hp] at h
          | some ps => rw [ih ha, evalList_mono (fun a v h => ih h) puts hp]; simpa [ha, hp] using h
      | record names items =>
        simp only [evalSpec] at h ⊢
        cases hl : evalList (evalSpec defs fuel env) items with
        | none => simp [hl] at h
        | some vs => rw [evalList_mono (fun a v h => ih h) items hl]; simpa [hl] using h
      | field e x =>
        simp only [evalSpec] at h ⊢
        cases he : evalSpec defs fuel env e with
        | none => simp [he] at h
        | some ve => rw [ih he]; simpa [he] using h
      | theNumber greatest x a b cond =>
        simp only [evalSpec] at h ⊢
        cases ha : evalSpec defs fuel env a with
        | none => simp [ha] at h
        | some va =>
          cases hb : evalSpec defs fuel env b with
          | none => simp [ha, hb] at h
          | some vb =>
            rw [ih ha, ih hb]
            simp only [ha, hb] at h
            cases va with
            | int lo =>
              cases vb with
              | int hi => simp only at h ⊢; exact firstWith_mono (fun i v h => ih h) _ h
              | _ => simp at h
            | _ => simp at h
      | thePower greatest x cond =>
        simp only [evalSpec] at h ⊢
        exact firstWith_mono (fun i v h => ih h) _ h
      | call f args =>
        simp only [evalSpec] at h ⊢
        cases hl : evalList (evalSpec defs fuel env) args with
        | none => simp [hl] at h
        | some vs =>
          rw [evalList_mono (fun a v h => ih h) args hl]
          simp only [hl] at h
          simp only
          split at h
          next hlen => rw [if_pos hlen]; exact h
          next hlen =>
            rw [if_neg hlen]
            split at h
            next ho => rw [if_pos ho]; exact h
            next ho =>
              rw [if_neg ho]
              cases hd : findDef defs f with
              | none => simp [hd] at h
              | some d =>
                simp only [hd] at h ⊢
                split at h
                next hp => rw [if_pos hp]; exact ih h
                next => contradiction

theorem Value.unique {defs : List Def} {env : List (String × Val)} {e : SExpr} {v v' : Val}
    (h : Value defs env e v) (h' : Value defs env e v') : v = v' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have a := evalSpec_mono defs f hf (max f f') (Nat.le_max_left _ _)
  have b := evalSpec_mono defs f' hf' (max f f') (Nat.le_max_right _ _)
  rw [a] at b
  injection b

theorem CallValue.unique {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {c : SCall} {x y : Val}
    (hx : CallValue ctx s0 ρ c x) (hy : CallValue ctx s0 ρ c y) : x = y := by
  unfold CallValue at hx hy
  cases h : findDef ctx.defs c.f with
  | none => simp [h] at hx
  | some d => simp [h] at hx hy; exact Value.unique hx hy

/-- The things a definition is used with have these values. -/
def Values (defs : List Def) (env : List (String × Val)) (l : SExpr) (vs : List Val) : Prop :=
  ∃ fuel, evalList (evalSpec defs fuel env) l = some vs

theorem Values.at_least {defs : List Def} {env : List (String × Val)} {l : SExpr} {vs : List Val} {fuel fuel' : Nat}
    (h : evalList (evalSpec defs fuel env) l = some vs) (le : fuel ≤ fuel') : evalList (evalSpec defs fuel' env) l = some vs :=
  evalList_mono (fun _ _ h => evalSpec_mono defs fuel h fuel' le) l h

theorem Values.unique {defs : List Def} {env : List (String × Val)} {l : SExpr} {vs vs' : List Val}
    (h : Values defs env l vs) (h' : Values defs env l vs') : vs = vs' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have a := Values.at_least hf (Nat.le_max_left f f')
  have b := Values.at_least hf' (Nat.le_max_right f f')
  rw [a] at b
  injection b

theorem knownValue_mem : ∀ {facts : List SFact} {c : SCall} {v : Row}, knownValue facts c = some v → SFact.value c v ∈ facts
  | [], _, _, h => by simp [knownValue] at h
  | .same _ _ :: more, c, v, h => by
    simp only [knownValue] at h
    exact List.mem_cons_of_mem _ (knownValue_mem h)
  | .neq _ :: more, c, v, h => by
    simp only [knownValue] at h
    exact List.mem_cons_of_mem _ (knownValue_mem h)
  | .definedNat _ _ :: more, c, v, h => by
    simp only [knownValue] at h
    exact List.mem_cons_of_mem _ (knownValue_mem h)
  | .value c' v' :: more, c, v, h => by
    simp only [knownValue] at h
    split at h
    next e =>
      injection h with h
      have e' : c' = c := by simpa using e
      subst e' h
      exact List.mem_cons_self ..
    next => exact List.mem_cons_of_mem _ (knownValue_mem h)

theorem Val.bytes_inj {bs1 bs2 : List Nat} (h : Val.bytes bs1 = Val.bytes bs2) : bs1 = bs2 := by
  simp only [Val.bytes, Val.list.injEq] at h
  have hlen : bs1.length = bs2.length := by
    have := congrArg List.length h
    simpa using this
  apply List.ext_getElem hlen
  intro i h1 h2
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
             Option.map_some, Option.some.injEq, Val.int.injEq, Int.natCast_inj] at this
  exact this

theorem mutCallBytes_eq {defs : List Def} {f : String} {args : List Val} {d : Def} {bs : List Nat}
    (hd : findDef defs f = some d) (hv : Value defs (d.params.zip args) d.body (.bytes bs)) :
    mutCallBytes defs f args = bs := by
  have hex : ∃ bs' : List Nat, Value defs (d.params.zip args) d.body (.bytes bs') := ⟨bs, hv⟩
  simp only [mutCallBytes, hd, dif_pos hex]
  exact Val.bytes_inj (Value.unique hex.choose_spec hv)

/-- Every valid mutable byte-list `SVal` denotes a byte list `.bytes bs` of exact length `n` with bytes `< 256`. -/
theorem SVal.mut_bytes {ctx : Ctx} {s0 : State} {ρ : Nat → Int} : ∀ {mv : SVal} {n : Nat},
    mutValLen ctx mv = some n → mv.valid ctx s0 ρ →
    ∃ bs : List Nat, bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧ semv ctx s0 ρ mv = .bytes bs
  | .inRun w, n, hl, _ => by
    simp only [mutValLen] at hl
    cases ho : ctx.contract.outs[w]? with
    | none => simp [ho] at hl
    | some p =>
      rcases p with ⟨nm, base, n'⟩
      simp only [ho, Option.map_some, Option.some.injEq] at hl
      subst hl
      refine ⟨(List.range n').map fun k => (s0.mem (s0.reg base + k)).val, by simp, ?_, ?_⟩
      · intro b hb
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
        exact (s0.mem _).isLt
      · simp [semv, ho]
  | .mutCall len f args, n, hl, hv => by
    simp only [mutValLen, Option.some.injEq] at hl; subst hl
    simp only [SVal.valid] at hv
    obtain ⟨_, hfd⟩ := hv
    cases hd : findDef ctx.defs f with
    | none => simp [hd] at hfd
    | some d =>
      simp only [hd] at hfd
      obtain ⟨_, bs, hlen, hlt, hval⟩ := hfd
      exact ⟨bs, hlen, hlt, by simp only [semv, mutCallBytes_eq hd hval]⟩
  | .put base o v _, n, hl, hv => by
    simp only [mutValLen] at hl
    simp only [SVal.valid, hl] at hv
    obtain ⟨hvb, ho0, holt, hv0, hvlt⟩ := hv
    obtain ⟨bs0, hlen0, hlt0, hsem0⟩ := SVal.mut_bytes hl hvb
    refine ⟨bs0.set (ev ρ o).toNat (ev ρ v).toNat, by simp [hlen0], ?_, ?_⟩
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      by_cases hEq : i = (ev ρ o).toNat
      · subst hEq
        rw [List.getElem_set_self]
        omega
      · rw [List.getElem_set_ne (Ne.symm hEq)]
        exact hlt0 _ (List.getElem_mem _)
    · simp only [semv, hsem0, Val.bytes]
      congr 1
      rw [List.map_set, Int.toNat_of_nonneg hv0]

theorem mutValLen_eq {ctx : Ctx} : ∀ {mv : SVal} {n1 n2 : Nat},
    mutValLen ctx mv = some n1 → mutValLen ctx mv = some n2 → n1 = n2 := by
  intro _ _ _ h1 h2; rw [h1] at h2; exact Option.some.inj h2

/-- Trace-cleanliness semantics of byte `k` in a mutable byte-list `SVal` with base cleanliness `bc` under `ρ`. -/
def mutValClean (bc : Bool) (ρ : Nat → Int) : SVal → Nat → Bool
  | .inRun _, _ => bc
  | .mutCall _ _ _, _ => bc
  | .put base o _ cl, k =>
    if (ev ρ o).toNat == k then cl else mutValClean bc ρ base k
  | _, _ => false

theorem mutValClean_agree {bc : Bool} {n : Nat} {ρ ρ' : Nat → Int} :
    ∀ {mv : SVal}, mv.bounded n → Agree n ρ ρ' → ∀ k, mutValClean bc ρ' mv k = mutValClean bc ρ mv k
  | .inRun _, _, _, _ => rfl
  | .mutCall _ _ _, _, _, _ => rfl
  | .put base o _ _, hb, ag, k => by
    simp only [mutValClean, ev_agree hb.2.1 ag, mutValClean_agree hb.1 ag k]
  | .lin _, _, _, _ | .region _, _, _, _ | .slice _ _ _, _, _, _ | .bool _, _, _, _ | .seq _ _ _ _, _, _, _ => rfl

theorem mutAllClean_sound {bc : Bool} {ρ : Nat → Int} :
    ∀ {mv : SVal}, mutAllClean bc mv = true → ∀ k, mutValClean bc ρ mv k = true
  | .inRun _, h, _ => h
  | .mutCall _ _ _, h, _ => h
  | .put base o v cl, h, k => by
    simp only [mutAllClean, Bool.and_eq_true] at h
    simp only [mutValClean]
    split
    · exact h.1
    · exact mutAllClean_sound h.2 k
  | .lin _, h, _ | .region _, h, _ | .slice _ _ _, h, _ | .bool _, h, _ | .seq _ _ _ _, h, _ => by simp [mutAllClean] at h

theorem setMutPutClean_len (ctx : Ctx) (c : Bool) : ∀ mv, mutValLen ctx (setMutPutClean c mv) = mutValLen ctx mv
  | .put base _ _ _ => setMutPutClean_len ctx c base
  | .lin _ | .region _ | .slice _ _ _ | .bool _ | .seq _ _ _ _ | .inRun _ | .mutCall _ _ _ => rfl

theorem setMutPutClean_bounded {n : Nat} (c : Bool) : ∀ {mv : SVal}, mv.bounded n → (setMutPutClean c mv).bounded n
  | .put base _ _ _, hb => ⟨setMutPutClean_bounded c hb.1, hb.2.1, hb.2.2⟩
  | .lin _, hb | .region _, hb | .slice _ _ _, hb | .bool _, hb | .seq _ _ _ _, hb | .inRun _, hb | .mutCall _ _ _, hb => hb

theorem setMutPutClean_semv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (c : Bool) :
    ∀ mv, semv ctx s0 ρ (setMutPutClean c mv) = semv ctx s0 ρ mv
  | .put base o v _ => by simp only [setMutPutClean, semv, setMutPutClean_semv ctx s0 ρ c base]
  | .lin _ | .region _ | .slice _ _ _ | .bool _ | .seq _ _ _ _ | .inRun _ | .mutCall _ _ _ => rfl

theorem setMutPutClean_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} (c : Bool) :
    ∀ {mv : SVal}, mv.valid ctx s0 ρ → (setMutPutClean c mv).valid ctx s0 ρ
  | .put base o v _, hv => by
    simp only [setMutPutClean, SVal.valid, setMutPutClean_len] at hv ⊢
    exact ⟨setMutPutClean_valid c hv.1, hv.2⟩
  | .lin _, hv | .region _, hv | .slice _ _ _, hv | .bool _, hv | .seq _ _ _ _, hv | .inRun _, hv | .mutCall _ _ _, hv => hv

theorem setMutPutClean_false_clean (ρ : Nat → Int) : ∀ mv k, mutValClean false ρ (setMutPutClean false mv) k = false
  | .put base o _ _, k => by
    simp only [setMutPutClean, mutValClean]
    split
    · rfl
    · exact setMutPutClean_false_clean ρ base k
  | .inRun _, _ | .mutCall _ _ _, _ | .lin _, _ | .region _, _ | .slice _ _ _, _ | .bool _, _ | .seq _ _ _ _, _ => rfl

/-- Every mutable byte-list `SVal` in `muts` has clean bytes clear in concrete memory marks `m`. -/
def MutsMarksOk (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (muts : List (MutKey × (SVal × Bool))) (m : Nat → Bool) : Prop :=
  ∀ k mv bc, (k, (mv, bc)) ∈ muts →
    ∃ base n, k.loc ctx s0 base n ∧
      ∀ i, i < n → mutValClean bc ρ mv i = true → m (base + i) = false

/-- Every `quiet` `mut` clause at place `pl` has all bytes of that run clear in concrete memory marks `m`. -/
def PlaceMutMarksOk (ctx : Ctx) (pl : Place) (s0 : State) (m : Nat → Bool) : Prop :=
  ∀ nm e q, (nm, e, q) ∈ pl.muts → q = true →
    ∀ (w : Nat) r n, findOutNamed nm ctx.contract.outs 0 = some (w, n) →
      ctx.contract.outs[w]? = some (nm, r, n) →
      ∀ k, k < n → m (s0.reg r + k) = false

theorem MutsMarksOk.nil {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {m : Nat → Bool} :
    MutsMarksOk ctx s0 ρ [] m := fun _ _ _ h => nomatch h

theorem MutsMarksOk.sub {ctx : Ctx} {s0 : State} {ρ : Nat → Int}
    {muts muts' : List (MutKey × (SVal × Bool))} {m : Nat → Bool}
    (hsub : ∀ k mv bc, (k, (mv, bc)) ∈ muts' → (k, (mv, bc)) ∈ muts)
    (Mm : MutsMarksOk ctx s0 ρ muts m) :
    MutsMarksOk ctx s0 ρ muts' m :=
  fun k mv bc hm => Mm k mv bc (hsub k mv bc hm)

theorem MutsMarksOk.agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {muts : List (MutKey × (SVal × Bool))} {m : Nat → Bool}
    (hb : ∀ k mv bc, (k, (mv, bc)) ∈ muts → mv.bounded n) (ag : Agree n ρ ρ') (Mm : MutsMarksOk ctx s0 ρ muts m) :
    MutsMarksOk ctx s0 ρ' muts m := by
  intro k mv bc hm
  obtain ⟨base, sz, hloc, hk⟩ := Mm k mv bc hm
  exact ⟨base, sz, hloc, fun i hlt hc => hk i hlt (by rw [← mutValClean_agree (hb k mv bc hm) ag i]; exact hc)⟩

theorem MutsMarksOk.disjointStore {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {muts : List (MutKey × (SVal × Bool))} {m : Nat → Bool}
    {ad sz : Nat} {b : Bool} (Mm : MutsMarksOk ctx s0 ρ muts m)
    (hdisj : ∀ k mv bc base n, (k, (mv, bc)) ∈ muts → k.loc ctx s0 base n →
      ad + sz ≤ base ∨ base + n ≤ ad) :
    MutsMarksOk ctx s0 ρ muts (markBytes m ad sz b) := by
  intro k mv bc hm
  obtain ⟨base, n, hloc, hk⟩ := Mm k mv bc hm
  have hd := hdisj k mv bc base n hm hloc
  refine ⟨base, n, hloc, fun i hlt hc => ?_⟩
  unfold markBytes
  rw [if_neg (by omega)]
  exact hk i hlt hc

/-- Single-step effect of a verified statement on `muts` and memory marks. -/
def MutMarkEffect (ctx : Ctx) (s0 : State) (perm : Perm) (bind : Bind) (stmt : Stmt) (storeClean : Bool)
    (ρ : Nat → Int) (s : Sym) (st : State) (ρ' : Nat → Int) (s' : Sym) : Prop :=
  ((∀ k mv bc, (k, (mv, bc)) ∈ s'.muts → (k, (mv, bc)) ∈ s.muts) ∧ ∀ f args v vs sz,
    stmtParts stmt = some (.call f args, v) → placeWidth stmt = some sz → values perm bind st args = some vs →
    ∀ k mv bc base n, (k, (mv, bc)) ∈ s'.muts → k.loc ctx s0 base n →
      sumList vs % M64 + sz ≤ base ∨ base + n ≤ sumList vs % M64) ∨
  (∃ f args v vs sz,
    stmt = .set (.call f args) v ∧ memSize f = some sz ∧ values perm bind st args = some vs ∧
    ∀ m b, (storeClean = true → b = false) → MutsMarksOk ctx s0 ρ s.muts m →
      MutsMarksOk ctx s0 ρ' s'.muts (markBytes m (sumList vs % M64) sz b))

mutual
theorem mutArgPlainEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List Row}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : SVal}, mutArgPlainEq facts a b = true → semv ctx s0 ρ a = semv ctx s0 ρ b
  | .lin r1, .lin r2, h => by
    simp only [mutArgPlainEq, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with rfl | ⟨h1, h2⟩
    · rfl
    · have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf
      simp only [ev_sub] at p1 p2
      simp only [semv]; congr 1; omega
  | .region k1, .region k2, h => by
    simp only [mutArgPlainEq, beq_iff_eq] at h; subst h; rfl
  | .slice k1 o1 l1, .slice k2 o2 l2, h => by
    simp only [mutArgPlainEq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨rfl, ho⟩, hl⟩ := h
    have eo : ev ρ o1 = ev ρ o2 := by
      rcases ho with rfl | ⟨h1, h2⟩; · rfl
      · have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf; simp only [ev_sub] at p1 p2; omega
    have el : ev ρ l1 = ev ρ l2 := by
      rcases hl with rfl | ⟨h1, h2⟩; · rfl
      · have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf; simp only [ev_sub] at p1 p2; omega
    simp only [semv, eo, el]
  | .bool b1, .bool b2, h => by
    simp only [mutArgPlainEq, beq_iff_eq] at h; subst h; rfl
  | .inRun w1, .inRun w2, h => by
    simp only [mutArgPlainEq, beq_iff_eq] at h; subst h; rfl
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2, h => by
    simp only [mutArgPlainEq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, ha⟩ := h
    simp only [semv, @mutArgsPlainEq_sound ctx s0 ρ facts hf a1 a2 ha]
  | .put b1 o1 v1 _, .put b2 o2 v2 _, h => by
    simp only [mutArgPlainEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hb, ho⟩, hv⟩ := h
    have eb := @mutArgPlainEq_sound ctx s0 ρ facts hf b1 b2 hb
    have eo : ev ρ o1 = ev ρ o2 := by
      rcases ho with rfl | ⟨h1, h2⟩; · rfl
      · have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf; simp only [ev_sub] at p1 p2; omega
    have ev' : ev ρ v1 = ev ρ v2 := by
      rcases hv with rfl | ⟨h1, h2⟩; · rfl
      · have p1 := plain_sound h1 ρ hf; have p2 := plain_sound h2 ρ hf; simp only [ev_sub] at p1 p2; omega
    simp only [semv, eb, eo, ev']
  | .seq n1 f1 a1 e1, .seq n2 f2 a2 e2, h => by
    simp only [mutArgPlainEq, beq_iff_eq] at h; rw [h]
  | .lin _, .region _, h | .lin _, .slice _ _ _, h | .lin _, .bool _, h | .lin _, .seq _ _ _ _, h | .lin _, .inRun _, h | .lin _, .put _ _ _ _, h | .lin _, .mutCall _ _ _, h
  | .region _, .lin _, h | .region _, .slice _ _ _, h | .region _, .bool _, h | .region _, .seq _ _ _ _, h | .region _, .inRun _, h | .region _, .put _ _ _ _, h | .region _, .mutCall _ _ _, h
  | .slice _ _ _, .lin _, h | .slice _ _ _, .region _, h | .slice _ _ _, .bool _, h | .slice _ _ _, .seq _ _ _ _, h | .slice _ _ _, .inRun _, h | .slice _ _ _, .put _ _ _ _, h | .slice _ _ _, .mutCall _ _ _, h
  | .bool _, .lin _, h | .bool _, .region _, h | .bool _, .slice _ _ _, h | .bool _, .seq _ _ _ _, h | .bool _, .inRun _, h | .bool _, .put _ _ _ _, h | .bool _, .mutCall _ _ _, h
  | .seq _ _ _ _, .lin _, h | .seq _ _ _ _, .region _, h | .seq _ _ _ _, .slice _ _ _, h | .seq _ _ _ _, .bool _, h | .seq _ _ _ _, .inRun _, h | .seq _ _ _ _, .put _ _ _ _, h | .seq _ _ _ _, .mutCall _ _ _, h
  | .inRun _, .lin _, h | .inRun _, .region _, h | .inRun _, .slice _ _ _, h | .inRun _, .bool _, h | .inRun _, .seq _ _ _ _, h | .inRun _, .put _ _ _ _, h | .inRun _, .mutCall _ _ _, h
  | .put _ _ _ _, .lin _, h | .put _ _ _ _, .region _, h | .put _ _ _ _, .slice _ _ _, h | .put _ _ _ _, .bool _, h | .put _ _ _ _, .seq _ _ _ _, h | .put _ _ _ _, .inRun _, h | .put _ _ _ _, .mutCall _ _ _, h
  | .mutCall _ _ _, .lin _, h | .mutCall _ _ _, .region _, h | .mutCall _ _ _, .slice _ _ _, h | .mutCall _ _ _, .bool _, h | .mutCall _ _ _, .seq _ _ _ _, h | .mutCall _ _ _, .inRun _, h | .mutCall _ _ _, .put _ _ _ _, h => by
    simp [mutArgPlainEq] at h

theorem mutArgsPlainEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List Row}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : List SVal}, mutArgsPlainEq facts a b = true → semvList ctx s0 ρ a = semvList ctx s0 ρ b
  | [], [], _ => rfl
  | a :: ra, b :: rb, h => by
    simp only [mutArgsPlainEq, Bool.and_eq_true] at h
    simp only [semvList, @mutArgPlainEq_sound ctx s0 ρ facts hf a b h.1, @mutArgsPlainEq_sound ctx s0 ρ facts hf ra rb h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mutArgsPlainEq] at h
end

mutual
theorem mutArgEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List Row}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : SVal} {items rest : Items},
      mutArgEq facts a b items = .ok ((), rest) → semv ctx s0 ρ a = semv ctx s0 ρ b
  | .lin r1, .lin r2, _, _, h => by
    unfold mutArgEq at h
    obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
    have p1 := entail_sound h1 ρ hf; have p2 := entail_sound h2 ρ hf
    simp only [ev_sub] at p1 p2
    simp only [semv]; congr 1; omega
  | .region k1, .region k2, _, _, h => by
    unfold mutArgEq at h
    by_cases he : (k1 == k2) = true
    · have : k1 = k2 := by simpa using he
      subst this; rfl
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
  | .slice k1 o1 l1, .slice k2 o2 l2, _, _, h => by
    unfold mutArgEq at h
    by_cases hne : (k1 != k2) = true
    · simp only [hne, ↓reduceIte] at h; exact (refuse_ok h).elim
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have hk : k1 = k2 := by simpa using hne
    subst hk
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h; obtain ⟨_, _, h2, h⟩ := V.bind_ok h
    obtain ⟨_, _, h3, h4⟩ := V.bind_ok h
    have p1 := entail_sound h1 ρ hf; have p2 := entail_sound h2 ρ hf
    have p3 := entail_sound h3 ρ hf; have p4 := entail_sound h4 ρ hf
    simp only [ev_sub] at p1 p2 p3 p4
    have eo : ev ρ o1 = ev ρ o2 := by omega
    have el : ev ρ l1 = ev ρ l2 := by omega
    simp only [semv, eo, el]
  | .bool b1, .bool b2, _, _, h => by
    unfold mutArgEq at h
    by_cases he : (b1 == b2) = true
    · have : b1 = b2 := by simpa using he
      subst this; rfl
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
  | .inRun w1, .inRun w2, _, _, h => by
    unfold mutArgEq at h
    by_cases he : (w1 == w2) = true
    · have : w1 = w2 := by simpa using he
      subst this; rfl
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
  | .mutCall n1 f1 a1, .mutCall n2 f2 a2, _, _, h => by
    unfold mutArgEq at h
    by_cases he : (n1 == n2 && f1 == f2) = true
    · simp only [he, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [semv, @mutArgsEq_sound ctx s0 ρ facts hf a1 a2 _ _ h]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
  | .put b1 o1 v1 _, .put b2 o2 v2 _, _, _, h => by
    unfold mutArgEq at h
    obtain ⟨_, _, hb, h⟩ := V.bind_ok h
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h; obtain ⟨_, _, h2, h⟩ := V.bind_ok h
    obtain ⟨_, _, h3, h4⟩ := V.bind_ok h
    have eb := @mutArgEq_sound ctx s0 ρ facts hf b1 b2 _ _ hb
    have p1 := entail_sound h1 ρ hf; have p2 := entail_sound h2 ρ hf
    have p3 := entail_sound h3 ρ hf; have p4 := entail_sound h4 ρ hf
    simp only [ev_sub] at p1 p2 p3 p4
    have eo : ev ρ o1 = ev ρ o2 := by omega
    have ev' : ev ρ v1 = ev ρ v2 := by omega
    simp only [semv, eb, eo, ev']
  | .seq n1 f1 a1 e1, .seq n2 f2 a2 e2, _, _, h => by
    unfold mutArgEq at h
    by_cases he : (SVal.seq n1 f1 a1 e1 == SVal.seq n2 f2 a2 e2) = true
    · rw [beq_iff_eq.mp he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim
  | .lin _, .region _, _, _, h | .lin _, .slice _ _ _, _, _, h | .lin _, .bool _, _, _, h | .lin _, .seq _ _ _ _, _, _, h | .lin _, .inRun _, _, _, h | .lin _, .put _ _ _ _, _, _, h | .lin _, .mutCall _ _ _, _, _, h
  | .region _, .lin _, _, _, h | .region _, .slice _ _ _, _, _, h | .region _, .bool _, _, _, h | .region _, .seq _ _ _ _, _, _, h | .region _, .inRun _, _, _, h | .region _, .put _ _ _ _, _, _, h | .region _, .mutCall _ _ _, _, _, h
  | .slice _ _ _, .lin _, _, _, h | .slice _ _ _, .region _, _, _, h | .slice _ _ _, .bool _, _, _, h | .slice _ _ _, .seq _ _ _ _, _, _, h | .slice _ _ _, .inRun _, _, _, h | .slice _ _ _, .put _ _ _ _, _, _, h | .slice _ _ _, .mutCall _ _ _, _, _, h
  | .bool _, .lin _, _, _, h | .bool _, .region _, _, _, h | .bool _, .slice _ _ _, _, _, h | .bool _, .seq _ _ _ _, _, _, h | .bool _, .inRun _, _, _, h | .bool _, .put _ _ _ _, _, _, h | .bool _, .mutCall _ _ _, _, _, h
  | .seq _ _ _ _, .lin _, _, _, h | .seq _ _ _ _, .region _, _, _, h | .seq _ _ _ _, .slice _ _ _, _, _, h | .seq _ _ _ _, .bool _, _, _, h | .seq _ _ _ _, .inRun _, _, _, h | .seq _ _ _ _, .put _ _ _ _, _, _, h | .seq _ _ _ _, .mutCall _ _ _, _, _, h
  | .inRun _, .lin _, _, _, h | .inRun _, .region _, _, _, h | .inRun _, .slice _ _ _, _, _, h | .inRun _, .bool _, _, _, h | .inRun _, .seq _ _ _ _, _, _, h | .inRun _, .put _ _ _ _, _, _, h | .inRun _, .mutCall _ _ _, _, _, h
  | .put _ _ _ _, .lin _, _, _, h | .put _ _ _ _, .region _, _, _, h | .put _ _ _ _, .slice _ _ _, _, _, h | .put _ _ _ _, .bool _, _, _, h | .put _ _ _ _, .seq _ _ _ _, _, _, h | .put _ _ _ _, .inRun _, _, _, h | .put _ _ _ _, .mutCall _ _ _, _, _, h
  | .mutCall _ _ _, .lin _, _, _, h | .mutCall _ _ _, .region _, _, _, h | .mutCall _ _ _, .slice _ _ _, _, _, h | .mutCall _ _ _, .bool _, _, _, h | .mutCall _ _ _, .seq _ _ _ _, _, _, h | .mutCall _ _ _, .inRun _, _, _, h | .mutCall _ _ _, .put _ _ _ _, _, _, h => by
    unfold mutArgEq at h; simp at h; exact (refuse_ok h).elim

theorem mutArgsEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : List Row}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : List SVal} {items rest : Items},
      mutArgsEq facts a b items = .ok ((), rest) → semvList ctx s0 ρ a = semvList ctx s0 ρ b
  | [], [], _, _, _ => rfl
  | a :: ra, b :: rb, _, _, h => by
    unfold mutArgsEq at h
    obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
    simp only [semvList, @mutArgEq_sound ctx s0 ρ facts hf a b _ _ h1, @mutArgsEq_sound ctx s0 ρ facts hf ra rb _ _ h2]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by unfold mutArgsEq at h; exact (refuse_ok h).elim
end

end Ode
