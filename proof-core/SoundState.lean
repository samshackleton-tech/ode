import SoundWord
import SoundMem
import SoundRuns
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

theorem bounded_wrapBy {n : Nat} {x : Row} {m : Int} (hx : bounded n x) : bounded n (wrapBy x m).2.1 := by
  unfold wrapBy; split
  · simp [bounded, List.length_map]; exact hx
  · exact hx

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
  | .slice _ off len | .inSlice _ off len => Ode.bounded n off ∧ Ode.bounded n len
  | .put base o v => base.bounded n ∧ Ode.bounded n o ∧ Ode.bounded n v
  | .mutCall _ _ args | .made _ args _ _ _ _ => SVal.boundedList n args
  | .items l => SVal.boundedList n l
  | _ => True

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

def SCall.bounded (n : Nat) (c : SCall) : Prop := ∀ v ∈ c.args, v.bounded n

def SFact.bounded (n : Nat) : SFact → Prop
  | .same a b => a.bounded n ∧ b.bounded n
  | .value c v => c.bounded n ∧ Ode.bounded n v
  | .neq r => Ode.bounded n r
  | .definedNat c _ | .number c => c.bounded n

def Key.wf (n t : Nat) : Key → Prop
  | .num r => bounded n r
  | .counter r => bounded n r
  | .word w => (∀ i ∈ w.ts.map Prod.fst, i < t) ∧ bounded n w.row
  | .words ids => ∀ i ∈ ids, i < t
  | .wbytes ids => ∀ i ∈ ids, i < t
  | .span _ off len => bounded n off ∧ bounded n len

theorem Tab.size_eq_length (t : Tab) : t.size = t.list.length := by
  simp [Tab.size, Tab.list]

/-- What is known of a number that is no row speaks only of unknowns in use (`n` of them) and of terms of
the table (`t` of them). -/
def Known.wf (n t : Nat) : Known → Prop
  | .bin _ v x y => v < n ∧ bounded n x ∧ bounded n y
  | .held _ keys ids => (∀ k ∈ keys, k.wf n t) ∧ ∀ i ∈ ids, i < t
  | .div x _ q => bounded n x ∧ q + 1 < n
  | .word32 _ hi => hi ≤ n
  | .rotr v x _ => v < n ∧ bounded n x
  | .termVal v id => v < n ∧ id < t

/-- The table of words is in order: a term stands after the terms it is made of; the rows of its terms
speak of unknowns in use; each known vector register has four or sixteen lanes in the table. -/
structure WordsWF (s : Sym) : Prop where
  table : WFT s.terms
  atoms : ∀ (j : Nat) (r : Row), s.terms[j]? = some (Node.atom r) → bounded s.nvars r
  vec : ∀ x ids, s.vec.lookup x = some ids → (ids.length = 4 ∨ ids.length = 16) ∧ ∀ i ∈ ids, i < s.terms.length
  rotrs : ∀ (j a n : Nat), s.terms[j]? = some (Node.shift .rotr a n) → n ≤ 32

/-- A machine has sixteen general registers at least. -/
theorem Ctx.nreg_ge (ctx : Ctx) : 16 ≤ ctx.nreg := by
  unfold Ctx.nreg Contract.regs
  split <;> decide

/-- A register of the first sixteen is a register of the function's machine. -/
theorem Ctx.lt_nreg (ctx : Ctx) {r : Nat} (h : r < 16) : r < ctx.nreg := Nat.lt_of_lt_of_le h ctx.nreg_ge

theorem Ctx.rsp_lt (ctx : Ctx) : RSP < ctx.nreg := ctx.lt_nreg (by decide)

def Says.wf (n t : Nat) : Says → Prop
  | .num r => bounded n r
  | .words ids => ∀ i ∈ ids, i < t
  | .value v start => v.bounded n ∧ bounded n start
  | .made l by_ start => (∀ nv ∈ l.env, nv.2.bounded n) ∧ (∀ f args, by_ = some (f, args) → ∀ v ∈ args, v.bounded n) ∧ bounded n start

structure Piece.wf (n t : Nat) (p : Piece) : Prop where
  lo : bounded n p.lo
  len : bounded n p.len
  says : ∀ x ∈ p.says, x.wf n t

def EnvB (n : Nat) (env : List (String × SVal)) : Prop := ∀ nv ∈ env, nv.2.bounded n

/-- The verifier's state speaks only of unknowns in use. (`ctx` is here for the count of the machine's
registers alone.) -/
structure WF (ctx : Ctx) (s : Sym) : Prop where
  regs : ctx.nreg ≤ s.nvars               -- (the registers at entry)
  reg : ∀ r, r < ctx.nreg → bounded s.nvars (s.reg r)
  zf : s.zf.bounded s.nvars
  cf : s.cf.bounded s.nvars
  facts : ∀ f ∈ s.facts, bounded s.nvars f
  spans : ∀ v src o w, (v, src, o, w) ∈ s.spans → v < s.nvars ∧ src.bounded s.nvars ∧ bounded s.nvars o
  spec : ∀ f ∈ s.spec, f.bounded s.nvars
  words : WordsWF s
  known : ∀ k ∈ s.known, k.wf s.nvars s.terms.length
  pieces : ∀ p ∈ s.mem, p.wf s.nvars s.terms.length
  choices : ∀ c ∈ s.choices, EnvB s.nvars c.env

/-! ## What the verifier's state says -/

/-- Word `k` from the address that register `r` held at entry, as memory held it then. -/
def inpOf (_ctx : Ctx) (s0 : State) (r k : Nat) : Nat := load s0.mem (s0.reg r + 4 * k) 4

/-- Known words agree with the machine's vector registers. -/
structure WordFacts (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (terms : List Node)
    (vectors : List (Nat × List Nat)) (reg : Nat → Nat → Nat) : Prop where
  vec : ∀ x ids, vectors.lookup x = some ids → ∀ k, k < ids.length → reg x k = den (inpOf ctx s0) ρ terms (ids.getD k 0)

abbrev VecOk (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) : Prop :=
  WordFacts ctx s0 ρ s.terms s.vec st.vec

/-- The four bytes of each word, the lowest first (as `ofWords` of the account gives them). -/
def wordBytes : List Nat → List Val
  | [] => []
  | w :: rest => .int (w % 256 : Nat) :: .int (w / 256 % 256 : Nat) :: .int (w / 65536 % 256 : Nat) :: .int (w / 16777216 % 256 : Nat) :: wordBytes rest

/-- The word that a sum is. -/
def WordSum.val (g : Nat → Nat) (ρ : Nat → Int) (w : WordSum) : Nat := (sumTerms g w.ts + (ev ρ w.row % W32i).toNat) % W32

/-- What a thing a definition is used with stands for: a value of the account. -/
noncomputable def Key.val (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : Key → Val
  | .num r => .int (ev ρ r)
  | .counter r => .int ((ev ρ r).toNat % 2 ^ 64 : Nat)
  | .word w => .int (w.val (den (inpOf ctx s0) ρ T) ρ : Nat)
  | .words ids => .list (ids.map fun i => Val.int (den (inpOf ctx s0) ρ T i : Nat))
  | .wbytes ids => .list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ T i))
  | .span r off len => .list ((List.range (ev ρ len).toNat).map fun k => Val.int (s0.mem (s0.reg r + (ev ρ off).toNat + k)))

/-- What is known of a number that is no row is so. -/
@[simp] abbrev KnownBinOp.eval : KnownBinOp → Nat → Nat → Nat
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .xor, a, b => a ^^^ b
  | .mul64, a, b => (a * b) % M64

def Known.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) : Known → Prop
  | .bin op v x y => 0 ≤ ev ρ x ∧ 0 ≤ ev ρ y ∧ ρ v = ((op.eval (ev ρ x).toNat (ev ρ y).toNat : Nat) : Int)
  | .held f keys ids => ∃ d, findDef ctx.defs f = some d ∧ d.params.length = keys.length ∧
      Value ctx.defs (d.params.zip (keys.map (Key.val ctx s0 ρ T))) d.body (.list (wordBytes (ids.map fun i => den (inpOf ctx s0) ρ T i)))
  | .div x m q => 0 < m → ρ q = ev ρ x / m ∧ ρ (q + 1) = ev ρ x % m
  | .word32 lo hi => ∀ v, lo ≤ v → v < hi → 0 ≤ ρ v ∧ ρ v < W32i
  | .rotr v x n => ρ v = ((Ode.rotr (ev ρ x % W32i).toNat n : Nat) : Int)
  | .termVal v id => ρ v = (den (inpOf ctx s0) ρ T id : Int)

/-- The bytes of a run given, as memory held them at entry. -/
def runBytes (s0 : State) (base : Nat) (len : RegionLen) : List Nat :=
  (List.range (len.val s0)).map fun k => s0.mem (s0.reg base + k)

/-- The length of an array is what the registers say, where the rows are what they hold. -/
theorem RegionLen.ev_at {ρ : Nat → Int} {reg : Nat → Row} {s : State} (l : RegionLen) (h : ∀ r w, l = .reg r w → ev ρ (reg r) = s.reg r) : ev ρ (l.at reg) = l.val s := by
  cases l with
  | reg r w => simp only [RegionLen.at, RegionLen.val, ev_scale, h r w rfl, Int.natCast_mul, Int.mul_comm]
  | const n => exact ev_const ..

theorem RegionLen.ev_row {ctx : Ctx} {s0 : State} {ρ : Nat → Int}
    (he : ∀ r, r < ctx.nreg → ρ r = s0.reg r) (l : RegionLen)
    (hr : ∀ r w, l = .reg r w → r < ctx.nreg) : ev ρ l.row = (l.val s0 : Int) := l.ev_at fun r w e => by rw [ev_var, he r (hr r w e)]

/-- A contiguous sub-slice of bytes from memory starting at `base + off`, of length `len`. -/
def sliceBytes (mem : Nat → Byte) (base off len : Nat) : List Nat :=
  (List.range len).map fun k => mem (base + off + k)

/-- The bytes of `n` numbers of `eb` bytes each: number `x` is what `b` gives, the names of `env` having these values. -/
noncomputable def madeBytes (defs : List Def) (env : List (String × Val)) (x : String) (b : SExpr) (n eb : Nat) : List Nat :=
  open Classical in
  (List.range (n * eb)).map fun k => (if h : ∃ v : Nat, Value defs ((x, .int (k / eb : Nat)) :: env) b (.int v) then h.choose else 0) / 256 ^ (k % eb) % 256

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
  | .inSlice w off len =>
    match ctx.contract.outs[w]? with
    | some (_, base, _) => .bytes (sliceBytes s0.mem (s0.reg base) (ev ρ off).toNat (ev ρ len).toNat)
    | none => .bytes []
  | .bool b => .bool b
  | .inRun w =>
    match ctx.contract.outs[w]? with
    | some (_, base, n) => .bytes ((List.range (n.val s0)).map fun k => (s0.mem (s0.reg base + k)).val)
    | none => .bytes []
  | .put base o v =>
    match semv ctx s0 ρ base with
    | .list l => .list (l.set (ev ρ o).toNat (.int (ev ρ v)))
    | _ => .bytes []
  | .mutCall _ f args =>
    .bytes (mutCallBytes ctx.defs f (semvList ctx s0 ρ args))
  | .made names vals x b n eb => .bytes (madeBytes ctx.defs (names.zip (semvList ctx s0 ρ vals)) x b n eb)
  | .items l => .list (semvList ctx s0 ρ l)

noncomputable def semvList (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : List SVal → List Val
  | [] => []
  | v :: rest => semv ctx s0 ρ v :: semvList ctx s0 ρ rest
end

theorem semvList_eq (ctx : Ctx) (s0 : State) (ρ : Nat → Int) :
    ∀ args, semvList ctx s0 ρ args = args.map (semv ctx s0 ρ)
  | [] => rfl
  | v :: rest => by simp only [semvList, List.map, semvList_eq]

/-- The use of a definition has the value `x`. -/
def CallValue (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (c : SCall) (x : Val) : Prop :=
  match findDef ctx.defs c.f with
  | some d => Value ctx.defs (d.params.zip (c.args.map (semv ctx s0 ρ))) d.body x
  | none => False

mutual
/-- What is so of a value for it to be used as one. Of a list made thing by thing: that each of its things is a number of its many bytes. -/
def SVal.valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SVal → Prop
  | .inRun w => (ctx.contract.outs[w]?).isSome
  | .put base o v =>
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
  | .made names vals x b n eb =>
    (eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) ∧ SVal.validList ctx s0 ρ vals ∧
    ∀ k : Nat, k < n → ∃ v : Nat, v < 256 ^ eb ∧ Value ctx.defs ((x, .int k) :: names.zip (semvList ctx s0 ρ vals)) b (.int v)
  | .items l => SVal.validList ctx s0 ρ l
  | _ => True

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

def SCall.valid (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (c : SCall) : Prop :=
  ∀ v ∈ c.args, v.valid ctx s0 ρ

def SFact.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : SFact → Prop
  | .same a b => a.valid ctx s0 ρ ∧ b.valid ctx s0 ρ ∧ ∀ x, CallValue ctx s0 ρ a x ↔ CallValue ctx s0 ρ b x
  | .value c v => c.valid ctx s0 ρ ∧ CallValue ctx s0 ρ c (.int (ev ρ v))
  | .neq r => ev ρ r ≠ 0
  | .definedNat c hi =>
    c.valid ctx s0 ρ ∧ ∃ n : Nat, (∀ b, hi = some b → n < b) ∧ CallValue ctx s0 ρ c (.int (n : Int))
  | .number c => c.valid ctx s0 ρ ∧ ∃ x : Int, CallValue ctx s0 ρ c (.int x)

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
  | .bool _ :: _, _, h | .list _ :: _, _, h => by
    simp [ofIntsLE] at h

/-! ### What stands in memory, byte by byte -/

/-- Where an area begins: the runs where the registers pointed at entry, the frame's places count from the stack pointer. -/
def Area.base (ctx : Ctx) (s0 : State) : Area → Int
  | .frame => (s0.reg RSP : Int)
  | .out w => match ctx.contract.outs[w]? with | some (_, r, _) => (s0.reg r : Int) | none => 0

/-- The bytes of an area: of the frame, those that the contract allows; of a run, as many as it has. -/
def Area.inside (ctx : Ctx) (s0 : State) (a : Area) (x : Int) : Prop :=
  match a with
  | .frame => -(ctx.contract.stackAt s0 : Int) ≤ x ∧ x < 0
  | .out w => ∃ name r n, ctx.contract.outs[w]? = some (name, r, n) ∧ 0 ≤ x ∧ x < (n.val s0 : Int)

/-- Where the byte `x` of an area stands in memory. -/
def Area.addr (ctx : Ctx) (s0 : State) (a : Area) (x : Int) : Nat := (a.base ctx s0 + x).toNat

/-- Names on symbols, as names with values. -/
noncomputable def semEnv (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (env : List (String × SVal)) : List (String × Val) :=
  env.map fun nv => (nv.1, semv ctx s0 ρ nv.2)

def EnvV (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (env : List (String × SVal)) : Prop :=
  ∀ nv ∈ env, nv.2.valid ctx s0 ρ

theorem semEnv_zip (ctx : Ctx) (s0 : State) (ρ : Nat → Int) : ∀ (params : List String) (args : List SVal),
    semEnv ctx s0 ρ (params.zip args) = params.zip (args.map (semv ctx s0 ρ))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, a :: as => by
    have ih := semEnv_zip ctx s0 ρ ps as
    simp only [semEnv, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem EnvB.zip {n : Nat} : ∀ (params : List String) (vs : List SVal), (∀ v ∈ vs, v.bounded n) → EnvB n (params.zip vs)
  | [], _, _ => fun _ m => nomatch m
  | _ :: _, [], _ => fun _ m => nomatch m
  | p :: ps, v :: vs, h => by
    intro nv m
    simp only [List.zip_cons_cons, List.mem_cons] at m
    rcases m with rfl | m
    · exact h v (List.mem_cons_self ..)
    · exact EnvB.zip ps vs (fun v' m' => h v' (List.mem_cons_of_mem _ m')) nv m

theorem EnvV.zip {ctx : Ctx} {s0 : State} {ρ : Nat → Int} : ∀ (params : List String) (vs : List SVal),
    (∀ v ∈ vs, v.valid ctx s0 ρ) → EnvV ctx s0 ρ (params.zip vs)
  | [], _, _ => fun _ m => nomatch m
  | _ :: _, [], _ => fun _ m => nomatch m
  | _ :: ps, v :: vs, h => fun nv m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h v (List.mem_cons_self ..)
    · exact EnvV.zip ps vs (fun v' m' => h v' (List.mem_cons_of_mem _ m')) nv m

/-- The list that a definition makes of these: its parts, the parameters standing for these. -/
theorem madeBy_spec {ctx : Ctx} {f : String} {args : List SVal} {l : Each} (h : madeBy ctx f args = some l) :
    native f = false ∧ ∃ d x b n eb, findDef ctx.defs f = some d ∧ d.params.length = args.length ∧ thingByThing d.body = some (x, b, n, eb) ∧
      l = ⟨d.params.zip args, x, b, n, eb⟩ := by
  unfold madeBy at h
  split at h
  · cases h
  next hn =>
  split at h
  · next d hd =>
    split at h
    · cases h
    next hl =>
    obtain ⟨⟨x, b, n, eb⟩, ht, e⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by simpa using hn, d, x, b, n, eb, hd, by simpa using hl, ht, e.symm⟩
  · cases h

/-- Number `j` of a list made thing by thing is `v`. -/
def Each.elem (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (l : Each) (j v : Nat) : Prop := Value ctx.defs ((l.x, .int j) :: semEnv ctx s0 ρ l.env) l.b (.int v)

/-- What is so of a thing said wherever it was written, of the bytes from `lo` to before `hi`: the number was in a register, the value is one of
the contract, the elements of the list that have a byte there have a value. -/
def Says.good (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (lo hi : Int) : Says → Prop
  | .num r => 0 ≤ ev ρ r ∧ ev ρ r < M64
  | .words _ => True
  | .value v _ => v.valid ctx s0 ρ
  | .made l by_ start => EnvV ctx s0 ρ l.env ∧ (l.eb = 1 ∨ l.eb = 2 ∨ l.eb = 4 ∨ l.eb = 8) ∧ (∀ f args, by_ = some (f, args) → madeBy ctx f args = some l) ∧
      ∀ j : Nat, j < l.n → (∃ r : Nat, r < l.eb ∧ lo ≤ ev ρ start + (l.eb * j + r : Nat) ∧ ev ρ start + (l.eb * j + r : Nat) < hi) →
        ∃ v : Nat, v < 256 ^ l.eb ∧ l.elem ctx s0 ρ j v

/-- What is so of each thing that a piece says, wherever the piece lies under others. -/
def Piece.good (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (p : Piece) : Prop := ∀ y ∈ p.says, y.good ctx s0 ρ (ev ρ p.lo) (ev ρ p.hi)

/-- What is said of a stretch that begins at `lo` is so of its byte `x`, which is `c`. -/
def Says.so (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (lo x : Int) (c : Nat) : Says → Prop
  | .num r => c = (ev ρ r).toNat / 256 ^ (x - lo).toNat % 256
  | .words ids => ∀ i, ids[((x - lo) / 4).toNat]? = some i → c = den (inpOf ctx s0) ρ T i / 256 ^ ((x - lo) % 4).toNat % 256
  | .value v start => ∀ bs, semv ctx s0 ρ v = .bytes bs → ∀ k : Nat, (k : Int) = x - ev ρ start → ∀ c', bs[k]? = some c' → c = c'
  | .made l _ start => ∀ j r v : Nat, j < l.n → r < l.eb → x = ev ρ start + (l.eb * j + r : Nat) → l.elem ctx s0 ρ j v → c = v / 256 ^ r % 256

/-- The piece tells something of its bytes: what they are, or that they are quiet. (A piece that tells nothing only hides older ones.) -/
def Piece.tells (p : Piece) : Prop := p.says ≠ [] ∨ p.quiet = true

/-- What a piece says is so of the byte `x` of its area. -/
structure Piece.so (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (mem : Nat → Byte) (p : Piece) (x : Int) : Prop where
  inside : p.tells → p.area.inside ctx s0 x
  says : ∀ y ∈ p.says, y.so ctx s0 ρ T (ev ρ p.lo) x (mem (p.area.addr ctx s0 x))

/-- What a byte holds is what the newest piece that has it says. -/
structure MemOk (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (T : List Node) (pieces : List Piece) (mem : Nat → Byte) : Prop where
  so : ∀ a x p, newest ρ a x pieces = some p → p.so ctx s0 ρ T mem x
  good : ∀ p ∈ pieces, p.good ctx s0 ρ

def Flag.holds (ρ : Nat → Int) (set : Bool) : Flag → Prop
  | .unknown => True
  | .equal a b => set = decide (ev ρ a = ev ρ b)
  | .below a b => set = decide (ev ρ a < ev ρ b)

/-- Little-endian `w`-byte integer read from a byte function `f` starting at offset `o`. -/
def loadN (f : Nat → Nat) (o : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => f o + 256 * loadN f (o + 1) w

theorem loadN_lt (f : Nat → Nat) (o : Nat) : ∀ w, (∀ j, j < w → f (o + j) < 256) → loadN f o w < 256 ^ w
  | 0, _ => by simp [loadN]
  | w + 1, hf => by
    have h0 : f o < 256 := by simpa using hf 0 (Nat.zero_lt_succ w)
    have hr := loadN_lt f (o + 1) w fun j hj => by
      have := hf (j + 1) (Nat.succ_lt_succ hj)
      rwa [show o + (j + 1) = o + 1 + j by omega] at this
    simp only [loadN, Nat.pow_succ]
    omega

theorem loadN_congr {f g : Nat → Nat} : ∀ (w : Nat) {o : Nat}, (∀ j, j < w → f (o + j) = g (o + j)) → loadN f o w = loadN g o w
  | 0, _, _ => rfl
  | w + 1, o, h => by
    have first : f o = g o := h 0 (Nat.succ_pos _)
    have more : loadN f (o + 1) w = loadN g (o + 1) w := loadN_congr w fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show o + (j + 1) = o + 1 + j by omega] at this
    rw [loadN, loadN, first, more]

theorem loadN_add (f : Nat → Nat) (o : Nat) : ∀ a b,
    loadN f o (a + b) = loadN f o a + 256 ^ a * loadN f (o + a) b
  | 0, b => by simp [loadN]
  | a + 1, b => by
    have ih := loadN_add f (o + 1) a b
    rw [show a + 1 + b = (a + b) + 1 by omega, loadN, loadN, ih,
        show o + 1 + a = o + (a + 1) by omega, Nat.pow_succ, Nat.mul_comm (256 ^ a) 256, Nat.mul_assoc]
    omega

theorem loadN_shift (mem : Nat → Byte) (base : Nat) : ∀ n a, loadN (fun k => (mem (base + k)).val) a n = load mem (base + a) n
  | 0, _ => rfl
  | n + 1, a => by simp only [load, loadN, loadN_shift mem base n (a + 1), Nat.add_assoc]

theorem getD_of_lt {α : Type} (l : List α) (d : α) {k : Nat} (h : k < l.length) : l.getD k d = l[k] := by
  simp [List.getD, List.getElem?_eq_getElem h]

/-- Memory that holds the bytes of a list from `o` on reads as they do. -/
theorem load_eq_loadN_bytes {mem : Nat → Byte} {bs : List Nat} {a o : Nat} :
    ∀ (size : Nat), o + size ≤ bs.length →
    (∀ j, j < size → ∀ c, bs[o + j]? = some c → (mem (a + j)).val = c) →
    load mem a size = loadN (fun k => bs.getD k 0) o size
  | 0, _, _ => rfl
  | n + 1, hlen, so => by
    have h0 : o < bs.length := by omega
    have hm0 := so 0 (Nat.zero_lt_succ n) bs[o] (by simpa using List.getElem?_eq_getElem h0)
    rw [Nat.add_zero] at hm0
    have hr := load_eq_loadN_bytes (mem := mem) (bs := bs) (a := a + 1) (o := o + 1) n (by omega) fun j hj c hc => by
      have := so (j + 1) (Nat.succ_lt_succ hj) c (by rwa [show o + (j + 1) = o + 1 + j by omega])
      rwa [show a + (j + 1) = a + 1 + j by omega] at this
    simp only [load, loadN, hm0, hr, getD_of_lt bs 0 h0]

theorem spanPow256_eq {w : Nat} (hw : validWidth w = true) : spanPow256 w = ((256 ^ w : Nat) : Int) := by
  simp only [validWidth, Bool.or_eq_true, beq_iff_eq] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide

/-- Backing byte function for an immutable snapshot span source (`.region`, `.inRun`, `.mutCall`). -/
def SpanSource (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (src : SVal) (n : Nat) (f : Nat → Nat) : Prop :=
  match src with
  | .region r => ∃ base len, ctx.contract.regions[r]? = some (base, len) ∧ n = len.val s0 ∧
      f = fun k => (s0.mem (s0.reg base + k)).val
  | .inRun w => ∃ x base len, ctx.contract.outs[w]? = some (x, base, len) ∧ n = len.val s0 ∧
      f = fun k => (s0.mem (s0.reg base + k)).val
  | _ => ∃ bs, mutValLen ctx src = some n ∧ src.valid ctx s0 ρ ∧
      semv ctx s0 ρ src = .bytes bs ∧ bs.length = n ∧ (∀ b ∈ bs, b < 256) ∧
      f = fun k => bs.getD k 0

theorem SpanSource.byte_lt {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {src : SVal} {n : Nat} {f : Nat → Nat}
    (hs : SpanSource ctx s0 ρ src n f) {k : Nat} (hk : k < n) : f k < 256 := by
  cases src with
  | region r =>
    obtain ⟨base, len, _, _, rfl⟩ := hs
    exact (s0.mem _).isLt
  | inRun w =>
    obtain ⟨_, base, len, _, _, rfl⟩ := hs
    exact (s0.mem _).isLt
  | _ =>
    obtain ⟨bs, _, _, _, hlen, hlt, rfl⟩ := hs
    have hk' : k < bs.length := by omega
    show bs.getD k 0 < 256
    rw [getD_of_lt bs 0 hk']
    exact hlt _ (List.getElem_mem hk')

/-- What a line of a place says: as an assertion of a contract (`Asserts`), but an equality `==` may also hold because
neither side has a value. -/
def LineSays (defs : List Def) (env : List (String × Val)) : SExpr → Prop
  | .bin op a b =>
    if op == "&&" then LineSays defs env a ∧ LineSays defs env b
    else if op == "||" then LineSays defs env a ∨ LineSays defs env b
    else if op == "==" then ∀ v, Value defs env a v ↔ Value defs env b v
    else ∃ x y : Int, Value defs env a (.int x) ∧ Value defs env b (.int y) ∧ binop op (.int x) (.int y) = some (.bool true)
  | _ => False

/-- What an assertion says where a contract asks or promises it, and where a place says it. -/
def Meant : Bool → List Def → List (String × Val) → SExpr → Prop
  | true => Asserts
  | false => LineSays

/-- One of the two sides of a choice is so, of what its names stood for where it became known. -/
def Choice.holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (c : Choice) : Prop :=
  EnvV ctx s0 ρ c.env ∧ (Meant c.promised ctx.defs (semEnv ctx s0 ρ c.env) c.left ∨ Meant c.promised ctx.defs (semEnv ctx s0 ρ c.env) c.right)

/-- What the verifier holds (`s`) is so of the machine's state `st`, the unknowns being `ρ`, and `s0` the
state at the function's entry. -/
structure Holds (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) : Prop where
  entry : ∀ r, r < ctx.nreg → ρ r = s0.reg r
  reg : ∀ r, r < ctx.nreg → (st.reg r : Int) = ev ρ (s.reg r)
  small : ∀ r, st.reg r < M64
  zf : s.zf.holds ρ st.zf
  cf : s.cf.holds ρ st.cf
  facts : ∀ f ∈ s.facts, f.holds ρ
  spans : ∀ v src o w, (v, src, o, w) ∈ s.spans →
    ∃ n f, SpanSource ctx s0 ρ src n f ∧ 0 ≤ ev ρ o ∧ ev ρ o + (w : Int) ≤ (n : Int) ∧
      validWidth w = true ∧ ρ v = (loadN f (ev ρ o).toNat w : Int)
  spec : ∀ f ∈ s.spec, f.holds ctx s0 ρ
  mem : ∀ a, ctx.contract.inFrame s0 a = false → ctx.contract.inOut s0 a = false → st.mem a = s0.mem a
  words : VecOk ctx s0 ρ s st
  known : ∀ k ∈ s.known, k.holds ctx s0 ρ s.terms
  pieces : MemOk ctx s0 ρ s.terms s.mem st.mem
  vecIntact : ∀ r ∈ s.vecIntact, st.vec r = s0.vec r
  choices : ∀ c ∈ s.choices, c.holds ctx s0 ρ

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
  | .slice k off len, hb, a | .inSlice k off len, hb, a => by simp only [semv]; rw [ev_agree hb.1 a, ev_agree hb.2 a]
  | .bool b, _, _ => rfl
  | .inRun _, _, _ => rfl
  | .put base o v, hb, a => by
    simp only [semv]
    rw [@semv_agree ctx s0 n ρ ρ' base hb.1 a, ev_agree hb.2.1 a, ev_agree hb.2.2 a]
  | .mutCall _ f args, hb, a | .made _ args _ _ _ _, hb, a => by
    simp only [semv]
    rw [@semvList_agree ctx s0 n ρ ρ' args hb a]
  | .items l, hb, a => by simp only [semv]; rw [@semvList_agree ctx s0 n ρ ρ' l hb a]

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
  | .slice _ _ _, _, _ | .inSlice _ _ _, _, _ => Iff.rfl
  | .bool _, _, _ => Iff.rfl
  | .inRun _, _, _ => Iff.rfl
  | .put base o v, hb, a => by
    simp only [SVal.valid]
    rw [ev_agree hb.2.1 a, ev_agree hb.2.2 a]
    exact and_congr (@SVal.valid_agree ctx s0 n ρ ρ' base hb.1 a) Iff.rfl
  | .mutCall len f args, hb, a => by
    simp only [SVal.valid]
    rw [@semvList_agree ctx s0 n ρ ρ' args hb a]
    exact and_congr (@SVal.validList_agree ctx s0 n ρ ρ' args hb a) Iff.rfl
  | .made names vals x b m eb, hb, a => by
    simp only [SVal.valid]
    rw [@semvList_agree ctx s0 n ρ ρ' vals hb a]
    exact and_congr Iff.rfl (and_congr (@SVal.validList_agree ctx s0 n ρ ρ' vals hb a) Iff.rfl)
  | .items l, hb, a => by simp only [SVal.valid]; exact @SVal.validList_agree ctx s0 n ρ ρ' l hb a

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
  | number c => exact ⟨(SCall.valid_agree hb a).mp h.1, h.2.imp fun _ hx => (CallValue_agree hb a _).mp hx⟩

theorem Flag.holds_agree {n : Nat} {ρ ρ' : Nat → Int} {f : Flag} {set : Bool} (hb : f.bounded n) (a : Agree n ρ ρ')
    (h : f.holds ρ set) : f.holds ρ' set := by
  cases f with
  | unknown => trivial
  | equal x y => simp only [Flag.holds] at h ⊢; rw [← ev_agree hb.1 a, ← ev_agree hb.2 a]; exact h
  | below x y => simp only [Flag.holds] at h ⊢; rw [← ev_agree hb.1 a, ← ev_agree hb.2 a]; exact h

theorem WordsWF.mono {s s' : Sym} (W : WordsWF s) (ht : s'.terms = s.terms) (hv : s'.vec = s.vec)
    (le : s.nvars ≤ s'.nvars) : WordsWF s' :=
  ⟨by rw [ht]; exact W.table, fun j r h => by rw [ht] at h; exact bounded_mono le (W.atoms j r h),
   fun x ids h => by rw [hv] at h; rw [ht]; exact W.vec x ids h, fun j a n h => by rw [ht] at h; exact W.rotrs j a n h⟩

theorem VecOk.agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State}
    (W : WordsWF s) (a : Agree s.nvars ρ ρ') (h : VecOk ctx s0 ρ s st) : VecOk ctx s0 ρ' s st := by
  refine ⟨?_⟩
  intro x ids hx k hk
  obtain ⟨len, lt⟩ := W.vec x ids hx
  have hk' : k < ids.length := by omega
  have e : ids.getD k 0 = ids[k] := by simp [List.getD, List.getElem?_eq_getElem hk']
  rw [h.vec x ids hx k hk]
  refine (den_agree W.table (fun j r hj => (ev_agree (W.atoms j r hj) a).symm) ?_).symm
  rw [e]; exact lt _ (List.getElem_mem hk')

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
  | word w => simp only [Key.val, WordSum.val]; rw [← ev_agree wk.2 a, sumTerms_congr fun i hi => den_mono hw ha a e (wk.1 i hi)]
  | words ids =>
    simp only [Key.val]
    congr 1
    exact List.map_congr_left fun i hi => by rw [den_mono hw ha a e (wk i hi)]
  | wbytes ids =>
    simp only [Key.val]
    congr 2
    exact List.map_congr_left fun i hi => by rw [den_mono hw ha a e (wk i hi)]
  | span r off len => simp only [Key.val]; rw [← ev_agree wk.1 a, ← ev_agree wk.2 a]

/-- What is known of numbers that are no rows stays so under other unknowns that agree on those in use,
and in a table with more terms after it. -/
theorem Known.holds_mono {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {k : Known}
    (wk : k.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T')
    (h : k.holds ctx s0 ρ T) : k.holds ctx s0 ρ' T' := by
  cases k with
  | bin _ v x y =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [Known.holds]
    rw [← ev_agree wk.2.1 a, ← ev_agree wk.2.2 a, ← a v wk.1]
    exact ⟨h1, h2, h3⟩
  | held f keys ids =>
    obtain ⟨d, h1, h2, h3⟩ := h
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
  | word32 lo hi =>
    intro v hv1 hv2
    rw [← a v (Nat.lt_of_lt_of_le hv2 wk)]
    exact h v hv1 hv2
  | rotr v x n =>
    simp only [Known.holds] at h ⊢
    rw [← a v wk.1, ← ev_agree wk.2 a]
    exact h
  | termVal v id =>
    simp only [Known.holds] at h ⊢
    rw [← a v wk.1, den_mono hw ha a e wk.2]
    exact h

theorem Key.wf_mono {n n' t t' : Nat} {k : Key} (hn : n ≤ n') (ht : t ≤ t') (wk : k.wf n t) : k.wf n' t' := by
  cases k with
  | num r => exact bounded_mono hn wk
  | counter r => exact bounded_mono hn wk
  | word w => exact ⟨fun i hi => Nat.lt_of_lt_of_le (wk.1 i hi) ht, bounded_mono hn wk.2⟩
  | words js => exact fun i hi => Nat.lt_of_lt_of_le (wk i hi) ht
  | wbytes js => exact fun i hi => Nat.lt_of_lt_of_le (wk i hi) ht
  | span r off len => exact ⟨bounded_mono hn wk.1, bounded_mono hn wk.2⟩

theorem Known.wf_mono {n n' t t' : Nat} {k : Known} (hn : n ≤ n') (ht : t ≤ t') (wk : k.wf n t) : k.wf n' t' := by
  cases k with
  | bin _ _ _ _ => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, bounded_mono hn wk.2.1, bounded_mono hn wk.2.2⟩
  | held _ keys ids => exact ⟨fun k hk => Key.wf_mono hn ht (wk.1 k hk), fun i hi => Nat.lt_of_lt_of_le (wk.2 i hi) ht⟩
  | div x m q => exact ⟨bounded_mono hn wk.1, Nat.lt_of_lt_of_le wk.2 hn⟩
  | word32 _ _ => exact Nat.le_trans wk hn
  | rotr _ _ _ => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, bounded_mono hn wk.2⟩
  | termVal _ _ => exact ⟨Nat.lt_of_lt_of_le wk.1 hn, Nat.lt_of_lt_of_le wk.2 ht⟩

mutual
theorem SVal.bounded_mono {n m : Nat} (h : n ≤ m) : ∀ {v : SVal}, v.bounded n → v.bounded m
  | .lin _, hb => Ode.bounded_mono h hb
  | .region _, _ => trivial
  | .slice _ _ _, hb | .inSlice _ _ _, hb => ⟨Ode.bounded_mono h hb.1, Ode.bounded_mono h hb.2⟩
  | .bool _, _ => trivial
  | .inRun _, _ => trivial
  | .put base _ _, hb => ⟨@SVal.bounded_mono n m h base hb.1, Ode.bounded_mono h hb.2.1, Ode.bounded_mono h hb.2.2⟩
  | .mutCall _ _ args, hb | .made _ args _ _ _ _, hb => @SVal.boundedList_mono n m h args hb
  | .items l, hb => @SVal.boundedList_mono n m h l hb

theorem SVal.boundedList_mono {n m : Nat} (h : n ≤ m) : ∀ {args : List SVal}, SVal.boundedList n args → SVal.boundedList m args
  | [], _ => trivial
  | v :: rest, hb => ⟨@SVal.bounded_mono n m h v hb.1, @SVal.boundedList_mono n m h rest hb.2⟩
end

theorem EnvB.mono {n m : Nat} {env : List (String × SVal)} (h : n ≤ m) (hb : EnvB n env) : EnvB m env :=
  fun nv mem => SVal.bounded_mono h (hb nv mem)

theorem EnvV.agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {env : List (String × SVal)}
    (hb : EnvB n env) (a : Agree n ρ ρ') (hv : EnvV ctx s0 ρ env) : EnvV ctx s0 ρ' env :=
  fun nv mem => (SVal.valid_agree (hb nv mem) a).mp (hv nv mem)

theorem semEnv_agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {env : List (String × SVal)} (hb : EnvB n env) (a : Agree n ρ ρ') :
    semEnv ctx s0 ρ env = semEnv ctx s0 ρ' env := by
  unfold semEnv
  exact List.map_congr_left fun nv m => by rw [semv_agree (hb nv m) a]

theorem Says.wf_mono {n n' t t' : Nat} {y : Says} (hn : n ≤ n') (ht : t ≤ t') (h : y.wf n t) : y.wf n' t' := by
  cases y with
  | num r => exact bounded_mono hn h
  | words ids => exact fun i hi => Nat.lt_of_lt_of_le (h i hi) ht
  | value v st => exact ⟨SVal.bounded_mono hn h.1, bounded_mono hn h.2⟩
  | made l by_ st => exact ⟨fun nv hv => SVal.bounded_mono hn (h.1 nv hv), fun f args e v hv => SVal.bounded_mono hn (h.2.1 f args e v hv), bounded_mono hn h.2.2⟩

theorem Piece.wf.wf_mono {n n' t t' : Nat} {p : Piece} (hn : n ≤ n') (ht : t ≤ t') (h : p.wf n t) : p.wf n' t' :=
  ⟨bounded_mono hn h.lo, bounded_mono hn h.len, fun y hy => Says.wf_mono hn ht (h.says y hy)⟩

theorem newest_agree {n : Nat} {ρ ρ' : Nat → Int} {a : Area} {x : Int} (ag : Agree n ρ ρ') : ∀ {mem : List Piece},
    (∀ p ∈ mem, bounded n p.lo ∧ bounded n p.len) → newest ρ' a x mem = newest ρ a x mem
  | [], _ => rfl
  | p :: older, h => by
    have e1 := ev_agree (h p (List.mem_cons_self ..)).1 ag
    have e2 := ev_agree (h p (List.mem_cons_self ..)).2 ag
    have ih := newest_agree (a := a) (x := x) ag (mem := older) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have iff : p.has ρ' a x ↔ p.has ρ a x := by simp only [Piece.has, Piece.ev_hi, e1, e2]
    by_cases hp : p.has ρ a x
    · rw [newest_cons_has hp, newest_cons_has (iff.mpr hp)]
    · rw [newest_cons_not hp, newest_cons_not (fun g => hp (iff.mp g)), ih]

theorem Each.elem_agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {n : Nat} {l : Each} (wf : EnvB n l.env) (a : Agree n ρ ρ') {j v : Nat} :
    l.elem ctx s0 ρ j v ↔ l.elem ctx s0 ρ' j v := by
  unfold Each.elem
  rw [semEnv_agree wf a]

/-- What a list takes its names from is what the definition was used with. -/
theorem madeBy_bounded {ctx : Ctx} {f : String} {args : List SVal} {l : Each} {n : Nat} (h : madeBy ctx f args = some l) (wf : ∀ v ∈ args, v.bounded n) : EnvB n l.env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := madeBy_spec h
  exact EnvB.zip _ _ wf

theorem madeBy_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {f : String} {args : List SVal} {l : Each} (h : madeBy ctx f args = some l)
    (va : ∀ v ∈ args, v.valid ctx s0 ρ) : EnvV ctx s0 ρ l.env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := madeBy_spec h
  exact EnvV.zip _ _ va

theorem Says.good_agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {n t : Nat} {lo hi : Int} {y : Says} (wf : y.wf n t) (a : Agree n ρ ρ')
    (h : y.good ctx s0 ρ lo hi) : y.good ctx s0 ρ' lo hi := by
  cases y with
  | num r => simp only [Says.good] at h ⊢; rw [← ev_agree wf a]; exact h
  | words ids => trivial
  | value v st => exact (SVal.valid_agree wf.1 a).mp h
  | made l by_ st =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨fun nv hv => (SVal.valid_agree (wf.1 nv hv) a).mp (h1 nv hv), h2, h3, fun j hj hr => ?_⟩
    rw [← ev_agree wf.2.2 a] at hr
    obtain ⟨v, hv, he⟩ := h4 j hj hr
    exact ⟨v, hv, (Each.elem_agree wf.1 a).mp he⟩

theorem Piece.good_agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {n t : Nat} {p : Piece} (wf : p.wf n t) (a : Agree n ρ ρ')
    (h : p.good ctx s0 ρ) : p.good ctx s0 ρ' := fun y hy => by
  rw [Piece.ev_hi, ← ev_agree wf.lo a, ← ev_agree wf.len a, ← Piece.ev_hi]
  exact Says.good_agree (wf.says y hy) a (h y hy)

/-- What is said of a byte stays so under other unknowns that agree on those in use, and in a table with more terms after it. -/
theorem Says.so_mono {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {y : Says} {lo x : Int} {b : Nat}
    (wf : y.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T')
    (h : y.so ctx s0 ρ T lo x b) : y.so ctx s0 ρ' T' lo x b := by
  cases y with
  | num r => simp only [Says.so] at h ⊢; rw [← ev_agree wf a]; exact h
  | words ids =>
    intro i hi
    rw [den_mono hw ha a e (wf i (List.mem_of_getElem? hi))]; exact h i hi
  | value v st => exact fun bs hbs k hk c hc => h bs ((semv_agree wf.1 a).trans hbs) k (by rw [hk, ev_agree wf.2 a]) c hc
  | made l by_ st =>
    exact fun j r v hj hr hx hv => h j r v hj hr (by rw [hx, ev_agree wf.2.2 a]) ((Each.elem_agree wf.1 a).mpr hv)

theorem MemOk.mono {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {T T' : List Node} {n : Nat} {pieces : List Piece} {mem : Nat → Byte}
    (h : MemOk ctx s0 ρ T pieces mem) (wf : ∀ p ∈ pieces, p.wf n T.length) (a : Agree n ρ ρ') (hw : WFT T)
    (ha : ∀ (j : Nat) (r : Row), T[j]? = some (Node.atom r) → bounded n r) (e : Ext T T') : MemOk ctx s0 ρ' T' pieces mem := by
  have same : ∀ {ar x}, newest ρ' ar x pieces = newest ρ ar x pieces := fun {ar x} =>
    newest_agree a fun p hp => ⟨(wf p hp).lo, (wf p hp).len⟩
  refine ⟨fun ar x p hp => ?_, fun p hp => Piece.good_agree (wf p hp) a (h.good p hp)⟩
  rw [same] at hp
  have g := h.so ar x p hp
  have w := wf p (newest_mem hp).1
  refine ⟨g.inside, fun y hy => ?_⟩
  rw [← ev_agree w.lo a]
  exact Says.so_mono (w.says y hy) a hw ha e (g.says y hy)

theorem Holds.agree {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s : Sym} {st : State}
    (h : Holds ctx s0 ρ s st) (wf : WF ctx s) (a : Agree s.nvars ρ ρ') : Holds ctx s0 ρ' s st where
  entry r hr := (a r (Nat.lt_of_lt_of_le hr wf.regs)).symm.trans (h.entry r hr)
  reg r hr := (h.reg r hr).trans (ev_agree (wf.reg r hr) a)
  small := h.small
  choices c m := by
    obtain ⟨v, side⟩ := h.choices c m
    exact ⟨v.agree (wf.choices c m) a, by rw [← semEnv_agree (wf.choices c m) a]; exact side⟩
  zf := Flag.holds_agree wf.zf a h.zf
  cf := Flag.holds_agree wf.cf a h.cf
  facts f m := by
    have := h.facts f m
    rw [holds_iff] at this ⊢
    rw [← ev_agree (wf.facts f m) a]; exact this
  spans v src o w m := by
    obtain ⟨n, f, hs, ho0, holt, hw, hrv⟩ := h.spans v src o w m
    have hbw := wf.spans v src o w m
    have e := ev_agree hbw.2.2 a
    refine ⟨n, f, ?_, by rw [← e]; exact ho0, by rw [← e]; exact holt, hw, by rw [← e, ← a v hbw.1]; exact hrv⟩
    cases src with
    | region _ | inRun _ => exact hs
    | _ =>
      obtain ⟨bs, hml, hv, hsem, hlen, hlt, hf⟩ := hs
      exact ⟨bs, hml, (SVal.valid_agree hbw.2.1 a).mp hv, (semv_agree hbw.2.1 a).symm.trans hsem, hlen, hlt, hf⟩
  spec f m := SFact.holds_agree (wf.spec f m) a (h.spec f m)
  mem := h.mem
  words := VecOk.agree wf.words a h.words
  known k m := Known.holds_mono (wf.known k m) a wf.words.table wf.words.atoms (Ext.refl _) (h.known k m)
  pieces := h.pieces.mono wf.pieces a wf.words.table wf.words.atoms (Ext.refl _)
  vecIntact := h.vecIntact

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
  | definedNat c _ | number c => exact SCall.bounded_mono h hb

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

theorem inpOf_lt (ctx : Ctx) (s0 : State) (r k : Nat) : inpOf ctx s0 r k < W32 := load_lt _ _ 4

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

theorem Values.nil_inv {defs : List Def} {env : List (String × Val)} {vs : List Val} (h : Values defs env .nil vs) : vs = [] := by
  obtain ⟨_, h⟩ := h; simp only [evalList, Option.some.injEq] at h; exact h.symm

theorem Values.cons_inv {defs : List Def} {env : List (String × Val)} {a l : SExpr} {vs : List Val} (h : Values defs env (.cons a l) vs) :
    ∃ v rest, vs = v :: rest ∧ Value defs env a v ∧ Values defs env l rest := by
  obtain ⟨g, h⟩ := h
  simp only [evalList] at h
  cases ha : evalSpec defs g env a with
  | none => simp [ha] at h
  | some v =>
    cases hl : evalList (evalSpec defs g env) l with
    | none => simp [ha, hl] at h
    | some rest => simp only [ha, hl, Option.some.injEq] at h; exact ⟨v, rest, h.symm, ⟨g, ha⟩, g, hl⟩

theorem Values.unique {defs : List Def} {env : List (String × Val)} {l : SExpr} {vs vs' : List Val}
    (h : Values defs env l vs) (h' : Values defs env l vs') : vs = vs' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have a := Values.at_least hf (Nat.le_max_left f f')
  have b := Values.at_least hf' (Nat.le_max_right f f')
  rw [a] at b
  injection b

theorem Values.nil {defs : List Def} {env : List (String × Val)} : Values defs env .nil [] := ⟨0, rfl⟩

theorem Values.cons {defs : List Def} {env : List (String × Val)} {a rest : SExpr} {v : Val} {vs : List Val} (ha : Value defs env a v) (hr : Values defs env rest vs) :
    Values defs env (.cons a rest) (v :: vs) := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨f', hf'⟩ := hr
  refine ⟨max f f', ?_⟩
  simp only [evalList]
  rw [evalSpec_mono defs f hf _ (Nat.le_max_left _ _), Values.at_least hf' (Nat.le_max_right _ _)]

theorem Value.num {defs : List Def} {env : List (String × Val)} {n : Int} (h : 0 ≤ n) : Value defs env (.num n) (.int n) := ⟨1, by simp [evalSpec, h]⟩

/-- A use of one of the language's own names has the value that it gives. -/
theorem Value.of_own {defs : List Def} {env : List (String × Val)} {f : String} {args : SExpr} {vs : List Val} {v : Val} (ho : own.contains f = true) (h : Values defs env args vs)
    (hb : builtin f vs = some v) : Value defs env (.call f args) v := by
  obtain ⟨g, hg⟩ := h
  have hf : (f == "len") = false := by
    cases hl : f == "len" with
    | false => rfl
    | true => rw [eq_of_beq hl] at ho; revert ho; decide
  exact ⟨g + 1, by simp only [evalSpec, hg, hf, ho, if_true, Bool.false_eq_true, if_false]; exact hb⟩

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
  | .number _ :: more, c, v, h => by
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

theorem SpanSource.unique {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {src : SVal} {n1 n2 : Nat} {f1 f2 : Nat → Nat}
    (h1 : SpanSource ctx s0 ρ src n1 f1) (h2 : SpanSource ctx s0 ρ src n2 f2) : n1 = n2 ∧ f1 = f2 := by
  cases src with
  | region r =>
    obtain ⟨b1, l1, hr1, rfl, rfl⟩ := h1
    obtain ⟨b2, l2, hr2, rfl, rfl⟩ := h2
    rw [hr1] at hr2; injection hr2 with hr2; injection hr2 with hb hl; subst hb hl
    exact ⟨rfl, rfl⟩
  | inRun w =>
    obtain ⟨_, b1, l1, hr1, rfl, rfl⟩ := h1
    obtain ⟨_, b2, l2, hr2, rfl, rfl⟩ := h2
    rw [hr1] at hr2; injection hr2 with hr2; injection hr2 with _ hr2; injection hr2 with hb hl; subst hb hl
    exact ⟨rfl, rfl⟩
  | _ =>
    obtain ⟨bs1, hm1, _, hs1, _, _, rfl⟩ := h1
    obtain ⟨bs2, hm2, _, hs2, _, _, rfl⟩ := h2
    rw [hm1] at hm2; injection hm2 with hn; subst hn
    rw [hs1] at hs2
    obtain rfl := Val.bytes_inj hs2
    exact ⟨rfl, rfl⟩

theorem SpanSource.agree {ctx : Ctx} {s0 : State} {nvars n : Nat} {ρ ρ' : Nat → Int} {src : SVal} {f : Nat → Nat}
    (hb : src.bounded nvars) (ag : Agree nvars ρ ρ') (hs : SpanSource ctx s0 ρ src n f) :
    SpanSource ctx s0 ρ' src n f := by
  cases src with
  | region _ | inRun _ => exact hs
  | _ =>
    obtain ⟨bs, hml, hv, hsem, hlen, hlt, hf⟩ := hs
    exact ⟨bs, hml, (SVal.valid_agree hb ag).mp hv, (semv_agree hb ag).symm.trans hsem, hlen, hlt, hf⟩

/-- The bytes of number `q`, which has the value `v`. -/
theorem madeBytes_get {defs : List Def} {env : List (String × Val)} {x : String} {b : SExpr} {n eb q v j : Nat} (h : Value defs ((x, .int (q : Nat)) :: env) b (.int v)) (lt : q < n) (hj : j < eb) :
    (madeBytes defs env x b n eb)[eb * q + j]? = some (v / 256 ^ j % 256) := by
  have pos : 0 < eb := by omega
  have lt' : eb * q + j < n * eb := by
    have : eb * (q + 1) ≤ eb * n := Nat.mul_le_mul_left _ lt
    rw [Nat.mul_succ, Nat.mul_comm eb n] at this; omega
  have hex : ∃ v : Nat, Value defs ((x, .int (q : Nat)) :: env) b (.int v) := ⟨v, h⟩
  have same : hex.choose = v := by have := Value.unique hex.choose_spec h; injection this with this; exact Int.ofNat.inj this
  unfold madeBytes
  rw [List.getElem?_map, List.getElem?_range lt', Option.map_some, Nat.mul_add_div pos, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, dif_pos hex, same]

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
  | .region r, n, hl, _ => by
    simp only [mutValLen] at hl
    split at hl
    · next base m hr =>
      injection hl with hl; subst hl
      exact ⟨runBytes s0 base (.const m), by simp [runBytes, RegionLen.val], fun b hb => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (s0.mem _).isLt, by simp only [semv, hr]⟩
    · cases hl
  | .slice r off len, n, hl, _ => by
    simp only [mutValLen] at hl
    split at hl
    · next p m hr hm =>
      injection hl with hl; subst hl
      exact ⟨sliceBytes s0.mem (s0.reg p.1) (ev ρ off).toNat (ev ρ len).toNat, by simp [sliceBytes, ev_isConst (ρ := ρ) hm],
        fun b hb => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (s0.mem _).isLt, by simp only [semv, hr]⟩
    · cases hl
  | .inSlice w off len, n, hl, _ => by
    simp only [mutValLen] at hl
    split at hl
    · next p m ho hm =>
      injection hl with hl; subst hl
      exact ⟨sliceBytes s0.mem (s0.reg p.2.1) (ev ρ off).toNat (ev ρ len).toNat, by simp [sliceBytes, ev_isConst (ρ := ρ) hm],
        fun b hb => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (s0.mem _).isLt, by simp only [semv, ho]⟩
    · cases hl
  | .made names vals x b m eb, n, hl, _ => by
    simp only [mutValLen, Option.some.injEq] at hl; subst hl
    refine ⟨madeBytes ctx.defs (names.zip (semvList ctx s0 ρ vals)) x b m eb, by simp [madeBytes], ?_, by simp only [semv]⟩
    intro b hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    exact Nat.mod_lt _ (by decide)
  | .inRun w, n, hl, _ => by
    obtain ⟨⟨nm, base, l⟩, ho, hl⟩ := Option.bind_eq_some_iff.mp hl
    cases l with
    | reg _ => cases hl
    | const m =>
      obtain rfl : m = n := Option.some.inj hl
      refine ⟨(List.range m).map fun k => (s0.mem (s0.reg base + k)).val, by simp, ?_, ?_⟩
      · intro b hb
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
        exact (s0.mem _).isLt
      · simp [semv, ho, RegionLen.val]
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
  | .put base o v, n, hl, hv => by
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

/-- What steps that write nothing and set no flag leave as it is: of each piece where it lies and whether it is quiet (the marks depend on that alone), the two flags, and `q`. -/
def Sym.shape (s : Sym) : List (Area × Row × Row × Bool) × Flag × Flag × SMarks := (s.mem.map fun p => (p.area, p.lo, p.len, p.quiet), s.zf, s.cf, s.q)

/-- A piece that is quiet: its bytes have no mark, where it is the newest that has them. -/
def MemMarksOk (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (pieces : List Piece) (m : Nat → Bool) : Prop :=
  ∀ a x p, newest ρ a x pieces = some p → p.quiet = true → m (a.addr ctx s0 x) = false

theorem MemMarksOk.agree {ctx : Ctx} {s0 : State} {n : Nat} {ρ ρ' : Nat → Int} {pieces : List Piece} {m : Nat → Bool}
    (hb : ∀ p ∈ pieces, bounded n p.lo ∧ bounded n p.len) (ag : Agree n ρ ρ') (h : MemMarksOk ctx s0 ρ pieces m) :
    MemMarksOk ctx s0 ρ' pieces m := fun a x p hp => h a x p (by rw [← newest_agree ag hb]; exact hp)

/-- The marks ask of the pieces only where they lie and which are quiet. -/
theorem newest_shape {ρ : Nat → Int} {a : Area} {x : Int} : ∀ {ps qs : List Piece},
    qs.map (fun p => (p.area, p.lo, p.len, p.quiet)) = ps.map (fun p => (p.area, p.lo, p.len, p.quiet)) →
    ∀ {q}, newest ρ a x qs = some q → ∃ p, newest ρ a x ps = some p ∧ p.quiet = q.quiet
  | [], [], _, _, h => nomatch h
  | [], _ :: _, e, _, _ => nomatch e
  | _ :: _, [], e, _, _ => nomatch e
  | p :: ps, q0 :: qs, e, q, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2, e3, e4⟩, e⟩ := e
    have iff : q0.has ρ a x ↔ p.has ρ a x := by simp only [Piece.has, Piece.ev_hi, e1, e2, e3]
    by_cases hp : p.has ρ a x
    · rw [newest_cons_has (iff.mpr hp)] at h; injection h with h; subst h
      exact ⟨p, newest_cons_has hp, e4.symm⟩
    · rw [newest_cons_not (fun g => hp (iff.mp g))] at h
      rw [newest_cons_not hp]; exact newest_shape e h

/-- The marks ask of a state only its pieces. -/
theorem MemMarksOk.carryMem {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s s' : Sym} {m : Nat → Bool} (hs : s'.shape.1 = s.shape.1)
    (wf : WF ctx s) (ag : Agree s.nvars ρ ρ') (h : MemMarksOk ctx s0 ρ s.mem m) : MemMarksOk ctx s0 ρ' s'.mem m := fun a x q hq hc => by
  obtain ⟨p, hp, e⟩ := newest_shape hs hq
  exact (h.agree (fun p hp => ⟨(wf.pieces p hp).lo, (wf.pieces p hp).len⟩) ag) a x p hp (e.trans hc)

theorem MemMarksOk.carry {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s s' : Sym} {m : Nat → Bool} (hs : s'.shape = s.shape)
    (wf : WF ctx s) (ag : Agree s.nvars ρ ρ') (h : MemMarksOk ctx s0 ρ s.mem m) : MemMarksOk ctx s0 ρ' s'.mem m := h.carryMem (congrArg Prod.fst hs) wf ag

/-- What a statement does to the marks of memory: none where it stores nothing; a store marks its bytes, unless what it stores is said to be quiet. -/
def MemMarkEffect (ctx : Ctx) (s0 : State) (perm : Perm) (bind : Bind) (stmt : Stmt) (storeClean : Bool)
    (ρ : Nat → Int) (s : Sym) (st : State) (ρ' : Nat → Int) (s' : Sym) : Prop :=
  ((∀ f args v, stmtParts stmt ≠ some (.call f args, v)) ∧ ∀ m, MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ' s'.mem m) ∨
  (∃ f args v vs sz,
    stmtParts stmt = some (.call f args, v) ∧ placeWidth stmt = some sz ∧ values perm bind st args = some vs ∧
    ∀ m b, (storeClean = true → b = false) → MemMarksOk ctx s0 ρ s.mem m →
      MemMarksOk ctx s0 ρ' s'.mem (markBytes m (sumList vs % M64) sz b))

theorem plainEq_sound {facts : Facts} {a b : Row} (h : plainEq facts a b = true)
    (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) : ev ρ a = ev ρ b := by
  unfold plainEq at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hs | ⟨h1, h2⟩
  · rw [beq_iff_eq.mp hs]
  · have g1 := plain_sound h1 ρ hf
    have g2 := plain_sound h2 ρ hf
    simp only [ev_sub] at g1 g2
    omega

mutual
theorem mutArgPlainEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : SVal}, mutArgPlainEq facts a b = true → semv ctx s0 ρ a = semv ctx s0 ρ b
  | .lin r1, b, h => by
    cases b <;> simp only [mutArgPlainEq, beq_iff_eq, reduceCtorEq] at h
    simp only [semv, plainEq_sound h ρ hf]
  | .slice k1 o1 l1, b, h | .inSlice k1 o1 l1, b, h => by
    cases b <;> simp only [mutArgPlainEq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨⟨rfl, ho⟩, hl⟩ := h
    simp only [semv, plainEq_sound ho ρ hf, plainEq_sound hl ρ hf]
  | .mutCall n1 f1 a1, b, h => by
    cases b <;> simp only [mutArgPlainEq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨⟨rfl, rfl⟩, ha⟩ := h
    simp only [semv, @mutArgsPlainEq_sound ctx s0 ρ facts hf a1 _ ha]
  | .put b1 o1 v1, b, h => by
    cases b <;> simp only [mutArgPlainEq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨⟨hb, ho⟩, hv⟩ := h
    simp only [semv, @mutArgPlainEq_sound ctx s0 ρ facts hf b1 _ hb, plainEq_sound ho ρ hf, plainEq_sound hv ρ hf]
  | .items l, b, h => by
    cases b <;> simp only [mutArgPlainEq, beq_iff_eq, reduceCtorEq] at h
    simp only [semv, @mutArgsPlainEq_sound ctx s0 ρ facts hf l _ h]
  | .made ns vs x b n e, c, h => by
    cases c <;> simp only [mutArgPlainEq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ha⟩ := h
    simp only [semv, @mutArgsPlainEq_sound ctx s0 ρ facts hf vs _ ha]
  | .region _, b, h | .bool _, b, h | .inRun _, b, h => by
    simp only [mutArgPlainEq, beq_iff_eq] at h; rw [h]

theorem mutArgsPlainEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : List SVal}, mutArgsPlainEq facts a b = true → semvList ctx s0 ρ a = semvList ctx s0 ρ b
  | [], [], _ => rfl
  | a :: ra, b :: rb, h => by
    simp only [mutArgsPlainEq, Bool.and_eq_true] at h
    simp only [semvList, @mutArgPlainEq_sound ctx s0 ρ facts hf a b h.1, @mutArgsPlainEq_sound ctx s0 ρ facts hf ra rb h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mutArgsPlainEq] at h
end

/-- Two rows shown to be equal are. -/
theorem entailEq_sound {ρ : Nat → Int} {facts : Facts} (hf : ∀ f ∈ facts, f.holds ρ) {a b : Row} {i1 r1 i2 r2 : Items}
    (h1 : entail facts (Lin.sub a b) i1 = .ok ((), r1)) (h2 : entail facts (Lin.sub b a) i2 = .ok ((), r2)) : ev ρ a = ev ρ b := by
  have p1 := entail_sound h1 ρ hf; have p2 := entail_sound h2 ρ hf
  simp only [ev_sub] at p1 p2; omega

mutual
theorem mutArgEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts}
    (hf : ∀ f ∈ facts, f.holds ρ) : ∀ {a b : SVal} {items rest : Items},
      mutArgEq facts a b items = .ok ((), rest) → semv ctx s0 ρ a = semv ctx s0 ρ b
  | .lin r1, b, _, _, h => by
    cases b <;> simp only [mutArgEq, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h <;> try exact (refuse_ok h).elim
    obtain ⟨_, _, h1, h2⟩ := V.bind_ok h
    simp only [semv, entailEq_sound hf h1 h2]
  | .slice k1 o1 l1, b, _, _, h | .inSlice k1 o1 l1, b, _, _, h => by
    cases b <;> simp only [mutArgEq, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h <;> try exact (refuse_ok h).elim
    next k2 o2 l2 =>
    by_cases hne : (k1 != k2) = true
    · simp only [hne, ↓reduceIte] at h; exact (refuse_ok h).elim
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have hk : k1 = k2 := by simpa using hne
    subst hk
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h; obtain ⟨_, _, h2, h⟩ := V.bind_ok h
    obtain ⟨_, _, h3, h4⟩ := V.bind_ok h
    simp only [semv, entailEq_sound hf h1 h2, entailEq_sound hf h3 h4]
  | .mutCall n1 f1 a1, b, _, _, h => by
    cases b <;> simp only [mutArgEq, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h <;> try exact (refuse_ok h).elim
    next n2 f2 a2 =>
    split at h
    · next he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at he; obtain ⟨rfl, rfl⟩ := he
      simp only [semv, @mutArgsEq_sound ctx s0 ρ facts hf a1 a2 _ _ h]
    · exact (refuse_ok h).elim
  | .put b1 o1 v1, b, _, _, h => by
    cases b <;> simp only [mutArgEq, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h <;> try exact (refuse_ok h).elim
    next b2 o2 v2 =>
    obtain ⟨_, _, hb, h⟩ := V.bind_ok h
    obtain ⟨_, _, h1, h⟩ := V.bind_ok h; obtain ⟨_, _, h2, h⟩ := V.bind_ok h
    obtain ⟨_, _, h3, h4⟩ := V.bind_ok h
    simp only [semv, @mutArgEq_sound ctx s0 ρ facts hf b1 b2 _ _ hb, entailEq_sound hf h1 h2, entailEq_sound hf h3 h4]
  | .items l, b, _, _, h => by
    cases b <;> simp only [mutArgEq, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h <;> try exact (refuse_ok h).elim
    next l2 => simp only [semv, @mutArgsEq_sound ctx s0 ρ facts hf l l2 _ _ h]
  | .made ns vs x b n e, c, _, _, h => by
    cases c <;> simp only [mutArgEq, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h <;> try exact (refuse_ok h).elim
    next ns2 vs2 x2 b2 n2 e2 =>
    split at h
    · next he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at he; obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
      simp only [semv, @mutArgsEq_sound ctx s0 ρ facts hf vs vs2 _ _ h]
    · exact (refuse_ok h).elim
  | .region _, b, _, _, h | .bool _, b, _, _, h | .inRun _, b, _, _, h => by
    simp only [mutArgEq] at h
    split at h
    · next he => rw [beq_iff_eq.mp he]
    · exact (refuse_ok h).elim

theorem mutArgsEq_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {facts : Facts}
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
