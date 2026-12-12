import Reader
import SoundTop

/-!
The four words of the reduction component. First do the arithmetic on natural
numbers. Then prove that the actual scalar definitions in a decoded job have
these values, using the same `Ode.Value` relation as the verifier.
-/
namespace Reduction
open Ode

def B : Nat := 2^51
def W : Nat := 2^64
def p : Nat := B^5 - 19

theorem modulus : p = 2^255 - 19 := by decide

structure Limbs where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def Limbs.number (x : Limbs) := x.a + B * (x.b + B * (x.c + B * (x.d + B * x.e)))
def Limbs.tight (x : Limbs) := x.a < B ∧ x.b < B ∧ x.c < B ∧ x.d < B ∧ x.e < B

structure Words where
  lo : Nat
  m₁ : Nat
  m₂ : Nat
  hi : Nat

def Words.number (x : Words) := x.lo + W * (x.m₁ + W * (x.m₂ + W * x.hi))
def Words.tight (x : Words) := x.lo < W ∧ x.m₁ < W ∧ x.m₂ < W ∧ x.hi < W

def Words.get (x : Words) (i : Nat) :=
  if i == 0 then x.lo else if i == 1 then x.m₁ else if i == 2 then x.m₂ else x.hi

def pack (x : Limbs) : Words :=
  ⟨x.a + x.b % 8192 * B,
   x.b / 8192 + x.c % 67108864 * 274877906944,
   x.c / 67108864 + x.d % 549755813888 * 33554432,
   x.d / 549755813888 + x.e * 4096⟩

/-- The carry out of the high limb and the five low digits of x + 19. -/
def split (x : Limbs) : Nat × Limbs :=
  let a := x.a + 19
  let b := x.b + a / B
  let c := x.c + b / B
  let d := x.d + c / B
  let e := x.e + d / B
  (e / B, ⟨a % B, b % B, c % B, d % B, e % B⟩)

def reduce (x : Limbs) := if (split x).1 == 1 then (split x).2 else x

theorem pack_number (x : Limbs) : (pack x).number = x.number := by
  simp only [Words.number, Limbs.number, pack, B, W]
  omega

theorem pack_tight (x : Limbs) (h : x.tight) : (pack x).tight := by
  simp only [Words.tight, Limbs.tight, pack, B, W] at *
  omega

theorem split_number (x : Limbs) :
    (split x).2.number + B^5 * (split x).1 = x.number + 19 := by
  simp only [Limbs.number, split, B]
  omega

theorem split_tight (x : Limbs) : (split x).2.tight := by
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
         Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem below (x : Limbs) (h : x.tight) : x.number < B^5 := by
  simp only [Limbs.tight, Limbs.number, B] at *
  omega

theorem reduce_tight (x : Limbs) (h : x.tight) : (reduce x).tight := by
  unfold reduce
  split
  · exact split_tight x
  · exact h

theorem reduce_number (x : Limbs) (h : x.tight) : (reduce x).number = x.number % p := by
  have hx := below x h
  have hr := below _ (split_tight x)
  have he := split_number x
  unfold reduce
  simp only [p, B, beq_iff_eq] at *
  split <;> omega

def atModulus : Limbs := ⟨B-19, B-1, B-1, B-1, B-1⟩
def outside : Limbs := ⟨B-38, B-1, B-1, B-1, 2*B-1⟩

theorem boundaries : atModulus.tight ∧ atModulus.number = p ∧
    outside.a < B ∧ outside.b < B ∧ outside.c < B ∧ outside.d < B ∧ outside.e = 2*B-1 := by
  unfold Limbs.tight
  decide

theorem domain_matters : outside.number = 2*p ∧ ¬ outside.tight ∧
    (pack (reduce outside)).number = p ∧ outside.number % p = 0 ∧ p ≠ 0 := by
  unfold Limbs.tight
  decide

/-! Identify the scalar definitions by their complete resolved syntax trees.
The names below are from the canonical contract, not the source glossary. -/

deriving instance DecidableEq for Ode.Def

def lit (x : Nat) : SExpr := .num x

def six (a b c d e i : SExpr) : SExpr :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons i .nil)))))

def params := ["a0", "a1", "a2", "a3", "a4", "a5"]
def args (x : Limbs) (i : Nat) : List Val :=
  [.int x.a, .int x.b, .int x.c, .int x.d, .int x.e, .int i]

def packDef : Def :=
  let a := SExpr.name "a0"
  let b := SExpr.name "a1"
  let c := SExpr.name "a2"
  let d := SExpr.name "a3"
  let e := SExpr.name "a4"
  let i := SExpr.name "a5"
  ⟨"f3", params,
   .ifx (.bin "==" i (lit 0))
     (.bin "+" a (.bin "*" (.bin "%" b (lit 8192)) (lit B)))
   (.ifx (.bin "==" i (lit 1))
     (.bin "+" (.bin "/" b (lit 8192)) (.bin "*" (.bin "%" c (lit 67108864)) (lit 274877906944)))
   (.ifx (.bin "==" i (lit 2))
     (.bin "+" (.bin "/" c (lit 67108864)) (.bin "*" (.bin "%" d (lit 549755813888)) (lit 33554432)))
     (.bin "+" (.bin "/" d (lit 549755813888)) (.bin "*" e (lit 4096)))))⟩

def carryDef : Def := ⟨"f4", ["a0"], .bin "/" (.name "a0") (lit B)⟩
def lowDef : Def := ⟨"f5", ["a0"], .bin "%" (.name "a0") (lit B)⟩
def carry (x : SExpr) : SExpr := .call "f4" (.cons x .nil)
def low (x : SExpr) : SExpr := .call "f5" (.cons x .nil)

def redDef : Def :=
  let a := SExpr.bin "+" (.name "a0") (lit 19)
  let b := SExpr.bin "+" (.name "a1") (carry a)
  let c := SExpr.bin "+" (.name "a2") (carry b)
  let d := SExpr.bin "+" (.name "a3") (carry c)
  let e := SExpr.bin "+" (.name "a4") (carry d)
  ⟨"f2", params, .ifx (.bin "==" (carry e) (lit 1))
    (.call "f3" (six (low a) (low b) (low c) (low d) (low e) (.name "a5")))
    (.call "f3" (six (.name "a0") (.name "a1") (.name "a2") (.name "a3") (.name "a4") (.name "a5")))⟩

abbrev Matches (ds : List Def) : Prop :=
  findDef ds "f2" = some redDef ∧ findDef ds "f3" = some packDef ∧
  findDef ds "f4" = some carryDef ∧ findDef ds "f5" = some lowDef

def applies (ds : List Def) : Bool := decide (Matches ds)

/-! Reason in `Value`, without guessing a common depth for evaluation. -/

abbrev Gives (ds : List Def) (env : List (String × Val)) (e : SExpr) (n : Nat) : Prop :=
  Value ds env e (.int n)

section
variable {ds : List Def} {env : List (String × Val)} {a b c : SExpr} {x y z : Nat}

theorem literal (n : Nat) : Gives ds env (lit n) n := Value.num (Int.natCast_nonneg n)

theorem add (ha : Gives ds env a x) (hb : Gives ds env b y) :
    Gives ds env (.bin "+" a b) (x+y) := Value.bin ha hb (by simp [binop])

theorem mul (ha : Gives ds env a x) (k : Nat) : Gives ds env (.bin "*" a (lit k)) (x*k) :=
  Value.bin ha (literal k) (by simp [binop])

theorem quot (ha : Gives ds env a x) (k : Nat) (hk : 0 < k) :
    Gives ds env (.bin "/" a (lit k)) (x/k) :=
  Value.bin ha (literal k) (by simp [binop, hk])

theorem rem (ha : Gives ds env a x) (k : Nat) (hk : 0 < k) :
    Gives ds env (.bin "%" a (lit k)) (x%k) :=
  Value.bin ha (literal k) (by simp [binop, hk])

theorem branch (ha : Gives ds env a x) (k : Nat) (hb : Gives ds env b y) (hc : Gives ds env c z) :
    Gives ds env (.ifx (.bin "==" a (lit k)) b c) (if x == k then y else z) := by
  have test : Value ds env (.bin "==" a (lit k)) (.bool (x == k)) := by
    apply Value.bin ha (literal k)
    simp [binop]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact Int.ofNat_inj)
  apply (Value.ifx test _).mpr
  split <;> assumption

theorem carry_value (h : Matches ds) (ha : Gives ds env a x) : Gives ds env (carry a) (x/B) := by
  apply (Value.call (by decide) (by decide) h.2.2.1 (by rfl) (Values.cons ha Values.nil) _).mpr
  exact quot (Value.name (by rfl)) B (by decide)

theorem low_value (h : Matches ds) (ha : Gives ds env a x) : Gives ds env (low a) (x%B) := by
  apply (Value.call (by decide) (by decide) h.2.2.2 (by rfl) (Values.cons ha Values.nil) _).mpr
  exact rem (Value.name (by rfl)) B (by decide)

end

section
variable {ds : List Def} {env : List (String × Val)} {es : SExpr}

theorem six_values (x : Limbs) (i : Nat) {a b c d e j : SExpr}
    (ha : Gives ds env a x.a) (hb : Gives ds env b x.b) (hc : Gives ds env c x.c)
    (hd : Gives ds env d x.d) (he : Gives ds env e x.e) (hi : Gives ds env j i) :
    Values ds env (six a b c d e j) (args x i) :=
  Values.cons ha (Values.cons hb (Values.cons hc (Values.cons hd
    (Values.cons he (Values.cons hi Values.nil)))))

theorem formals (ds : List Def) (x : Limbs) (i : Nat) :
    let ctx := params.zip (args x i)
    Gives ds ctx (.name "a0") x.a ∧ Gives ds ctx (.name "a1") x.b ∧
    Gives ds ctx (.name "a2") x.c ∧ Gives ds ctx (.name "a3") x.d ∧
    Gives ds ctx (.name "a4") x.e ∧ Gives ds ctx (.name "a5") i := by
  dsimp only
  exact ⟨Value.name (by rfl), Value.name (by rfl), Value.name (by rfl),
         Value.name (by rfl), Value.name (by rfl), Value.name (by rfl)⟩

theorem pack_value (h : Matches ds) (x : Limbs) (i : Nat) (hv : Values ds env es (args x i)) :
    Gives ds env (.call "f3" es) ((pack x).get i) := by
  apply (Value.call (by decide) (by decide) h.2.1 (by rfl) hv _).mpr
  obtain ⟨a,b,c,d,e,j⟩ := formals ds x i
  exact branch j 0 (add a (mul (rem b 8192 (by decide)) B))
    (branch j 1 (add (quot b 8192 (by decide)) (mul (rem c 67108864 (by decide)) 274877906944))
    (branch j 2 (add (quot c 67108864 (by decide)) (mul (rem d 549755813888 (by decide)) 33554432))
      (add (quot d 549755813888 (by decide)) (mul e 4096))))

/-- The helper packs five limbs without reducing them. If the fifth
limb can reach 2^52, its high output no longer fits in one word. -/
def tooHigh : SExpr :=
  .call "f3" (six (lit 0) (lit 0) (lit 0) (lit 0) (lit (2^52)) (lit 3))

theorem fifth (hc : applies ds = true) :
    Gives ds [] tooHigh W ∧ ∀ v < W, ¬ Gives ds [] tooHigh v := by
  let x : Limbs := ⟨0, 0, 0, 0, 2^52⟩
  have size : (pack x).get 3 = W := by decide +revert
  have big : Gives ds [] tooHigh W := by
    rw [← size]
    apply pack_value (of_decide_eq_true hc) x 3
    exact six_values x 3 (literal _) (literal _) (literal _) (literal _) (literal _) (literal _)
  refine ⟨big, ?_⟩
  intro v small hv
  have eq : v = W := Int.ofNat_inj.mp (Val.int.inj (Value.unique hv big))
  exact Nat.ne_of_lt small eq

theorem choose (x : Limbs) (i : Nat) : (pack (reduce x)).get i =
    if (split x).1 == 1 then (pack (split x).2).get i else (pack x).get i := by
  unfold reduce
  split <;> rfl

/-- The arguments can be expressions, not just literals. This is the
connection needed at a call from another definition. -/
theorem red_value (h : Matches ds) (x : Limbs) (i : Nat) (hv : Values ds env es (args x i)) :
    Gives ds env (.call "f2" es) ((pack (reduce x)).get i) := by
  rw [choose]
  apply (Value.call (by decide) (by decide) h.1 (by rfl) hv _).mpr
  obtain ⟨a,b,c,d,e,j⟩ := formals ds x i
  have u := add a (literal 19)
  have v := add b (carry_value h u)
  have r := add c (carry_value h v)
  have s := add d (carry_value h r)
  have t := add e (carry_value h s)
  exact branch (carry_value h t) 1
    (pack_value h (split x).2 i (six_values (split x).2 i
      (low_value h u) (low_value h v) (low_value h r) (low_value h s) (low_value h t) j))
    (pack_value h x i (six_values x i a b c d e j))

def call (x : Limbs) (i : Nat) : SExpr :=
  .call "f2" (six (lit x.a) (lit x.b) (lit x.c) (lit x.d) (lit x.e) (lit i))

theorem result (h : Matches ds) (x : Limbs) (i : Nat) : Gives ds [] (call x i) ((pack (reduce x)).get i) :=
  red_value h x i (six_values x i (literal _) (literal _) (literal _) (literal _) (literal _) (literal i))

/-- Existence, range and agreement with any value in hand, for every
entry in the mathematical domain. No assumption about machine inputs. -/
theorem meaning (hc : applies ds = true) (x : Limbs) (hx : x.tight) :
    ∃ w : Words, w.tight ∧ w.number = x.number % p ∧
      ∀ i : Nat, i < 4 → ∀ v : Val, Value ds [] (call x i) v ↔ v = .int (w.get i) := by
  have h : Matches ds := of_decide_eq_true hc
  refine ⟨pack (reduce x), pack_tight _ (reduce_tight x hx),
          (pack_number _).trans (reduce_number x hx), ?_⟩
  intro i _ v
  exact ⟨fun hv => Value.unique hv (result h x i), fun e => e.symm ▸ result h x i⟩

theorem wider (hc : applies ds = true) :
    ∃ w : Words, w.number ≠ outside.number % p ∧
      ∀ i : Nat, i < 4 → Gives ds [] (call outside i) (w.get i) := by
  refine ⟨pack (reduce outside), ?_, fun i _ => result (of_decide_eq_true hc) outside i⟩
  obtain ⟨_, _, hw, hr, hn⟩ := domain_matters
  rw [hw, hr]
  exact hn

end

/-! Derive the values of the three remaining definitions that occur in
the export, including the two changes of representation. -/

def readDef : Def := ⟨"f6", ["a0", "a1"], leReadExpr "a0" "a1" 7⟩

def readAt (off : Nat) : SExpr := .call "f6" (.cons (.name "a0") (.cons (lit off) .nil))

def selectDef : Def := ⟨"f1", ["a0", "a1"],
  .call "f2" (six (readAt 0) (readAt 8) (readAt 16) (readAt 24) (readAt 32) (.name "a1"))⟩

def element : SExpr := .call "f1" (.cons (.name "a0") (.cons (.name "v0") .nil))

def bytesDef : Def := ⟨"f0", ["a0"],
  .call "le_bytes" (.cons (lit 8) (.cons (.each element "v0" (lit 0) (lit 4)) .nil))⟩

abbrev Wrappers (ds : List Def) : Prop :=
  Matches ds ∧ findDef ds "f6" = some readDef ∧ findDef ds "f1" = some selectDef ∧
  findDef ds "f0" = some bytesDef

def buffer (m : Nat → Byte) (a n : Nat) := (List.range n).map fun k => (m (a+k)).val

def input (m : Nat → Byte) (a : Nat) : Limbs :=
  ⟨load m (a+0) 8, load m (a+8) 8, load m (a+16) 8, load m (a+24) 8, load m (a+32) 8⟩

section
variable {ds : List Def} {m : Nat → Byte} {a width : Nat}

theorem read_value (h : Wrappers ds) {env : List (String × Val)}
    (buf : Value ds env (.name "a0") (.bytes (buffer m a width))) (off : Nat) (fits : off + 8 ≤ width) :
    Gives ds env (readAt off) (load m (a+off) 8) := by
  have argsOk := Values.cons buf (Values.cons (literal off) Values.nil)
  apply (Value.call (by decide) (by decide) h.2.1 (by rfl) argsOk _).mpr
  let n := load m (a+off) 8
  have bits (j : Nat) (hj : j ≤ 7) : (buffer m a width)[off+j]? = some (n / 256^j % 256) := by
    rw [show n / 256^j % 256 = _ from load_byteAt_gen 8 (a+off) j m (by omega)]
    simp [buffer, show off+j < width by omega, Nat.add_assoc]
  have read := leReadExpr_sound (defs := ds) (b := "a0") (o := "a1") (by decide) 7 bits
  rw [Nat.mod_eq_of_lt (load_lt_pow256 m 8 (a+off))] at read
  exact read

theorem select_value (h : Wrappers ds) (room : 40 ≤ width) (i : Nat) :
    Gives ds [("v0", .int i), ("a0", .bytes (buffer m a width))] element ((pack (reduce (input m a))).get i) := by
  let env := [("v0", Val.int i), ("a0", Val.bytes (buffer m a width))]
  have bs : Value ds env (.name "a0") (.bytes (buffer m a width)) := Value.name (by rfl)
  have v : Gives ds env (.name "v0") i := Value.name (by rfl)
  have vs := Values.cons bs (Values.cons v Values.nil)
  apply (Value.call (by decide) (by decide) h.2.2.1 (by rfl) vs _).mpr
  let ctx := [("a0", Val.bytes (buffer m a width)), ("a1", Val.int i)]
  have b : Value ds ctx (.name "a0") (.bytes (buffer m a width)) := Value.name (by rfl)
  apply red_value h.1 (input m a) i
  exact six_values _ _ (read_value h b 0 (by omega)) (read_value h b 8 (by omega))
    (read_value h b 16 (by omega)) (read_value h b 24 (by omega))
    (read_value h b 32 room) (Value.name (by rfl))

/-- The byte at offset k of a sequence of words in little-endian order. -/
def image (word : Nat → Nat) (k : Nat) : Byte :=
  ⟨word (k/8) / 256^(k%8) % 256, Nat.mod_lt _ (by decide)⟩

theorem word_read {word : Nat → Nat} (i : Nat) (hw : word i < W)
    (hb : ∀ j < 8, (m (a+j)).val = (image word (i*8+j)).val) : load m a 8 = word i := by
  apply load_of_bytesLE _ _ _ _ hw
  intro j hj
  rw [hb j hj]
  simp only [image, show (i*8+j) / 8 = i by omega, show (i*8+j) % 8 = j by omega]

theorem Words.tight.get_lt {w : Words} (hw : w.tight) (i : Nat) : w.get i < W := by
  unfold Words.get
  split
  · exact hw.1
  split
  · exact hw.2.1
  split
  · exact hw.2.2.1
  · exact hw.2.2.2

theorem serialized (h : Wrappers ds) (room : 40 ≤ width) (hx : (input m a).tight) :
    Value ds [("a1", .bytes (buffer m a width))] (.call "f0" (.cons (.name "a1") .nil))
      (.bytes (buffer (image (pack (reduce (input m a))).get) 0 32)) := by
  have hw := pack_tight _ (reduce_tight (input m a) hx)
  have arg : Value ds [("a1", .bytes (buffer m a width))] (.name "a1") (.bytes (buffer m a width)) :=
    Value.name (by rfl)
  apply (Value.call (by decide) (by decide) h.2.2.2 (by rfl) (Values.cons arg Values.nil) _).mpr
  let w := pack (reduce (input m a))
  refine eachOfStrided_body_value (d := bytesDef) (b := element) (x := "v0") (hi := 4) (eb := 8)
    (image w.get) 0 (by decide) (Or.inr rfl) ?_
  intro j _
  rw [word_read (word := w.get) j (hw.get_lt j) (by intros; simp [w])]
  exact select_value h room j

/-- Two adjoining little-endian loads form one number. -/
theorem load_parts (m : Nat → Byte) (a i j : Nat) :
    load m a (i+j) = load m a i + 256^i * load m (a+i) j := by
  induction i generalizing a with
  | zero => simp [load]
  | succ i ih =>
    rw [Nat.succ_add, load, ih, load, Nat.pow_succ', show a+i.succ = a+1+i by omega]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem joined {w : Words} (hw : w.tight) (hb : ∀ k < 32, (m (a+k)).val = (image w.get k).val) :
    load m a 32 = w.number := by
  have word (i : Nat) (hi : i < 4) : load m (a+i*8) 8 = w.get i := by
    apply word_read (word := w.get) i (hw.get_lt i)
    intro j hj
    rw [Nat.add_assoc]
    exact hb _ (by omega)
  rw [load_parts m a 8 24, load_parts m (a+8) 8 16, load_parts m (a+8+8) 8 8]
  change load m (a+0*8) 8 + W * (load m (a+1*8) 8 + W *
    (load m (a+2*8) 8 + W * load m (a+3*8) 8)) = w.number
  rw [word 0 (by decide), word 1 (by decide), word 2 (by decide), word 3 (by decide)]
  rfl

end

/-! Read just the premises needed for the numerical conclusion. The
machine verdict still requires the whole contract. -/

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure

def promise : Ensure :=
  ⟨"a0", lit 0, lit 32, .call "f0" (.cons (.name "a1") .nil)⟩

def offsets : List Nat := [0, 8, 16, 24, 32]

abbrev Layout (c : Contract) (width : Nat) : Prop :=
  c.args = [("a0", .out 32), ("a1", .bytesConst width)] ∧ c.customArgs = none ∧
  c.result = none ∧ promise ∈ c.ensures ∧
  40 ≤ width ∧ offsets.all (fun i => decide (("a1", i, 8, B) ∈ c.regBounds)) = true

def dst (c : Contract) : Nat := if c.arm64 then 0 else 7
def src (c : Contract) : Nat := if c.arm64 then 1 else 6

section
variable {c : Contract} {program : Program} {s t : State} {ds : List Def} {width : Nat}

theorem regions (h : Layout c width) (s : State) :
    c.outs = [("a0", dst c, 32)] ∧ c.bytesConsts = [("a1", src c, width)] ∧
    c.valArrays = [] ∧ c.env s = [("a1", .bytes (buffer s.mem (s.reg (src c)) width))] := by
  simp only [Contract.outs, Contract.bytesConsts, Contract.valArrays, Contract.env,
    h.1, Contract.argRegs, h.2.1, src, dst]
  cases c.arm64 <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem field (h : Layout c width) (hp : c.pre program s) {i b : Nat}
    (mem : ("a1", i, 8, b) ∈ c.regBounds) (fits : i+8 ≤ width) :
    load s.mem (s.reg (src c)+i) 8 < b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := hp
  exact bounds _ _ _ _ mem _ _ (by rw [(regions h s).2.1]; exact .head _) fits

theorem entry (h : Layout c width) (hp : c.pre program s) : (input s.mem (s.reg (src c))).tight := by
  obtain ⟨room, bounds⟩ := h.2.2.2.2
  have atOff (i : Nat) (hi : i ∈ offsets) (fits : i+8 ≤ 40) : load s.mem (s.reg (src c)+i) 8 < B :=
    field h hp (of_decide_eq_true (List.all_eq_true.mp bounds i hi)) (Nat.le_trans fits room)
  exact ⟨atOff 0 (by decide) (by decide), atOff 8 (by decide) (by decide),
    atOff 16 (by decide) (by decide), atOff 24 (by decide) (by decide), atOff 32 (by decide) (by decide)⟩

theorem same_bytes {l r : List Nat} (h : Val.bytes l = Val.bytes r) : l = r := by
  let nat : Val → Nat := fun v => match v with | .int n => n.toNat | _ => 0
  have eq := congrArg (List.map nat) (Val.list.inj h)
  simpa [List.map_map, Function.comp_def, nat] using eq

/-- Both addresses are the ones the caller supplied, even if the function
has used the argument registers for something else before returning. -/
def remainder (c : Contract) (s t : State) : Prop :=
  load t.mem (s.reg (dst c)) 32 = (input s.mem (s.reg (src c))).number % p

theorem stored (hw : Wrappers ds) (h : Layout c width) (hp : c.pre program s) (post : c.post ds s t) :
    remainder c s t := by
  have room := h.2.2.2.2.1
  obtain ⟨outputs, _, noArrays, env⟩ := regions h s
  have preVals : c.preVals ds s := by
    intro x r l ch el member
    rw [noArrays] at member
    cases member
  obtain ⟨_, _, _, _, _, _, promises, _⟩ := post
  obtain ⟨r, n, lo, hi, data, mem, first, _, value, _, _, _, written⟩ :=
    (promises preVals).1 promise h.2.2.2.1
  rw [outputs, List.mem_singleton] at mem
  cases mem
  have start : lo = 0 := Val.int.inj (Value.unique first (Value.num (by decide)))
  subst lo
  rw [Contract.envAfter, h.2.2.1] at value
  simp only [env] at value
  have tight := entry h hp
  have eq := same_bytes (Value.unique value (serialized hw room tight))
  subst data
  unfold remainder
  rw [← reduce_number _ tight, ← pack_number]
  apply joined (pack_tight _ (reduce_tight _ tight))
  intro k hk
  have got := written k (by simpa [buffer] using hk)
  simpa [buffer] using got

end

/-- All tests below select the contract by name in the job being checked. -/
def atName (job : Job) (name : String) (test : Contract → Bool) : Bool :=
  match job.fns.find? (fun f => f.name == name) with
  | none => false
  | some f => test f.contract

/-- Applicability of the byte argument is separate from machine acceptance.
The requested input extent must match exactly. -/
def covers (job : Job) (name : String) (width : Nat) : Bool :=
  atName job name fun c => decide (Wrappers job.defs ∧ Layout c width)

/-- A direct corollary of the existing verifier theorem. Keep all machine
obligations, permissions and postconditions. Add the number in memory. -/
theorem from_verdict (job : Job) (name : String) (world : List Program) {width : Nat}
    (linked : Linked world job.fns) (ok : verdictAll job.pieces job.defs job.fns = none)
    (here : covers job name width = true) :
    ∃ f ∈ job.fns, f.name = name ∧ job.fns.find? (fun g => g.name == name) = some f ∧
    ∃ program, findProgram world name = some program ∧ program.code = f.code ∧ program.fits ∧
      ∀ s, Loaded job.pieces s → f.contract.clear world job.pieces s → f.contract.pre program s →
        RunsPlain world (f.contract.perm job.pieces s) program
          (fun t => f.contract.post job.defs s t ∧ remainder f.contract s t) s := by
  cases found : job.fns.find? (fun f => f.name == name) with
  | none => simp [covers, atName, found] at here
  | some f =>
    have member := List.mem_of_find?_eq_some found
    have matched := List.find?_some found
    have same : f.name = name := beq_iff_eq.mp matched
    have useAt : Wrappers job.defs ∧ Layout f.contract width := by
      simpa only [covers, atName, found, decide_eq_true_eq] using here
    obtain ⟨program, bound, meets⟩ := verify_all_sound world _ _ _ linked ok f member
    obtain ⟨q, lookup, code, fits⟩ := linked f member
    rw [bound] at lookup
    cases lookup
    rw [same] at bound
    refine ⟨f, member, same, rfl, program, bound, code, fits, ?_⟩
    intro s loaded clear pre
    exact runsPlain_mono (fun _ post => ⟨post, stored useAt.1 useAt.2 pre post⟩)
      (meets s loaded clear pre)

/-! ## An entry for every pair

Number the input words from byte 512, with the output address a parameter. The stack ends
at 2048. On x86-64 the return slot occupies its last eight bytes; AArch64
uses the link register. Both return to 3072. Code starts at 4096. -/

def digits (n : Nat) : Limbs :=
  ⟨n % B, n / B % B, n / B^2 % B, n / B^3 % B, n / B^4⟩

theorem digits_exact (n : Nat) (h : n < 2^255) :
    (digits n).tight ∧ (digits n).number = n := by
  simp only [Limbs.tight, Limbs.number, digits, B]
  omega

def initialWords (x : Limbs) (z : Nat) : Nat → Nat
  | 64 => x.a
  | 65 => x.b
  | 66 => x.c
  | 67 => x.d
  | 68 => x.e
  | 69 => z
  | 255 => 3072
  | _ => 0

def registers (c : Contract) (out r : Nat) : Nat :=
  if r = RSP then 2048 - c.slot else if r = LINK then 3072
  else if r = dst c then out else if r = src c then 512 else 0

/-- The smaller of the two stack bottoms is 2048 minus eight for the
return slot and 256 for the frame. This is a sufficient placement. -/
abbrev Room (width out : Nat) := 512 + width ≤ out ∧ out + 32 ≤ 1784 ∧ out % 8 = 0

def start (c : Contract) (program : Program) (out : Nat) (x : Limbs) (z : Nat) : State :=
  { reg := registers c out, mem := image (initialWords x z), rip := program.base,
    zf := false, cf := false, vec := fun _ _ => 0, data := fun _ => 0 }

section
variable {x : Limbs} {z : Nat} {c : Contract} {program : Program}

theorem initial_word (hx : x.tight) (hz : z < W) (i : Nat) :
    load (image (initialWords x z)) (i*8) 8 = initialWords x z i := by
  apply word_read (word := initialWords x z) i _ (by intros; rfl)
  simp only [Limbs.tight, B, W] at *
  unfold initialWords
  split <;> omega

theorem pointers (c : Contract) (out : Nat) :
    registers c out (dst c) = out ∧ registers c out (src c) = 512 := by
  cases h : c.arm64 <;> simp [registers, dst, src, RSP, LINK, h]

theorem placed (hx : x.tight) (hz : z < W) (c : Contract) (program : Program) (out : Nat) :
    let s := start c program out x z
    input s.mem (s.reg (src c)) = x ∧ load s.mem (s.reg (src c)+40) 8 = z ∧ c.backTo s = 3072 := by
  simp only [start, (pointers c out).2]
  have atOff (j i : Nat) (pos : 512 + j = i*8) :
      load (image (initialWords x z)) (512+j) 8 = initialWords x z i := by
    rw [pos, initial_word hx hz]
  rw [input, atOff 0 64 rfl, atOff 8 65 rfl, atOff 16 66 rfl, atOff 24 67 rfl,
      atOff 32 68 rfl, atOff 40 69 rfl]
  refine ⟨rfl, rfl, ?_⟩
  unfold Contract.backTo
  split
  · rfl
  · rename_i h
    simp only [show registers c out RSP = 2048 - c.slot from rfl, Contract.slot, ite_eq_right h]
    exact initial_word hx hz 255

end

/-- Give each function one 4096-byte region, in the order of first occurrence. -/
def place (job : Job) (f : Fn) : Program :=
  ⟨f.name, 4096 * ((job.fns.map Fn.name).idxOf f.name + 1), f.code⟩

def world (job : Job) := job.fns.map (place job)

abbrev Spaced (w : List Program) : Prop :=
  w.Pairwise (fun p q => p.base + 4096 ≤ q.base) ∧
  w.all (fun p => decide (4096 ≤ p.base ∧ p.base + 4096 < M64) &&
    p.code.all (fun oi => decide (oi.1 < oi.2.next ∧ oi.2.next ≤ 4096))) = true

/-- In this arrangement, repeated names would share a base address. -/
theorem found {job : Job} {fs : List Fn} {f : Fn}
    (apart : (fs.map (place job)).Pairwise (fun p q => p.base + 4096 ≤ q.base))
    (member : f ∈ fs) : fs.find? (fun g => g.name == f.name) = some f := by
  induction fs with
  | nil => cases member
  | cons g gs ih =>
    rw [List.map_cons, List.pairwise_cons] at apart
    rcases List.mem_cons.mp member with rfl | mem
    · simp
    · have ne : g.name ≠ f.name := by
        intro same
        have h := apart.1 _ (List.mem_map_of_mem mem)
        simp only [place, same] at h
        omega
      rw [List.find?_cons, beq_eq_false_iff_ne.mpr ne]
      exact ih apart.2 mem

theorem linked {job : Job} (space : Spaced (world job)) : Linked (world job) job.fns := by
  intro f mem
  refine ⟨place job f, ?_, rfl, ?_⟩
  · unfold findProgram world
    rw [List.find?_map]
    have chosen := found (job := job) space.1 mem
    exact congrArg (Option.map (place job)) chosen
  · have h := List.all_eq_true.mp space.2 (place job f) (List.mem_map_of_mem mem)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    intro i hi
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (h.2 i hi).2 _) h.1.2

/-- The bounds on a read-only region must cover every proposed input.
The order of the clauses does not matter. Layout already requires all
five limb bounds. -/
def fields (wide : Bool) :=
  (offsets.map fun i => ("a1", i, 8, B)) ++ if wide then [] else [("a1", 40, 8, 8)]

abbrev Caller (c : Contract) (wide : Bool) : Prop :=
  c.stack = 256 ∧ c.stackBits.isNone = true ∧ c.bounds = [] ∧ c.atLeast = [] ∧
  c.preLines.all (fun l => decide (0 ≤ l.1 ∧ l.2 = [])) = true ∧
  c.aligns = [("a0", 8), ("a1", 8)] ∧ c.disjoint = [("a0", "a1", 1)] ∧
  c.regBounds.all (fun b => decide (b ∈ fields wide)) = true ∧
  (wide = false → ("a1", 40, 8, 8) ∈ c.regBounds)

def limit (wide : Bool) : Nat := if wide then W else 8

/-- The byte theorem is conditional on entry. This additional test is
for constructing the entry in the same job. -/
def admits (job : Job) (name : String) (wide : Bool) : Bool :=
  covers job name 48 && job.pieces.isEmpty && decide (Spaced (world job)) &&
    atName job name (fun c => decide (Caller c wide))

theorem selected {job : Job} {name : String} {wide : Bool} (test : admits job name wide = true) :
    covers job name 48 = true ∧ job.pieces = [] ∧ Spaced (world job) ∧
    ∀ f ∈ job.fns, f.name = name → job.fns.find? (fun g => g.name == name) = some f ∧
      Layout f.contract 48 ∧ Caller f.contract wide := by
  simp only [admits, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at test
  obtain ⟨⟨⟨here, empty⟩, space⟩, more⟩ := test
  refine ⟨here, empty, space, ?_⟩
  intro f mem same
  have pick := found (job := job) space.1 mem
  rw [same] at pick
  simp only [covers, atName, pick, decide_eq_true_eq] at here more
  exact ⟨pick, here.2, more⟩

section
variable {wide : Bool} {c : Contract} {program : Program} {s : State} {width out : Nat}

theorem sixth (h : Layout c 48) (caller : Caller c wide) (hp : c.pre program s) :
    load s.mem (s.reg (src c)+40) 8 < limit wide := by
  obtain ⟨_, _, _, _, _, _, _, _, last⟩ := caller
  cases wide
  · exact field h hp (last rfl) (by decide)
  · exact load_lt_pow256 _ _ _

theorem bounds_for (h : Layout c width) (caller : Caller c wide)
    (tight : (input s.mem (s.reg (src c))).tight)
    (last : wide = false → load s.mem (s.reg (src c)+40) 8 < 8) :
    ∀ x off sz b, (x, off, sz, b) ∈ c.regBounds → ∀ r n, (x, r, n) ∈ c.bytesConsts →
      off + sz ≤ n → load s.mem (s.reg r + off) sz < b := by
  obtain ⟨_, _, _, _, _, _, _, allowed, _⟩ := caller
  intro name off sz b member r n region _
  rw [(regions h s).2.1, List.mem_singleton] at region
  cases region
  have seen := of_decide_eq_true (List.all_eq_true.mp allowed _ member)
  rcases List.mem_append.mp seen with limb | extra
  · obtain ⟨i, hi, eq⟩ := List.mem_map.mp limb
    cases eq
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact tight.1
    · exact tight.2.1
    · exact tight.2.2.1
    · exact tight.2.2.2.1
    · exact tight.2.2.2.2
  · cases wide
    · simp at extra
      obtain ⟨rfl, rfl, rfl⟩ := extra
      exact last rfl
    · cases extra

theorem stack (caller : Caller c wide) (s : State) : c.stackAt s = 256 := by
  simp [Contract.stackAt, caller.1, Option.isNone_iff_eq_none.mp caller.2.1]

theorem apart {w : List Program} (h : Layout c width) (room : Room width out)
    (above : ∀ q ∈ w, 4096 ≤ q.base) (reg : s.reg = registers c out) :
    c.clear w [] s := by
  intro a fixed
  have high : 4096 ≤ a := by
    rcases fixed with data | ⟨q, member, i, _, lo, _⟩
    · simp [inPieces] at data
    · have := above q member
      omega
  have slot : c.slot ≤ 8 := by unfold Contract.slot; split <;> decide
  have sp : s.reg RSP = 2048 - c.slot := by rw [reg]; rfl
  have dest : s.reg (dst c) = out := by rw [reg, (pointers c out).1]
  have := room.2.1
  simp [Contract.inFrame, Contract.inOut, (regions h s).1, dest, sp]
  omega

theorem addressing (h : Layout c width) (s : State) :
    c.regions = [(src c, .const width)] ∧ c.fixeds = [] ∧ c.cleanAtEntry = [RSP, dst c, src c] ∧
    c.regOf "a0" = some (dst c) ∧ c.regOf "a1" = some (src c) ∧
    c.bufSpan s "a0" = some (s.reg (dst c), 32) ∧ c.bufSpan s "a1" = some (s.reg (src c), width) := by
  simp only [Contract.regions, Contract.fixeds, Contract.cleanAtEntry, Contract.regOf,
    Contract.bufSpan, h.1, Contract.argRegs, h.2.1, src, dst]
  cases c.arm64 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem call_ready (h : Layout c width) (caller : Caller c wide) (fits : program.fits)
    (room : Room width out) (pc : s.rip = program.base) (reg : s.reg = registers c out)
    (tight : (input s.mem (s.reg (src c))).tight)
    (last : wide = false → load s.mem (s.reg (src c)+40) 8 < 8) : c.pre program s := by
  obtain ⟨beyond, below, aligned⟩ := room
  have budget := stack caller s
  have bounds := bounds_for h caller tight last
  obtain ⟨_, _, numbers, lower, lines, aligns, disjoint, _⟩ := caller
  obtain ⟨outs, _, values, _⟩ := regions h s
  obtain ⟨read, fixed, _, dstReg, srcReg, dstSpan, srcSpan⟩ := addressing h s
  have sp : s.reg RSP = 2048 - c.slot := by rw [reg]; rfl
  have dest : s.reg (dst c) = out := by rw [reg, (pointers c out).1]
  have arg : s.reg (src c) = 512 := by rw [reg, (pointers c out).2]
  have small (r : Nat) : s.reg r < M64 := by
    rw [reg, registers]
    unfold M64
    repeat' first | split | omega
  have linear (k ts) (mem : (k, ts) ∈ c.preLines) : 0 ≤ preLineVal c s k ts := by
    obtain ⟨nonneg, rfl⟩ := of_decide_eq_true (List.all_eq_true.mp lines _ mem)
    simpa [preLineVal] using nonneg
  refine ⟨pc, small, ?_, ?_, fits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, linear, ?_, ?_, ?_, bounds⟩
  all_goals simp [budget, sp, outs, read, fixed, values, numbers, lower, Contract.tableAt,
    aligns, disjoint, RegionLen.val, dest, arg, M64, Contract.slot]
  all_goals grind only

end

/-- Read the represented pair at the actual input address. -/
def Represents (job : Job) (c : Contract) (program : Program) (n z : Nat) (s : State) : Prop :=
  Loaded job.pieces s ∧ c.clear (world job) job.pieces s ∧ c.pre program s ∧
  (input s.mem (s.reg (src c))).number = n ∧ load s.mem (s.reg (src c)+40) 8 = z

theorem supply {job : Job} {wide : Bool} {c : Contract} {program : Program}
    (empty : job.pieces = []) (space : Spaced (world job)) (fits : program.fits)
    (h : Layout c 48) (caller : Caller c wide) {n z : Nat} (hn : n < 2^255) (hz : z < limit wide) :
    let s := start c program 1024 (digits n) z
    Represents job c program n z s ∧ c.backTo s = 3072 := by
  obtain ⟨tight, value⟩ := digits_exact n hn
  have small : z < W := Nat.lt_of_lt_of_le hz (by unfold limit; split <;> decide)
  obtain ⟨limbs, last, back⟩ := placed tight small c program 1024
  have room : Room 48 1024 := by decide
  refine ⟨⟨?_, ?_, call_ready h caller fits room rfl rfl ?_ ?_, ?_, last⟩, back⟩
  · simp [empty, Loaded]
  · rw [empty]
    refine apart h room ?_ rfl
    intro q member
    have b := List.all_eq_true.mp space.2 q member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at b
    exact b.1.1
  · rw [limbs]; exact tight
  · rintro rfl; rw [last]; exact hz
  · rw [limbs]; exact value

theorem numbered {s : State} {c : Contract} {n : Nat} {ds : List Def}
    (number : (input s.mem (s.reg (src c))).number = n) (t : State)
    (h : c.post ds s t ∧ remainder c s t) :
    c.post ds s t ∧ load t.mem (s.reg (dst c)) 32 = n % (2^255-19) := by
  rw [← number, ← modulus]
  exact h

/-- The same world works for all inputs. The first conclusion about each
pair is an equivalence, not just a bound on the entries that happen to
exist. The second covers every such entry, not only the one we built. -/
theorem exact_domain (job : Job) (name : String) (wide : Bool)
    (ok : verdictAll job.pieces job.defs job.fns = none) (test : admits job name wide = true) :
    Spaced (world job) ∧ Linked (world job) job.fns ∧
    ∃ f ∈ job.fns, f.name = name ∧ ∃ program, findProgram (world job) name = some program ∧
      program.code = f.code ∧ ∀ n z : Nat,
      ((∃ s, Represents job f.contract program n z s) ↔ n < 2^255 ∧ z < limit wide) ∧
      ∀ s, Represents job f.contract program n z s →
        RunsPlain (world job) (f.contract.perm job.pieces s) program
          (fun t => f.contract.post job.defs s t ∧ load t.mem (s.reg (dst f.contract)) 32 = n % (2^255-19)) s := by
  obtain ⟨here, empty, space, pick⟩ := selected test
  have link := linked space
  obtain ⟨f, mem, same, _, program, bound, code, fits, run⟩ := from_verdict job name _ link ok here
  obtain ⟨_, layout, caller⟩ := pick f mem same
  refine ⟨space, link, f, mem, same, program, bound, code, ?_⟩
  intro n z
  constructor
  · constructor
    · rintro ⟨s, _, _, pre, number, last⟩
      rw [← number, ← last]
      exact ⟨below _ (entry layout pre), sixth layout caller pre⟩
    · rintro ⟨hn, hz⟩
      exact ⟨_, (supply empty space fits layout caller hn hz).1⟩
  · rintro s ⟨loaded, clear, pre, number, _⟩
    exact runsPlain_mono (numbered number) (run s loaded clear pre)

/-- A positive test for one impossible condition, not the negation of admits. -/
def blocked (job : Job) (name : String) : Bool :=
  atName job name fun c => decide ((-1, []) ∈ c.preLines)

theorem no_entry (job : Job) (name : String) (bad : blocked job name = true) :
    ∃ f, job.fns.find? (fun g => g.name == name) = some f ∧ ∀ program s, ¬f.contract.pre program s := by
  cases pick : job.fns.find? (fun f => f.name == name) with
  | none => simp [blocked, atName, pick] at bad
  | some f =>
    simp only [blocked, atName, pick, decide_eq_true_eq] at bad
    refine ⟨f, rfl, ?_⟩
    intro program s pre
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, lines, _⟩ := pre
    have impossible := lines _ _ bad
    simp [preLineVal] at impossible

/-! ## One observable trace at fixed addresses -/

/-- Choose one plain execution. The inductive derivation, not a bound on
how long to try, supplies a return from every call. -/
theorem returns {w perm prog Q s} (h : RunsPlain w perm prog Q s) :
    ∃ t, Q t ∧ EndsP w prog s.plain t.plain := by
  induction h with
  | step perm p Q s i hf safe _ ret ih =>
    let u := fun _ : Nat => 0
    cases he : exec perm p i u s with
    | none => exact (safe u he).elim
    | some o =>
      have pass : execP Perm.all p i u s.plain = some o.plain := by
        rw [exec_plain, exec_all he]; rfl
      cases o with
      | returned t => exact ⟨t, ret u t he, .ret p _ i u _ hf pass⟩
      | next a =>
        obtain ⟨t, ok, rest⟩ := ih u a he
        exact ⟨t, ok, .step p _ i u a.plain _ hf pass rest⟩
  | call _ p Q s i name q _ _ _ hf hc hw _ _ _ _ _ _ inner cont =>
    obtain ⟨a, ok, done⟩ := inner
    obtain ⟨t, post, rest⟩ := cont a ok
    rw [← afterCallP_plain] at done
    exact ⟨t, post, .call p _ i name q a.plain _ hf hc hw done rest⟩
  | tail _ p Q s i name q _ hf ht hw _ _ _ inner =>
    obtain ⟨t, ok, done⟩ := inner
    exact ⟨t, ok, .tail p _ i name q _ hf ht hw done⟩

/-- A successful attempt carries a derivation of an execution, as well
as the remaining allowance of instruction fetches. -/
structure Run (w : List Program) (p : Program) (s : State) (fuel : Nat) where
  state : State
  left : Nat
  bound : left ≤ fuel
  proof : EndsP w p s state

/-- Choose a value for free machine choices. A call consumes a fetch, then
passes only the allowance left by the callee to the continuation. -/
def sample (w : List Program) (u : Nat → Nat) (p : Program) (s : State) (fuel : Nat) :
    Option (Run w p s fuel) :=
  match fuel with
  | 0 => none
  | n+1 =>
    match hf : p.fetch s.rip with
    | none => none
    | some i =>
      match hc : callTarget i with
      | some name =>
        match hw : findProgram w name with
        | none => none
        | some q => do
          let a ← sample w u q (afterCallP p q i s) n
          have less : a.left < n+1 := Nat.lt_succ_of_le a.bound
          let b ← sample w u p a.state a.left
          return ⟨b.state, b.left, Nat.le_trans b.bound (Nat.le_of_lt less),
            .call p s i name q a.state b.state hf hc hw a.proof b.proof⟩
      | none =>
        match ht : tailTarget i with
        | some name =>
          match hw : findProgram w name with
          | none => none
          | some q => do
            let a ← sample w u q (afterTail q s) n
            return ⟨a.state, a.left, Nat.le_trans a.bound (Nat.le_succ n),
              .tail p s i name q a.state hf ht hw a.proof⟩
        | none =>
          match he : execP Perm.all p i u s with
          | none => none
          | some (.returned t) => some ⟨t, n, Nat.le_succ n, .ret p s i u t hf he⟩
          | some (.next t) => do
            let a ← sample w u p t n
            return ⟨a.state, a.left, Nat.le_trans a.bound (Nat.le_succ n),
              .step p s i u t a.state hf he a.proof⟩
termination_by fuel

/-- Hold the addresses and initial trace fixed, not the data in the
buffers, the scratch registers or the flags. The entry PC follows from pre. -/
def Site (c : Contract) (out : Nat) (s : State) : Prop :=
  s.reg (src c) = 512 ∧ s.reg (dst c) = out ∧ s.reg RSP = 2048 - c.slot ∧
  c.backTo s = 3072 ∧ s.data = (fun _ => 0) ∧ s.trace = []

/-- For this signature, the trace may depend on the addresses, but not
on the input bytes or a further expression. -/
def policy (job : Job) (name : String) : Bool :=
  atName job name fun c => c.hiddenAt (src c) && c.traceExprs.isEmpty

section
variable {c : Contract} {defs : List Def} {prog : Program} {a b : State} {width out : Nat}

theorem agree (h : Layout c width) (keep : c.hiddenAt (src c) = true) (none : c.traceExprs = [])
    (pa : c.pre prog a) (pb : c.pre prog b) (sa : Site c out a) (sb : Site c out b) :
    c.traceAgree defs a b := by
  obtain ⟨read, fixed, clean, _⟩ := addressing h a
  obtain ⟨ia, oa, sp, back, data, past⟩ := sa
  obtain ⟨ib, ob, sp', back', data', past'⟩ := sb
  refine ⟨pa.1.trans pb.1.symm, data.trans data'.symm, past.trans past'.symm,
    sp.trans sp'.symm, back.trans back'.symm, ?_, ?_, ?_, ?_⟩
  · simp [clean, sp, sp', ia, ib, oa, ob]
  · intro r l mem
    rw [read, List.mem_singleton] at mem
    cases mem
    simp [keep]
  · simp [fixed]
  · simp [none]

/-- Contrast: if the input may show in the trace, agreement requires equal
input values. This does not imply the instructions give different traces. -/
theorem agreement_requires_input (h : Layout c width) (showInput : c.hiddenAt (src c) = false)
    (same : c.traceAgree defs a b) : input a.mem (a.reg (src c)) = input b.mem (b.reg (src c)) := by
  have room := h.2.2.2.2.1
  obtain ⟨read, _, clean, _⟩ := addressing h a
  obtain ⟨_, _, _, _, _, regs, region, _⟩ := same
  have addr := regs (src c) (by simp [clean])
  have bytes := (region (src c) (.const width) (by rw [read]; exact .head _) showInput).2
  have word (i : Nat) (hi : i+8 ≤ 40) :
      load a.mem (a.reg (src c)+i) 8 = load b.mem (b.reg (src c)+i) 8 := by
    rw [← addr]
    apply load_same
    intro j lo high
    have eq := bytes (j - a.reg (src c)) (by change _ < width; omega)
    rw [← addr, Nat.add_sub_of_le (by omega)] at eq
    exact eq
  unfold input
  rw [word 0 (by decide), word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide)]

end

/-- One execution exists and every returning execution has the stated
trace and result. The data address comes from the call, not its last state. -/
def Completes (w : List Program) (defs : List Def) (c : Contract) (prog : Program)
    (s : State) (out n : Nat) (events : List (Nat × Nat)) : Prop :=
  (∃ t, EndsP w prog s.plain t) ∧ ∀ t, EndsP w prog s.plain t →
    t.trace = events ∧ c.post defs s t ∧ load t.mem out 32 = n % (2^255-19)

theorem completes {w defs c prog s out n events perm} (site : Site c out s)
    (run : RunsPlain w perm prog (fun t => c.post defs s t ∧
      load t.mem (s.reg (dst c)) 32 = n % (2^255-19)) s)
    (agree : ∀ t, EndsP w prog s.plain t → t.trace = events) :
    Completes w defs c prog s out n events := by
  obtain ⟨t, _, done⟩ := returns run
  refine ⟨⟨t.plain, done⟩, ?_⟩
  intro last ended
  obtain ⟨state, ⟨post, value⟩, rfl⟩ := runsPlain_endsP run ended
  refine ⟨agree _ ended, post_plain rfl post, ?_⟩
  rw [← site.2.1]
  exact value

/-- One event list for the whole domain. Existence of a state and of a
run are both explicit. All runs from such a state must give the answer. -/
def Common (job : Job) (c : Contract) (prog : Program) (wide : Bool)
    (events : List (Nat × Nat)) : Prop :=
  ∀ n z : Nat, n < 2^255 → z < limit wide →
    (∃ s, Represents job c prog n z s ∧ Site c 1024 s) ∧
    ∀ s, Represents job c prog n z s → Site c 1024 s →
      Completes (world job) job.defs c prog s 1024 n events

/-- Any completed execution on zero supplies the common trace. Such
an execution exists without any assumption about a search budget. -/
theorem uniform (job : Job) (name : String) (wide : Bool)
    (ok : verdictAll job.pieces job.defs job.fns = none)
    (test : admits job name wide = true) (quiet : policy job name = true) :
    ∃ f, job.fns.find? (fun g => g.name == name) = some f ∧
      ∃ prog, findProgram (world job) name = some prog ∧ prog.code = f.code ∧
        let zero := (start f.contract prog 1024 (digits 0) 0).plain
        (∃ t, EndsP (world job) prog zero t) ∧
        ∀ t, EndsP (world job) prog zero t → Common job f.contract prog wide t.trace := by
  obtain ⟨space, link, f, mem, same, prog, atName', code, result⟩ := exact_domain job name wide ok test
  obtain ⟨_, empty, _, select⟩ := selected test
  obtain ⟨pick, layout, caller⟩ := select f mem same
  simp only [policy, atName, pick, Bool.and_eq_true, List.isEmpty_iff] at quiet
  obtain ⟨q, lookup, _, fits⟩ := link f mem
  rw [same, atName'] at lookup
  cases lookup
  obtain ⟨q, whereAt, equal⟩ := verify_all_trace _ _ _ _ link ok f mem
  rw [same, atName'] at whereAt
  cases whereAt
  have prepare (n z : Nat) (hn : n < 2^255) (hz : z < limit wide) :
      let s := start f.contract prog 1024 (digits n) z
      Represents job f.contract prog n z s ∧ Site f.contract 1024 s := by
    obtain ⟨ready, back⟩ := supply empty space fits layout caller hn hz
    exact ⟨ready, (pointers _ _).2, (pointers _ _).1, rfl, back, rfl, rfl⟩
  obtain ⟨zero, site₀⟩ := prepare 0 0 (by decide) (by unfold limit; split <;> decide)
  refine ⟨f, pick, prog, atName', code, ?_, ?_⟩
  · obtain ⟨t, _, run⟩ := returns ((result 0 0).2 _ zero)
    exact ⟨t.plain, run⟩
  · intro u first n z hn hz
    refine ⟨⟨_, prepare n z hn hz⟩, ?_⟩
    intro s valid site
    apply completes site ((result n z).2 s valid)
    intro last ended
    exact equal _ _ valid.1 valid.2.1 valid.2.2.1 zero.1 zero.2.1 zero.2.2.1
      (agree layout quiet.1 quiet.2 valid.2.2.1 zero.2.2.1 site site₀) last u ended first

/-- Ask for one execution of the named function, using the chosen budget
and machine choice. No verifier verdict follows from this computation. -/
def observe (job : Job) (w : List Program) (name : String) (out n z choice fuel : Nat) :
    Option (State × Nat) :=
  match job.fns.find? (fun f => f.name == name), findProgram w name with
  | some f, some prog =>
    let s := start f.contract prog out (digits n) z
    (sample w (fun _ => choice) prog s.plain fuel).map fun r => (r.state, r.left)
  | _, _ => none

/-- If the computation on zero succeeds, its particular trace serves for
all inputs. This is where a concrete witness meets the universal claim. -/
theorem witness {job : Job} {name : String} {wide : Bool} {choice fuel left : Nat} {t : State}
    (ok : verdictAll job.pieces job.defs job.fns = none)
    (test : admits job name wide = true) (quiet : policy job name = true)
    (run : observe job (world job) name 1024 0 0 choice fuel = some (t, left)) :
    ∃ f, job.fns.find? (fun g => g.name == name) = some f ∧
      ∃ prog, findProgram (world job) name = some prog ∧ prog.code = f.code ∧
        Common job f.contract prog wide t.trace := by
  obtain ⟨f, pick, prog, addr, code, _, claim⟩ := uniform job name wide ok test quiet
  simp only [observe, pick, addr] at run
  obtain ⟨r, _, eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  exact ⟨f, pick, prog, addr, code, claim _ r.proof⟩

/-! ## Two contracts at one address -/

/-- Only the name on this program changes. In particular, calls keep the
same named targets in the same world and the same return obligations. -/
theorem run_as {w perm p Q s} (name : String) (h : RunsPlain w perm p Q s) :
    RunsPlain w perm { p with name := name } Q s := by
  induction h with
  | step _ _ _ _ i fetch next _ ret ih => exact .step _ _ _ _ i fetch next ih ret
  | call _ _ _ _ i n q inner R kept fetch toName found slot rd wr call keep _ _ ih =>
    exact .call _ _ _ _ i n q inner R kept fetch toName found slot rd wr call keep ih
  | tail _ _ _ _ i n q inner fetch toName found rd wr call _ =>
    exact .tail _ _ _ _ i n q inner fetch toName found rd wr call

theorem meets_at {w pieces c defs p} (h : Meets w pieces c defs p) (q : Program)
    (addr : p.base = q.base) (same : p.code = q.code) : Meets w pieces c defs q := by
  have eq : { p with name := q.name } = q := by
    cases p; cases q; simp_all only
  rw [← eq]
  exact fun s loaded clear pre => run_as q.name (h s loaded clear pre)

/- Deciding equality of complete instructions includes the nested lists of
operands in an expression. Decide the two cases by structural recursion. -/
mutual
  private def decideExpr : ∀ a b : Expr, Decidable (a = b)
    | .number a, .number b | .name a, .name b => decidable_of_iff (a = b) (by simp)
    | .lane a i, .lane b j => decidable_of_iff (a = b ∧ i = j) (by simp)
    | .call a xs, .call b ys =>
      letI := decideArgs xs ys
      decidable_of_iff (a = b ∧ xs = ys) (by simp)
    | .number _, .name _ | .number _, .lane .. | .number _, .call ..
    | .name _, .number _ | .name _, .lane .. | .name _, .call ..
    | .lane .., .number _ | .lane .., .name _ | .lane .., .call ..
    | .call .., .number _ | .call .., .name _ | .call .., .lane .. =>
      .isFalse (by intro h; cases h)
  private def decideArgs : ∀ xs ys : List Expr, Decidable (xs = ys)
    | [], [] => .isTrue rfl
    | x :: xs, y :: ys =>
      letI := decideExpr x y
      letI := decideArgs xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [], _ :: _ | _ :: _, [] => .isFalse (by intro h; cases h)
end
local instance : DecidableEq Expr := decideExpr
deriving instance DecidableEq for Ode.Stmt
deriving instance DecidableEq for Ode.Instr

/-- Symbol offset relative to the section, and size in bytes. -/
structure Slot where
  name : String
  offset : Nat
  size : Nat

def imageAt (job : Job) (slots : List Slot) : List Program :=
  job.fns.zipWith (fun f t => ⟨t.name, 4096 + t.offset, f.code⟩) slots

/-- Check the exact hypothesis of the verifier theorem first, before asking
whether two names at one address describe the same instructions. -/
def binds (w : List Program) (fs : List Fn) : Bool :=
  fs.all fun f => match findProgram w f.name with
    | none => false
    | some p => decide (p.code = f.code) && p.code.all (fun i => decide (p.base + i.2.next < M64))

theorem binds_iff (w : List Program) (fs : List Fn) : binds w fs = true ↔ Linked w fs := by
  unfold binds Linked
  rw [List.all_eq_true]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  cases findProgram w f.name <;> simp [List.all_eq_true, Program.fits]

def insideSlot (f : Fn) (t : Slot) : Bool :=
  let rec walk (pc : Nat) : List (Nat × Instr) → Bool
    | [] => pc == t.size
    | (here, i) :: rest => here == pc && pc < i.next && walk i.next rest
  0 < t.size && walk 0 f.code

/-- The positions follow the order of these jobs. Coincident ranges are
allowed, partial overlaps are not. -/
def geometry (job : Job) (slots : List Slot) : Bool :=
  decide ((slots.map Slot.name).Nodup ∧ job.fns.map Fn.name = slots.map Slot.name ∧
    slots.Pairwise (fun a b => a.offset + a.size ≤ b.offset ∨ (a.offset = b.offset ∧ a.size = b.size))) &&
  (job.fns.zipWith insideSlot slots).all id

def consistent (w : List Program) : Bool :=
  w.all fun p => w.all fun q => p.base != q.base || decide (p.code = q.code)

def placedOK (job : Job) (slots : List Slot) : Bool :=
  let w := imageAt job slots
  geometry job slots && binds w job.fns && consistent w

def together (w : List Program) (a b : String) : Bool :=
  match findProgram w a, findProgram w b with
  | some p, some q => p.base == q.base
  | _, _ => false

theorem placed_link {job : Job} {slots : List Slot} (test : placedOK job slots = true) :
    Linked (imageAt job slots) job.fns := by
  simp only [placedOK, Bool.and_eq_true, binds_iff] at test
  exact test.1.2

/-- Both contracts apply to p. The caller must still establish the entry
conditions of the particular contract used at each call. -/
theorem one_program {job : Job} {slots : List Slot}
    (ok : verdictAll job.pieces job.defs job.fns = none) (test : placedOK job slots = true)
    (a b : Fn) (ha : a ∈ job.fns) (hb : b ∈ job.fns)
    (share : together (imageAt job slots) a.name b.name = true) :
    let w := imageAt job slots
    ∃ p, findProgram w a.name = some p ∧ p.code = a.code ∧ p.code = b.code ∧
      Meets w job.pieces a.contract job.defs p ∧ Meets w job.pieces b.contract job.defs p := by
  let w := imageAt job slots
  have link := placed_link test
  have checked (f : Fn) (mem : f ∈ job.fns) : ∃ p, findProgram w f.name = some p ∧
      p.code = f.code ∧ Meets w job.pieces f.contract job.defs p := by
    obtain ⟨p, found, code, _⟩ := link f mem
    obtain ⟨q, other, holds⟩ := verify_all_sound _ _ _ _ link ok f mem
    rw [found] at other
    cases other
    exact ⟨p, found, code, holds⟩
  obtain ⟨p, first, left, hp⟩ := checked a ha
  obtain ⟨q, second, right, hq⟩ := checked b hb
  change together w a.name b.name = true at share
  have addr : p.base = q.base := by simpa [together, first, second] using share
  simp only [placedOK, Bool.and_eq_true] at test
  have atBase : consistent w = true := test.2
  have same := List.all_eq_true.mp (List.all_eq_true.mp atBase p (List.mem_of_find?_eq_some first))
    q (List.mem_of_find?_eq_some second)
  have body : p.code = q.code := by simpa [addr] using same
  exact ⟨p, first, left, body.trans right, hp, meets_at hq p addr.symm body.symm⟩

/-! ## What the short caller may supply -/

/-- The stack read range includes any return slot. The write range ends
below it. Input and output addresses may be adjacent. -/
def Footprint (pieces : List Piece) (c : Contract) (width : Nat) (s : State) : Prop :=
  let sp := s.reg RSP
  let input := s.reg (src c)
  let output := s.reg (dst c)
  ∀ a, ((c.perm pieces s).read a = true ↔
      (input ≤ a ∧ a < input + width) ∨ (sp - 256 ≤ a ∧ a < sp + c.slot)) ∧
    ((c.perm pieces s).write a = true ↔
      (output ≤ a ∧ a < output + 32) ∨ (sp - 256 ≤ a ∧ a < sp))

section
variable {c : Contract} {s : State} {prog : Program} {wide : Bool} {width out : Nat} {pieces : List Piece}

theorem permissions (h : Layout c width) (caller : Caller c wide) (empty : pieces = []) (s : State) :
    Footprint pieces c width s := by
  obtain ⟨outs, _, arrays, _⟩ := regions h s
  obtain ⟨read, fixed, _⟩ := addressing h s
  have io : c.inouts = [] := by
    simp only [Contract.inouts, h.1, Contract.argRegs, h.2.1]
    cases c.arm64 <;> rfl
  intro a
  simp [Contract.perm, Contract.inFrame, Contract.inOut, Contract.inFixed, Contract.inLane,
    Contract.tables, Contract.inValArray, inPieces, empty, stack caller, outs, read, fixed,
    arrays, io]
  simp only [RegionLen.val]
  omega

theorem after_input (ok : Footprint pieces c 40 s) (room : Room 40 out) (reg : s.reg = registers c out)
    (k : Nat) (small : k < 8) :
    (c.perm pieces s).read (552+k) = false ∧ ((c.perm pieces s).write (552+k) = true ↔ out = 552) := by
  obtain ⟨rd, wr⟩ := ok (552+k)
  obtain ⟨beyond, _, aligned⟩ := room
  have sp : s.reg RSP = 2048 - c.slot := by rw [reg]; rfl
  have cap : c.slot ≤ 8 := by unfold Contract.slot; split <;> decide
  simp only [Bool.eq_false_iff, ne_eq, rd, wr, sp, reg, (pointers c out).1, (pointers c out).2]
  omega

theorem longer (h : Layout c 48) (pre : c.pre prog s) :
    s.reg (dst c) ≠ s.reg (src c) + 40 := by
  obtain ⟨_, _, _, _, _, _, writes, _⟩ := pre
  have writable := writes "a0" (dst c) 32 (by rw [(regions h s).1]; exact .head _)
  have sep := writable.2.2 (src c) (.const 48) (by rw [(addressing h s).1]; exact .head _)
  simp only [RegionLen.val] at sep
  omega
end

theorem above {job : Job} {slots : List Slot} (p : Program) (member : p ∈ imageAt job slots) :
    4096 ≤ p.base := by
  unfold imageAt at member
  generalize job.fns = fs at member
  induction fs generalizing slots with
  | nil => cases member
  | cons f fs ih =>
    cases slots with
    | nil => cases member
    | cons t ts =>
      rcases List.mem_cons.mp member with rfl | h
      · exact Nat.le_add_right _ _
      · exact ih h

/-- Represent only the five-limb number. There is no condition on any
further word. Keep the actual positions of the job's instructions. -/
def Entered (job : Job) (slots : List Slot) (c : Contract) (prog : Program) (n : Nat) (s : State) :=
  Loaded job.pieces s ∧ c.clear (imageAt job slots) job.pieces s ∧ c.pre prog s ∧
  (input s.mem (s.reg (src c))).number = n

def admitsFive (job : Job) (slots : List Slot) (name : String) : Bool :=
  placedOK job slots && covers job name 40 && job.pieces.isEmpty &&
    atName job name (fun c => decide (Caller c true))

/-- Any memory with the five required digits suffices at these registers.
The return address will be specified when we construct a particular entry. -/
theorem can_enter {job : Job} {slots : List Slot} {c : Contract} {prog : Program} {out : Nat}
    (empty : job.pieces = []) (fits : prog.fits) (h : Layout c 40) (caller : Caller c true)
    (room : Room 40 out) {s : State} (pc : s.rip = prog.base) (reg : s.reg = registers c out)
    (tight : (input s.mem (s.reg (src c))).tight) :
    Entered job slots c prog (input s.mem (s.reg (src c))).number s := by
  refine ⟨?_, ?_, call_ready h caller fits room pc reg tight (by intro bad; cases bad), rfl⟩
  · simp [empty, Loaded]
  · rw [empty]; exact apart h room above reg

/-- Every representable number has an entry at every output position with
room. At any permitted entry the existing return theorem applies. -/
theorem five_domain (job : Job) (slots : List Slot) (name : String)
    (ok : verdictAll job.pieces job.defs job.fns = none)
    (test : admitsFive job slots name = true) :
    let w := imageAt job slots
    Linked w job.fns ∧ ∃ f ∈ job.fns, f.name = name ∧
      job.fns.find? (fun g => g.name == name) = some f ∧ ∃ prog, findProgram w name = some prog ∧
      prog.code = f.code ∧ (∀ s, Footprint job.pieces f.contract 40 s) ∧ ∀ n : Nat,
      ((∃ s, Entered job slots f.contract prog n s) ↔ n < 2^255) ∧
      (∀ out, Room 40 out → n < 2^255 →
        let s := start f.contract prog out (digits n) 0
        Entered job slots f.contract prog n s ∧ f.contract.backTo s = 3072 ∧
          ∀ k < 8, (f.contract.perm job.pieces s).read (552+k) = false ∧
            ((f.contract.perm job.pieces s).write (552+k) = true ↔ out = 552)) ∧
      ∀ s, Entered job slots f.contract prog n s →
        let answer := fun t => f.contract.post job.defs s t ∧
          load t.mem (s.reg (dst f.contract)) 32 = n % (2^255-19)
        RunsPlain w (f.contract.perm job.pieces s) prog answer s ∧
          ∃ t, answer t ∧ EndsP w prog s.plain t.plain := by
  simp only [admitsFive, Bool.and_eq_true, List.isEmpty_iff] at test
  obtain ⟨⟨⟨good, here⟩, empty⟩, more⟩ := test
  have link := placed_link good
  obtain ⟨f, mem, same, pick, prog, found, code, fits, run⟩ := from_verdict job name _ link ok here
  simp only [atName, pick, decide_eq_true_eq] at more
  simp only [covers, atName, pick, decide_eq_true_eq] at here
  have perms := permissions here.2 more empty
  refine ⟨link, f, mem, same, pick, prog, found, code, perms, ?_⟩
  intro n
  have provide (out : Nat) (room : Room 40 out) (hn : n < 2^255) :
      let s := start f.contract prog out (digits n) 0
      Entered job slots f.contract prog n s ∧ f.contract.backTo s = 3072 := by
    obtain ⟨tight, value⟩ := digits_exact n hn
    obtain ⟨limbs, _, back⟩ := placed tight (show 0 < W by decide) f.contract prog out
    refine ⟨?_, back⟩
    let s := start f.contract prog out (digits n) 0
    change input s.mem (s.reg (src f.contract)) = digits n at limbs
    have h := can_enter (slots := slots) empty fits here.2 more room (s := s) rfl rfl
      (by rw [limbs]; exact tight)
    rw [limbs, value] at h
    exact h
  refine ⟨⟨?_, fun hn => ⟨_, (provide 1024 (by decide) hn).1⟩⟩, ?_, ?_⟩
  · rintro ⟨s, _, _, pre, number⟩
    rw [← number]
    exact below _ (entry here.2 pre)
  · intro out room hn
    obtain ⟨ready, back⟩ := provide out room hn
    exact ⟨ready, back, after_input (perms _) room rfl⟩
  · rintro s ⟨loaded, clear, pre, number⟩
    have result := runsPlain_mono (numbered number) (run s loaded clear pre)
    exact ⟨result, returns result⟩

private theorem first_byte {m : Nat → Byte} {n : Nat} (word : load m 552 32 = n) (small : n < 256) :
    (m 552).val = n := by
  have b := load_byteAt_gen 32 552 0 m (by decide)
  simpa [word, Nat.mod_eq_of_lt small] using b.symm

/-- A forced change in the very next byte, not just permission to write. -/
theorem changed (job : Job) (slots : List Slot) (name : String)
    (ok : verdictAll job.pieces job.defs job.fns = none)
    (test : admitsFive job slots name = true) :
    let w := imageAt job slots
    ∃ f ∈ job.fns, f.name = name ∧ ∃ prog, findProgram w name = some prog ∧
      ∃ s, Entered job slots f.contract prog 1 s ∧ s.reg (src f.contract) = 512 ∧
        s.reg (dst f.contract) = 552 ∧ load s.mem 552 32 = 0 ∧ (s.mem 552).val = 0 ∧
        (∃ t, EndsP w prog s.plain t) ∧ ∀ t, EndsP w prog s.plain t → (t.mem 552).val = 1 := by
  obtain ⟨_, f, mem, same, _, prog, found, _, _, domain⟩ := five_domain job slots name ok test
  obtain ⟨_, supply, run⟩ := domain 1
  let s := start f.contract prog 552 (digits 1) 0
  obtain ⟨ready, _, _⟩ := supply 552 (by decide) (by decide)
  obtain ⟨all, t, _, ended⟩ := run s ready
  have blank : load s.mem 552 32 = 0 := by
    change load (image (initialWords (digits 1) 0)) 552 32 = 0
    decide
  have dest : s.reg (dst f.contract) = 552 := (pointers _ _).1
  refine ⟨f, mem, same, prog, found, s, ready, (pointers _ _).2, dest, blank,
    first_byte blank (by decide), ⟨_, ended⟩, ?_⟩
  intro u returned
  obtain ⟨last, ⟨_, value⟩, rfl⟩ := runsPlain_endsP all returned
  rw [dest, show 1 % (2^255-19) = 1 by decide] at value
  exact first_byte value (by decide)

/-! ## A common trace at the recorded positions -/

def CommonAt (job : Job) (slots : List Slot) (c : Contract) (prog : Program)
    (out : Nat) (events : List (Nat × Nat)) : Prop :=
  ∀ n, n < 2^255 →
    (∃ s, Entered job slots c prog n s ∧ Site c out s) ∧
    ∀ s, Entered job slots c prog n s → Site c out s →
      Completes (imageAt job slots) job.defs c prog s out n events

/-- Pick any representable number as the reference. A returning execution
exists without a bound on instruction fetches. Its trace works for all
permitted inputs, at this output address in this world. -/
theorem uniform_at {job : Job} {slots : List Slot} {name : String} {out ref : Nat}
    (ok : verdictAll job.pieces job.defs job.fns = none)
    (test : admitsFive job slots name = true) (quiet : policy job name = true)
    (room : Room 40 out) (href : ref < 2^255) :
    let w := imageAt job slots
    ∃ f, job.fns.find? (fun g => g.name == name) = some f ∧
      ∃ prog, findProgram w name = some prog ∧ prog.code = f.code ∧
        let origin := (start f.contract prog out (digits ref) 0).plain
        (∃ t, EndsP w prog origin t) ∧
        ∀ t, EndsP w prog origin t → CommonAt job slots f.contract prog out t.trace := by
  obtain ⟨link, f, mem, same, pick, prog, found, code, _, domain⟩ := five_domain job slots name ok test
  simp only [admitsFive, Bool.and_eq_true, covers, atName, pick, decide_eq_true_eq] at test
  obtain ⟨⟨⟨_, _, layout⟩, _⟩, _⟩ := test
  simp only [policy, atName, pick, Bool.and_eq_true, List.isEmpty_iff] at quiet
  obtain ⟨q, lookup, equal⟩ := verify_all_trace _ _ _ _ link ok f mem
  rw [same, found] at lookup
  cases lookup
  have prepare (n : Nat) (hn : n < 2^255) :
      let s := start f.contract prog out (digits n) 0
      Entered job slots f.contract prog n s ∧ Site f.contract out s := by
    obtain ⟨ready, back, _⟩ := (domain n).2.1 out room hn
    exact ⟨ready, (pointers _ _).2, (pointers _ _).1, rfl, back, rfl, rfl⟩
  obtain ⟨entry₀, site₀⟩ := prepare ref href
  refine ⟨f, pick, prog, found, code, ?_, ?_⟩
  · obtain ⟨_, t, _, done⟩ := (domain ref).2.2 _ entry₀
    exact ⟨t.plain, done⟩
  · intro u first n hn
    refine ⟨⟨_, prepare n hn⟩, ?_⟩
    intro s valid site
    apply completes site ((domain n).2.2 s valid).1
    intro last ended
    exact equal _ _ valid.1 valid.2.1 valid.2.2.1 entry₀.1 entry₀.2.1 entry₀.2.2.1
      (agree layout quiet.1 quiet.2 valid.2.2.1 entry₀.2.2.1 site site₀) last u ended first

/-- The observer supplies a particular event list, not a new verdict. -/
theorem witness_at {job : Job} {slots : List Slot} {name : String} {out ref choice fuel left : Nat} {t : State}
    (ok : verdictAll job.pieces job.defs job.fns = none)
    (test : admitsFive job slots name = true) (quiet : policy job name = true)
    (room : Room 40 out) (href : ref < 2^255)
    (seen : observe job (imageAt job slots) name out ref 0 choice fuel = some (t, left)) :
    ∃ f, job.fns.find? (fun g => g.name == name) = some f ∧
      ∃ prog, findProgram (imageAt job slots) name = some prog ∧ prog.code = f.code ∧
        CommonAt job slots f.contract prog out t.trace := by
  obtain ⟨f, pick, prog, found, code, _, claim⟩ := uniform_at ok test quiet room href
  simp only [observe, pick, found] at seen
  obtain ⟨r, _, eq⟩ := Option.map_eq_some_iff.mp seen
  cases eq
  exact ⟨f, pick, prog, found, code, claim _ r.proof⟩

theorem same_number {job : Job} {slots : List Slot} {c : Contract} {prog : Program} {n m : Nat} {s t : State}
    (layout : Layout c 40) (showInput : c.hiddenAt (src c) = false)
    (first : Entered job slots c prog n s) (second : Entered job slots c prog m t)
    (same : c.traceAgree job.defs s t) : n = m := by
  rw [← first.2.2.2, ← second.2.2.2, agreement_requires_input layout showInput same]

end Reduction

#print axioms Reduction.completes
#print axioms Reduction.uniform_at
#print axioms Reduction.witness_at
#print axioms Reduction.same_number
#print axioms Reduction.permissions
#print axioms Reduction.after_input
#print axioms Reduction.longer
#print axioms Reduction.above
#print axioms Reduction.can_enter
#print axioms Reduction.five_domain
#print axioms Reduction.changed
#print axioms Reduction.numbered
#print axioms Reduction.run_as
#print axioms Reduction.meets_at
#print axioms Reduction.binds_iff
#print axioms Reduction.placed_link
#print axioms Reduction.one_program
#print axioms Reduction.agreement_requires_input
#print axioms Reduction.uniform
#print axioms Reduction.witness
#print axioms Reduction.returns
#print axioms Reduction.Run.proof
#print axioms Reduction.sample
#print axioms Reduction.supply
#print axioms Reduction.exact_domain
#print axioms Reduction.no_entry
#print axioms Reduction.fifth
#print axioms Reduction.serialized
#print axioms Reduction.stored
#print axioms Reduction.from_verdict
#print axioms Reduction.red_value
#print axioms Reduction.meaning
#print axioms Reduction.domain_matters
#print axioms Reduction.wider

/-! The following program connects the application condition to files. It
uses Ode's reader. Like `odeverify`, this I/O is outside the theorem. -/
open Ode Reduction

/-- A bounded probe for the controls only. `meaning` proves existence
without a fuel assumption. -/
private def probe (ds : List Def) (x : Limbs) : String :=
  match evalSpec ds 64 [] (Reduction.call x 0) with
  | some (.int n) => toString n
  | _ => "none"

private def report (job : Job) (name : String) (width : Nat) : IO Unit := do
  let ds := job.defs
  let atB : Limbs := ⟨0, 1, 0, 0, 0⟩
  IO.println s!"scalar {applies ds} bytes {covers job name width} low(p) {probe ds atModulus} low(B) {probe ds atB}"
  IO.println s!"entry original {admits job name false} wide {admits job name true} blocked {blocked job name}"

private def eventList (s : State) : String :=
  String.intercalate " " (s.trace.map fun e => s!"{e.1}:{e.2}")

private def reportPolicy (job : Job) (name : String) : IO Unit := do
  let showInput := atName job name fun c => !c.hiddenAt (src c)
  IO.println s!"policy {policy job name} permits-input {showInput}"

private def boundary (job : Job) (slots : List Slot) (name : String) : IO Unit := do
  let can := admitsFive job slots name
  IO.println s!"five {can} blocked {blocked job name}"
  if !can then return ()
  let w := imageAt job slots
  let some f := job.fns.find? (fun f => f.name == name) | throw (IO.userError "entry")
  let some prog := findProgram w name | throw (IO.userError "position")
  reportPolicy job name
  let top := W - 1
  for out in [1024, 552] do
    for (n, u) in [(1, 0), (1, top), (0, 0), (p, top), (2^255-1, top)] do
      let s := start f.contract prog out (digits n) 0
      let perm := f.contract.perm job.pieces s
      let allowed (p : Nat → Bool) := ((List.range 8).filter (fun k => p (552+k))).length
      let some (t, left) := observe job w name out n 0 u 512
        | throw (IO.userError "no boundary sample")
      let actual := (input s.mem (s.reg (src f.contract))).number
      IO.println (s!"boundary {out} {actual} {u} {load s.mem out 32} {load t.mem out 32} " ++
        s!"{(s.mem 552).val} {(t.mem 552).val} {allowed perm.read} {allowed perm.write} " ++
        s!"{left} {eventList t}")

private def traces (job : Job) (name : String) (wide : Bool) : IO Unit := do
  reportPolicy job name
  let top := W - 1
  for (n, z, u) in [(0, 0, 0), (1, 0, 0), (0, 0, top), (p, 0, top), (2^255-1, limit wide - 1, top)] do
    let some (t, left) := observe job (world job) name 1024 n z u 512
      | throw (IO.userError "no sample within 512 fetches")
    let count := (t.trace.filter fun e => e.2 == 0).length
    if count + left != 512 || count == 0 then throw (IO.userError "fetch count")
    if n == 0 && z == 0 && u == 0 then
      let some (again, 0) := observe job (world job) name 1024 n z u count
        | throw (IO.userError "no sample at exact count")
      if again.trace != t.trace || (observe job (world job) name 1024 n z u (count - 1)).isSome then
        throw (IO.userError "wrong boundary or different trace")
    IO.println s!"sample {n} {z} {u} {load t.mem 1024 32} {count} {eventList t}"

private def positions : List String → Except String (List Slot)
  | [] => pure []
  | name :: a :: b :: rest => do
      let some off := a.toNat? | throw "expected offset"
      let some size := b.toNat? | throw "expected extent"
      return ⟨name, off, size⟩ :: (← positions rest)
  | _ => throw "expected name, offset and extent"

private def assess (label : String) (job : Job) (slots : List Slot) : IO Unit := do
  let w := imageAt job slots
  let both := together w "h1" "h2"
  IO.println s!"position {label} {geometry job slots} {binds w job.fns} {consistent w} {both} {placedOK job slots}"

private def placements (job : Job) (name : String) (args : List String) : IO Unit := do
  let slots ← IO.ofExcept (positions args)
  let [fold, left, right, output] := slots | throw (IO.userError "expected four positions")
  let [a, b, c, d] := job.fns | throw (IO.userError "expected four functions")
  unless [a.name, b.name, c.name, d.name] == ["h0", "h1", "h2", name] && placedOK job slots do
    throw (IO.userError "placement does not match the job")
  let w := imageAt job slots
  for p in w do IO.println s!"program {p.name} {p.base} {p.code.length}"
  assess "object" job slots
  boundary job slots name
  -- Alter the description only. None of these other placements is an object verdict.
  assess "omit" job [fold, left, output]
  assess "repeat" job [fold, left, { right with name := left.name }, output]
  assess "short" job [fold, { left with size := left.size - 1 }, right, output]
  assess "gap" { job with fns := [{ a with code := a.code.tail }, b, c, d] } slots
  assess "overlap" job [fold, left, { right with offset := left.offset + 4 }, output]
  assess "moved" job (slots.map fun t => { t with offset := t.offset + 16 })
  let pair := [fold, left, { right with offset := left.offset }, output]
  assess "coincide" job pair
  -- The two local entries still have equal extents. Change one decoded
  -- operand binding in a separate model job, without asking for a verdict.
  let (pc, i) :: rest := c.code | throw (IO.userError "empty packer")
  let _ :: tail := i.bind | throw (IO.userError "missing operand")
  let altered := { c with code := (pc, { i with bind := tail }) :: rest }
  assess "different" { job with fns := [a, b, altered, d] } pair

def ReductionMeaning.replay (argv : List String) : IO UInt32 := do
  let table :: statement :: proof :: name :: size :: controls := argv
    | throw (IO.userError "expected TABLE STATEMENT PROOF SYMBOL WIDTH [CONTROL_STATEMENT ...]")
  let some width := size.toNat? | throw (IO.userError "expected input extent in bytes")
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let job ← IO.ofExcept (← Job.readPair tab statement proof)
  if job.fns.isEmpty then throw (IO.userError "empty job")
  if let some why := verdictAll job.pieces job.defs job.fns then
    throw (IO.userError why)
  report job name width
  if !covers job name width then return 1
  if let "--place" :: args := controls then
    placements job name args
    return 0
  let wide := admits job name true
  if wide || admits job name false then traces job name wide
  for path in controls do
    -- Only test applicability here. No machine claim about a changed statement.
    let changed ← Job.readFile tab false {} path
    report (← IO.ofExcept (changed.bind Job.finishChecked)) name width
  return 0
