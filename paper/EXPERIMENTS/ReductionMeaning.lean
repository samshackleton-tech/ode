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
variable {ds : List Def} {m : Nat → Byte} {a : Nat}

theorem read_value (h : Wrappers ds) {env : List (String × Val)}
    (buf : Value ds env (.name "a0") (.bytes (buffer m a 48))) (off : Nat) (fits : off + 8 ≤ 48) :
    Gives ds env (readAt off) (load m (a+off) 8) := by
  have argsOk := Values.cons buf (Values.cons (literal off) Values.nil)
  apply (Value.call (by decide) (by decide) h.2.1 (by rfl) argsOk _).mpr
  let n := load m (a+off) 8
  have bits (j : Nat) (hj : j ≤ 7) : (buffer m a 48)[off+j]? = some (n / 256^j % 256) := by
    rw [show n / 256^j % 256 = _ from load_byteAt_gen 8 (a+off) j m (by omega)]
    simp [buffer, show off+j < 48 by omega, Nat.add_assoc]
  have read := leReadExpr_sound (defs := ds) (b := "a0") (o := "a1") (by decide) 7 bits
  rw [Nat.mod_eq_of_lt (load_lt_pow256 m 8 (a+off))] at read
  exact read

theorem select_value (h : Wrappers ds) (i : Nat) :
    Gives ds [("v0", .int i), ("a0", .bytes (buffer m a 48))] element ((pack (reduce (input m a))).get i) := by
  let env := [("v0", Val.int i), ("a0", Val.bytes (buffer m a 48))]
  have bs : Value ds env (.name "a0") (.bytes (buffer m a 48)) := Value.name (by rfl)
  have v : Gives ds env (.name "v0") i := Value.name (by rfl)
  have vs := Values.cons bs (Values.cons v Values.nil)
  apply (Value.call (by decide) (by decide) h.2.2.1 (by rfl) vs _).mpr
  let ctx := [("a0", Val.bytes (buffer m a 48)), ("a1", Val.int i)]
  have b : Value ds ctx (.name "a0") (.bytes (buffer m a 48)) := Value.name (by rfl)
  apply red_value h.1 (input m a) i
  exact six_values _ _ (read_value h b 0 (by decide)) (read_value h b 8 (by decide))
    (read_value h b 16 (by decide)) (read_value h b 24 (by decide))
    (read_value h b 32 (by decide)) (Value.name (by rfl))

/-- The byte at offset k of the four words in little-endian order. -/
def image (w : Words) (k : Nat) : Byte :=
  ⟨w.get (k/8) / 256^(k%8) % 256, Nat.mod_lt _ (by decide)⟩

theorem word_read {w : Words} (hw : w.tight) (i : Nat)
    (hb : ∀ j < 8, (m (a+j)).val = (image w (i*8+j)).val) : load m a 8 = w.get i := by
  apply load_of_bytesLE
  · change w.get i < W
    unfold Words.get
    split
    · exact hw.1
    split
    · exact hw.2.1
    split
    · exact hw.2.2.1
    · exact hw.2.2.2
  · intro j hj
    rw [hb j hj]
    simp only [image, show (i*8+j) / 8 = i by omega, show (i*8+j) % 8 = j by omega]

theorem serialized (h : Wrappers ds) (hx : (input m a).tight) :
    Value ds [("a1", .bytes (buffer m a 48))] (.call "f0" (.cons (.name "a1") .nil))
      (.bytes (buffer (image (pack (reduce (input m a)))) 0 32)) := by
  have hw := pack_tight _ (reduce_tight (input m a) hx)
  have arg : Value ds [("a1", .bytes (buffer m a 48))] (.name "a1") (.bytes (buffer m a 48)) :=
    Value.name (by rfl)
  apply (Value.call (by decide) (by decide) h.2.2.2 (by rfl) (Values.cons arg Values.nil) _).mpr
  let w := pack (reduce (input m a))
  refine eachOfStrided_body_value (d := bytesDef) (b := element) (x := "v0") (hi := 4) (eb := 8)
    (image w) 0 (by decide) (Or.inr rfl) ?_
  intro j _
  rw [word_read hw j (by intros; simp [w])]
  exact select_value h j

/-- Two adjoining little-endian loads form one number. -/
theorem load_parts (m : Nat → Byte) (a i j : Nat) :
    load m a (i+j) = load m a i + 256^i * load m (a+i) j := by
  induction i generalizing a with
  | zero => simp [load]
  | succ i ih =>
    rw [Nat.succ_add, load, ih, load, Nat.pow_succ', show a+i.succ = a+1+i by omega]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem joined {w : Words} (hw : w.tight) (hb : ∀ k < 32, (m (a+k)).val = (image w k).val) :
    load m a 32 = w.number := by
  have word (i : Nat) (hi : i < 4) : load m (a+i*8) 8 = w.get i := by
    apply word_read hw i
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

abbrev Layout (c : Contract) : Prop :=
  c.args = [("a0", .out 32), ("a1", .bytesConst 48)] ∧ c.customArgs = none ∧
  c.result = none ∧ promise ∈ c.ensures ∧
  offsets.all (fun i => decide (("a1", i, 8, B) ∈ c.regBounds)) = true

def dst (c : Contract) : Nat := if c.arm64 then 0 else 7
def src (c : Contract) : Nat := if c.arm64 then 1 else 6

section
variable {c : Contract} {program : Program} {s t : State} {ds : List Def}

theorem regions (h : Layout c) (s : State) :
    c.outs = [("a0", dst c, 32)] ∧ c.bytesConsts = [("a1", src c, 48)] ∧
    c.valArrays = [] ∧ c.env s = [("a1", .bytes (buffer s.mem (s.reg (src c)) 48))] := by
  simp only [Contract.outs, Contract.bytesConsts, Contract.valArrays, Contract.env,
    h.1, Contract.argRegs, h.2.1, src, dst]
  cases c.arm64 <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem entry (h : Layout c) (hp : c.pre program s) : (input s.mem (s.reg (src c))).tight := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := hp
  have atOff (i : Nat) (hi : i ∈ offsets) (fits : i+8 ≤ 48) : load s.mem (s.reg (src c)+i) 8 < B := by
    have inContract := of_decide_eq_true (List.all_eq_true.mp h.2.2.2.2 i hi)
    exact bounds _ _ _ _ inContract _ _ (by rw [(regions h s).2.1]; exact .head _) fits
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

theorem stored (hw : Wrappers ds) (h : Layout c) (hp : c.pre program s) (post : c.post ds s t) :
    remainder c s t := by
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
  have eq := same_bytes (Value.unique value (serialized hw tight))
  subst data
  unfold remainder
  rw [← reduce_number _ tight, ← pack_number]
  apply joined (pack_tight _ (reduce_tight _ tight))
  intro k hk
  have got := written k (by simpa [buffer] using hk)
  simpa [buffer] using got

end

/-- Test the contract of this entry in this job, not merely the presence
of the seven definitions. This condition is separate from acceptance. -/
def covers (job : Job) (name : String) : Bool :=
  match job.fns.find? (fun f => f.name == name) with
  | none => false
  | some f => decide (Wrappers job.defs ∧ Layout f.contract)

/-- A direct corollary of the existing verifier theorem. Keep all machine
obligations, permissions and postconditions. Add the number in memory. -/
theorem from_verdict (job : Job) (name : String) (world : List Program)
    (linked : Linked world job.fns) (ok : verdictAll job.pieces job.defs job.fns = none)
    (here : covers job name = true) :
    ∃ f ∈ job.fns, f.name = name ∧ ∃ program, findProgram world name = some program ∧
      ∀ s, Loaded job.pieces s → f.contract.clear world job.pieces s → f.contract.pre program s →
        RunsPlain world (f.contract.perm job.pieces s) program
          (fun t => f.contract.post job.defs s t ∧ remainder f.contract s t) s := by
  cases found : job.fns.find? (fun f => f.name == name) with
  | none => simp [covers, found] at here
  | some f =>
    have member := List.mem_of_find?_eq_some found
    have matched := List.find?_some found
    have same : f.name = name := beq_iff_eq.mp matched
    have useAt : Wrappers job.defs ∧ Layout f.contract := by
      simpa only [covers, found, decide_eq_true_eq] using here
    obtain ⟨program, bound, meets⟩ := verify_all_sound world _ _ _ linked ok f member
    rw [same] at bound
    refine ⟨f, member, same, program, bound, ?_⟩
    intro s loaded clear pre
    exact runsPlain_mono (fun _ post => ⟨post, stored useAt.1 useAt.2 pre post⟩)
      (meets s loaded clear pre)

end Reduction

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

private def readLines (tab : MachineTable) (proof : Bool) (job : Job) (path : String) : IO Job := do
  let ls := ((← IO.FS.readFile path).splitOn "\n").map fun l => l.replace "\r" ""
  IO.ofExcept (ls.foldlM (Job.line tab proof) job)

/-- A bounded probe for the controls only. `meaning` proves existence
without a fuel assumption. -/
private def probe (ds : List Def) (x : Limbs) : String :=
  match evalSpec ds 64 [] (Reduction.call x 0) with
  | some (.int n) => toString n
  | _ => "none"

private def report (job : Job) (name : String) : IO Unit := do
  let ds := job.defs
  let atB : Limbs := ⟨0, 1, 0, 0, 0⟩
  IO.println s!"scalar {applies ds} bytes {covers job name} low(p) {probe ds atModulus} low(B) {probe ds atB}"

def main (argv : List String) : IO UInt32 := do
  let table :: statement :: proof :: name :: controls := argv
    | throw (IO.userError "expected TABLE STATEMENT PROOF SYMBOL [CONTROL_STATEMENT ...]")
  let tab ← IO.ofExcept (readTable (← IO.FS.readFile table))
  let decls ← readLines tab false {} statement
  let whole ← readLines tab true decls proof
  let job ← IO.ofExcept whole.finishChecked
  if job.fns.isEmpty then throw (IO.userError "empty job")
  if let some why := verdictAll job.pieces job.defs job.fns then
    throw (IO.userError why)
  report job name
  if !covers job name then return 1
  for path in controls do
    -- Only test applicability here. No machine claim about a changed statement.
    let changed ← readLines tab false {} path
    report changed name
  return 0
