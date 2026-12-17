import ReductionMeaning

/-! A buyer's reading of the bounded regular-file tar profile. First the
functions on bytes, with no instruction names or compiler terms. Then a
proof that the resolved mathematical definitions give exactly these answers.
This is not a policy for using the returned path on a file system. -/
namespace Tar
open Ode

abbrev Header := Nat → Byte

def bad : Nat := 8589934592  -- 8^11, just outside the size field

def byte (x : Header) (p : Nat) : Nat := (x p).val

/-- Read exactly k octal digits, starting at p, with accumulator z. -/
def digits (x : Header) : Nat → Nat → Nat → Nat
  | 0, _, z => z
  | k+1, p, z =>
    let c := byte x p
    if c < 48 ∨ 55 < c then bad else digits x k (p+1) (8*z + (c-48))

/-- Count spaces instead of the header's own checksum. -/
def weight (x : Header) (p : Nat) : Nat :=
  if 148 ≤ p ∧ p < 156 then 32 else byte x p

def total (x : Header) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, p => weight x p + total x k (p+1)

/-- These tests report mismatches with the required field values. -/
def badMagic (x : Header) : Bool :=
  let b := byte x
  b 257 != 117 || b 258 != 115 || b 259 != 116 || b 260 != 97 || b 261 != 114

def badVersion (x : Header) : Bool :=
  let b := byte x
  b 262 != 0 || b 263 != 48 || b 264 != 48

def badKind (x : Header) : Bool := byte x 156 != 48 && byte x 156 != 0

def badFields (x : Header) : Bool :=
  let b := byte x
  b 0 == 0 || b 135 != 0 || b 154 != 0 || b 155 != 32

/-- A nonempty name, ustar signature, version 00, regular file, correct
field endings and checksum. No payload bytes are part of this order. -/
def fileSize (n : Nat) (x : Header) : Nat :=
  if n ≠ 512 then bad
  else if badMagic x || badVersion x || badKind x || badFields x then bad
  else if digits x 6 148 0 ≠ total x 512 0 then bad
  else digits x 11 124 0

/-- Stop at the first zero byte or the end of the k-byte field. -/
def stop (x : Header) : Nat → Nat → Nat
  | 0, p => p
  | k+1, p => if byte x p = 0 then p else stop x k (p+1)

def joined (x : Header) (pre name i : Nat) : Nat :=
  if pre = 0 then (if i < name then byte x i else 0)
  else if i < pre then byte x (345+i)
  else if i = pre then 47
  else if i < pre+1+name then byte x (i-pre-1) else 0

def pathname (n : Nat) (x : Header) : List Nat :=
  (List.range 256).map fun i => if fileSize n x = bad then 0
    else joined x (stop x 155 345 - 345) (stop x 100 0) i

/-! Resolve each symbol in the buyer's order. The literals below are
compared with the decoded definitions, not with a supplier's glossary. -/
namespace Terms
open SExpr

def s := SExpr.name "a0"
def p := SExpr.name "a1"
def e := SExpr.name "a2"
def a := SExpr.name "a3"
abbrev n := Reduction.lit
def one (x : SExpr) := cons x .nil
def two (x y : SExpr) := cons x (one y)
def three (x y z : SExpr) := cons x (two y z)
def four (x y z w : SExpr) := cons x (three y z w)
def len (t : SExpr) := call "len" (one t)
def orElse (c d : SExpr) := ifx c (bin "==" (n 0) (n 0)) d
def andThen (c d : SExpr) := ifx c d (bin "==" (n 0) (n 1))
def wrong (i v : Nat) := bin "!=" (index s (n i)) (n v)

def octal : Def :=
  let c := index s p
  let fail := orElse (orElse (bin "<" c (n 48)) (bin ">" c (n 55))) (bin ">=" a (n 1073741824))
  let next := bin "-" (bin "+" (bin "*" a (n 8)) c) (n 48)
  ⟨"f6", ["a0","a1","a2","a3"], ifx (bin "==" p e) a
    (ifx fail (n bad) (call "f6" (four s (bin "+" p (n 1)) e next)))⟩

def contribution : Def :=
  ⟨"f8", ["a0","a1"], ifx (andThen (bin ">=" p (n 148)) (bin "<" p (n 156))) (n 32) (index s p)⟩

def checksum : Def :=
  ⟨"f7", ["a0","a1","a2"], ifx (bin ">=" p (len s)) e
    (call "f7" (three s (bin "+" p (n 1)) (bin "+" e (call "f8" (two s p)))))⟩

def format : Def :=
  let m := orElse (orElse (orElse (orElse (wrong 257 117) (wrong 258 115)) (wrong 259 116))
    (wrong 260 97)) (wrong 261 114)
  let v := orElse (orElse (wrong 262 0) (wrong 263 48)) (wrong 264 48)
  let t := andThen (wrong 156 48) (wrong 156 0)
  let f := orElse (orElse (orElse (bin "==" (index s (n 0)) (n 0)) (wrong 135 0)) (wrong 154 0)) (wrong 155 32)
  ⟨"f9", ["a0"], ifx (bin "!=" (len s) (n 512)) (n 0)
    (ifx m (n 0) (ifx v (n 0) (ifx t (n 0) (ifx f (n 0) (n 1)))))⟩

def size : Def :=
  let fail := orElse (bin "!=" (len s) (n 512)) (bin "==" (call "f9" (one s)) (n 0))
  let check := call "f6" (four s (n 148) (n 154) (n 0))
  let sum := call "f7" (three s (n 0) (n 0))
  ⟨"f5", ["a0"], ifx fail (n bad) (ifx (bin "!=" check sum) (n bad)
    (call "f6" (four s (n 124) (n 135) (n 0))))⟩

def terminator : Def :=
  ⟨"f4", ["a0","a1","a2"], ifx (orElse (bin "==" p e) (bin "==" (index s p) (n 0))) p
    (call "f4" (three s (bin "+" p (n 1)) e))⟩

def join : Def :=
  ⟨"f3", ["a0","a1","a2","a3"], ifx (bin "==" p (n 0)) (ifx (bin "<" a e) (index s a) (n 0))
    (ifx (bin "<" a p) (index s (bin "+" (n 345) a))
      (ifx (bin "==" a p) (n 47) (ifx (bin "<" a (bin "+" (bin "+" p (n 1)) e))
        (index s (bin "-" (bin "-" a p) (n 1))) (n 0))))⟩

def octet : Def :=
  let fail := orElse (bin "==" p (n bad)) (bin "!=" (len s) (n 512))
  let pre := bin "-" (call "f4" (three s (n 345) (n 500))) (n 345)
  let name := call "f4" (three s (n 0) (n 100))
  ⟨"f2", ["a0","a1","a2"], ifx fail (n 0) (call "f3" (four s pre name e))⟩

def atByte : Def := ⟨"f1", ["a0","a1"], call "f2" (three s (call "f5" (one s)) p)⟩
def output : Def := ⟨"f0", ["a0"], .each (call "f1" (two s (.name "v0"))) "v0" (n 0) (n 256)⟩

end Terms

open Terms

abbrev Matches (ds : List Def) :=
  findDef ds "f0" = some output ∧ findDef ds "f1" = some atByte ∧
  findDef ds "f2" = some octet ∧ findDef ds "f3" = some join ∧
  findDef ds "f4" = some terminator ∧ findDef ds "f5" = some size ∧
  findDef ds "f6" = some octal ∧ findDef ds "f7" = some checksum ∧
  findDef ds "f8" = some contribution ∧ findDef ds "f9" = some format

/-- The arguments here are the promised slice, not an arbitrary list
outside the header's bounds. -/
def input (x : Header) (length : Nat) := Val.bytes ((List.range length).map fun i => byte x i)

namespace Meaning
open Reduction (Gives lit literal add mul)

abbrev Test (ds : List Def) (env : List (String × Val)) (term : SExpr) (b : Bool) :=
  Value ds env term (.bool b)
abbrev Buf (ds : List Def) (env : List (String × Val)) (term : SExpr) (x : Header) (l : Nat) :=
  Value ds env term (input x l)

variable {ds : List Def} {env : List (String × Val)} {x : Header} {l i j : Nat}
  {b c d : SExpr} {b₁ b₂ : Bool}

private theorem get (buf : Buf ds env b x l) (atI : Gives ds env c i) (fits : i < l) :
    Gives ds env (.index b c) (byte x i) := by
  apply Value.index buf atI (by omega)
  simp [fits]

private theorem lengthOf (buf : Buf ds env b x l) : Gives ds env (len b) l := by
  have h := Value.len (Values.cons buf Values.nil)
  simpa [len, one] using h

private theorem subtract (left : Gives ds env b i) (right : Gives ds env c j) (enough : j ≤ i) :
    Gives ds env (.bin "-" b c) (i-j) := Value.bin left right (by simp [binop, enough, Int.ofNat_sub])

private theorem same (i j : Nat) : ((i : Int) == (j : Int)) = decide (i = j) :=
  Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)

private theorem eq (left : Gives ds env b i) (right : Gives ds env c j) :
    Test ds env (.bin "==" b c) (decide (i = j)) := Value.bin left right (by simp [binop, same])
private theorem ne (left : Gives ds env b i) (right : Gives ds env c j) :
    Test ds env (.bin "!=" b c) (decide (i ≠ j)) := Value.bin left right (by simp [binop, bne, same])
private theorem lt (left : Gives ds env b i) (right : Gives ds env c j) :
    Test ds env (.bin "<" b c) (decide (i < j)) := Value.bin left right (by simp [binop])
private theorem gt (left : Gives ds env b i) (right : Gives ds env c j) :
    Test ds env (.bin ">" b c) (decide (j < i)) := Value.bin left right (by simp [binop])
private theorem ge (left : Gives ds env b i) (right : Gives ds env c j) :
    Test ds env (.bin ">=" b c) (decide (j ≤ i)) := Value.bin left right (by simp [binop])
private theorem either (left : Test ds env b b₁) (right : Test ds env c b₂) :
    Test ds env (Terms.orElse b c) (b₁ || b₂) := by
  apply (Value.ifx left _).mpr
  cases b₁
  · exact right
  · exact eq (literal 0) (literal 0)
private theorem both (left : Test ds env b b₁) (right : Test ds env c b₂) :
    Test ds env (Terms.andThen b c) (b₁ && b₂) := by
  apply (Value.ifx left _).mpr
  cases b₁
  · exact eq (literal 0) (literal 1)
  · exact right

private theorem eitherFirst (left : Test ds env b true) (c : SExpr) :
    Test ds env (Terms.orElse b c) true := by
  exact (Value.ifx left _).mpr (eq (literal 0) (literal 0))

private theorem branch (test : Test ds env b b₁) (yes : b₁ = true → Gives ds env c i)
    (no : b₁ = false → Gives ds env d i) : Gives ds env (.ifx b c d) i := by
  apply (Value.ifx test _).mpr
  split
  · exact yes (by assumption)
  · exact no (by simpa using ‹¬b₁ = true›)

variable {r z : Nat} {u : SExpr}

private theorem yes (test : Test ds env b b₁) (isTrue : b₁ = true)
    (proof : Gives ds env c i) : Gives ds env (.ifx b c d) i :=
  (Value.ifx (isTrue ▸ test : Test ds env b true) _).mpr proof

private theorem no (test : Test ds env b b₁) (isFalse : b₁ = false)
    (proof : Gives ds env d i) : Gives ds env (.ifx b c d) i :=
  (Value.ifx (isFalse ▸ test : Test ds env b false) _).mpr proof

private def args (x : Header) (l : Nat) (more : List (String × Val)) := ("a0", input x l) :: more

private theorem stopValue (h : Matches ds) (k : Nat) (last : i+k = j) (limit : j ≤ l)
    (buf : Buf ds env b x l) (pos : Gives ds env c i) (finish : Gives ds env d j) :
    Gives ds env (.call "f4" (three b c d)) (stop x k i) := by
  induction k generalizing i env b c d with
  | zero =>
    apply (Value.call (by decide) (by decide) h.2.2.2.2.1 (by rfl)
      (Values.cons buf (.cons pos (.cons finish .nil))) _).mpr
    let ctx := args x l [("a1",.int i),("a2",.int j)]
    have fromP : Gives ds ctx p i := Value.name rfl
    have toE : Gives ds ctx e j := Value.name rfl
    have test := eq fromP toE
    rw [show decide (i = j) = true by simp [← last]] at test
    exact yes (eitherFirst test _) rfl fromP
  | succ k ih =>
    apply (Value.call (by decide) (by decide) h.2.2.2.2.1 (by rfl)
      (Values.cons buf (.cons pos (.cons finish .nil))) _).mpr
    let ctx := args x l [("a1",.int i),("a2",.int j)]
    have fromP : Gives ds ctx p i := Value.name rfl
    have toE : Gives ds ctx e j := Value.name rfl
    have arr : Buf ds ctx s x l := Value.name rfl
    have test := either (eq fromP toE) (eq (get arr fromP (by omega)) (literal 0))
    rw [stop]
    split
    next zero => exact yes test (by simp [zero]) fromP
    next nz =>
      apply no test (by simp [nz, show i ≠ j by omega])
      exact ih (by omega) arr (add fromP (literal 1)) toE

private theorem span (x : Header) (k i : Nat) : i ≤ stop x k i ∧ stop x k i ≤ i+k := by
  induction k generalizing i with
  | zero => simp [stop]
  | succ k ih =>
    have next := ih (i+1)
    rw [stop]; split <;> omega

/-- The order has a guard against an accumulator of 8^10 or more. For
at most eleven digits the guard cannot fire before the last step. -/
private theorem octalValue (h : Matches ds) (k m : Nat) (room : m+k ≤ 11)
    (cap : z < 8^m) (last : i+k = j) (limit : j ≤ l) (buf : Buf ds env b x l)
    (pos : Gives ds env c i) (finish : Gives ds env d j) (acc : Gives ds env u z) :
    Gives ds env (.call "f6" (four b c d u)) (digits x k i z) := by
  induction k generalizing i z m env b c d u with
  | zero =>
    apply (Value.call (by decide) (by decide) h.2.2.2.2.2.2.1 (by rfl)
      (Values.cons buf (.cons pos (.cons finish (.cons acc .nil)))) _).mpr
    let ctx := args x l [("a1",.int i),("a2",.int j),("a3",.int z)]
    have fromP : Gives ds ctx p i := Value.name rfl
    have toE : Gives ds ctx e j := Value.name rfl
    exact yes (eq fromP toE) (by simp [← last]) (Value.name rfl)
  | succ k ih =>
    apply (Value.call (by decide) (by decide) h.2.2.2.2.2.2.1 (by rfl)
      (Values.cons buf (.cons pos (.cons finish (.cons acc .nil)))) _).mpr
    let ctx := args x l [("a1",.int i),("a2",.int j),("a3",.int z)]
    have fromP : Gives ds ctx p i := Value.name rfl
    have toE : Gives ds ctx e j := Value.name rfl
    have value : Gives ds ctx a z := Value.name rfl
    have arr : Buf ds ctx s x l := Value.name rfl
    have here := get arr fromP (by omega)
    have ok : z < 1073741824 := Nat.lt_of_lt_of_le cap
      (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 10) : 8^m ≤ 8^10)
    have test := either (either (lt here (literal 48)) (gt here (literal 55))) (ge value (literal 1073741824))
    apply no (eq fromP toE) (by simp [show i ≠ j by omega])
    rw [digits]
    split
    next invalid => exact yes test (by simp [Nat.not_le.mpr ok,invalid]) (literal bad)
    next valid =>
      apply no test (by simp [Nat.not_le.mpr ok]; omega)
      have step : 8*z + (byte x i - 48) = z*8 + byte x i - 48 := by omega
      rw [step]
      exact ih (m+1) (by omega) (by rw [Nat.pow_succ]; omega) (by omega) arr
        (add fromP (literal 1)) toE (subtract (add (mul value 8) here) (literal 48) (by omega))

private theorem contributionValue (h : Matches ds) (buf : Buf ds env b x l)
    (pos : Gives ds env c i) (fits : i < l) :
    Gives ds env (.call "f8" (two b c)) (weight x i) := by
  apply (Value.call (by decide) (by decide) h.2.2.2.2.2.2.2.2.1 (by rfl)
    (Values.cons buf (.cons pos .nil)) _).mpr
  let ctx := args x l [("a1",.int i)]
  have arr : Buf ds ctx s x l := Value.name rfl
  have loc : Gives ds ctx p i := Value.name rfl
  have test := both (ge loc (literal 148)) (lt loc (literal 156))
  unfold weight
  split
  next inField => exact yes test (by simpa using inField) (literal 32)
  next other => exact no test (by simp; omega) (get arr loc fits)

private theorem totalValue (h : Matches ds) (k : Nat) (last : i+k = l) (buf : Buf ds env b x l)
    (pos : Gives ds env c i) (acc : Gives ds env d z) :
    Gives ds env (.call "f7" (three b c d)) (z + total x k i) := by
  induction k generalizing i z env b c d with
  | zero =>
    apply (Value.call (by decide) (by decide) h.2.2.2.2.2.2.2.1 (by rfl)
      (Values.cons buf (.cons pos (.cons acc .nil))) _).mpr
    let ctx := args x l [("a1",.int i),("a2",.int z)]
    have arr : Buf ds ctx s x l := Value.name rfl
    have loc : Gives ds ctx p i := Value.name rfl
    exact yes (ge loc (lengthOf arr)) (by simp [← last]) (Value.name rfl)
  | succ k ih =>
    apply (Value.call (by decide) (by decide) h.2.2.2.2.2.2.2.1 (by rfl)
      (Values.cons buf (.cons pos (.cons acc .nil))) _).mpr
    let ctx := args x l [("a1",.int i),("a2",.int z)]
    have arr : Buf ds ctx s x l := Value.name rfl
    have loc : Gives ds ctx p i := Value.name rfl
    have sum : Gives ds ctx e z := Value.name rfl
    apply no (ge loc (lengthOf arr)) (by simp; omega)
    rw [total, ← Nat.add_assoc]
    exact ih (by omega) arr (add loc (literal 1)) (add sum (contributionValue h arr loc (by omega)))

private theorem choose (test : Test ds env b b₁) (left : Gives ds env c i) (right : Gives ds env d j) :
    Gives ds env (.ifx b c d) (if b₁ then i else j) := by
  apply (Value.ifx test _).mpr
  split <;> assumption

private def mismatch (x : Header) := badMagic x || badVersion x || badKind x || badFields x

private theorem formatValue (h : Matches ds) (buf : Buf ds env b x 512) :
    Gives ds env (.call "f9" (one b)) (if mismatch x then 0 else 1) := by
  apply (Value.call (by decide) (by decide) h.2.2.2.2.2.2.2.2.2 (by rfl)
    (Values.cons buf .nil) _).mpr
  let ctx := args x 512 []
  have arr : Buf ds ctx s x 512 := Value.name rfl
  have diff (i v : Nat) (hi : i < 512) : Test ds ctx (wrong i v) (byte x i != v) := by
    have diff := ne (get arr (literal i) hi) (literal v)
    rw [show decide (byte x i ≠ v) = (byte x i != v) from Bool.eq_iff_iff.mpr (by simp)] at diff
    exact diff
  have empty := eq (get arr (literal 0) (by decide)) (literal 0)
  rw [show decide (byte x 0 = 0) = (byte x 0 == 0) from Bool.eq_iff_iff.mpr (by simp)] at empty
  have m := either (either (either (either (diff 257 117 (by decide)) (diff 258 115 (by decide)))
    (diff 259 116 (by decide))) (diff 260 97 (by decide))) (diff 261 114 (by decide))
  have v := either (either (diff 262 0 (by decide)) (diff 263 48 (by decide))) (diff 264 48 (by decide))
  have t := both (diff 156 48 (by decide)) (diff 156 0 (by decide))
  have f := either (either (either empty (diff 135 0 (by decide))) (diff 154 0 (by decide))) (diff 155 32 (by decide))
  have cases4 (w x y z : Bool) : (if w || x || y || z then 0 else 1) =
      (if w then 0 else if x then 0 else if y then 0 else if z then 0 else 1) := by decide +revert
  unfold mismatch
  rw [cases4]
  exact no (ne (lengthOf arr) (literal 512)) (by decide)
    (choose m (literal 0) (choose v (literal 0) (choose t (literal 0) (choose f (literal 0) (literal 1)))))

theorem sizeValue (h : Matches ds) (buf : Buf ds env b x l) :
    Gives ds env (.call "f5" (one b)) (fileSize l x) := by
  apply (Value.call (by decide) (by decide) h.2.2.2.2.2.1 (by rfl) (Values.cons buf .nil) _).mpr
  have arr : Buf ds (args x l []) s x l := Value.name rfl
  have test := ne (lengthOf arr) (literal 512)
  by_cases full : l = 512
  · subst l
    have fmt := formatValue h arr
    have reject := either test (eq fmt (literal 0))
    change Gives ds (args x 512 []) size.body (fileSize 512 x)
    rw [fileSize, ite_eq_right (by decide)]
    change Gives ds (args x 512 []) size.body (if mismatch x then bad else _)
    split
    next wrong => exact yes reject (by simp [wrong]) (literal bad)
    next ok =>
      apply no reject (by simp [ok])
      have parsed := octalValue h 6 0 (by decide) (by decide) (by decide) (by decide)
        arr (literal 148) (literal 154) (literal 0)
      have sum := totalValue h 512 (by decide) arr (literal 0) (literal 0)
      rw [Nat.zero_add] at sum
      have bytes := octalValue h 11 0 (by decide) (by decide) (by decide) (by decide)
        arr (literal 124) (literal 135) (literal 0)
      simpa using choose (ne parsed sum) (literal bad) bytes
  · rw [fileSize, ite_eq_left full]
    rw [show decide (l ≠ 512) = true by simp [full]] at test
    exact yes (eitherFirst test _) rfl (literal bad)

private theorem joinValue (h : Matches ds) (buf : Buf ds env b x 512)
    (pre : Gives ds env c i) (name : Gives ds env d j) (atI : Gives ds env u z)
    (bound : i ≤ 155) (maxName : j ≤ 100) :
    Gives ds env (.call "f3" (four b c d u)) (joined x i j z) := by
  apply (Value.call (by decide) (by decide) h.2.2.2.1 (by rfl)
    (Values.cons buf (.cons pre (.cons name (.cons atI .nil)))) _).mpr
  let ctx := args x 512 [("a1",.int i),("a2",.int j),("a3",.int z)]
  have arr : Buf ds ctx s x 512 := Value.name rfl
  have prefixLen : Gives ds ctx p i := Value.name rfl
  have nameLen : Gives ds ctx e j := Value.name rfl
  have index : Gives ds ctx a z := Value.name rfl
  unfold joined
  apply branch (eq prefixLen (literal 0))
  · intro absent
    simp only [decide_eq_true_eq] at absent
    rw [ite_eq_left absent]
    split
    next inside => exact yes (lt index nameLen) (by simp [inside]) (get arr index (by omega))
    next outside => exact no (lt index nameLen) (by simp [outside]) (literal 0)
  · intro present
    simp only [decide_eq_false_iff_not] at present
    rw [ite_eq_right present]
    split
    next before =>
      exact yes (lt index prefixLen) (by simp [before]) (get arr (add (literal 345) index) (by omega))
    next after =>
      apply no (lt index prefixLen) (by simp [after])
      split
      next slash => exact yes (eq index prefixLen) (by simp [slash]) (literal 47)
      next rest =>
        apply no (eq index prefixLen) (by simp [rest])
        have test := lt index (add (add prefixLen (literal 1)) nameLen)
        split
        next inside =>
          have position := subtract (subtract index prefixLen (by omega)) (literal 1) (by omega)
          exact yes test (by simp [inside]) (get arr position (by omega))
        next outside => exact no test (by simp [outside]) (literal 0)

private def octetAt (l : Nat) (x : Header) (j : Nat) :=
  if fileSize l x = bad then 0 else joined x (stop x 155 345 - 345) (stop x 100 0) j

private theorem octetValue (h : Matches ds) (buf : Buf ds env b x l)
    (value : Gives ds env c (fileSize l x)) (atI : Gives ds env d j) :
    Gives ds env (.call "f2" (three b c d)) (octetAt l x j) := by
  apply (Value.call (by decide) (by decide) h.2.2.1 (by rfl)
    (Values.cons buf (.cons value (.cons atI .nil))) _).mpr
  let ctx := args x l [("a1",.int (fileSize l x)),("a2",.int j)]
  have arr : Buf ds ctx s x l := Value.name rfl
  have parsed : Gives ds ctx p (fileSize l x) := Value.name rfl
  have index : Gives ds ctx e j := Value.name rfl
  have test := either (eq parsed (literal bad)) (ne (lengthOf arr) (literal 512))
  unfold octetAt
  split
  next error => exact yes test (by simp [error]) (literal 0)
  next valid =>
    have full : l = 512 := Decidable.byContradiction fun ne => valid (by rw [fileSize, ite_eq_left ne])
    subst l
    apply no test (by simp [valid])
    have last := stopValue h 155 (by decide) (by decide) arr (literal 345) (literal 500)
    have name := stopValue h 100 (by decide) (by decide) arr (literal 0) (literal 100)
    have pre := subtract last (literal 345) (span x 155 345).1
    have := span x 155 345
    exact joinValue h arr pre name index (by omega) (span x 100 0).2

private theorem atValue (h : Matches ds) (buf : Buf ds env b x l) (atI : Gives ds env c i) :
    Gives ds env (.call "f1" (two b c)) (octetAt l x i) := by
  apply (Value.call (by decide) (by decide) h.2.1 (by rfl) (Values.cons buf (.cons atI .nil)) _).mpr
  have arr : Buf ds (args x l [("a1",.int i)]) s x l := Value.name rfl
  exact octetValue h arr (sizeValue h arr) (Value.name rfl)

theorem pathValue (h : Matches ds) (buf : Buf ds env b x l) :
    Value ds env (.call "f0" (one b)) (.bytes (pathname l x)) := by
  apply (Value.call (by decide) (by decide) h.1 (by rfl) (Values.cons buf .nil) _).mpr
  apply Value.each_bytes (octetAt l x) 256
  intro j _
  exact atValue h (Value.name rfl) (Value.name rfl)

end Meaning

#print axioms Tar.Meaning.sizeValue
#print axioms Tar.Meaning.pathValue
end Tar
