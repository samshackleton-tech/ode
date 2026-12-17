import Reader
import SoundTop

/-! The split and lane schedules of the two plain hash orders.

Keep the block and parent operations arbitrary. In particular there is no
assumption that a parent is associative or commutative. Compare the block
positions, lengths, counters, flags and tree shape. Below, identify the
actual decoded entry and recursive equations. The interpretation of the
block, chunk and group calculations remains an explicit hypothesis.
-/
namespace AccordTree

structure Ops (A : Type) where
  iv : A
  block : A → Nat → Nat → Nat → Nat → A  -- value, byte offset, length, counter, flags
  merge : A → A → Nat → A                  -- left, right, flags

variable {A : Type} (s : Ops A)

def rootFlag (r : Bool) : Nat := if r then 8 else 0

def Ops.parent (left right : A) (root : Bool) := s.merge left right (rootFlag root + 4)

/-- The full blocks strictly before the last block of this chunk. -/
def prior (pos : Nat) : Nat → A
  | 0 => s.iv
  | j+1 => s.block (prior pos j) (pos + 64*j) 64 (pos/1024) (if j = 0 then 1 else 0)

def Ops.leaf (pos n : Nat) (root : Bool) : A :=
  let j := (n-1)/64
  s.block (prior s pos j) (pos + 64*j) (n - 64*j) (pos/1024)
    ((if j = 0 then 1 else 0) + rootFlag root + 2)

theorem oneBlock (n : Nat) (small : n ≤ 64) :
    s.leaf 0 n true = s.block s.iv 0 n 0 11 := by
  rw [Ops.leaf, show (n-1)/64 = 0 by omega]; rfl

/-- The offset in a stripe is in words. The offset of the selected
quarter and the index of the block within the chunk are in bytes. -/
theorem address (pos chunk step word : Nat) :
    pos + 4096*(chunk/4) + 64*step + 4*(256*(chunk%4) + word) =
      pos + 1024*chunk + 64*step + 4*word := by omega

theorem counter (pos i : Nat) : (pos + 1024*i)/1024 = pos/1024 + i :=
  Nat.add_mul_div_left _ _ (by decide)

/-- The two counter columns carry every bit, including the carry from
adding a lane index at the end of a run of low words. -/
theorem parts (pos i : Nat) (fits : pos + 1024*i < 2^64) :
    let t := pos/1024 + i
    t%2^32 + 2^32 * (t/2^32%2^32) = (pos + 1024*i)/1024 := by
  rw [counter]; dsimp; omega

/-- Follow one lane through a group of four blocks. The group step is
in blocks; the lane keeps its counter for all sixteen blocks. -/
def stripe (pos t i first last : Nat) (h : A) : A :=
  let a := s.block h (pos + 64*i) 64 t first
  let b := s.block a (pos + 64*(i+1)) 64 t 0
  let c := s.block b (pos + 64*(i+2)) 64 t 0
  s.block c (pos + 64*(i+3)) 64 t last

def lane (pos t : Nat) : A :=
  let h := stripe s pos t 0 1 0 s.iv
  let h := stripe s pos t 4 0 0 h
  let h := stripe s pos t 8 0 0 h
  stripe s pos t 12 0 2 h

theorem laneValue (pos i : Nat) :
    lane s (pos + 1024*i) (pos/1024+i) = s.leaf (pos + 1024*i) 1024 false := by
  rw [← counter]
  rfl

/-- The last byte has chunk number (n-1)/1024. The left child covers
as many whole chunks as the highest set bit in this number. -/
def cut (n : Nat) := 1024 * 2 ^ ((n-1)/1024).log2

private theorem smaller (n : Nat) (big : ¬n ≤ 1024) : 0 < cut n ∧ cut n < n := by
  have high := Nat.log2_self_le (show (n-1)/1024 ≠ 0 by omega)
  have low := Nat.two_pow_pos ((n-1)/1024).log2
  unfold cut; omega

def serial (pos n : Nat) (root : Bool) : A :=
  if _small : n ≤ 1024 then s.leaf pos n root
  else s.parent (serial pos (cut n) false) (serial (pos + cut n) (n - cut n) false) root
termination_by n
decreasing_by
  · exact (smaller n _small).2
  · have := (smaller n _small).1; omega

/-- Bytes covered by a complete tree of height h above its chunks. -/
def cap (h : Nat) := 1024 * 2 ^ h

theorem halve (h : Nat) : (cap (h+1) - 1) / 2 = cap h - 1 := by
  simp only [cap, Nat.pow_succ]; omega

private theorem splitAt {n h : Nat} (lo : cap h < n) (hi : n ≤ cap (h+1)) : cut n = cap h := by
  unfold cap at lo hi
  have := Nat.two_pow_pos h
  have eq := (Nat.log2_eq_iff (n := (n-1)/1024) (k := h) (by omega)).mpr (by omega)
  rw [cut, eq]; rfl

/-- Abstract leaf numbers let us compare the two orders without even
requiring leaf values to be distinct. -/
def perfect (f : Nat → Bool → A) (i : Nat) : Nat → Bool → A
  | 0, root => f i root
  | h+1, root => s.parent (perfect f i h false) (perfect f (i+2^h) h false) root

def chunks (pos i : Nat) (root : Bool) :=
  if root then s.leaf (pos + 1024*i) 1024 true
  else lane s (pos + 1024*i) (pos/1024+i)

theorem full (pos i h : Nat) (root : Bool) :
    perfect s (chunks s pos) i h root = serial s (pos + 1024*i) (cap h) root := by
  induction h generalizing i root with
  | zero =>
    rw [serial.eq_def, dite_eq_left (by decide), perfect, chunks, laneValue]
    cases root <;> rfl
  | succ h ih =>
    have low : 1024 ≤ cap h := by have := Nat.two_pow_pos h; unfold cap; omega
    have twice : cap (h+1) = cap h + cap h := by simp only [cap, Nat.pow_succ]; omega
    have eq := splitAt (n := cap (h+1)) (h := h) (by omega) (by omega)
    rw [serial.eq_def, dite_eq_right (by omega), eq, perfect, ih, ih]
    rw [show cap (h+1)-cap h = cap h by omega, Nat.mul_add, ← Nat.add_assoc]; rfl

/-- Reverse a four-bit lane number. -/
def rev (i : Nat) := i % 2 * 8 + i / 2 % 2 * 4 + i / 4 % 2 * 2 + i / 8

/-- Repeat one or two quarters to fill sixteen lanes at the smaller
widths. Each quarter consists of four consecutive chunks. -/
def input (f : Nat → Bool → A) (width i : Nat) : A :=
  let j := rev i
  let q := if width ≥ 16 then j / 4 else if width ≥ 8 then j / 4 % 2 else 0
  f (4*q + j%4) false

/-- Even and odd chunks at the same position form a complete pair. -/
def twins (f : Nat → Bool → A) (i : Nat) : A :=
  s.parent (f (2 * rev i) false) (f (2 * rev i + 1) false) false

def pair (v : Nat → A) (width i : Nat) : A :=
  let l := if width ≥ 8 then i%8 else if width ≥ 4 then i%4 else (i/4)*4 + i%2
  let r := if width ≥ 8 then l+8 else if width ≥ 4 then l+4 else l+2
  s.parent (v l) (v r) false

def finish (v : Nat → A) (gap : Nat) (root : Bool) := s.parent (v 0) (v gap) root

def lanes (f : Nat → Bool → A) (h : Nat) (root : Bool) : A :=
  let v := if h = 5 then twins s f else input f (2 ^ h)
  let a := pair s v 8
  if h = 2 then finish s a 4 root else
  let b := pair s a 4
  if h = 3 then finish s b 2 root else
  finish s (pair s b 2) 1 root

/-- All four identities are by reduction: the same arguments occur at
every node and in the same order, including the final root bit. -/
theorem layout (f : Nat → Bool → A) (root : Bool) {h : Nat} (group : h ∈ [2,3,4,5]) :
    lanes s f h root = perfect s f 0 h root := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at group
  rcases group with rfl | rfl | rfl | rfl <;> rfl

theorem collapse (pos : Nat) (root : Bool) {h : Nat} (group : h ∈ [2,3,4,5]) :
    lanes s (chunks s pos) h root = serial s pos (cap h) root := by
  rw [layout s _ _ group, full, Nat.mul_zero, Nat.add_zero]

/-! ## The two actual decoded tree equations

The numbers below are local to the selected canonical contracts. Match
both definitions as syntax, including their parameters. Names alone are
not a test of what they do. -/
open Ode
namespace Terms
open SExpr

def lit (i : Nat) := SExpr.num i
def buf := SExpr.name "a0"
def pos := SExpr.name "a1"
def len := SExpr.name "a2"
def lim := SExpr.name "a3"
def flag := SExpr.name "a4"
def half := SExpr.name "v0"
def mid := SExpr.name "v1"
def one (x : SExpr) := cons x .nil
def three (x y z : SExpr) := cons x (cons y (one z))
def four (x y z t : SExpr) := cons x (three y z t)
def tree (p n k f : SExpr) := call "f1" (cons buf (four p n k f))

def recur :=
  letx "v0" (bin "/" lim (lit 2)) <|
  letx "v1" (bin "+" half (lit 1)) <|
  ifx (bin "<=" len mid) (tree pos len half flag) <|
  letx "v2" (tree pos mid half (lit 0)) <|
  letx "v3" (tree (bin "+" pos mid) (bin "-" len mid) half (lit 0)) <|
  call "f2" (three (name "v2") (name "v3") (bin "+" flag (lit 4)))

def exactSize (n : Nat) (rest : SExpr) :=
  ifx (bin "==" len (lit n)) (call "f9" (four buf pos len flag)) rest

def groups :=
  ifx (bin "==" len (lit 32768))
    (call "f20" (three (slice buf pos (bin "+" pos (lit 32768))) (bin "/" pos (lit 1024)) flag))
    (exactSize 16384 (exactSize 8192 (exactSize 4096 recur)))

def leafName (wide : Bool) := if wide then "f29" else "f9"
def smallName (wide : Bool) := if wide then "f33" else "f13"

def branch (wide : Bool) : Def :=
  ⟨"f1", ["a0","a1","a2","a3","a4"],
    ifx (bin "<=" len (lit 1024)) (call (leafName wide) (four buf pos len flag))
      (if wide then groups else recur)⟩

def size := call "len" (one buf)

def entry (wide : Bool) : Def :=
  ⟨"f0", ["a0"],
    ifx (bin "<=" size (lit 64)) (call (smallName wide) (one buf)) <|
    ifx (bin "<=" size (lit 1024)) (call (leafName wide) (four buf (lit 0) size (lit 8))) <|
    ifx (bin "<=" size (lit 65536)) (tree (lit 0) size (lit 65535) (lit 8))
      (tree (lit 0) size (lit 18446744073709551615) (lit 8))⟩
end Terms

open Terms

abbrev Matches (ds : List Def) (wide : Bool) :=
  findDef ds "f0" = some (entry wide) ∧ findDef ds "f1" = some (branch wide)

/-- A call of the named definition with these values, however supplied. -/
def Gives (ds : List Def) (f : String) (args : List Val) (v : Val) : Prop :=
  ∀ {env : List (String × Val)} {xs : SExpr}, Values ds env xs args → Value ds env (.call f xs) v

/-- Meaning still required of the other equations. In particular, the
wide case asks for the specified lane computation, not for equivalence
with the serial tree. The latter is the conclusion. -/
structure Parts (ds : List Def) (wide : Bool) (data : List Nat) (op : Ops A) (enc : A → Val) : Prop where
  small : data.length ≤ 64 → Gives ds (smallName wide) [.bytes data] (enc (op.leaf 0 data.length true))
  leaf : ∀ p n r, p + n ≤ data.length → n ≤ 1024 →
    Gives ds (leafName wide) [.bytes data, .int p, .int n, .int (rootFlag r)] (enc (op.leaf p n r))
  merge : ∀ a b r, Gives ds "f2" [enc a, enc b, .int (rootFlag r + 4 : Nat)] (enc (op.parent a b r))
  group : wide = true → ∀ p h r, h ∈ [2,3,4] → p + cap h ≤ data.length →
    Gives ds "f9" [.bytes data, .int p, .int (cap h), .int (rootFlag r)]
      (enc (lanes op (chunks op p) h r))
  double : wide = true → ∀ p r, p + 32768 ≤ data.length →
    Gives ds "f20" [.bytes ((data.drop p).take 32768), .int (p/1024 : Nat), .int (rootFlag r)]
      (enc (lanes op (chunks op p) 5 r))

section
variable {ds : List Def} {env : List (String × Val)} {b c d : SExpr} {i j : Nat} {v z : Val}

private abbrev Num (ds : List Def) (env : List (String × Val)) (t : SExpr) (n : Nat) :=
  Value ds env t (.int n)

private theorem literal (n : Nat) : Num ds env (lit n) n := Value.num (by omega)

private theorem add (l : Num ds env b i) (r : Num ds env c j) : Num ds env (.bin "+" b c) (i+j) :=
  Value.bin l r (by simp [binop])

private theorem sub (l : Num ds env b i) (r : Num ds env c j) (ok : j ≤ i) :
    Num ds env (.bin "-" b c) (i-j) := Value.bin l r (by simp [binop, ok, Int.ofNat_sub])

private theorem divide (l : Num ds env b i) (r : Num ds env c j) (ok : 0 < j) :
    Num ds env (.bin "/" b c) (i/j) := Value.bin l r (by simp [binop, ok, Int.natCast_ediv])

private theorem le (l : Num ds env b i) (r : Num ds env c j) :
    Value ds env (.bin "<=" b c) (.bool (decide (i ≤ j))) := Value.bin l r (by simp [binop])

private theorem eq (l : Num ds env b i) (r : Num ds env c j) :
    Value ds env (.bin "==" b c) (.bool (decide (i = j))) := by
  apply Value.bin l r
  have same : ((i : Int) == (j : Int)) = decide (i = j) := Bool.eq_iff_iff.mpr (by simp; exact Int.ofNat_inj)
  simp [binop, same]

private theorem choose {P : Prop} [Decidable P] (test : Value ds env b (.bool (decide P)))
    (yes : P → Value ds env c v) (no : ¬P → Value ds env d v) :
    Value ds env (.ifx b c d) v := by
  apply (Value.ifx test _).mpr
  split
  next h => exact yes (of_decide_eq_true h)
  next h => exact no (by simpa using h)

private theorem bindVal {x : String} (item : Value ds env b v)
    (rest : Value ds ((x,v) :: env) c z) : Value ds env (.letx x b c) z := by
  obtain ⟨f,hf⟩ := item
  obtain ⟨g,hg⟩ := rest
  refine ⟨max f g + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds f hf _ (Nat.le_max_left _ _)]
  exact evalSpec_mono ds g hg _ (Nat.le_max_right _ _)
end

variable {ds : List Def} {wide : Bool} {data : List Nat} {op : Ops A} {enc : A → Val}
  {p n h : Nat} {root : Bool}

private def inputs (data : List Nat) (p n h : Nat) (root : Bool) : List Val :=
  [.bytes data, .int p, .int n, .int (cap h - 1 : Nat), .int (rootFlag root)]

private def context (data : List Nat) (p n h : Nat) (r : Bool) :=
  ["a0","a1","a2","a3","a4"].zip (inputs data p n h r)

private theorem groupAt (law : Parts ds true data op enc) (ok : p+n ≤ data.length)
    (k : Nat) (use : k ∈ [2,3,4]) {alt : SExpr}
    (otherwise : Value ds (context data p n h root) alt (enc (serial op p n root))) :
    Value ds (context data p n h root) (exactSize (cap k) alt) (enc (serial op p n root)) := by
  have sizeV : Num ds (context data p n h root) len n := Value.name rfl
  apply choose (eq sizeV (literal (cap k)))
  · intro same
    subst n
    have member : k ∈ [2,3,4,5] := by simp at use ⊢; omega
    rw [← collapse op p root member]
    exact law.group rfl p k root use ok
      (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) (.cons (.name rfl) .nil))))
  · exact fun _ => otherwise

private theorem selectGroup (law : Parts ds wide data op enc) (ok : p+n ≤ data.length)
    (otherwise : Value ds (context data p n h root) recur (enc (serial op p n root))) :
    Value ds (context data p n h root) (if wide then groups else recur) (enc (serial op p n root)) := by
  cases wide with
  | false => exact otherwise
  | true =>
    let ctx := context data p n h root
    have sizeV : Num ds ctx len n := Value.name rfl
    apply choose (eq sizeV (literal 32768))
    · intro same
      subst n
      have off : Num ds ctx pos p := Value.name rfl
      have msg : Value ds ctx buf (.bytes data) := Value.name rfl
      have span := Value.slice msg off (add off (literal 32768)) (by omega) (by omega) (by omega)
      have region : Value ds ctx (.slice buf pos (.bin "+" pos (lit 32768)))
          (.bytes ((data.drop p).take 32768)) := by
        rw [show (((p+32768 : Nat) : Int) - p).toNat = 32768 by omega, Int.toNat_natCast] at span
        exact span
      have groupsEq := collapse op p root (h := 5) (by decide)
      change lanes op (chunks op p) 5 root = serial op p 32768 root at groupsEq
      rw [← groupsEq]
      exact law.double rfl p root ok
        (.cons region (.cons (divide off (literal 1024) (by decide)) (.cons (.name rfl) .nil)))
    · intro _
      exact groupAt law ok 4 (by decide) (groupAt law ok 3 (by decide) (groupAt law ok 2 (by decide) otherwise))

private theorem descend (law : Parts ds wide data op enc) (big : ¬n ≤ 1024) (ok : p+n ≤ data.length)
    (fits : n ≤ cap (h+1))
    (ih : ∀ p n r, p+n ≤ data.length → n ≤ cap h →
      Gives ds "f1" (inputs data p n h r) (enc (serial op p n r))) :
    Value ds (context data p n (h+1) root) recur (enc (serial op p n root)) := by
  let ctx := context data p n (h+1) root
  have limitV : Num ds ctx lim (cap (h+1)-1) := Value.name rfl
  have v0 := divide limitV (literal 2) (by decide)
  rw [halve] at v0
  refine bindVal v0 ?_
  let first := ("v0", Val.int (cap h - 1 : Nat)) :: ctx
  have halfV : Num ds first half (cap h - 1) := Value.name rfl
  have v1 := add halfV (literal 1)
  have posCap : 0 < cap h := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  rw [Nat.sub_add_cancel posCap] at v1
  refine bindVal v1 ?_
  let second := ("v1", Val.int (cap h)) :: first
  have sizeV : Num ds second len n := Value.name rfl
  have midV : Num ds second mid (cap h) := Value.name rfl
  apply choose (le sizeV midV)
  · intro small
    exact ih p n root ok small
      (.cons (.name rfl) (.cons (.name rfl) (.cons sizeV (.cons (.name rfl) (.cons (.name rfl) .nil)))))
  · intro long
    have k := splitAt (Nat.lt_of_not_ge long) fits
    have right : n - cap h ≤ cap h := by simp only [cap, Nat.pow_succ] at fits ⊢; omega
    rw [serial.eq_def, dite_eq_right big, k]
    refine bindVal (ih p (cap h) false (by omega) (Nat.le_refl _)
      (.cons (.name rfl) (.cons (.name rfl) (.cons midV (.cons (.name rfl) (.cons (literal 0) .nil)))))) ?_
    let left := enc (serial op p (cap h) false)
    let third := ("v2", left) :: second
    have pV : Num ds third pos p := Value.name rfl
    have nV : Num ds third len n := Value.name rfl
    have kV : Num ds third mid (cap h) := Value.name rfl
    refine bindVal (ih (p + cap h) (n - cap h) false (by omega) right
      (.cons (.name rfl) (.cons (add pV kV) (.cons (sub nV kV (by omega))
        (.cons (.name rfl) (.cons (literal 0) .nil)))))) ?_
    let rhs := enc (serial op (p + cap h) (n-cap h) false)
    have rV : Num ds (("v3", rhs) :: third) flag (rootFlag root) := Value.name rfl
    exact law.merge _ _ root (.cons (.name rfl) (.cons (.name rfl) (.cons (add rV (literal 4)) .nil)))

/-- Equality at every recursive call, including partial right subtrees. -/
theorem treeValue (matchesTree : Matches ds wide) (law : Parts ds wide data op enc)
    (p n h : Nat) (root : Bool) (ok : p+n ≤ data.length) (fits : n ≤ cap h) :
    Gives ds "f1" (inputs data p n h root) (enc (serial op p n root)) := by
  induction h generalizing p n root with
  | zero =>
    intro env args actual
    apply (Value.call (by decide) (by decide) matchesTree.2 (by rfl) actual _).mpr
    have small : n ≤ 1024 := fits
    have sizeV : Num ds (context data p n 0 root) len n := Value.name rfl
    rw [serial.eq_def, dite_eq_left small]
    apply choose (le sizeV (literal 1024))
    · exact fun _ => law.leaf p n root ok small
        (.cons (.name rfl) (.cons (.name rfl) (.cons sizeV (.cons (.name rfl) .nil))))
    · exact fun bad => (bad small).elim
  | succ h ih =>
    intro env args actual
    apply (Value.call (by decide) (by decide) matchesTree.2 (by rfl) actual _).mpr
    have sizeV : Num ds (context data p n (h+1) root) len n := Value.name rfl
    apply choose (le sizeV (literal 1024))
    · intro small
      rw [serial.eq_def, dite_eq_left small]
      exact law.leaf p n root ok small
        (.cons (.name rfl) (.cons (.name rfl) (.cons sizeV (.cons (.name rfl) .nil))))
    · intro big
      exact selectGroup law ok (descend law big ok fits ih)

/-- The 64 KiB cutoff and the full-word case use the same split. -/
theorem digestValue (shape : Matches ds wide) (law : Parts ds wide data op enc) (legal : data.length < 2^64) :
    Gives ds "f0" [.bytes data] (enc (serial op 0 data.length true)) := by
  intro env args actual
  apply (Value.call (by decide) (by decide) shape.1 (by rfl) actual _).mpr
  let ctx := [("a0", Val.bytes data)]
  have msg : Value ds ctx buf (.bytes data) := Value.name rfl
  have length : Num ds ctx size data.length := Value.len (.cons msg .nil)
  apply choose (le length (literal 64))
  · intro small
    rw [serial.eq_def, dite_eq_left (by omega)]
    exact law.small small (.cons msg .nil)
  intro _
  apply choose (le length (literal 1024))
  · intro small
    rw [serial.eq_def, dite_eq_left small]
    exact law.leaf 0 data.length true (by omega) small
      (.cons msg (.cons (literal 0) (.cons length (.cons (literal 8) .nil))))
  intro _
  apply choose (le length (literal 65536))
  · intro fits
    exact treeValue shape law 0 data.length 6 true (by omega) fits
      (.cons msg (.cons (literal 0) (.cons length (.cons (literal 65535) (.cons (literal 8) .nil)))))
  · intro _
    exact treeValue shape law 0 data.length 54 true (by omega) (show data.length ≤ 2^64 by omega)
      (.cons msg (.cons (literal 0) (.cons length (.cons (literal 18446744073709551615) (.cons (literal 8) .nil)))))

/-! ## From the decoded job to the caller's 32 bytes -/

def request := SExpr.call "f0" (one (.name "a1"))
def promise : EnsureW := ⟨"a0", .call "bytes_of" (one request), none⟩

def order (arm wide : Bool) : Contract :=
  { arm64 := arm, args := [("a0", .out 32), ("a1", .bytes "a1_len"), ("a1_len", .number)],
    returns := none, stack := 18432, hidden := ["a1"], disjoint := [("a0", "a1", 1)],
    needs := if arm then [] else if wide then ["avx512"] else ["avx"], ensuresW := [promise] }

def source (arm : Bool) (st : State) :=
  (List.range (st.reg 2)).map fun k => (st.mem (st.reg (if arm then 1 else 6) + k)).val

/-- The result has the mathematical root's words in byte order. -/
def Written (arm : Bool) (initial final : State) (result : Val) : Prop :=
  ∃ words bytes : List Nat, result = .list (words.map Val.word) ∧
    (∀ w ∈ words, w < W32) ∧ bytes.map (fun (b : Nat) => Val.int b) = wordBytes words ∧ bytes.length = 32 ∧
    ∀ i (ok : i < bytes.length), (final.mem (initial.reg (if arm then 0 else 7) + i)).val = bytes[i]

variable {arm : Bool} {initial final : State} {pr : Program}

theorem observed (shape : Matches ds wide) (pre : (order arm wide).pre pr initial)
    (post : (order arm wide).post ds initial final)
    (law : Parts ds wide (source arm initial) op enc) :
    Written arm initial final (enc (serial op 0 (initial.reg 2) true)) := by
  have legal : (source arm initial).length < 2^64 := by
    simp only [source, List.length_map, List.length_range]
    exact pre.2.1 2
  have given : Value ds ((order arm wide).envW initial) (.name "a1") (.bytes (source arm initial)) := by
    apply Value.name
    cases arm <;> rfl
  have requested : Value ds ((order arm wide).envW initial) request
      (enc (serial op 0 (source arm initial).length true)) :=
    digestValue shape law legal (.cons given .nil)
  simp only [source, List.length_map, List.length_range] at requested
  have preV : (order arm wide).preVals ds initial := by
    simp [Contract.preVals, show (order arm wide).valArrays = [] by cases arm <;> rfl]
  have result := (post.2.2.2.2.2.2.1 preV).2 promise (by simp [order])
  obtain ⟨r,n,bs,out,vs,lenB,wrote⟩ := (EnsureW.holds_whole (e := promise) rfl).mp result
  rw [show (order arm wide).outs = [("a0", if arm then 0 else 7, 32)] by cases arm <;> rfl] at out
  cases List.mem_singleton.mp out
  obtain ⟨fuel,ws,formula,small,repr⟩ := bytes_of_inv vs
  exact ⟨ws,bs,requested.unique ⟨fuel, formula⟩,small,repr,lenB,wrote⟩

/-- All placements that implement the decoded programs. Require a legal
entry state. Retain the original machine postcondition and identify the
schedule for every interpretation satisfying Parts. -/
def Scheduled (job : Job) (name : String) (arm wide : Bool) : Prop :=
  ∀ world, Linked world job.fns → ∃ pr, findProgram world name = some pr ∧
    ∀ initial, Loaded job.pieces initial → (order arm wide).clear world job.pieces initial →
      (order arm wide).pre pr initial →
      RunsPlain world ((order arm wide).perm job.pieces initial) pr (fun final =>
        (order arm wide).post job.defs initial final ∧
        ∀ (A : Type) (op : Ops A) (enc : A → Val), Parts job.defs wide (source arm initial) op enc →
          Written arm initial final (enc (serial op 0 (initial.reg 2) true))) initial

theorem certify {job : Job} {f : Fn} {name : String} (shape : Matches job.defs wide)
    (last : job.fns.getLast? = some f) (symbol : f.name = name) (contract : f.contract = order arm wide)
    (proof : verdictAll job.pieces job.defs job.fns = none) : Scheduled job name arm wide := by
  intro world link
  obtain ⟨pr, found, meets⟩ := verify_all_sound world _ _ _ link proof f (List.mem_of_getLast? last)
  rw [symbol] at found
  rw [contract] at meets
  refine ⟨pr, found, ?_⟩
  intro initial loaded clear pre
  exact runsPlain_mono (fun _ post => ⟨post, fun _ _ _ law => observed shape pre post law⟩)
    (meets initial loaded clear pre)

private def number : Val → Nat
  | .word w => w
  | .int n => n.toNat
  | _ => 0

/-- Two executions need not share a processor or buffer addresses.
If the smaller equations have the common interpretation, compare every
result byte, not merely an intermediate tree description. -/
theorem agreement {other : List Def} {start stop : State} {q : Program}
    (row : Matches ds false) (col : Matches other true)
    (pre1 : (order arm false).pre pr initial) (pre2 : (order false true).pre q start)
    (post1 : (order arm false).post ds initial final) (post2 : (order false true).post other start stop)
    (same : source arm initial = source false start)
    (first : Parts ds false (source arm initial) op enc)
    (second : Parts other true (source arm initial) op enc) (k : Nat) (bound : k < 32) :
    (final.mem (initial.reg (if arm then 0 else 7) + k)).val = (stop.mem (start.reg 7 + k)).val := by
  have size := congrArg List.length same
  simp only [source, List.length_map, List.length_range] at size
  rw [same] at second
  obtain ⟨ws,bs,h1,_,x,n,at1⟩ := observed row pre1 post1 first
  obtain ⟨vs,cs,h2,_,y,m,at2⟩ := observed col pre2 post2 second
  rw [size] at h1
  have words := congrArg (List.map number) (Val.list.inj (h1.symm.trans h2))
  simp [List.map_map, Function.comp_def, number] at words
  subst vs
  have bytes := congrArg (List.map number) (x.trans y.symm)
  simp [List.map_map, Function.comp_def, number] at bytes
  subst cs
  exact (at1 k (by omega)).trans (at2 k (by omega)).symm

deriving instance DecidableEq for Ode.Kind
deriving instance DecidableEq for Ode.Ensure
deriving instance DecidableEq for Ode.EnsureW
deriving instance DecidableEq for Ode.StackBits
deriving instance DecidableEq for Ode.ValArraySpec
deriving instance DecidableEq for Ode.Contract
deriving instance DecidableEq for Ode.Def

/-- Match the buyer's tree and entry before replaying the complete job. -/
def check (job : Job) (name : String) (arm wide : Bool) : Except String (PLift (Scheduled job name arm wide)) := do
  job.checkSections none
  match last : job.fns.getLast? with
  | none => throw "no entry"
  | some f =>
    if shape : Matches job.defs wide then
      if interface : f.name = name ∧ f.contract = order arm wide then
        if proof : verdictAll job.pieces job.defs job.fns = none then
          return ⟨certify shape last interface.1 interface.2 proof⟩
        else throw "proof"
      else throw "entry"
    else throw "schedule"

end AccordTree

#print axioms AccordTree.layout
#print axioms AccordTree.digestValue
#print axioms AccordTree.certify
#print axioms AccordTree.agreement

/-- The test driver supplies decoded inputs from the same audited object.
These are private to the test, not a second delivery format. -/
def main (args : List String) : IO UInt32 := do
  let [table, isa, name, statement, proof] := args | return 2
  unless ["avx", "avx512", "arm64"].contains isa do return 2
  let tab ← IO.ofExcept (Ode.readTable (← IO.FS.readFile table))
  let job ← IO.ofExcept (← Job.readPair tab statement proof)
  match AccordTree.check job name (isa == "arm64") (isa == "avx512") with
  | .ok _ => IO.println s!"schedule {isa}: matches under Parts"; return 0
  | .error why => IO.println s!"different {why}"; return 1
