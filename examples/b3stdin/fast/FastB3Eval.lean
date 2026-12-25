import SoundTop
import FastBlakeModel

/-!
Reusable `Ode.Value` evaluation combinators for `examples/b3stdin/fast/`:
- `Num`, `Gives`, `bindVal`, `tab`, `useTable`, `buildTable`, `tupleValue`
- `encoded` (word lists), `bytesVal` (byte lists), `toWords` / `ofWords` bridge to `FastBlakeModel`
- Parameterized `grid W count words` covering both 4-lane NEON (`W = 4`) and 16-lane AVX-512 (`W = 16`).
-/

namespace FastB3Eval
open Ode FastBlakeModel

deriving instance DecidableEq for Ode.Def

abbrev Num (ds : List Def) (env : List (String × Val)) (e : SExpr) (n : Nat) : Prop :=
  Value ds env e (.int n)

def Gives (ds : List Def) (f : String) (vs : List Val) (v : Val) : Prop :=
  ∀ {env args}, Values ds env args vs → Value ds env (.call f args) v

def encoded (xs : List Nat) : Val := Val.list (xs.map Val.word)
def bytesVal (xs : List Nat) : Val := Val.bytes xs

def quadVal (q : Quad) : Val := encoded q.words
def cvVal (h : CV) : Val := encoded h.words
def blockVal (m : Block) : Val := encoded m.words

def tab (n : Nat) (f : Nat → Val) : Val := .list ((List.range n).map f)

def argsOf (es : List SExpr) : SExpr := es.foldr SExpr.cons SExpr.nil
def tupleOf (es : List SExpr) : SExpr := SExpr.list (argsOf es)

theorem lit (ds : List Def) (env : List (String × Val)) (n : Nat) :
    Num ds env (.num n) n := Value.num (Int.natCast_nonneg n)

theorem bindVal {ds : List Def} {env : List (String × Val)} {x : String} {e body : SExpr} {v r : Val}
    (hv : Value ds env e v) (hb : Value ds ((x, v) :: env) body r) :
    Value ds env (.letx x e body) r := by
  obtain ⟨k, hk⟩ := hv
  obtain ⟨m, hm⟩ := hb
  refine ⟨max k m + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds k hk _ (Nat.le_max_left _ _)]
  exact evalSpec_mono ds m hm _ (Nat.le_max_right _ _)

theorem tabEq {f g : Nat → Val} (n : Nat) (h : ∀ i, i < n → f i = g i) : tab n f = tab n g := by
  unfold tab
  exact congrArg Val.list (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem useTable {ds : List Def} {env : List (String × Val)} {a b : SExpr} {n i : Nat} {f : Nat → Val}
    (table : Value ds env a (tab n f)) (pos : Num ds env b i) (ok : i < n) :
    Value ds env (.index a b) (f i) := by
  obtain ⟨k, hk⟩ := table
  obtain ⟨m, hm⟩ := pos
  refine ⟨max k m + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds k hk _ (Nat.le_max_left _ _), evalSpec_mono ds m hm _ (Nat.le_max_right _ _)]
  simp [tab, ok]

theorem selectWord {ds : List Def} {env : List (String × Val)} {a b : SExpr} {xs : List Nat} {i : Nat}
    (table : Value ds env a (encoded xs)) (pos : Num ds env b i) (ok : i < xs.length) :
    Value ds env (.index a b) (.word (xs.getD i 0)) := by
  obtain ⟨k, hk⟩ := table
  obtain ⟨m, hm⟩ := pos
  refine ⟨max k m + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds k hk _ (Nat.le_max_left _ _), evalSpec_mono ds m hm _ (Nat.le_max_right _ _)]
  simp [encoded, List.getD, ok]

theorem selectByte {ds : List Def} {env : List (String × Val)} {a b : SExpr} {xs : List Nat} {i : Nat}
    (table : Value ds env a (bytesVal xs)) (pos : Num ds env b i) (ok : i < xs.length) :
    Value ds env (.index a b) (.int (xs.getD i 0)) := by
  obtain ⟨k, hk⟩ := table
  obtain ⟨m, hm⟩ := pos
  refine ⟨max k m + 1, ?_⟩
  simp only [evalSpec]
  rw [evalSpec_mono ds k hk _ (Nat.le_max_left _ _), evalSpec_mono ds m hm _ (Nat.le_max_right _ _)]
  simp [bytesVal, Val.bytes, List.getD, ok]

private theorem evalRange {ds : List Def} {env : List (String × Val)} {x : String} {body : SExpr}
    (f : Nat → Val) :
    ∀ n first : Nat, (∀ i, first ≤ i → i < first + n → Value ds ((x, .int i) :: env) body (f i)) →
      ∃ k, evalEach (fun i => evalSpec ds k ((x, .int i) :: env) body) n first =
        some ((List.range' first n).map f)
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, first, h => by
    obtain ⟨k, hk⟩ := h first (Nat.le_refl _) (by omega)
    obtain ⟨m, hm⟩ := evalRange f n (first + 1) (fun i lo hi => h i (by omega) (by omega))
    refine ⟨max k m, ?_⟩
    simp only [evalEach]
    rw [evalSpec_mono ds k hk _ (Nat.le_max_left _ _)]
    have ih := evalEach_mono (ev' := fun i => evalSpec ds (max k m) ((x, .int i) :: env) body)
      (fun i v hv => evalSpec_mono ds m hv _ (Nat.le_max_right _ _)) n _ hm
    rw [show ((first + 1 : Nat) : Int) = (first : Int) + 1 by omega] at ih
    rw [ih]
    rfl

theorem buildTable {ds : List Def} {env : List (String × Val)} {x : String} {body : SExpr}
    (n : Nat) (f : Nat → Val)
    (h : ∀ i, i < n → Value ds ((x, .int i) :: env) body (f i)) :
    Value ds env (.each body x (.num 0) (.num n)) (tab n f) := by
  obtain ⟨m, hm⟩ := evalRange (ds := ds) (env := env) (x := x) (body := body) f n 0
    (fun i _ hi => h i (by omega))
  refine ⟨m + 2, ?_⟩
  have kh := evalEach_mono (ev' := fun i => evalSpec ds (m + 1) ((x, .int i) :: env) body)
    (fun i v hv => evalSpec_mono ds m hv _ (Nat.le_succ _)) n _ hm
  have lo : evalSpec ds (m + 1) env (.num 0) = some (.int 0) := by simp [evalSpec]
  have hi : evalSpec ds (m + 1) env (.num n) = some (.int n) := by simp [evalSpec]
  rw [evalSpec, lo, hi]
  simp only [Int.sub_zero, Int.toNat_natCast]
  rw [Int.natCast_zero] at kh
  rw [kh]
  simp [tab, List.range_eq_range']

theorem buildBytes {ds : List Def} {env : List (String × Val)} {x : String} {body : SExpr}
    (n : Nat) (f : Nat → Nat)
    (h : ∀ i, i < n → Num ds ((x, .int i) :: env) body (f i)) :
    Value ds env (.each body x (.num 0) (.num n)) (bytesVal ((List.range n).map f)) := by
  have ht := buildTable n (fun i => .int (f i)) h
  simpa [tab, bytesVal, Val.bytes, List.map_map, Function.comp_def] using ht

theorem tupleValue {ds : List Def} {env : List (String × Val)} {es : List SExpr} {vs : List Val}
    (hs : Values ds env (argsOf es) vs) :
    Value ds env (tupleOf es) (.list vs) := by
  obtain ⟨k, hk⟩ := hs
  exact ⟨k + 1, by simp [tupleOf, evalSpec, hk]⟩

theorem listVal {ds : List Def} {env : List (String × Val)} {xs : SExpr} {vs : List Val}
    (hs : Values ds env xs vs) :
    Value ds env (.list xs) (.list vs) := by
  obtain ⟨k, hk⟩ := hs
  exact ⟨k + 1, by simp [evalSpec, hk]⟩

theorem addN {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) : Num ds env (.bin "+" a b) (i + j) :=
  Value.bin l r (by simp [binop])

theorem subN {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) (h : j ≤ i) : Num ds env (.bin "-" a b) (i - j) :=
  Value.bin l r (by simp [binop]; omega)

theorem mulN {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) : Num ds env (.bin "*" a b) (i * j) :=
  Value.bin l r (by simp [binop])

theorem divN {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) (ok : 0 < j) : Num ds env (.bin "/" a b) (i / j) :=
  Value.bin l r (by simp [binop, ok, Int.natCast_ediv])

theorem remN {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) (ok : 0 < j) : Num ds env (.bin "%" a b) (i % j) :=
  Value.bin l r (by simp [binop, ok, Int.natCast_emod])

theorem eqB {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) :
    Value ds env (.bin "==" a b) (.bool (decide (i = j))) :=
  Value.bin l r (by simp [binop]; by_cases h : i = j <;> simp [h]; omega)

theorem ltB {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) :
    Value ds env (.bin "<" a b) (.bool (decide (i < j))) :=
  Value.bin l r (by simp [binop])

theorem leB {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) :
    Value ds env (.bin "<=" a b) (.bool (decide (i ≤ j))) :=
  Value.bin l r (by simp [binop])

theorem geB {ds : List Def} {env : List (String × Val)} {a b : SExpr} {i j : Nat}
    (l : Num ds env a i) (r : Num ds env b j) :
    Value ds env (.bin ">=" a b) (.bool (decide (i ≥ j))) :=
  Value.bin l r (by simp [binop])

theorem ifTrue {ds : List Def} {env : List (String × Val)} {c a b : SExpr} {v : Val}
    (hc : Value ds env c (.bool true)) (ha : Value ds env a v) : Value ds env (.ifx c a b) v :=
  (Value.ifx hc v).mpr ha

theorem ifFalse {ds : List Def} {env : List (String × Val)} {c a b : SExpr} {v : Val}
    (hc : Value ds env c (.bool false)) (hb : Value ds env b v) : Value ds env (.ifx c a b) v :=
  (Value.ifx hc v).mpr hb

theorem ifEqTrue {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : i = j) (ht : Value ds env t v) :
    Value ds env (.ifx (.bin "==" a b) t f) v :=
  ifTrue (by simpa [h] using eqB ha hb) ht

theorem ifEqFalse {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : i ≠ j) (hf : Value ds env f v) :
    Value ds env (.ifx (.bin "==" a b) t f) v :=
  ifFalse (by simpa [h] using eqB ha hb) hf

theorem ifLtTrue {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : i < j) (ht : Value ds env t v) :
    Value ds env (.ifx (.bin "<" a b) t f) v :=
  ifTrue (by simpa [h] using ltB ha hb) ht

theorem ifLtFalse {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : ¬ i < j) (hf : Value ds env f v) :
    Value ds env (.ifx (.bin "<" a b) t f) v :=
  ifFalse (by simpa [h] using ltB ha hb) hf

theorem ifLeTrue {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : i ≤ j) (ht : Value ds env t v) :
    Value ds env (.ifx (.bin "<=" a b) t f) v :=
  ifTrue (by simpa [h] using leB ha hb) ht

theorem ifLeFalse {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : ¬ i ≤ j) (hf : Value ds env f v) :
    Value ds env (.ifx (.bin "<=" a b) t f) v :=
  ifFalse (by simpa [h] using leB ha hb) hf

theorem ifGeTrue {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : i ≥ j) (ht : Value ds env t v) :
    Value ds env (.ifx (.bin ">=" a b) t f) v :=
  ifTrue (by simpa [h] using geB ha hb) ht

theorem ifGeFalse {ds : List Def} {env : List (String × Val)} {a b t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : ¬ i ≥ j) (hf : Value ds env f v) :
    Value ds env (.ifx (.bin ">=" a b) t f) v :=
  ifFalse (by simpa [h] using geB ha hb) hf

/-- `a <= b || c == d`, as an equation writes it. -/
theorem ifLeOrEqTrue {ds : List Def} {env : List (String × Val)} {a b c d t f : SExpr} {i j : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : i ≤ j) (ht : Value ds env t v) :
    Value ds env (.ifx (.ifx (.bin "<=" a b) (.bin "==" (.num 0) (.num 0)) (.bin "==" c d)) t f) v :=
  ifTrue (ifLeTrue ha hb h (by simpa using eqB (lit _ _ 0) (lit _ _ 0))) ht

theorem ifLeOrEqFalse {ds : List Def} {env : List (String × Val)} {a b c d t f : SExpr} {i j k l : Nat} {v : Val}
    (ha : Num ds env a i) (hb : Num ds env b j) (h : ¬ i ≤ j) (hc : Num ds env c k) (hd : Num ds env d l) (h' : k ≠ l) (hf : Value ds env f v) :
    Value ds env (.ifx (.ifx (.bin "<=" a b) (.bin "==" (.num 0) (.num 0)) (.bin "==" c d)) t f) v :=
  ifFalse (ifLeFalse ha hb h (by simpa [h'] using eqB hc hd)) hf

theorem callBuiltin {ds : List Def} {env : List (String × Val)} {f : String} {args : SExpr}
    {vs : List Val} {v : Val}
    (hf : (f == "len") = false) (ho : own.contains f = true)
    (hargs : Values ds env args vs) (hb : builtin f vs = some v) :
    Value ds env (.call f args) v := by
  obtain ⟨k, hk⟩ := hargs
  refine ⟨k + 1, ?_⟩
  simp only [evalSpec, hk, hf, Bool.false_eq_true, ↓reduceIte, ho, hb]

theorem wordCall {ds : List Def} {env : List (String × Val)} {e : SExpr} {n : Nat}
    (h : Num ds env e n) :
    Value ds env (.call "word" (.cons e .nil)) (.word (n % 2 ^ 32)) :=
  callBuiltin (by decide) (by decide) (.cons h .nil) (by simp [builtin, W32])

theorem counterCall {ds : List Def} {env : List (String × Val)} {e : SExpr} {n : Nat}
    (h : Num ds env e n) :
    Value ds env (.call "counter" (.cons e .nil)) (.counter (n % 2 ^ 64)) :=
  callBuiltin (by decide) (by decide) (.cons h .nil) (by simp [builtin])

theorem counterNat {ds : List Def} {env : List (String × Val)} {e : SExpr} {n : Nat}
    (h : Num ds env e n) (hlt : n < 2 ^ 64) :
    Value ds env (.call "counter" (.cons e .nil)) (.counter n) := by
  simpa [Nat.mod_eq_of_lt hlt] using counterCall h

theorem wordNat {ds : List Def} {env : List (String × Val)} {e : SExpr} {n : Nat}
    (h : Num ds env e n) (hlt : n < 2 ^ 32) :
    Value ds env (.call "word" (.cons e .nil)) (.word n) := by
  simpa [Nat.mod_eq_of_lt hlt] using wordCall h

theorem loCall {ds : List Def} {env : List (String × Val)} {e : SExpr} {t : Nat}
    (h : Value ds env e (.counter t)) :
    Value ds env (.call "lo" (.cons e .nil)) (.word (t % 2 ^ 32)) :=
  callBuiltin (by decide) (by decide) (.cons h .nil) (by simp [builtin, W32])

theorem hiCall {ds : List Def} {env : List (String × Val)} {e : SExpr} {t : Nat}
    (h : Value ds env e (.counter t)) :
    Value ds env (.call "hi" (.cons e .nil)) (.word (t / 2 ^ 32)) :=
  callBuiltin (by decide) (by decide) (.cons h .nil) (by simp [builtin, W32])

theorem lenBytes {ds : List Def} {env : List (String × Val)} {e : SExpr} {xs : List Nat}
    (h : Value ds env e (bytesVal xs)) :
    Num ds env (.call "len" (.cons e .nil)) xs.length :=
  Value.len (.cons h .nil)

theorem sliceBytes {ds : List Def} {env : List (String × Val)} {e lo hi : SExpr}
    {xs : List Nat} {a b : Nat}
    (he : Value ds env e (bytesVal xs)) (ha : Num ds env lo a) (hb : Num ds env hi b)
    (hab : a ≤ b) (hbx : b ≤ xs.length) :
    Value ds env (.slice e lo hi) (bytesVal ((xs.drop a).take (b - a))) := by
  have hs := Value.slice he ha hb (Int.natCast_nonneg a) (by omega) (by omega)
  simpa [bytesVal, Int.toNat_natCast, show ((b : Int) - a).toNat = b - a by omega] using hs

theorem sliceBytesLen {ds : List Def} {env : List (String × Val)} {e lo hi : SExpr}
    {xs : List Nat} {a b d : Nat}
    (he : Value ds env e (bytesVal xs)) (ha : Num ds env lo a) (hb : Num ds env hi b)
    (hab : a ≤ b) (hbx : b ≤ xs.length) (hd : b - a = d) :
    Value ds env (.slice e lo hi) (bytesVal ((xs.drop a).take d)) := by
  rw [← hd]; exact sliceBytes he ha hb hab hbx

theorem wordsTab {ws : List Nat} {n : Nat} (len : ws.length = n) :
    encoded ws = tab n (fun j => .word (ws.getD j 0)) := by
  unfold encoded tab
  congr 1
  apply List.ext_getElem
  · simp [len]
  intro i hi _
  have bound : i < ws.length := by simpa using hi
  simp [List.getD, bound]

/-! ## `words` / `bytes_of` <-> `FastBlakeModel.little` / `serialize` -/

theorem quad_words_lt (q : Quad) : ∀ w ∈ q.words, w < 2 ^ 32 := by
  rcases q with ⟨x0, x1, x2, x3⟩
  intro w hw
  simp only [Quad.words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact Fin.isLt _

theorem cv_words_lt (cv : CV) : ∀ w ∈ cv.words, w < 2 ^ 32 := by
  intro w hw
  unfold CV.words at hw
  rcases List.mem_append.mp hw with h | h
  · exact quad_words_lt cv.lo w h
  · exact quad_words_lt cv.hi w h

theorem block_words_lt (m : Block) : ∀ w ∈ m.words, w < 2 ^ 32 := by
  intro w hw
  unfold Block.words at hw
  rcases List.mem_append.mp hw with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact quad_words_lt m.a w h
      · exact quad_words_lt m.b w h
    · exact quad_words_lt m.c w h
  · exact quad_words_lt m.d w h

theorem ofWords_encoded {ws : List Nat} (hlt : ∀ w ∈ ws, w < 2 ^ 32) :
    ofWords (ws.map Val.word) =
      some ((ws.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]).map
        fun (b : Nat) => Val.int b) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < W32 := hlt w (List.Mem.head _)
    have hrest := ih (fun x hx => hlt x (List.Mem.tail _ hx))
    simp only [List.map_cons, ofWords, hw, ↓reduceIte, hrest, Option.map_some, List.flatMap_cons, List.map_append]
    rfl

theorem bytesOfCV {ds : List Def} {env : List (String × Val)} {e : SExpr} {cv : CV}
    (h : Value ds env e (cvVal cv)) :
    Value ds env (.call "bytes_of" (.cons e .nil)) (bytesVal (serialize cv)) := by
  have ho := ofWords_encoded (cv_words_lt cv)
  exact callBuiltin (by decide) (by decide) (.cons h .nil)
    (by simp [builtin, cvVal, encoded, ho, serialize, bytesVal, Val.bytes])

theorem bytesOfBlock {ds : List Def} {env : List (String × Val)} {e : SExpr} {m : Block}
    (h : Value ds env e (blockVal m)) :
    Value ds env (.call "bytes_of" (.cons e .nil))
      (bytesVal (m.words.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256])) := by
  have ho := ofWords_encoded (block_words_lt m)
  exact callBuiltin (by decide) (by decide) (.cons h .nil)
    (by simp [builtin, blockVal, encoded, ho, bytesVal, Val.bytes])

def wordsOfList (bs : List Nat) : List Nat :=
  (List.range (bs.length / 4)).map fun j =>
    (little (fun i => bs.getD i 0) j).val

theorem wordsOfList_cons4 (a b c d : Nat) (rest : List Nat) (hrest : rest.length % 4 = 0)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    wordsOfList (a :: b :: c :: d :: rest) =
      (a + 256 * b + 65536 * c + 16777216 * d) :: wordsOfList rest := by
  have hsum : a + 256 * b + 65536 * c + 16777216 * d < 2 ^ 32 := by omega
  have hlen : (a :: b :: c :: d :: rest).length / 4 = rest.length / 4 + 1 := by simp; omega
  unfold wordsOfList
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  simp [little, word, Nat.mod_eq_of_lt hsum]

theorem toWords_bytes {bs : List Nat} (hlen : bs.length % 4 = 0) (hb : ∀ b ∈ bs, b < 256) :
    toWords (bs.map fun (b : Nat) => Val.int b) = some ((wordsOfList bs).map Val.word) := by
  suffices ∀ n (l : List Nat), l.length = 4 * n → (∀ b ∈ l, b < 256) →
      toWords (l.map fun (b : Nat) => Val.int b) = some ((wordsOfList l).map Val.word) from
    this (bs.length / 4) bs (by omega) hb
  intro n
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl hbl
    match l with
    | a :: b :: c :: d :: rest =>
      have hrl : rest.length = 4 * n := by simp at hl; omega
      have ha : a < 256 := hbl a (by simp)
      have hbb : b < 256 := hbl b (by simp)
      have hc : c < 256 := hbl c (by simp)
      have hd : d < 256 := hbl d (by simp)
      have hcond : 0 ≤ (a : Int) ∧ (a : Int) < 256 ∧ 0 ≤ (b : Int) ∧ (b : Int) < 256 ∧
                   0 ≤ (c : Int) ∧ (c : Int) < 256 ∧ 0 ≤ (d : Int) ∧ (d : Int) < 256 := by omega
      have hrest := ih rest hrl (fun x hx => hbl x (by simp [hx]))
      rw [wordsOfList_cons4 a b c d rest (by omega) ha hbb hc hd]
      simp only [List.map_cons, toWords, hcond, and_self, ↓reduceIte, hrest, Option.map_some, Int.toNat_natCast]
    | [] | [_] | [_, _] | [_, _, _] => simp at hl; try omega

theorem wordsCall {ds : List Def} {env : List (String × Val)} {e : SExpr} {bs : List Nat}
    (he : Value ds env e (bytesVal bs)) (hlen : bs.length % 4 = 0) (hb : ∀ b ∈ bs, b < 256) :
    Value ds env (.call "words" (.cons e .nil)) (encoded (wordsOfList bs)) :=
  callBuiltin (by decide) (by decide) (.cons he .nil)
    (by simp [builtin, bytesVal, Val.bytes, toWords_bytes hlen hb, encoded])

theorem wordsOfList_ofWords {ws : List Nat} (hlt : ∀ w ∈ ws, w < 2 ^ 32) :
    wordsOfList (ws.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < 2 ^ 32 := hlt w (List.Mem.head _)
    have hlen : (ws.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]).length % 4 = 0 := by
      clear ih hlt hw
      induction ws with
      | nil => rfl
      | cons _ _ ih2 =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [wordsOfList_cons4 _ _ _ _ _ hlen (by omega) (by omega) (by omega) (by omega)]
    rw [ih (fun x hx => hlt x (List.Mem.tail _ hx))]
    congr 1; omega

theorem wordsOfBytes_CV {cv : CV} :
    wordsOfList (serialize cv) = cv.words :=
  wordsOfList_ofWords (cv_words_lt cv)

theorem serialize_length (cv : CV) : (serialize cv).length = 32 := by
  rcases cv with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl

theorem serialize_lt256 (cv : CV) : ∀ b ∈ serialize cv, b < 256 := by
  intro b hb
  unfold serialize at hb
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨w, _, rfl | rfl | rfl | rfl⟩ <;> omega

theorem words_of_slice64 {data : List Nat} {p : Nat} (hp : p + 64 ≤ data.length) :
    wordsOfList ((data.drop p).take 64) = (block data p 64).words := by
  have hlen : ((data.drop p).take 64).length = 64 := by simp; omega
  unfold wordsOfList
  rw [hlen]
  apply List.ext_getElem
  · simp [Block.words, Quad.words]
  intro j hj _
  have hj16 : j < 16 := by simpa using hj
  simp only [List.getElem_map, List.getElem_range]
  have hget : ∀ k, k < 4 → ((data.drop p).take 64).getD (4 * j + k) 0 = byteAt data p 64 (4 * j + k) := by
    intro k hk
    have hlt : 4 * j + k < 64 := by omega
    have hlt' : p + (4 * j + k) < data.length := by omega
    simp only [byteAt, hlt, ↓reduceIte, List.getD, List.getElem?_take, List.getElem?_drop,
      List.getElem?_eq_getElem hlt', Option.getD_some]
  have h0 : ((data.drop p).take 64).getD (4 * j) 0 = byteAt data p 64 (4 * j) := by
    simpa using hget 0 (by decide)
  have hw : (little (fun i => ((data.drop p).take 64).getD i 0) j).val =
      (little (byteAt data p 64) j).val := by
    simp only [little, h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  rw [hw]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | _ + 16 => omega

/-! ## Parameterized `W`-lane parallel grid (`W = 4` NEON, `W = 16` AVX-512) -/

def grid (W count : Nat) (ws : Nat → List Nat) : Val :=
  tab (W * count) (fun k => .word ((ws (k % W)).getD (k / W) 0))

def cvsW (W : Nat) (hs : Nat → CV) : Val := grid W 8 (fun i => (hs i).words)
def blocksW (W : Nat) (ms : Nat → Block) : Val := grid W 16 (fun i => (ms i).words)
def controlsW (W : Nat) (ts : Nat → Nat) (n fl : Nat) : Val :=
  grid W 4 fun i =>
    [(word (ts i)).val, (word (ts i / 2 ^ 32)).val, (word n).val, (word fl).val]

theorem gridAt {ds : List Def} {env : List (String × Val)} {a b : SExpr}
    {W count i j p : Nat} {ws : Nat → List Nat}
    (xs : Value ds env a (grid W count ws)) (pos : Num ds env b p)
    (hi : i < W) (hj : j < count) (atWord : p = W * j + i) :
    Value ds env (.index a b) (.word ((ws i).getD j 0)) := by
  have hW : 0 < W := by omega
  have hlt : p < W * count := by
    rw [atWord]
    have : W * j + i < W * (j + 1) := by rw [Nat.mul_succ]; omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_left W hj)
  have h := useTable xs pos hlt
  have hmod : p % W = i := by rw [atWord, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdiv : p / W = j := by rw [atWord, Nat.mul_add_div hW, Nat.div_eq_of_lt hi, Nat.add_zero]
  rw [hmod, hdiv] at h
  exact h

end FastB3Eval
