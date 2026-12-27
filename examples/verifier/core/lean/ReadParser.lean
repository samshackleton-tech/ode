import ReadSyntax
/-!
# The same contract in `odeverify`'s parser

The tokens of a contract of our syntax, parsed as `parseContract` of `proof-core/FnRead.lean` parses them.
-/

namespace OdeVerify

open Ode.ExecRead (Tok OExpr OType OSpecFn parseUnary parseAtom parsePostfix parseExpr parseBinRest parseArgs parseBlock parseBlockBody parseSpecFn parseDefs opPrec parseRange constOf)
open Ode.FnRead (parsePType parsePParams parseClauses parseContract parseExprs OContract Param)

/-! ## Expressions -/

/-- What may follow an atom. -/
def after : List Tok := [.sym "}", .sym ")", .sym "+", .sym "-", .ident "stack"]

theorem postfix_none {e : OExpr} {x : Tok} {l : List Tok} (f : Nat) (h : x ∈ after) : parsePostfix (f + 1) e (x :: l) = .ok (e, x :: l) := by
  simp only [after, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem atom_parse {a : Atom} {x : Tok} {l : List Tok} (f : Nat) (ha : ∀ k ∈ a.uses, k < 10) (h : x ∈ after) : parseUnary (f + 3) (a.toks ++ x :: l) = .ok (a.expr, x :: l) := by
  cases a with
  | num v =>
    show parseUnary (f + 3) (.num v :: x :: l) = _
    rw [parseUnary]
    · rw [parseAtom]; exact postfix_none _ h
    all_goals (intro _ h; cases h)
  | ref k =>
    show parseUnary (f + 3) (.ident (fname k) :: .sym "(" :: .sym ")" :: x :: l) = _
    have hk := ha k (by simp [Atom.uses])
    have call : parseAtom (f + 2) (.ident (fname k) :: .sym "(" :: .sym ")" :: x :: l) = .ok (.call (fname k) [], x :: l) := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [parseUnary]
    · rw [call]; exact postfix_none _ h
    all_goals (intro _ h; cases h)

theorem high_none {e : OExpr} {x : Tok} {l : List Tok} (f : Nat) (h : x ∈ after) : parseBinRest (f + 1) 9 e (x :: l) = .ok (e, x :: l) := by
  simp only [after, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- What may follow an expression. -/
def ends : List Tok := [.sym "}", .sym ")", .ident "stack"]
theorem rest_none {e : OExpr} {x : Tok} {l : List Tok} (f p : Nat) (h : x ∈ ends) : parseBinRest (f + 1) p e (x :: l) = .ok (e, x :: l) := by
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- The tokens of more atoms. -/
def moreToks (l : List (Bool × Atom)) : List Tok := l.flatMap fun a => .sym (sign a.1) :: a.2.toks

theorem sign_prec (p : Bool) : opPrec (sign p) = some 8 := by cases p <;> rfl

theorem more_parse {x : Tok} {l : List Tok} (h : x ∈ ends) (p : Nat) (hp : p ≤ 8) : ∀ (as : List (Bool × Atom)) (e : OExpr) (f : Nat), (∀ k ∈ as.flatMap fun a => a.2.uses, k < 10) →
    parseBinRest (f + 5 + as.length) p e (moreToks as ++ x :: l) = .ok (as.foldl (fun e (p, a) => .bin (sign p) e a.expr) e, x :: l)
  | [], e, f, _ => rest_none _ p h
  | (s, a) :: as, e, f, ha => by
    simp only [List.flatMap_cons, List.mem_append] at ha
    -- what comes after this atom
    obtain ⟨y, r, hy, e'⟩ : ∃ y r, y ∈ after ∧ moreToks as ++ x :: l = y :: r := by
      cases as with
      | nil => exact ⟨x, l, by simp only [ends, after, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h <;> simp [h], rfl⟩
      | cons b as => exact ⟨.sym (sign b.1), b.2.toks ++ moreToks as ++ x :: l, by cases b.1 <;> simp [after, sign], by simp [moreToks]⟩
    have ih := more_parse (l := l) h p hp as (.bin (sign s) e a.expr) f fun k hk => ha k (.inr hk)
    rw [e'] at ih
    rw [show moreToks ((s, a) :: as) ++ x :: l = .sym (sign s) :: (a.toks ++ (moreToks as ++ x :: l)) by simp [moreToks], e', List.length_cons, show f + 5 + (as.length + 1) = (f + 5 + as.length) + 1 by omega, parseBinRest]
    simp only [sign_prec]
    rw [ite_eq_left (show 8 ≥ p from hp)]
    have rhs : parseExpr (f + 5 + as.length) (8 + 1) (a.toks ++ y :: r) = .ok (a.expr, y :: r) := by
      rw [show f + 5 + as.length = (f + as.length + 1 + 3) + 1 by omega, parseExpr, atom_parse _ (fun k hk => ha k (.inl hk)) hy]
      exact high_none _ hy
    rw [rhs]; exact ih

theorem sum_parse {s : Sum'} {x : Tok} {l : List Tok} (h : x ∈ ends) (p : Nat) (hp : p ≤ 8) (hs : ∀ k ∈ s.uses, k < 10) (few : s.more.length ≤ 16) (f : Nat) : parseExpr (f + 30) p (s.toks ++ x :: l) = .ok (s.expr, x :: l) := by
  obtain ⟨y, r, hy, e'⟩ : ∃ y r, y ∈ after ∧ moreToks s.more ++ x :: l = y :: r := by
    cases s.more with
    | nil => exact ⟨x, l, by simp only [ends, after, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h <;> simp [h], rfl⟩
    | cons b as => exact ⟨.sym (sign b.1), b.2.toks ++ moreToks as ++ x :: l, by cases b.1 <;> simp [after, sign], by simp [moreToks]⟩
  have more := more_parse (l := l) h p hp s.more s.first.expr (f + 24 - s.more.length) fun k hk => hs k (List.mem_append_right _ hk)
  rw [show f + 24 - s.more.length + 5 + s.more.length = f + 29 by omega, e'] at more
  rw [show s.toks ++ x :: l = s.first.toks ++ (moreToks s.more ++ x :: l) by simp [Sum'.toks, moreToks], e', show f + 30 = (f + 26 + 3) + 1 by omega, parseExpr, atom_parse _ (fun k hk => hs k (List.mem_append_left _ hk)) hy]
  exact more

/-! ## Definitions -/

theorem def_type_parse {l : List Tok} (f : Nat) (nat : Bool) : Ode.ExecRead.parseType (f + 1) (.ident (if nat then "nat" else "u64") :: l) = .ok (.prim (if nat then "nat" else "u64"), l) := by cases nat <;> rfl

theorem block_parse {s : Sum'} {l : List Tok} (hs : ∀ k ∈ s.uses, k < 10) (few : s.more.length ≤ 16) (f : Nat) : parseBlock (f + 32) (.sym "{" :: (s.toks ++ .sym "}" :: l)) = .ok (s.expr, l) := by
  have e := sum_parse (l := l) (x := .sym "}") (by simp [ends]) 0 (by decide) hs few f
  have body : parseBlockBody (f + 31) (s.toks ++ .sym "}" :: l) = .ok (s.expr, .sym "}" :: l) := by
    rw [parseBlockBody]
    · rw [e]; rfl
    · intro rest h
      cases c : s.first with
      | num v => simp [Sum'.toks, c, Atom.toks] at h
      | ref k =>
        have k10 := hs k (List.mem_append_left _ (by rw [c]; simp [Atom.uses]))
        have ne : fname k ≠ "let" := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simp [Sum'.toks, c, Atom.toks] at h; exact ne h.1
  rw [parseBlock]
  show (do let (e, rest) ← parseBlockBody (f + 31) (s.toks ++ Tok.sym "}" :: l); let ((), rest) ← Ode.ExecRead.expectSym "}" rest; Except.ok (e, rest)) = _
  rw [body]; rfl

theorem def_parse {d : DefS} {l : List Tok} (hs : ∀ k ∈ d.sum.uses, k < 10) (few : d.sum.more.length ≤ 16) (f : Nat) : parseSpecFn (f + 32) (d.toks ++ l) = .ok (d.parsed, l) := by
  have b := block_parse (l := l) hs few f
  rw [show d.toks ++ l = .ident "spec" :: .ident "fn" :: .ident (fname d.k) :: .sym "(" :: .sym ")" :: .sym "->" :: .ident (if d.nat then "nat" else "u64") :: .sym "{" :: (d.sum.toks ++ .sym "}" :: l) by simp [DefS.toks]]
  unfold parseSpecFn
  show (do
    let (retTy, rest) ← Ode.ExecRead.parseType (f + 32) (Tok.ident (if d.nat then "nat" else "u64") :: Tok.sym "{" :: (d.sum.toks ++ Tok.sym "}" :: l))
    let ((), rest) ← Ode.ExecRead.skipMeasure (f + 32) rest
    let (body, rest) ← parseBlock (f + 32) rest
    Except.ok (({ name := fname d.k, params := [], retTy := retTy, body := body } : OSpecFn), rest)) = _
  rw [def_type_parse]
  show (do let (body, rest) ← parseBlock (f + 32) (Tok.sym "{" :: (d.sum.toks ++ Tok.sym "}" :: l)); Except.ok (({ name := fname d.k, params := [], retTy := .prim (if d.nat then "nat" else "u64"), body := body } : OSpecFn), rest)) = _
  rw [b]; rfl

theorem fname_inj : ∀ j, j < 10 → ∀ k, k < 10 → fname j = fname k → j = k := by decide

theorem defs_parse {l : List Tok} : ∀ (ds : List DefS) (acc : List OSpecFn) (f : Nat), (∀ d ∈ ds, d.k < 10 ∧ (∀ k ∈ d.sum.uses, k < 10) ∧ d.sum.more.length ≤ 16) →
    (ds.map (·.k)).Nodup → (∀ d ∈ ds, ∀ y ∈ acc, y.name ≠ fname d.k) →
    parseDefs (f + 33 + ds.length) (ds.flatMap DefS.toks ++ .ident "contract" :: l) acc = .ok (acc.reverse ++ ds.map DefS.parsed, .ident "contract" :: l)
  | [], acc, f, _, _, _ => by
    show parseDefs (f + 32 + 1) (.ident "contract" :: l) acc = _
    rw [List.map_nil, List.append_nil]; rfl
  | d :: ds, acc, f, h, nd, out => by
    obtain ⟨h1, h2, h3⟩ := h d List.mem_cons_self
    obtain ⟨nd1, nd2⟩ := List.nodup_cons.mp nd
    have ih := defs_parse (l := l) ds (d.parsed :: acc) f (fun d hd => h d (List.mem_cons_of_mem _ hd)) nd2 fun d' hd' y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · intro e
        have same := fname_inj _ h1 _ (h d' (List.mem_cons_of_mem _ hd')).1 e
        exact nd1 (List.mem_map.mpr ⟨d', hd', same.symm⟩)
      · exact out d' (List.mem_cons_of_mem _ hd') y hy
    have dp := def_parse (l := ds.flatMap DefS.toks ++ .ident "contract" :: l) h2 h3 (f + 1 + ds.length)
    have free : (Ode.own.contains (fname d.k) || ["len", "old", "bits", "select", "rotl", "rotr", "u8", "u16", "u32", "u64"].contains (fname d.k)) = false := by
      have : d.k = 0 ∨ d.k = 1 ∨ d.k = 2 ∨ d.k = 3 ∨ d.k = 4 ∨ d.k = 5 ∨ d.k = 6 ∨ d.k = 7 ∨ d.k = 8 ∨ d.k = 9 := by omega
      rcases this with e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> decide
    rw [show (d :: ds).flatMap DefS.toks ++ .ident "contract" :: l = d.toks ++ (ds.flatMap DefS.toks ++ .ident "contract" :: l) by simp, List.length_cons, show f + 33 + (ds.length + 1) = f + 33 + ds.length + 1 by omega]
    rw [show f + 1 + ds.length + 32 = f + 33 + ds.length by omega] at dp
    generalize ds.flatMap DefS.toks ++ .ident "contract" :: l = r at *
    obtain ⟨r', e⟩ : ∃ r', d.toks ++ r = .ident "spec" :: r' := ⟨_, rfl⟩
    rw [e] at dp ⊢
    rw [parseDefs, dp]
    have fresh : acc.any (·.name == fname d.k) = false := by
      simpa using out d List.mem_cons_self
    simp only [bind, Except.bind, show d.parsed.name = fname d.k from rfl, fresh, free, Bool.false_eq_true, ite_false]
    rw [ih]; simp

/-! ## Types and parameters -/

/-- What may follow a type. -/
def closers : List Tok := [.sym ",", .sym ")", .sym "{"]

theorem range_parse {lo hi : Nat} {x : Tok} {l : List Tok} (f : Nat) : parseRange (f + 1) (.num lo :: .sym ".." :: .num hi :: x :: l) = .ok ((some (.num lo), some (.num hi), false), x :: l) := rfl

theorem plain_type {u : Bool} {r : Option (Nat × Nat)} {x : Tok} {l : List Tok} (hx : x ∈ closers) (hr : ∀ lo hi, r = some (lo, hi) → lo < hi ∧ hi ≤ 4294967296) (hu : u = true → r = none) (f : Nat) :
    parsePType (f + 2) (.ident (if u then "usize" else "u64") :: (rangeToks r ++ x :: l)) = .ok ({ ty := .prim (if u then "usize" else "u64"), range := r }, x :: l) := by
  simp only [closers, List.mem_cons, List.not_mem_nil, or_false] at hx
  cases r with
  | none => cases u <;> rcases hx with rfl | rfl | rfl <;> rfl
  | some lh =>
    obtain ⟨lo, hi⟩ := lh
    obtain ⟨h1, h2⟩ := hr lo hi rfl
    cases u with
    | true => cases hu rfl
    | false =>
      show parsePType (f + 2) (.ident "u64" :: .ident "in" :: .num lo :: .sym ".." :: .num hi :: x :: l) = _
      have c : (decide (lo < hi) && decide (hi ≤ 18446744073709551616)) = true := by simp; omega
      rw [parsePType]
      · simp only [range_parse, bind, Except.bind, pure, Except.pure, show Ode.FnRead.bitsOf "u64" = some 64 from rfl, Option.getD_some, constOf]
        rw [ite_eq_left (by simp; omega)]
        rcases hx with rfl | rfl | rfl <;> rfl
      · decide

theorem type_parse {y : TypeS} {x : Tok} {l : List Tok} (hx : x ∈ closers) (hr : ∀ lo hi, y.range = some (lo, hi) → lo < hi ∧ hi ≤ 4294967296) (hu : y.usize = true → y.range = none) (f : Nat) :
    parsePType (f + 3) (y.toks ++ x :: l) = .ok (asParam ⟨y, "result"⟩, x :: l) := by
  obtain ⟨u, v, r⟩ := y
  have plain := fun f => plain_type (x := x) (l := l) hx hr hu f
  cases v with
  | false =>
    rw [show TypeS.toks ⟨u, false, r⟩ ++ x :: l = .ident (if u then "usize" else "u64") :: (rangeToks r ++ x :: l) by simp [TypeS.toks, modeToks]]
    exact plain (f + 1)
  | true =>
    rw [show TypeS.toks ⟨u, true, r⟩ ++ x :: l = .ident "vartime" :: .ident (if u then "usize" else "u64") :: (rangeToks r ++ x :: l) by simp [TypeS.toks, modeToks]]
    rw [parsePType, plain f]
    simp only [closers, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl

/-- Parameter k and the ones after it, without the comma before k. -/
def coreToks (k : Nat) (y : TypeS) (ys : List TypeS) : List Tok := .ident (called k) :: .sym ":" :: (y.toks ++ paramsToks (k + 1) ys)

/-- The parameters ys, the first of which is number k. -/
def namedFrom : Nat → List TypeS → List ParamS
  | _, [] => []
  | k, y :: ys => ⟨y, called k⟩ :: namedFrom (k + 1) ys

def Ranged (y : TypeS) : Prop := (∀ lo hi, y.range = some (lo, hi) → lo < hi ∧ hi ≤ 4294967296) ∧ (y.usize = true → y.range = none)

theorem core_parse {l : List Tok} : ∀ (ys : List TypeS) (k : Nat) (y : TypeS) (f : Nat), k + ys.length < 4 → (∀ z ∈ y :: ys, Ranged z) →
    parsePParams (f + 4 + ys.length) (coreToks k y ys ++ .sym ")" :: l) = .ok ((namedFrom k (y :: ys)).map asParam, l) := by
  intro ys
  induction ys with
  | nil =>
    intro k y f hk h
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
    have ty := type_parse (y := y) (x := .sym ")") (l := l) (by simp [closers]) (h y List.mem_cons_self).1 (h y List.mem_cons_self).2 f
    rw [show coreToks k y [] ++ .sym ")" :: l = .ident (called k) :: .sym ":" :: (y.toks ++ .sym ")" :: l) by simp [coreToks, paramsToks]]
    rcases hk with rfl | rfl | rfl | rfl
    all_goals
      show (do let (t, rest) ← parsePType (f + 3) (y.toks ++ Tok.sym ")" :: l); _) = _
      rw [ty]; rfl
  | cons z zs ih =>
    intro k y f hk h
    rw [List.length_cons] at hk ⊢
    have ih := ih (k + 1) z f (by omega) fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    have ty := type_parse (y := y) (x := .sym ",") (l := coreToks (k + 1) z zs ++ .sym ")" :: l) (by simp [closers]) (h y List.mem_cons_self).1 (h y List.mem_cons_self).2 (f + 1 + zs.length)
    rw [show coreToks k y (z :: zs) ++ .sym ")" :: l = .ident (called k) :: .sym ":" :: (y.toks ++ .sym "," :: (coreToks (k + 1) z zs ++ .sym ")" :: l)) by simp [coreToks, paramsToks]]
    rw [show f + 4 + (zs.length + 1) = f + 4 + zs.length + 1 by omega]
    rw [show f + 1 + zs.length + 3 = f + 4 + zs.length by omega] at ty
    generalize coreToks (k + 1) z zs ++ .sym ")" :: l = r at *
    generalize f + 4 + zs.length = g at *
    have go : parsePParams (g + 1) (.ident (called k) :: .sym ":" :: (y.toks ++ .sym "," :: r)) = (do let (t, rest) ← parsePType g (y.toks ++ Tok.sym "," :: r); match rest with
        | .sym "," :: rest => do let (more, rest) ← parsePParams g rest; return ({ t with name := called k, mode := "" } :: more, rest)
        | .sym ")" :: rest => return ([{ t with name := called k, mode := "" }], rest)
        | _ => throw "contract: expected `,` or `)` after a parameter") := by
      rcases hk with rfl | rfl | rfl | rfl <;> rfl
    rw [go, ty]
    show (do let (more, rest) ← parsePParams g r; return ({ asParam ⟨y, "result"⟩ with name := called k, mode := "" } :: more, rest)) = _
    rw [ih]; rfl

/-- All the parameters. -/
theorem params_parse {ys : List TypeS} {l : List Tok} (four : ys.length ≤ 4) (h : ∀ z ∈ ys, Ranged z) (f : Nat) : parsePParams (f + 8) (paramsToks 0 ys ++ .sym ")" :: l) = .ok ((namedFrom 0 ys).map asParam, l) := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    rw [List.length_cons] at four
    have := core_parse (l := l) ys 0 y (f + 4 - ys.length) (by omega) h
    rw [show f + 4 - ys.length + 4 + ys.length = f + 8 by omega] at this
    rwa [show paramsToks 0 (y :: ys) = coreToks 0 y ys by simp [paramsToks, coreToks]]

/-! ## The whole -/

def EnsuresS.expr : EnsuresS → OExpr
  | .param k => .ident (called k)
  | .sum s => s.expr

/-- What a contract of our syntax is, once `odeverify` has parsed it. -/
def ContractS.parsed (x : ContractS) : OContract :=
  { params := (namedFrom 0 x.params).map asParam, ret := some (asParam ⟨x.ret, "result"⟩), ensures := [.bin "==" (.ident "result") x.ensures.expr], stack := some (.num x.stack) }

/-- What the syntax promises of its numbers. -/
structure ContractS.Fine (x : ContractS) : Prop where
  ten : x.defs.length ≤ 10
  defs : ∀ d ∈ x.defs, d.k < 10 ∧ (∀ k ∈ d.sum.uses, k < 10) ∧ d.sum.more.length ≤ 16
  distinct : (x.defs.map (·.k)).Nodup
  four : x.params.length ≤ 4
  params : ∀ y ∈ x.params, Ranged y
  ret : Ranged x.ret
  ensures : match x.ensures with
    | .param k => k < 4
    | .sum s => (∀ k ∈ s.uses, k < 10) ∧ s.more.length ≤ 16

theorem ensures_parse {e : EnsuresS} {l : List Tok} (h : match e with | .param k => k < 4 | .sum s => (∀ k ∈ s.uses, k < 10) ∧ s.more.length ≤ 16) (f : Nat) :
    parseExprs (f + 34) (.ident "result" :: .sym "==" :: (e.toks ++ .ident "stack" :: l)) = .ok ([.bin "==" (.ident "result") e.expr], .ident "stack" :: l) := by
  have right : Ode.ExecRead.parseExpr (f + 31) 4 (e.toks ++ .ident "stack" :: l) = .ok (e.expr, .ident "stack" :: l) := by
    cases e with
    | param k =>
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by dsimp only at h; omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    | sum s => dsimp only at h; exact sum_parse (x := .ident "stack") (by simp [ends]) 4 (by decide) h.1 h.2 (f + 1)
  -- `result ==`, and then what is on its right
  have whole : Ode.ExecRead.parseExpr (f + 33) 0 (.ident "result" :: .sym "==" :: (e.toks ++ .ident "stack" :: l)) = .ok (.bin "==" (.ident "result") e.expr, .ident "stack" :: l) := by
    show (do let (rhs, rest') ← Ode.ExecRead.parseExpr (f + 31) 4 (e.toks ++ Tok.ident "stack" :: l); Ode.ExecRead.parseBinRest (f + 31) 0 (.bin "==" (.ident "result") rhs) rest') = _
    rw [right]; rfl
  rw [parseExprs, whole]; rfl

def stackToks (N : Nat) : List Tok := [.sym "(", .num N, .sym ")", .sym "}"]
def bodyToks (e : EnsuresS) (N : Nat) : List Tok := .ident "ensures" :: .ident "result" :: .sym "==" :: (e.toks ++ .ident "stack" :: stackToks N)
def resultToks (ret : TypeS) (e : EnsuresS) (N : Nat) : List Tok := .sym "->" :: (ret.toks ++ .sym "{" :: bodyToks e N)

theorem body_parse {c : OContract} {e : EnsuresS} {N : Nat} (h : match e with | .param k => k < 4 | .sum s => (∀ k ∈ s.uses, k < 10) ∧ s.more.length ≤ 16) (hc : c.stack = none) (f : Nat) :
    parseClauses (f + 40) c (bodyToks e N) = .ok ({ c with ensures := c.ensures ++ [.bin "==" (.ident "result") e.expr], stack := some (.num N) }, []) := by
  have a := ensures_parse (l := stackToks N) h (f + 5)
  unfold bodyToks
  rw [parseClauses, a]
  show parseClauses (f + 39) { c with ensures := c.ensures ++ [.bin "==" (.ident "result") e.expr] } (.ident "stack" :: stackToks N) = _
  unfold stackToks
  rw [parseClauses]
  obtain ⟨params, ret, requires, ensures, reveal, needs, decreases, stack⟩ := c
  cases hc; rfl

/-- **`odeverify` parses the tokens of a contract as that contract.** -/
theorem contract_parse {x : ContractS} (h : x.Fine) : parseContract x.toks = .ok (x.defs.map DefS.parsed, x.parsed) := by
  obtain ⟨defs, ps, ret, e, N⟩ := x
  obtain ⟨ten, h1, nd, four, h2, h3, h4⟩ := h
  dsimp only at ten h1 nd four h2 h3 h4
  have toks : ContractS.toks ⟨defs, ps, ret, e, N⟩ = defs.flatMap DefS.toks ++ .ident "contract" :: .sym "(" :: (paramsToks 0 ps ++ .sym ")" :: resultToks ret e N) := by simp [ContractS.toks, resultToks, bodyToks, stackToks]
  rw [toks]
  unfold parseContract
  dsimp only
  -- the fuel is enough for each part
  generalize (defs.flatMap DefS.toks ++ .ident "contract" :: .sym "(" :: (paramsToks 0 ps ++ .sym ")" :: resultToks ret e N)).length * 8 = g
  have a1 := defs_parse (l := .sym "(" :: (paramsToks 0 ps ++ .sym ")" :: resultToks ret e N)) defs [] (g + 31 - defs.length) h1 nd (by simp)
  rw [show g + 31 - defs.length + 33 + defs.length = g + 64 by omega] at a1
  have a2 := params_parse (l := resultToks ret e N) four h2 (g + 56)
  have a3 := type_parse (x := .sym "{") (l := bodyToks e N) (by simp [closers]) h3.1 h3.2 (g + 61)
  have a4 := body_parse (N := N) (c := { params := (namedFrom 0 ps).map asParam, ret := some (asParam ⟨ret, "result"⟩) }) h4 rfl (g + 24)
  rw [a1]
  show (do let (params, rest) ← parsePParams (g + 64) (paramsToks 0 ps ++ Tok.sym ")" :: resultToks ret e N); _) = _
  rw [a2]
  unfold resultToks
  show (do let (t, rest) ← parsePType (g + 64) (ret.toks ++ Tok.sym "{" :: bodyToks e N); _) = _
  rw [a3]
  show (do let (c, rest) ← parseClauses (g + 64) { params := (namedFrom 0 ps).map asParam, ret := some (asParam ⟨ret, "result"⟩) } (bodyToks e N); _) = _
  rw [a4]
  rfl
end OdeVerify
