import SpecTerm
import SoundFn
import Lean
/-!
# The definitions of a contract, in Lean

`definitions_of TEXT NAMES` makes a definition of Lean from each definition in the text of a contract, as `odeverify` reads it. And it proves that this is what the text says: whatever value `evalSpec` finds for the one is the value of the other. The term of
Lean and the proof are made together, along the expression in the text, by the lemma of `SpecTerm.lean` for each part of it. Nothing relies on the code here: the kernel of Lean verifies the proofs that it makes.
-/

namespace InLean

open Lean Meta Elab
deriving instance Hashable, ToExpr for Ode.SExpr
deriving instance ToExpr for Ode.Kind
deriving instance ToExpr for Ode.Ensure
deriving instance ToExpr for Ode.EnsureW
deriving instance ToExpr for Ode.StackBits
deriving instance ToExpr for Ode.ResultRange
deriving instance ToExpr for Ode.Contract
deriving instance ToExpr for Ode.ExecSpec

/-- What there is one of, or lists of, `lists` deep: numbers, words of 32 bits, counters of 64. In Lean each of these is a `Nat`. -/
inductive One where | num | word | counter deriving BEq, Hashable, Inhabited
structure Kind where
  one : One
  lists : Nat := 0
  deriving BEq, Hashable, Inhabited

def natT : Expr := mkConst ``Nat
def listT (t : Expr) : Expr := mkApp (mkConst ``List [.zero]) t
def Kind.type (k : Kind) : Expr := k.lists.repeat listT natT
/-- How a thing of Lean is a value. -/
def Kind.val : Kind → Expr
  | ⟨.num, 0⟩ => mkConst ``InLean.nat | ⟨.word, 0⟩ => mkConst ``Ode.Val.word | ⟨.counter, 0⟩ => mkConst ``Ode.Val.counter
  | ⟨one, n + 1⟩ => mkApp2 (mkConst ``InLean.vals) (Kind.type ⟨one, n⟩) (Kind.val ⟨one, n⟩)
/-- The kind of which this is `Kind.val`. -/
partial def kind? (c : Expr) : Option Kind :=
  if c.isConstOf ``InLean.nat then some ⟨.num, 0⟩ else if c.isConstOf ``Ode.Val.word then some ⟨.word, 0⟩ else if c.isConstOf ``Ode.Val.counter then some ⟨.counter, 0⟩
  else if c.isConstOf ``Ode.Val.bytes then some ⟨.num, 1⟩
  else if c.isAppOfArity ``InLean.vals 2 then (kind? c.appArg!).map fun k => { k with lists := k.lists + 1 } else none
def value (k : Kind) (term : Expr) : Expr := mkApp k.val term

/-- What an expression means: a thing of a kind, or a test (the proposition, and how it is decided); and the proof. -/
inductive Got where
  | thing (kind : Kind) (term proof : Expr)
  | test (prop inst proof : Expr)

def Got.proof : Got → Expr | .thing _ _ p => p | .test _ _ p => p
def Got.thing! : Got → MetaM (Kind × Expr) | .thing k t _ => return (k, t) | .test .. => throwError "a test in the place of a value"

/-- A proof of `Is defs n env e w` says what e means. -/
def got (proof : Expr) : MetaM Got := do
  let type ← instantiateMVars (← inferType proof)
  let w := type.appArg!.headBeta
  if w.isAppOfArity ``Ode.Val.bool 1 && w.appArg!.isAppOfArity ``Decidable.decide 2 then return .test (w.appArg!.getArg! 0) (w.appArg!.getArg! 1) proof
  if w.isApp then if let some k := kind? w.appFn! then return .thing k w.appArg! (← mkExpectedTypeHint proof (mkApp type.appFn! (value k w.appArg!)))
  throwError "what is {w}?"

/-- A definition: its name in the text, and for a use of it with `n` steps, in `env`, with the arguments `args`: from what these are, what it gives. -/
structure Known where
  name : String
  said : (n env args : Expr) → (are : Expr) → (terms : Array Expr) → MetaM Expr

structure Cx where
  defs : Expr
  n : Expr
  known : List Known

def rflOf (type value : Expr) : MetaM Expr := do let u ← getLevel type; return mkApp2 (mkConst ``rfl [u]) type value
/-- `a = b`, which the kernel sees. -/
def seen (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← rflOf (← inferType b) b) (← mkEq a b)
def valT : Expr := mkConst ``Ode.Val
def pairT : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) valT
def add (s : String) (v env : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) pairT (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``String) valT (mkStrLit s) v) env
def envOf (l : List (String × Expr)) : Expr := l.foldr (fun (s, v) e => add s v e) (mkApp (mkConst ``List.nil [.zero]) pairT)

/-- What an operator gives of two words, but for the turns and shifts. -/
def wordOp (op : String) (x y : Expr) : MetaM Expr := do
  let cut (e : Expr) : MetaM Expr := mkAppM ``HMod.hMod #[e, mkNatLit 4294967296]
  match op with
  | "+" => cut (← mkAppM ``HAdd.hAdd #[x, y])
  | "-" => cut (← mkAppM ``HAdd.hAdd #[x, ← mkAppM ``HMul.hMul #[mkNatLit 4294967295, y]])
  | "*" => cut (← mkAppM ``HMul.hMul #[x, y])
  | "^" => mkAppM ``HXor.hXor #[x, y]
  | "&" => mkAppM ``HAnd.hAnd #[x, y]
  | "|" => mkAppM ``HOr.hOr #[x, y]
  | _ => throwError "no operator {op} of words"

/-- `p ∧ q`, or with `∨`, with no parentheses to the left; and that it says the same. -/
partial def right (op more : Name) (p q : Expr) : MetaM Expr := do
  if p.isAppOfArity op 2 then mkAppOptM more #[p.getArg! 0, none, none, none, ← right op more (p.getArg! 1) q] else mkAppM ``Iff.refl #[mkApp2 (mkConst op) p q]

/-- Two tests. -/
def tests (c d : Got) (lemma_ op more : Name) : MetaM Got := do
  let .test p _ hp := c | throwError "a value in the place of a test"
  let .test q _ hq := d | throwError "a value in the place of a test"
  let both ← mkAppM lemma_ #[hp, hq]
  if p.isAppOfArity op 2 then got (← mkAppM ``same_ #[both, ← right op more p q]) else got both

def ops : List (String × Name) := [("+", ``add_), ("-", ``sub_), ("*", ``mul_), ("/", ``div_), ("%", ``mod_), ("^", ``xor_), ("|", ``or_), ("&", ``and_),
  ("==", ``eq_), ("!=", ``ne_), ("<", ``lt_), ("<=", ``le_), (">", ``gt_), (">=", ``ge_)]

/-- A use of a definition, whose body is what it is for fewer steps: `body`. -/
def use (defs n env args are : Expr) (name : String) (found gives : Expr) (body : (m less : Expr) → Expr) : MetaM Expr := do
  let native ← seen (mkApp (mkConst ``Ode.native) (mkStrLit name)) (mkConst ``false)
  let body ← withLocalDeclD `m (natT) fun m => do withLocalDeclD `less (← mkLt m n) fun less => do mkLambdaFVars #[m, less] (body m less)
  mkAppOptM ``call_ #[defs, n, env, args, gives, mkStrLit name, none, none, native, found, are, body]

mutual
partial def go (cx : Cx) (names : List (String × Kind × Expr)) (env : Expr) (e : Ode.SExpr) : MetaM Got := do
  let sub := go cx names env
  match e with
  | .num i =>
    let k := mkNatLit i.toNat
    got (← mkAppOptM ``num_ #[cx.defs, cx.n, env, k, toExpr i, ← seen (toExpr i) (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, k])])
  | .name s =>
    let some (kind, v) := names.lookup s | throwError "no name {s}"
    got (← mkAppOptM ``name_ #[cx.defs, cx.n, env, value kind v, mkStrLit s, ← seen (← mkAppM ``List.lookup #[mkStrLit s, env]) (mkApp2 (mkConst ``Option.some [.zero]) valT (value kind v))])
  | .bin op a b =>
    let a ← sub a; let b ← sub b
    let (k, x) ← a.thing!; let (k', y) ← b.thing!
    if k.lists + k'.lists != 0 then throwError "an operator {op} of lists"
    let low (e : Expr) : MetaM Expr := mkAppM ``HMod.hMod #[e, mkNatLit 4294967296]
    let words (x y : Expr) : MetaM (Expr × Expr) := do                       -- what they give, and that it is so
      let z ← wordOp op x y
      return (z, ← seen (← mkAppM ``Ode.wordop #[mkStrLit op, x, y]) (← mkAppM ``Option.some #[mkApp (mkConst ``Ode.Val.word) z]))
    let not (s : String) : MetaM Expr := do seen (← mkAppM ``BEq.beq #[mkStrLit op, mkStrLit s]) (mkConst ``false)
    match k.one, k'.one with
    | .num, .num =>
      let some lemma_ := ops.lookup op | throwError "no operator {op} of numbers"
      got (← mkAppM lemma_ #[a.proof, b.proof])
    | .word, .word => got (← mkAppM ``word_op #[a.proof, b.proof, (← words x y).2])
    | .word, .num =>
      if op == ">>>" then got (← mkAppM ``turn_ #[a.proof, b.proof])
      else if op == ">>" then got (← mkAppM ``shift_ #[a.proof, b.proof])
      else got (← mkAppM ``word_num #[a.proof, b.proof, ← not ">>>", ← not ">>", (← words x (← low y)).2])
    | .num, .word => got (← mkAppM ``num_word #[a.proof, b.proof, (← words (← low x) y).2])
    | .counter, .num => if op == "+" then got (← mkAppM ``count_ #[a.proof, b.proof]) else throwError "an operator {op} of a counter"
    | _, _ => throwError "an operator {op} of these"
  | .ifx c d (.bin "==" (.num 0) (.num 1)) => tests (← sub c) (← sub d) ``both_ ``And ``and_right
  | .ifx c (.bin "==" (.num 0) (.num 0)) d => tests (← sub c) (← sub d) ``either_ ``Or ``or_right
  | .ifx c a b =>
    let a ← sub a
    got (← mkAppM ``if_kind #[(← a.thing!).1.val, (← sub c).proof, a.proof, (← sub b).proof])
  | .index a i =>
    let a ← sub a
    let (k, _) ← a.thing!
    let else_ ← if k.lists == 1 then pure (mkNatLit 0) else mkListLit { k with lists := k.lists - 2 }.type []      -- (it is never used: where nothing is there is no value)
    got (← mkAppOptM ``index_ #[cx.defs, cx.n, env, none, none, none, { k with lists := k.lists - 1 }.type, none, { k with lists := k.lists - 1 }.val, else_, a.proof, (← sub i).proof])
  | .slice a i j => got (← mkAppM ``slice_ #[(← sub a).proof, (← sub i).proof, (← sub j).proof])
  | .letx s x rest =>
    let x ← sub x
    let (kind, t) ← x.thing!
    withLetDecl (Name.mkSimple s) kind.type t fun v => do
      let r ← go cx ((s, kind, v) :: names) (add s (value kind v) env) rest
      let (k, t) ← r.thing!
      return .thing k (← mkLetFVars #[v] t) (← mkLetFVars #[v] (← mkAppM ``let_ #[x.proof, r.proof]))
  | .each e s a b =>
    let (k, f, h) ← withLocalDeclD (Name.mkSimple s) natT fun i => do
      let r ← go cx ((s, ⟨.num, 0⟩, i) :: names) (add s (value ⟨.num, 0⟩ i) env) e
      let (k, t) ← r.thing!
      return (k, ← mkLambdaFVars #[i] t, ← mkLambdaFVars #[i] r.proof)
    if let .num 0 := a then return ← got (← mkAppOptM ``each_0 #[cx.defs, cx.n, env, none, none, toExpr e, none, k.type, k.val, mkStrLit s, f, h, (← sub a).proof, (← sub b).proof])
    got (← mkAppOptM ``each_ #[cx.defs, cx.n, env, none, none, toExpr e, none, none, k.type, k.val, mkStrLit s, f, h, (← sub a).proof, (← sub b).proof])
  | .withx a items =>
    let a ← sub a
    let (ws, are) ← goes cx names env items
    let (all, l) ← a.thing!
    let k := { all with lists := all.lists - 1 }                            -- of what is in the list
    let rec pairs (l : Expr) : List Expr → MetaM (Expr × Expr)              -- the pairs, and the list with them
      | i :: x :: more => do let (ps, l) ← pairs (← mkAppM ``List.set #[l, i, x]) more; return (← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[i, x], ps], l)
      | _ => return (← mkListLit (← mkAppM ``Prod #[natT, k.type]) [], l)
    let (ps, l) ← pairs l (← ws.mapM fun w => return (← w.thing!).2)
    let proof ← mkAppOptM ``with_ #[cx.defs, cx.n, env, none, none, k.type, none, k.val, ps, a.proof, are]
    got (← mkExpectedTypeHint proof (mkApp (← inferType proof).appFn! (value all l)))
  | .list items =>
    let (ws, are) ← goes cx names env items
    let ws ← ws.mapM Got.thing!
    let k : Kind := match ws with | (k, _) :: _ => k | [] => ⟨.num, 0⟩
    got (← mkAppOptM ``list_ #[cx.defs, cx.n, env, none, k.type, ← mkListLit k.type (ws.map (·.2)), k.val, are])
  | .call "le_bytes" (.cons w (.cons a .nil)) => got (← mkAppM ``le_bytes_ #[(← sub w).proof, (← sub a).proof])
  | .call "len" (.cons a .nil) => got (← mkAppM ``len_ #[(← sub a).proof])
  | .call "word" (.cons a .nil) => let a ← sub a; got (← mkAppM (if (← a.thing!).1.one == .word then ``word_word else ``word_) #[a.proof])
  | .call "counter" (.cons a .nil) => let a ← sub a; got (← mkAppM (if (← a.thing!).1.one == .counter then ``counter_counter else ``counter_) #[a.proof])
  | .call "lo" (.cons a .nil) => got (← mkAppM ``lo_ #[(← sub a).proof])
  | .call "hi" (.cons a .nil) => got (← mkAppM ``hi_ #[(← sub a).proof])
  | .call "words" (.cons a .nil) => got (← mkAppM ``words_ #[(← sub a).proof])
  | .call "bytes_of" (.cons a .nil) => got (← mkAppM ``bytes_of_ #[(← sub a).proof])
  | .call "number.of" (.cons a .nil) => let a ← sub a; got (← mkAppM (if (← a.thing!).1.one == .word then ``number_word else ``number_counter) #[a.proof])
  | .call f items =>
    let some g := cx.known.find? (·.name == f) | throwError "no definition {f}"
    let (ws, are) ← goes cx names env items
    got (← g.said cx.n env (toExpr items) are (← ws.toArray.mapM fun w => return (← w.thing!).2))
  | _ => throwError "what is {repr e}?"

partial def goes (cx : Cx) (names : List (String × Kind × Expr)) (env : Expr) : Ode.SExpr → MetaM (List Got × Expr)
  | .cons a rest => do
    let g ← go cx names env a
    let (gs, p) ← goes cx names env rest
    return (g :: gs, ← mkAppM ``cons_ #[g.proof, p])
  | .nil => return ([], ← mkAppOptM ``nil_ #[cx.defs, cx.n, env])
  | _ => throwError "no arguments"
end

/-! ## The command -/

/-- Under variables for these parameters. -/
def along {α : Type} (ps : List (String × Kind)) (k : List (String × Kind × Expr) → Array Expr → MetaM α) (names : List (String × Kind × Expr) := []) (args : Array Expr := #[]) : MetaM α :=
  match ps with
  | (s, b) :: more => withLocalDeclD (Name.mkSimple s) b.type fun x => along more k (names ++ [(s, b, x)]) (args.push x)
  | [] => k names args

open Ode.ExecRead (OExpr Tok) in
/-- What the text says falls when a definition uses itself. (`odeverify` passes over it.) -/
def measures : List Tok → String → Except String (List (String × OExpr))
  | .ident "fn" :: .ident name :: more, _ => measures more name
  | .ident "decreases" :: more, name => do return (name, (← Ode.ExecRead.parseExpr more.length 0 more).1) :: (← measures more name)
  | _ :: more, name => measures more name
  | [], _ => return []

partial def measure : Ode.ExecRead.OExpr → MetaM Term
  | .num n | .const n _ => return quote n
  | .ident s => return mkIdent (Name.mkSimple s)
  | .field a "len" => do `(List.length $(← measure a))
  | .bin "+" a b => do `($(← measure a) + $(← measure b))
  | .bin "-" a b => do `($(← measure a) - $(← measure b))
  | .bin "*" a b => do `($(← measure a) * $(← measure b))
  | e => throwError "what falls is {repr e}"

/-- An expression and all in it. -/
partial def nodes (e : Ode.SExpr) : List Ode.SExpr := e :: match e with
  | .num _ | .name _ | .nil => []
  | .call _ a | .list a => nodes a
  | .bin _ a b | .index a b | .cons a b | .letx _ a b | .withx a b => nodes a ++ nodes b
  | .ifx a b c | .each a _ b c | .slice a b c => nodes a ++ nodes b ++ nodes c

/-- The definitions that are used to work out what `f` gives itself. -/
partial def behind (f : String) (body : Ode.SExpr) : List String :=
  let all := nodes body
  let named := all.filterMap fun | .letx x e _ => some (x, e) | _ => none
  let rec uses (e : Ode.SExpr) : List String := (nodes e).flatMap fun | .call g _ => if g == f then [] else [g] | .name x => ((named.lookup x).map uses).getD [] | _ => []
  (all.flatMap fun | .call g a => if g == f then uses a else [] | _ => []).eraseDups

/-- The form in which `odeverify` holds a value, as a kind of thing in Lean. -/
def kindOf : Ode.ExecRead.Form → Kind
  | .number | .any => ⟨.num, 0⟩
  | .word => ⟨.word, 0⟩
  | .counter => ⟨.counter, 0⟩
  | .numbers | .bytes => ⟨.num, 1⟩
  | .words => ⟨.word, 1⟩
  | .counters => ⟨.counter, 1⟩
  | .lists f => let k := kindOf f; { k with lists := k.lists + 1 }

/-- The definitions in a text; of each, what it takes and what it gives, and what falls. -/
def read (text : String) : Except String (List (Ode.Def × List Kind × Kind × Option Ode.ExecRead.OExpr)) := do
  let toks ← Ode.ExecRead.tokenize text
  let falls ← measures toks ""
  let (fns, defs) ← if toks.contains (.ident "executable") then do pure ((← Ode.ExecRead.parseFile toks).1, (← Ode.ExecRead.parseExecOclText false text).1)
    else do pure ((← Ode.FnRead.parseContract toks).1, (← Ode.FnRead.readFunction false text.toUTF8).1)
  let onWords := Ode.ExecRead.computeWordModeFns fns
  let counters := Ode.ExecRead.countersOf fns
  return (fns.zip defs).map fun (f, d) =>
    let on := onWords.contains f.name; let gives := f.retTy.value
    (d, (Ode.ExecRead.takes onWords counters f).map (kindOf ·.2), kindOf (if gives.isArr then if on then .words else gives.given else if on then .word else .number), falls.lookup d.name)

/-- What else a contract asks, for each processor: a function that says for which one it is. -/
def order (text : String) : MetaM Expr := do
  let on (arm : Bool) : MetaM (Name × Expr) := ofExcept do
    let toks ← Ode.ExecRead.tokenize text
    if toks.contains (.ident "executable") then return (``Ode.ExecSpec, toExpr (← Ode.ExecRead.parseExecOclText arm text).2)
    return (``Ode.Contract, toExpr (← Ode.FnRead.readFunction arm text.toUTF8).2)
  let (type, c) ← on false
  let at_ := (getStructureFields (← getEnv) type).idxOf `arm64
  let of (arm : Expr) := mkAppN c.getAppFn (c.getAppArgs.set! at_ arm)
  unless of (toExpr true) == (← on true).2 do throwError "this contract says something else for each processor"
  return .lam `arm (mkConst ``Bool) (of (.bvar 0)) .default

def theorem_ (name : Name) (type value : Expr) : MetaM Unit := do addDecl (.thmDecl { name, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value })
def def_ (name : Name) (type value : Expr) : MetaM Declaration := do
  let value ← instantiateMVars value
  return .defnDecl { name, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
def some_ (t v : Expr) : MetaM Expr := mkAppOptM ``Option.some #[t, v]
/-- `l[k]? = some v`, which the kernel sees. -/
def nth (l : Expr) (k : Nat) (t v : Expr) : MetaM Expr := do
  seen (← mkAppM ``GetElem?.getElem? #[l, mkNatLit k]) (← some_ t v)

/-- The definitions that are there: a number for what each says, and its name in Lean. It is a hint where to look: what is found is compared. -/
initialize there : SimplePersistentEnvExtension (UInt64 × Name) (Std.HashMap UInt64 Name) ←
  let put := fun (m : Std.HashMap UInt64 Name) (k, n) => m.insertIfNew k n
  registerSimplePersistentEnvExtension { addEntryFn := put, addImportedFn := fun files => files.foldl (fun m found => found.foldl put m) {} }

/-- `definitions_of TEXT NAMES`: the text of a contract, and names for its definitions, as in `"f0 verdict f1 letter"`: the one that it has there, and the one that it gets here. The definition `verdict` of Lean is what `f0` says there. `f0.said` is that about
each use of it: from what the arguments are, what it gives. `text` has all definitions, as `odeverify` reads them, and `order arm` what else the contract asks, on AArch64 or on x86-64.

Where a definition of Lean with such a name is there already, none is made: it has to say the same. One without a name here is a definition that is there already from another contract, if one says the same; else it keeps the name that it has in the text.
So the contracts of a program and of its parts share theirs. -/
elab "definitions_of " text:term:max names:(str)? : command => Command.liftTermElabM do
  withTheReader Core.Context (fun c => { c with maxRecDepth := 100000 }) do                       -- (a list of all definitions is nested as deep as it is long)
  let .lit (.strVal text) ← Term.elabTerm text (some (mkConst ``String)) | throwError "no text"
  let ds ← ofExcept (read text)
  let given := (((names.map (·.getString)).getD "").splitOn " ").filter (· != "")
  let here := fun s => return (← getCurrNamespace) ++ String.toName s
  let defT := mkConst ``Ode.Def; let sexpT := mkConst ``Ode.SExpr
  let envT ← mkAppM ``List #[pairT]
  -- the text
  let mut terms : List Expr := []
  for (d, _) in ds do
    let body := (← here d.name) ++ `text
    addAndCompile (← def_ body sexpT (toExpr d.body))
    terms := terms ++ [mkApp3 (mkConst ``Ode.Def.mk) (toExpr d.name) (toExpr d.params) (mkConst body)]
  let all ← here "text"; let defs := mkConst all
  addAndCompile (← def_ all (← mkAppM ``List #[defT]) (← mkListLit defT terms))
  let order ← order text
  addAndCompile (← def_ (← here "order") (← inferType order) order)
  let apart ← withLocalDeclD `d defT fun d => do mkAppM ``List.Nodup #[← mkAppM ``List.map #[← mkLambdaFVars #[d] (← mkAppM ``letters #[← mkAppM ``Ode.Def.name #[d]]), defs]]
  let apart := mkApp3 (mkConst ``of_decide_eq_true) apart (← synthInstance (← mkAppM ``Decidable #[apart])) (← rflOf (mkConst ``Bool) (mkConst ``true))
  theorem_ (all ++ `distinct) (← mkAppM ``List.Nodup #[← mkAppM ``List.map #[mkConst ``Ode.Def.name, defs]]) (← mkAppM ``distinct_of #[apart])
  -- each definition, and that it is what the text says
  let mut known : List Known := []
  let mut leans : Std.HashMap String (UInt64 × Name) := {}
  for ((d, takes, gives, falls), (term, k)) in ds.zip terms.zipIdx do
    let says := hash (takes, gives, d.body.rename fun g => if g == d.name then "" else ((leans.get? g).map (toString ·.1)).getD g)
    let lean ← match (given.idxOf? d.name).bind (given[· + 1]?), (there.getState (← getEnv)).get? says with
      | some s, _ => let near ← here s; pure (if !(← getEnv).contains near && (← getEnv).contains s.toName then s.toName else near)
      | none, some n => pure n
      | none, none => here d.name
    leans := leans.insert d.name (says, lean)
    let f := mkConst lean
    let name ← here d.name; let found := mkConst (name ++ `found)
    try
      theorem_ (name ++ `found) (← mkEq (← mkAppM ``Ode.findDef #[defs, mkStrLit d.name]) (← some_ defT term)) (← mkAppM ``find_nth #[mkConst (all ++ `distinct), mkNatLit k, ← nth defs k defT term])
      let params := d.params.zip takes
      let type := params.foldr (fun (s, b) t => .forallE (Name.mkSimple s) b.type t .default) gives.type
      let envOf (names : List (String × Kind × Expr)) := envOf (names.map fun (s, b, x) => (s, value b x))
      -- the body, with n steps, is w
      let is (n : Expr) (names : List (String × Kind × Expr)) (w : Expr) := mkApp5 (mkConst ``Is) defs n (envOf names) (mkConst (name ++ `text)) (value gives w)
      -- for f, a constant or a variable, and n, and all arguments: the body is what f gives
      let isT (f n : Expr) : MetaM Expr := along params fun names args => do mkForallFVars args (is n names (mkAppN f args))
      let fewerT (f n : Expr) : MetaM Expr := withLocalDeclD `m natT fun m => do withLocalDeclD `less (← mkLt m n) fun less => do mkForallFVars #[m, less] (← isT f m)
      -- the term of Lean and the proof, where the definition that is being made is a variable that is right for fewer steps
      let (term, step) ← withLocalDeclD `self type fun self => do withLocalDeclD `n natT fun n => do withLocalDeclD `fewer (← fewerT self n) fun fewer => do along params fun names args => do
        let me : Known := { name := d.name, said := fun n env args are terms => use defs n env args are d.name found (value gives (mkAppN self terms)) fun m less => mkAppN (mkApp2 fewer m less) terms }
        let r ← go { defs, n, known := me :: known } names (envOf names) d.body
        return (← mkLambdaFVars #[self] (← instantiateMVars (← mkLambdaFVars args (← r.thing!).2)), ← mkLambdaFVars #[self] (← instantiateMVars (← mkLambdaFVars (#[n, fewer] ++ args) r.proof)))
      let step := step.beta #[f]
      let made := !(← getEnv).contains lean
      let recursive := term.bindingBody!.hasLooseBVars
      if made && !recursive then
        addAndCompile (← def_ lean type term.bindingBody!)
        enableRealizationsForConst lean
      if made && recursive then
          let some falls := falls | throwError "it uses itself, and the text does not say what falls"
          let used := ((behind d.name d.body).filterMap fun g => (leans.get? g).map (mkIdent ·.2)).toArray
          let hints : TerminationHints := { (default : TerminationHints) with
            terminationBy? := some { ref := .missing, structural := false, vars := (d.params.map fun s => ⟨mkIdent (Name.mkSimple s)⟩).toArray, body := ← measure falls }
            decreasingBy? := some { ref := .missing, tactic := ← `(Lean.Parser.Tactic.tacticSeq| all_goals first | decreasing_tactic | grind | grind [$[$used:ident],*]) }
            extraParams := d.params.length }
          addPreDefinitions ({}, {}) #[{ ref := ← getRef, kind := .def, levelParams := [], modifiers := default, declName := lean, binders := .missing, type, value := term.beta #[f], termination := hints }]
      -- it is its term by its definition, or, if it uses itself or was there before, by its equation
      let step ← if made && !recursive then pure step else do
          let some eqn ← getUnfoldEqnFor? lean (nonRec := true) | throwError "it has no equation"
          withLocalDeclD `n natT fun n => do withLocalDeclD `fewer (← fewerT f n) fun fewer => do along params fun names args => do
            let t := (term.beta #[f]).beta args
            let some (_, _, is_) := (← inferType (mkAppN (mkConst eqn) args)).eq? | throwError "it has no equation"
            unless ← isDefEq is_ t do throwError "it says{indentExpr is_}\nand not{indentExpr t}"
            let same ← mkAppM ``congrArg #[← withLocalDeclD `w gives.type fun w => do mkLambdaFVars #[w] (is n names w), ← mkExpectedTypeHint (mkAppN (mkConst eqn) args) (← mkEq (mkAppN f args) t)]
            mkLambdaFVars (#[n, fewer] ++ args) (← mkAppOptM ``Eq.mpr #[is n names (mkAppN f args), none, same, ← mkExpectedTypeHint (step.beta (#[n, fewer] ++ args)) (is n names t)])
      let motive ← withLocalDeclD `n natT fun n => do mkLambdaFVars #[n] (← isT f n)
      theorem_ (name ++ `is) (← withLocalDeclD `n natT fun n => do mkForallFVars #[n] (← isT f n)) (← withLocalDeclD `n natT fun n => do mkLambdaFVars #[n] (← mkAppOptM ``Nat.strongRecOn #[motive, n, step]))
      -- a use of it
      let (saidT, said) ← withLocalDecl `n .implicit natT fun n => do withLocalDecl `env .implicit envT fun env => do withLocalDecl `args .implicit sexpT fun args => do along params fun names terms => do
        withLocalDeclD `are (mkApp5 (mkConst ``Are) defs n env args (← mkListLit valT (names.map fun (_, b, x) => value b x))) fun are => do
          let r ← use defs n env args are d.name found (value gives (mkAppN f terms)) fun m _ => mkAppN (mkApp (mkConst (name ++ `is)) m) terms
          let xs := #[n, env, args] ++ terms ++ #[are]
          return (← mkForallFVars xs (mkApp5 (mkConst ``Is) defs n env (mkApp2 (mkConst ``Ode.SExpr.call) (mkStrLit d.name) args) (value gives (mkAppN f terms))), ← mkLambdaFVars xs r)
      theorem_ (name ++ `said) saidT said
      modifyEnv (there.addEntry · (says, lean))
      known := { name := d.name, said := fun n env args are terms => return mkAppN (mkConst (name ++ `said)) (#[n, env, args] ++ terms ++ #[are]) } :: known
    catch e => throwError "{d.name}, here {lean}: {e.toMessageData}"

end InLean
