import Text
import SoundFn
import Lean
/-!
# The definitions of Lean are what the contract's text says

`Definitions.lean` was written by a program in Python. `definitions_of_text` reads the text of the contract as `odeverify` does, and proves of every definition in it that the one of Lean with its name says the same. The proof goes along the text, with the
lemma of `Text.lean` for each expression. Nothing relies on the code here: the kernel of Lean verifies the proofs that it makes.
-/

namespace OdeVerify.Text

open Lean Meta Elab
deriving instance ToExpr for Ode.SExpr

/-- What an expression means: a number, a list of bytes or a test; and the proof. -/
inductive Got where
  | nat (term proof : Expr)
  | list (term proof : Expr)
  | test (prop inst proof : Expr)

def Got.proof : Got → Expr | .nat _ p | .list _ p | .test _ _ p => p
def Got.term? : Got → Option Expr | .nat t _ => some t | .list t _ => some t | .test .. => none
def Got.val : Got → Expr | .nat t _ => mkApp (mkConst ``Text.nat) t | .list t _ => mkApp (mkConst ``Ode.Val.bytes) t | .test p i _ => mkApp (mkConst ``Ode.Val.bool) (mkApp2 (mkConst ``Decidable.decide) p i)

/-- A proof of `Is defs n env e w` says what e means. -/
def got (proof : Expr) : MetaM Got := do
  let w := (← instantiateMVars (← inferType proof)).appArg!
  if w.isAppOfArity ``Text.nat 1 then return .nat w.appArg! proof
  if w.isAppOfArity ``Ode.Val.bytes 1 then return .list w.appArg! proof
  if w.isAppOfArity ``Ode.Val.bool 1 && w.appArg!.isAppOfArity ``Decidable.decide 2 then return .test (w.appArg!.getArg! 0) (w.appArg!.getArg! 1) proof
  throwError "what is {w}?"

/-- A definition: the name that the text has for it, the constant of Lean, its parameters (is it a number?), and is its value a number? -/
structure Known where
  name : String
  lean : Name
  params : List (String × Bool)
  gives : Bool

structure Cx where
  defs : Expr
  n : Expr
  below : Expr
  known : List Known

def rflOf (type value : Expr) : MetaM Expr := do let u ← getLevel type; return mkApp2 (mkConst ``rfl [u]) type value
def value (number : Bool) (v : Expr) : Expr := mkApp (mkConst (if number then ``Text.nat else ``Ode.Val.bytes)) v
def typeOf (number : Bool) : Expr := if number then mkConst ``Nat else mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
def valT : Expr := mkConst ``Ode.Val
def pairT : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) valT
def pair (s : String) (v : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``String) valT (mkStrLit s) v
def add (s : String) (v env : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) pairT (pair s v) env
def envOf (l : List (String × Expr)) : Expr := l.foldr (fun (s, v) e => add s v e) (mkApp (mkConst ``List.nil [.zero]) pairT)

def ops : List (String × Name) := [("+", ``add_), ("-", ``sub_), ("*", ``mul_), ("/", ``div_), ("%", ``mod_), ("^", ``xor_), ("|", ``or_), ("&", ``and_),
  ("==", ``eq_), ("!=", ``ne_), ("<", ``lt_), ("<=", ``le_), (">", ``gt_), (">=", ``ge_)]

mutual
partial def go (cx : Cx) (names : List (String × Bool × Expr)) (env : Expr) (e : Ode.SExpr) : MetaM Got := do
  let sub := go cx names env
  match e with
  | .num i =>
    let k := mkNatLit i.toNat
    let proof ← mkExpectedTypeHint (← rflOf (mkConst ``Int) (toExpr i)) (← mkEq (toExpr i) (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, k]))
    got (← mkAppOptM ``num_ #[cx.defs, cx.n, env, k, toExpr i, proof])
  | .name s =>
    let some (number, v) := names.lookup s | throwError "no name {s}"
    let w := value number v
    let some_ := mkApp2 (mkConst ``Option.some [.zero]) valT w
    let look ← mkAppM ``List.lookup #[mkStrLit s, env]
    got (← mkAppOptM ``name_ #[cx.defs, cx.n, env, w, mkStrLit s, ← mkExpectedTypeHint (← rflOf (mkApp (mkConst ``Option [.zero]) valT) some_) (← mkEq look some_)])
  | .bin op a b =>
    let some lemma_ := ops.lookup op | throwError "no operator {op}"
    got (← mkAppM lemma_ #[(← sub a).proof, (← sub b).proof])
  | .ifx c d (.bin "==" (.num 0) (.num 1)) => got (← mkAppM ``both_ #[(← sub c).proof, (← sub d).proof])
  | .ifx c (.bin "==" (.num 0) (.num 0)) d => got (← mkAppM ``either_ #[(← sub c).proof, (← sub d).proof])
  | .ifx c a b =>
    let a ← sub a
    got (← mkAppM (match a with | .nat .. => ``if_nat | _ => ``if_list) #[(← sub c).proof, a.proof, (← sub b).proof])
  | .index a i => got (← mkAppM ``index_ #[(← sub a).proof, (← sub i).proof])
  | .slice a i j => got (← mkAppM ``slice_ #[(← sub a).proof, (← sub i).proof, (← sub j).proof])
  | .letx s x rest =>
    let x ← sub x
    let (number, t) := match x with | .nat t _ => (true, t) | .list t _ => (false, t) | .test t .. => (false, t)
    withLetDecl (Name.mkSimple s) (typeOf number) t fun v => do
      let r ← go cx ((s, number, v) :: names) (add s (value number v) env) rest
      let proof ← mkLetFVars #[v] (← mkAppM ``let_ #[x.proof, r.proof])
      match r with
      | .nat t _ => return .nat (← mkLetFVars #[v] t) proof
      | .list t _ => return .list (← mkLetFVars #[v] t) proof
      | .test .. => throwError "a test in a name"
  | .each e s a b =>
    let (f, h) ← withLocalDeclD (Name.mkSimple s) (mkConst ``Nat) fun i => do
      let .nat t p ← go cx ((s, true, i) :: names) (add s (value true i) env) e | throwError "no number"
      return (← mkLambdaFVars #[i] t, ← mkLambdaFVars #[i] p)
    let a ← sub a; let b ← sub b
    got (← mkAppOptM ``each_ #[cx.defs, cx.n, env, none, none, toExpr e, none, none, mkStrLit s, f, h, a.proof, b.proof])
  | .withx a items =>
    let (ws, are) ← goes cx names env items
    let rec pairs : List Got → MetaM Expr
      | .nat i _ :: .nat x _ :: more => do mkAppM ``List.cons #[← mkAppM ``Prod.mk #[i, x], ← pairs more]
      | [] => do mkListLit (← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]) []
      | _ => throwError "no pairs"
    got (← mkAppOptM ``with_ #[none, none, none, none, none, none, ← pairs ws, (← sub a).proof, are])
  | .call "len" (.cons a .nil) => got (← mkAppM ``len_ #[(← sub a).proof])
  | .call f items =>
    let some g := cx.known.find? (·.name == f) | throwError "no definition {f}"
    let (ws, are) ← goes cx names env items
    let args := ws.map fun | .nat t _ | .list t _ | .test t _ _ => t
    let hb ← withLocalDeclD `m (mkConst ``Nat) fun m => do withLocalDeclD `hm (← mkLt m cx.n) fun hm => do
      mkLambdaFVars #[m, hm] (mkAppN (mkAppN cx.below #[mkConst (`OdeVerify.Text.says ++ Name.mkSimple f), mkConst (`OdeVerify.Text.mem ++ Name.mkSimple f), m, hm]) args.toArray)
    let w := value g.gives (mkAppN (mkConst g.lean) args.toArray)
    let native ← mkExpectedTypeHint (← rflOf (mkConst ``Bool) (mkConst ``false)) (← mkEq (mkApp (mkConst ``Ode.native) (mkStrLit f)) (mkConst ``false))
    got (← mkAppOptM ``call_ #[cx.defs, cx.n, env, none, w, mkStrLit f, none, none, native, mkConst (`OdeVerify.Text.found ++ Name.mkSimple f), are, hb])
  | _ => throwError "what is {repr e}?"

partial def goes (cx : Cx) (names : List (String × Bool × Expr)) (env : Expr) : Ode.SExpr → MetaM (List Got × Expr)
  | .cons a rest => do
    let g ← go cx names env a
    let (gs, p) ← goes cx names env rest
    return (g :: gs, ← mkAppM ``cons_ #[g.proof, p])
  | .nil => return ([], ← mkAppOptM ``nil_ #[cx.defs, cx.n, env])
  | _ => throwError "no arguments"
end

/-! ## The command -/

def theorem_ (name : Name) (type value : Expr) : MetaM Unit := do addDecl (.thmDecl { name, levelParams := [], type, value := ← instantiateMVars value })
def def_ (name : Name) (type value : Expr) : MetaM Declaration := return .defnDecl { name, levelParams := [], type, value := ← instantiateMVars value, hints := .abbrev, safety := .safe }
def some_ (t v : Expr) : MetaM Expr := mkAppOptM ``Option.some #[t, v]
/-- `l[k]? = some v`, which the kernel sees. -/
def nth (l : Expr) (k : Nat) (t v : Expr) : MetaM Expr := do
  let s ← some_ t v
  mkExpectedTypeHint (← rflOf (← inferType s) s) (← mkEq (← mkAppM ``GetElem?.getElem? #[l, mkNatLit k]) s)
def at_ (part f : String) : Name := (`OdeVerify.Text ++ Name.mkSimple part) ++ Name.mkSimple f

/-- For each definition `f` of the text: `text.f`, what it says there; `says.f n`, that the one of Lean is what it says, with at most n steps nested; and `body.f`, that this is so if all of them are so for less than n. For all together: `theDefs`, and
`every`, from which `all_of` gives them for every n. -/
elab "definitions_of_text" : command => Command.liftTermElabM do
  let some (.defnInfo { value := .lit (.strVal text), .. }) := (← getEnv).find? ``accordText | throwError "no text"
  let .ok (ds, _) := Ode.FnRead.readFunction false text.toUTF8 | throwError "this text is no contract"
  let defT := mkConst ``Ode.Def; let sexpT := mkConst ``Ode.SExpr
  -- the definitions
  let mut known : List Known := []
  let mut terms : List Expr := []
  for d in ds do
    let some lean := (theirNames.lookup d.name).map fun s => `OdeVerify ++ s.toName | throwError "what is {d.name} here?"
    addAndCompile (← def_ (at_ "text" d.name) sexpT (toExpr d.body))
    terms := terms ++ [mkApp3 (mkConst ``Ode.Def.mk) (toExpr d.name) (toExpr d.params) (mkConst (at_ "text" d.name))]
    let k ← forallTelescope (← inferType (mkConst lean)) fun xs r => do
      let number (t : Expr) : MetaM Bool := do if t.isConstOf ``Nat then return true else if t.isAppOfArity ``List 1 then return false else throwError "what type is {t}?"
      return { name := d.name, lean, params := d.params.zip (← xs.toList.mapM fun x => do number (← inferType x)), gives := ← number r : Known }
    known := known ++ [k]
  let defs := mkConst `OdeVerify.Text.theDefs
  addAndCompile (← def_ `OdeVerify.Text.theDefs (← mkAppM ``List #[defT]) (← mkListLit defT terms))
  let apart ← withLocalDeclD `d defT fun d => do mkAppM ``List.Nodup #[← mkAppM ``List.map #[← mkLambdaFVars #[d] (← mkAppM ``letters #[← mkAppM ``Ode.Def.name #[d]]), defs]]
  let apart := mkApp3 (mkConst ``of_decide_eq_true) apart (← synthInstance (← mkAppM ``Decidable #[apart])) (← rflOf (mkConst ``Bool) (mkConst ``true))
  theorem_ `OdeVerify.Text.distinct (← mkAppM ``List.Nodup #[← mkAppM ``List.map #[mkConst ``Ode.Def.name, defs]]) (← mkAppM ``distinct_of #[apart])
  -- what there is to show of each
  let sayT ← mkArrow (mkConst ``Nat) (mkSort .zero)
  let mut says : List Expr := []
  for (d, k) in terms.zipIdx, g in known do
    theorem_ (at_ "found" g.name) (← mkEq (← mkAppM ``Ode.findDef #[defs, mkStrLit g.name]) (← some_ defT d)) (← mkAppM ``find_nth #[mkConst `OdeVerify.Text.distinct, mkNatLit k, ← nth defs k defT d])
    let rec say (n : Expr) (env : List (String × Expr)) (args : Array Expr) : List (String × Bool) → MetaM Expr
      | [] => return mkApp5 (mkConst ``Is) defs n (envOf env) (mkConst (at_ "text" g.name)) (value g.gives (mkAppN (mkConst g.lean) args))
      | (s, b) :: more => withLocalDeclD (Name.mkSimple s) (typeOf b) fun x => do mkForallFVars #[x] (← say n (env ++ [(s, value b x)]) (args.push x) more)
    addDecl (← def_ (at_ "says" g.name) sayT (← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← say n [] #[] g.params)))
    says := says ++ [mkConst (at_ "says" g.name)]
  let statements := mkConst `OdeVerify.Text.statements
  addDecl (← def_ `OdeVerify.Text.statements (← mkAppM ``List #[sayT]) (← mkListLit sayT says))
  for (s, k) in says.zipIdx, g in known do
    theorem_ (at_ "mem" g.name) (← mkAppM ``Membership.mem #[statements, s]) (← mkAppM ``List.mem_of_getElem? #[← nth statements k sayT s])
  let belowT (n : Expr) : MetaM Expr := withLocalDeclD `s sayT fun s => do withLocalDeclD `h (← mkAppM ``Membership.mem #[statements, s]) fun h => do withLocalDeclD `m (mkConst ``Nat) fun m => do
    withLocalDeclD `hm (← mkLt m n) fun hm => mkForallFVars #[s, h, m, hm] (mkApp s m)
  -- that it is so
  for d in ds, g in known do
    try
      withLocalDeclD `n (mkConst ``Nat) fun n => do withLocalDeclD `below (← belowT n) fun below => do
        let rec along (names : List (String × Bool × Expr)) (args : Array Expr) : List (String × Bool) → MetaM Unit
          | (s, b) :: more => withLocalDeclD (Name.mkSimple s) (typeOf b) fun x => along (names ++ [(s, b, x)]) (args.push x) more
          | [] => do
            let env := envOf (names.map fun (s, b, x) => (s, value b x))
            let r ← go { defs, n, below, known } names env d.body
            let some t := r.term? | throwError "it is a test"
            -- the definition of Lean is this term
            let some eqn ← getUnfoldEqnFor? g.lean (nonRec := true) | throwError "it has no equation"
            let e := mkAppN (mkConst eqn) args
            let some (_, _, said) := (← inferType e).eq? | throwError "it has no equation"
            unless ← isDefEq said t do throwError "{said}\n\nand not\n\n{t}"
            let is (w : Expr) := mkApp5 (mkConst ``Is) defs n env (mkConst (at_ "text" g.name)) (value g.gives w)
            let f := mkAppN (mkConst g.lean) args
            let same ← mkAppM ``congrArg #[← withLocalDeclD `w (typeOf g.gives) fun w => do mkLambdaFVars #[w] (is w), ← mkExpectedTypeHint e (← mkEq f t)]
            theorem_ (at_ "body" g.name) (← mkForallFVars #[n, below] (mkApp (mkConst (at_ "says" g.name)) n)) (← mkLambdaFVars (#[n, below] ++ args) (← mkAppOptM ``Eq.mpr #[is f, none, same, ← mkExpectedTypeHint r.proof (is t)]))
        along [] #[] g.params
    catch e => throwError "{g.lean} is not what the text says of {g.name}: {e.toMessageData}"
  -- all of them
  let each (s : Expr) : MetaM Expr := withLocalDeclD `n (mkConst ``Nat) fun n => do mkForallFVars #[n] (← mkArrow (← belowT n) (mkApp s n))
  let motive ← withLocalDeclD `s sayT fun s => do mkLambdaFVars #[s] (← each s)
  let (_, all) ← (says.zip known).foldrM (init := (← mkListLit sayT [], ← mkAppOptM ``List.forall_mem_nil #[sayT, motive])) fun (s, g) (l, h) => do
    return (← mkAppM ``List.cons #[s, l], ← mkAppM ``Iff.mpr #[← mkAppOptM ``List.forall_mem_cons #[sayT, motive, s, l], ← mkAppM ``And.intro #[← mkExpectedTypeHint (mkConst (at_ "body" g.name)) (mkApp motive s), h]])
  theorem_ `OdeVerify.Text.every (← withLocalDeclD `s sayT fun s => do mkForallFVars #[s] (← mkArrow (← mkAppM ``Membership.mem #[statements, s]) (← each s))) all

end OdeVerify.Text
