import Accord1
import Blake3
/-!
# Reading the canonical text of an Accord 1 contract

A file carries the canonical text of its contract, and after it, each behind an empty line, the texts of the definitions that
it uses. A contract names a definition by the hash of its text, so a text is read as that definition only if it has that hash,
and it does not matter who put it there. What this does not read it refuses.
-/
namespace Accord

abbrev Toks := List String
abbrev P (α : Type) := Toks → Except String (α × Toks)

/-- What the words of an expression may name. -/
structure Names where
  definitions : List String                    -- the IDs of the texts that came with the contract, in order
  here : List String := []                     -- the hashes of the `where` lines
  self : Option Nat := none                    -- inside a definition: its place

def eat (w : String) : P Unit
  | t :: r => if t == w then .ok ((), r) else .error s!"contract: `{w}` expected, and `{t}` found"
  | [] => .error s!"contract: `{w}` expected at the end"

def number (w : String) : Option Nat := if w == "0" || !w.startsWith "0" then (if w.all (·.isDigit) then w.toNat? else none) else none

/-- `p3`, `v0`: the number after the letter. -/
def after (letter : Char) (w : String) : Option Nat :=
  match w.toList with | c :: r => if c == letter && !r.isEmpty then number (String.ofList r) else none | [] => none

def operator : String → Option Op
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "div" => some .div | "mod" => some .mod | "**" => some .pow
  | "xor" => some .xor | "bitand" => some .bitand | "bitor" => some .bitor | "++" => some .append | "..<" => some .range
  | "=" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le | "and" => some .and | "or" => some .or
  | _ => none

def through : String → Option (Through × String)
  | "every" => some (.all, "has") | "some" => some (.any, "has") | "sum" => some (.sum, "of") | "list" => some (.list, "of") | _ => none

mutual
/-- An expression. `depth`: how many words that go through a list it stands inside. -/
def expr (N : Names) : Nat → Nat → P Expr
  | 0, _, _ => .error "contract: an expression that does not end"
  | fuel + 1, depth, toks => do
    let (e, rest) ← match toks with
      | "(" :: w :: rest =>
        if w == "if" then do
          let (c, rest) ← expr N fuel depth rest; let (_, rest) ← eat "then" rest
          let (a, rest) ← expr N fuel depth rest; let (_, rest) ← eat "else" rest
          let (b, rest) ← expr N fuel depth rest; let (_, rest) ← eat ")" rest
          .ok (Expr.ite c a b, rest)
        else if w == "not" || w == "-" then do
          let (a, rest) ← expr N fuel depth rest; let (_, rest) ← eat ")" rest
          .ok (if w == "not" then Expr.not a else .neg a, rest)
        else match through w with
        | some (t, sep) => match rest with
          | v :: rest => do
            if after 'v' v != some depth then throw s!"contract: the variable `{v}` out of order"
            let (_, rest) ← eat "in" rest; let (l, rest) ← expr N fuel depth rest
            let (_, rest) ← eat sep rest; let (b, rest) ← expr N fuel (depth + 1) rest; let (_, rest) ← eat ")" rest
            .ok (Expr.through t l b, rest)
          | [] => .error "contract: a word without its variable"
        | none => do
          let (a, rest) ← expr N fuel depth (w :: rest)
          match rest with
          | o :: rest => do
            let some o := operator o | throw s!"contract: `{o}` is no operator"
            let (b, rest) ← expr N fuel depth rest; let (_, rest) ← eat ")" rest
            .ok (Expr.op o a b, rest)
          | [] => .error "contract: an operation that does not end"
      | "[" :: rest => do let (l, rest) ← items N fuel depth "]" rest; .ok (Expr.list l, rest)
      | "{" :: rest => do let (ns, l, rest) ← parts N fuel depth rest; .ok (Expr.record ns l, rest)
      | "true" :: rest => .ok (.truth true, rest)
      | "false" :: rest => .ok (.truth false, rest)
      | "r" :: rest => .ok (.result, rest)
      | "len" :: "(" :: rest => do let (a, rest) ← expr N fuel depth rest; let (_, rest) ← eat ")" rest; .ok (Expr.len a, rest)
      | "old" :: w :: rest => match after 'p' w with | some k => .ok (.old k, rest) | none => .error s!"contract: `old {w}`"
      | w :: rest =>
        if let some n := number w then .ok (.num n, rest)
        else if let some k := after 'p' w then .ok (.param k, rest)
        else if let some k := after 'v' w then (if k < depth then .ok (.var k, rest) else .error s!"contract: `{w}` outside its expression")
        else if let some k := N.here.findIdx? (· == w) then .ok (.here k, rest)
        else match if w == "self" then N.self else N.definitions.findIdx? (· == w) with
          | none => .error s!"contract: `{w}` names nothing that came with the contract"
          | some k => match rest with
            | "(" :: rest => do let (l, rest) ← items N fuel depth ")" rest; .ok (Expr.use k l, rest)
            | _ => .ok (Expr.use k .nil, rest)
      | [] => .error "contract: an expression expected at the end"
    suffixes N fuel depth e rest
/-- `a [ i ]` and `a . name`, as many as there are. -/
def suffixes (N : Names) : Nat → Nat → Expr → P Expr
  | 0, _, _, _ => .error "contract: an expression that does not end"
  | fuel + 1, depth, e, toks => match toks with
    | "[" :: rest => do let (i, rest) ← expr N fuel depth rest; let (_, rest) ← eat "]" rest; suffixes N fuel depth (.index e i) rest
    | "." :: n :: rest => suffixes N fuel depth (.part e n) rest
    | _ => .ok (e, toks)
/-- Expressions with commas between them, up to the word that closes them. -/
def items (N : Names) : Nat → Nat → String → P Expr
  | 0, _, _, _ => .error "contract: a list that does not end"
  | fuel + 1, depth, close, toks => match toks with
    | t :: rest => if t == close then .ok (.nil, rest) else do
      let (a, rest) ← expr N fuel depth (t :: rest)
      match rest with
      | "," :: t :: rest => do
        if t == close then throw "contract: a comma before the end of a list"
        let (l, rest) ← items N fuel depth close (t :: rest); .ok (.cons a l, rest)
      | rest => do let (_, rest) ← eat close rest; .ok (.cons a .nil, rest)
    | [] => .error s!"contract: `{close}` expected at the end"
/-- The parts of a record. -/
def parts (N : Names) : Nat → Nat → Toks → Except String (List String × Expr × Toks)
  | 0, _, _ => .error "contract: a record that does not end"
  | fuel + 1, depth, toks => match toks with
    | n :: "=" :: rest => do
      let (a, rest) ← expr N fuel depth rest
      match rest with
      | "," :: rest => do let (ns, l, rest) ← parts N fuel depth rest; .ok (n :: ns, .cons a l, rest)
      | rest => do let (_, rest) ← eat "}" rest; .ok ([n], .cons a .nil, rest)
    | _ => .error "contract: a part of a record expected"
end

/-- A kind. (One that is given by a name is not read yet.) -/
def kind : Nat → P Kind
  | 0, _ => .error "contract: a kind that does not end"
  | fuel + 1, toks => match toks with
    | "u8" :: r => .ok (.unsigned 1, r) | "u16" :: r => .ok (.unsigned 2, r) | "u32" :: r => .ok (.unsigned 4, r) | "u64" :: r => .ok (.unsigned 8, r)
    | "i8" :: r => .ok (.signed 1, r) | "i16" :: r => .ok (.signed 2, r) | "i32" :: r => .ok (.signed 4, r) | "i64" :: r => .ok (.signed 8, r)
    | "int" :: r => .ok (.int, r) | "bool" :: r => .ok (.bool, r)
    | "[" :: "]" :: r => do let (k, r) ← kind fuel r; .ok (.list none k, r)
    | "[" :: n :: "]" :: r => match number n with | some n => do let (k, r) ← kind fuel r; .ok (.list (some n) k, r) | none => .error s!"contract: a length `{n}`"
    | t :: _ => .error s!"contract: the kind `{t}` is not read"
    | [] => .error "contract: a kind expected at the end"

def kinds : Nat → P (List Kind)
  | 0, _ => .error "contract: kinds that do not end"
  | fuel + 1, toks => do
    let (k, rest) ← kind (toks.length + 1) toks
    match rest with | "," :: rest => do let (ks, rest) ← kinds fuel rest; .ok (k :: ks, rest) | _ => .ok ([k], rest)

/-- The words of a line, which stand with one space between them. -/
def words (line : String) : Toks := (line.splitOn " ")

/-- All of a line is this. -/
def whole {α : Type} (p : P α) (toks : Toks) : Except String α := do
  match ← p toks with | (a, []) => .ok a | (_, t :: _) => .error s!"contract: `{t}` after the end of a clause"

def value (N : Names) (toks : Toks) : Except String Expr := whole (expr N (4 * toks.length + 4) 0) toks

/-- The names that `where` lines give, and what each stands for: a name is the hash of its expression. -/
def wheres (lines : List Toks) : Except String (List (String × Toks)) :=
  lines.filterMapM fun
    | "where" :: h :: "=" :: e => if Ode.Blake3.contractId (" ".intercalate e).toUTF8 == h then .ok (some (h, e)) else .error "contract: a `where` under another hash"
    | "where" :: _ => .error "contract: a `where` that is not read"
    | _ => .ok none

/-- A definition, from the lines of its text behind `accord 1`. -/
def definition (ids : List String) (self : Nat) : List Toks → Except String Definition
  | ("definition" :: head) :: ("=" :: body) :: rest => do
    let params ← match head with
      | [] => pure []
      | "(" :: ks => match ks.getLast? with
        | some ")" => whole (kinds (ks.length + 1)) ks.dropLast
        | _ => throw "contract: the kinds of a definition without `)`"
      | t :: _ => throw s!"contract: a definition that begins with `{t}` is not read"
    let given ← wheres rest
    let N : Names := { definitions := ids, here := given.map (·.1), self := some self }
    let requires ← rest.filterMapM fun
      | "requires" :: e => return some (← value N e)
      | "where" :: _ | "decreases" :: _ => return none
      | l => throw s!"contract: a line of a definition that is not read: `{" ".intercalate l}`"
    return { params, body := ← value N body, names := ← given.mapM (fun g => value N g.2), requires }
  | _ => .error "contract: a definition that is not read"

/-- A place that a clause names: a parameter, whole. -/
def place : Toks → Except String Nat
  | [w] => match after 'p' w with | some k => .ok k | none => .error s!"contract: the place `{w}` is not read"
  | l => .error s!"contract: the place `{" ".intercalate l}` is not read"

/-- One clause more. -/
def clause (N : Names) (c : Procedure) : Toks → Except String Procedure
  | "takes" :: ks => return { c with takes := ← whole (kinds (ks.length + 1)) ks }
  | "returns" :: k => return { c with returns := some (← whole (kind (k.length + 1)) k) }
  | "requires" :: e => return { c with requires := c.requires ++ [← value N e] }
  | "ensures" :: e => return { c with ensures := c.ensures ++ [← value N e] }
  | "may" :: "change" :: w => return { c with mayChange := c.mayChange ++ [← place w] }
  | ["may", "reveal", "everything"] => return { c with mayReveal := none }
  | "may" :: "reveal" :: e => return { c with mayReveal := c.mayReveal.map (· ++ [← value N e]) }
  | [a, ",", b, "may", "be", "the", "same"] => return { c with shared := c.shared ++ [(← place [a], ← place [b], false)] }
  | [a, ",", b, "may", "overlap"] => return { c with shared := c.shared ++ [(← place [a], ← place [b], true)] }
  | "leaves" :: "open" :: w => return { c with leavesOpen := c.leavesOpen ++ [← place w] }
  | "where" :: _ => .ok c
  | "may" :: "use" :: w => match w.reverse with
    | "stack" :: "of" :: "bytes" :: e => return { c with stack := .op .add c.stack (← value N e.reverse) }
    | [feature] => return { c with needs := c.needs ++ [feature] }
    | _ => .error s!"contract: a clause that is not read: `may use {" ".intercalate w}`"
  | l => .error s!"contract: a clause that is not read: `{" ".intercalate l}`"

/-- The lines of a text that is written as a canonical text is: `accord 1` first, and a line feed at the end of each. -/
def lines (text : String) : Except String (List Toks) :=
  match (text.splitOn "\n").reverse with
  | "" :: ls => match ls.reverse with | "accord 1" :: ls => .ok (ls.map words) | _ => .error "contract: a text that does not begin with `accord 1`"
  | _ => .error "contract: a text without its last line feed"

def procedure (ids : List String) (text : String) : Except String Procedure := do
  match ← lines text with
  | ["procedure"] :: cs =>
    let given ← wheres cs
    let N : Names := { definitions := ids, here := given.map (·.1) }
    cs.foldlM (clause N) { takes := [], names := ← given.mapM fun g => value N g.2 }
  | _ => throw "contract: only the contract of a procedure is read yet"

/-- What a file carries: the text of the contract, and those of the definitions. -/
structure Bundle where
  contract : String
  definitions : List String

/-- A text ends where an empty line follows. -/
def Bundle.of (carried : String) : Except String Bundle :=
  match carried.splitOn "\n\n" with
  | [] => .error "contract: nothing is carried"
  | [c] => .ok ⟨c, []⟩
  | c :: ds => match ds.reverse with
    | l :: r => .ok ⟨c ++ "\n", (l :: r.map (· ++ "\n")).reverse⟩
    | [] => .ok ⟨c, []⟩

def idOf (text : String) : String := Ode.Blake3.contractId text.toUTF8

/-- **The contract that the bytes of a file say**: its ID, its clauses, and the definitions that they use, each of which has come under its own hash. -/
def readBundle (bytes : ByteArray) : Except String (String × Procedure × List Definition) := do
  let some text := String.fromUTF8? bytes | throw "contract: the bytes are not UTF-8"
  let b ← Bundle.of text
  let ids := b.definitions.map idOf
  let defs ← b.definitions.zipIdx.mapM fun (t, k) => do definition ids k (← lines t)
  return (idOf b.contract, ← procedure ids b.contract, defs)

end Accord
