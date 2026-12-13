import DelayCover
import DelayCode

/-! Local deductions, not proof files. The two machines differ only in the
columns for the argument and the fresh symbols at and after the call.
Each row means its constant plus the indicated terms is at least zero.
A step (i,a,j,b,d) adds a copies of row i to b copies of row j and divides
by d, rounding the constant down. Rows are numbered from zero afresh in
each deduction. The final row contradicts the contrary assumption. -/
namespace DelayProofs
open Ode Arithmetic DelayCover DelayCaller

private def row (k : Int) (xs : List (Nat × Int)) : Row :=
  xs.foldl (fun a b => Lin.add a (Lin.scale b.2 (Lin.var b.1))) (Lin.const k)

/-- n is the length, y the reply, q and m the quotient and remainder
of n+1023 by 1024. In the low case z is the bit (1-n) OR q. -/
private structure Columns where
  n : Nat
  y : Nat
  q : Nat

private def columns (arm : Bool) : Columns :=
  if arm then ⟨0,33,65⟩ else ⟨7,17,33⟩

/-- The first subtraction needs y ≥ 1. In the low case 1024q ≥ n,
z ≥ q and z ≥ 1-n give 1025z ≥ 1. -/
private def positive (c : Columns) (hi : Bool) : Item :=
  let ⟨n,y,q⟩ := c
  let m := q+1
  let z := q+2
  let div := row (-1023) [(n,-1),(q,1024),(m,1)]
  let rem := row 1023 [(m,-1)]
  let bad := row 0 [(y,-1)]
  if hi then
    .proof [div,rem,row (-1) [(n,1)],row 0 [(y,1),(q,-1)],bad]
      [⟨0,1,1,1,1⟩,⟨5,1,2,1,1⟩,⟨6,1,3,1024,1⟩,⟨7,1,4,1024,1⟩]
  else
    .proof [div,rem,row (-1) [(n,1),(z,1)],row 0 [(q,-1),(z,1)],row 0 [(y,1),(z,-1)],bad]
      [⟨0,1,1,1,1⟩,⟨6,1,2,1,1⟩,⟨7,1,3,1024,1⟩,⟨8,1,4,1025,1⟩,⟨9,1,5,1025,1⟩]

/-- Exact shift of y-1 by ten requires y ≤ 2^54. -/
private def shift (c : Columns) (hi : Bool) : Item :=
  let ⟨n,y,q⟩ := c
  let m := q+1
  let z := q+2
  let bad := row (-(2^54+1)) [(y,1)]
  if hi then
    .proof [row 1023 [(n,1),(q,-1024),(m,-1)],row 0 [(m,1)],row (2^64-1) [(n,-1)],
      row 0 [(y,-1),(q,1)],bad]
      [⟨0,1,1,1,1⟩,⟨5,1,2,1,1024⟩,⟨6,1,3,1,1⟩,⟨7,1,4,1,1⟩]
  else .proof [row 1 [(z,-1)],row 0 [(y,-1),(z,1)],bad]
      [⟨0,1,1,1,1⟩,⟨3,1,2,1,1⟩]

/-- Lower and upper bounds on n - 1024(y-1). The contrary assumption
changes its constant k for the different machine operations. -/
private def lower (c : Columns) (hi : Bool) (k : Int) : Item :=
  let ⟨n,y,q⟩ := c
  let m := q+1
  let z := q+2
  let bad := row k [(n,-1),(y,1024)]
  if hi then
    .proof [row 1023 [(n,1),(q,-1024),(m,-1)],row 0 [(m,1)],row 0 [(y,-1),(q,1)],bad]
      [⟨0,1,1,1,1⟩,⟨4,1,2,1024,1⟩,⟨5,1,3,1,1⟩]
  else .proof [row 1 [(z,-1)],row 0 [(y,-1),(z,1)],row 0 [(n,1)],bad]
      [⟨0,1,1,1,1⟩,⟨4,1024,2,1,1⟩,⟨5,1,3,1,1⟩]

private def upper (c : Columns) (hi : Bool) (k : Int) : Item :=
  let ⟨n,y,q⟩ := c
  let m := q+1
  let z := q+2
  let bad := row k [(n,1),(y,-1024)]
  if hi then
    .proof [row (-1023) [(n,-1),(q,1024),(m,1)],row 1023 [(m,-1)],row 0 [(y,1),(q,-1)],bad]
        [⟨0,1,1,1,1⟩,⟨4,1,2,1024,1⟩,⟨5,1,3,1,1⟩]
  else
    .proof [row 1 [(n,-1)],bad,row (-1023) [(n,-1),(q,1024),(m,1)],row 1023 [(m,-1)],
       row (-1) [(n,1),(z,1)],row 0 [(q,-1),(z,1)],row 0 [(y,1),(z,-1)]]
       [⟨0,1,1,1,1024⟩,⟨2,1,3,1,1⟩,⟨8,1,4,1,1⟩,⟨9,1,5,1024,1⟩,⟨10,1,6,1025,1⟩,⟨11,1,7,1025,1⟩]

/-- At a low return split on n ≤ 0. In the positive half n = 1,
so the remainder b of n-1 must be below 64. -/
private def low (c : Columns) : List Item :=
  let n := c.n
  let t := c.q+3
  let b := t+1
  [.tag "dead" 0, upper c false 959, .tag "live" 0,
   .tag "split" 0, .know (row 0 [(n,-1)]), .tag "eq" 0, .tag "gt" 0, .tag "lt" 0,
   .proof [row 1 [(n,-1),(t,1024),(b,1)],row 1023 [(b,-1)],row (-1) [(n,1)],
      row (-1) [(n,1),(t,-1024),(b,-1)],row 1 [(n,-1)],row (-64) [(b,1)]]
     [⟨0,1,1,1,1⟩,⟨6,1,2,1,1024⟩,⟨7,1024,3,1,1⟩,⟨8,1,4,1,1⟩,⟨9,1,5,1,1⟩]]

/-- At a high return t and b divide n-1 by 1024. Show b ≥ m or b ≤ m
by first showing t ≤ y-1 or t ≥ y-1. For a comparison with 64 add the
corresponding fact from the select before contradicting the assumption. -/
private def link (c : Columns) (ge branch : Bool) (bad : Row) : Item :=
  let ⟨n,y,q⟩ := c
  let m := q+1
  let t := q+2
  let b := q+3
  let facts := if ge then
      [row (-1023) [(n,-1),(q,1024),(m,1)],row 1023 [(m,-1)],row 0 [(y,1),(q,-1)],
       row (-1) [(n,1),(t,-1024),(b,-1)],row 0 [(b,1)],row 1 [(n,-1),(t,1024),(b,1)]]
    else
      [row 1023 [(n,1),(q,-1024),(m,-1)],row 0 [(m,1)],row 0 [(y,-1),(q,1)],
       row 1 [(n,-1),(t,1024),(b,1)],row 1023 [(b,-1)],row (-1) [(n,1),(t,-1024),(b,-1)]]
  if branch then
    let way := if ge then row 959 [(n,1),(y,-1024)] else row (-960) [(n,-1),(y,1024)]
    .proof (facts ++ [way,bad])
      [⟨0,1,1,1,1⟩,⟨8,1,2,1024,1⟩,⟨9,1,3,1,1⟩,⟨10,1,4,1,1024⟩,
       ⟨11,1024,5,1,1⟩,⟨12,1,6,1,1⟩,⟨13,1,7,1,1⟩]
  else
    .proof (facts ++ [bad])
      [⟨0,1,1,1,1⟩,⟨7,1,2,1024,1⟩,⟨8,1,3,1,1⟩,⟨9,1,4,1,1024⟩,
       ⟨10,1024,5,1,1⟩,⟨11,1,6,1,1⟩]

private def high (c : Columns) : List Item :=
  let ⟨n,y,q⟩ := c
  let b := q+3
  [.tag "live" 0, .tag "live" 0,
   .tag "gt" 0, .tag "ge" 0, link c true true (row 63 [(b,-1)]),
   link c false false (row (-1024) [(n,-1),(y,1024),(b,1)]),
   link c true false (row 1022 [(n,1),(y,-1024),(b,-1)]),
   .tag "gt" 0, .tag "lt" 0, link c false true (row (-64) [(b,1)])]

def items (arm hi : Bool) : List Item :=
  let c := columns arm
  [if hi then .tag "gt" 0 else .know (row 1023 [(c.n,1)]),
   positive c hi, .tag "exact" 0, shift c hi,
   lower c hi (-1025), upper c hi (1024-2^64),
   upper c hi (-2), lower c hi (1-2^64)] ++ (if hi then high c else low c)

end DelayProofs
