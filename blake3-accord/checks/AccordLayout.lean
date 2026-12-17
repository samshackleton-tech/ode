import AccordSerial

/-! The parallel order has twenty more equations. They say how the
bytes, counters and parent values occupy the lanes. Keep the syntax in
one place. The proofs use the fields of Layout, each obtained by exact
comparison with the corresponding decoded definition. -/
namespace AccordBlake
open Ode AccordTree
open AccordTree.Terms (lit)
namespace Syntax
open SExpr

/-! ## Lanes of one compression -/

def reversing : Def :=
  let part d k := bin "*" (bin "%" (if d == 1 then arg 0 else bin "/" (arg 0) (lit d)) (lit 2)) (lit k)
  ⟨"f11", ["a0"], bin "+" (bin "+" (bin "+" (part 1 8) (part 2 4)) (part 4 2)) (bin "/" (arg 0) (lit 8))⟩

def onLane (a : SExpr) (j : Nat) :=
  index a (if j == 0 then arg 3 else bin "+" (arg 3) (lit (16*j)))

def laneInit := tuple (((List.range 8).map (onLane (arg 0))) ++
  ([1779033703,3144134277,1013904242,2773480762].map wordLit) ++
  ((List.range 4).map (onLane (arg 2))))

def laneBlock := each (index (arg 1) (bin "+" (bin "*" (lit 16) (localV 1)) (arg 3)))
    "v1" (lit 0) (lit 16)

def oneLane : Def :=
  ⟨"f15", ["a0","a1","a2","a3"], letx "v0" laneInit (letx "v2" laneBlock (stages true))⟩

def flatten (n : Nat) :=
  each (index (index (localV 1) (bin "%" (localV 2) (lit 16))) (bin "/" (localV 2) (lit 16)))
    "v2" (lit 0) (lit (16*n))

def allLanes : Def := ⟨"f14",["a0","a1","a2"],
  letx "v1" (each (invoke "f15" [arg 0,arg 1,arg 2,localV 0]) "v0" (lit 0) (lit 16))
    (flatten 16)⟩

/-! ## Reducing the parents -/

def child (i : Nat) (pos : SExpr) :=
  each (index (arg 0) (bin "+" (bin "*" (lit 16) (localV i)) pos)) ("v" ++ toString i) (lit 0) (lit 8)

def pairDef : Def :=
  let choose a b c := ifx (bin ">=" (arg 1) (lit 8)) a (ifx (bin ">=" (arg 1) (lit 4)) b c)
  let low n := bin "%" (arg 2) (lit n)
  let plus n := bin "+" (localV 0) (lit n)
  ⟨"f19",["a0","a1","a2"],
    letx "v0" (choose (low 8) (low 4)
      (bin "+" (bin "*" (bin "/" (arg 2) (lit 4)) (lit 4)) (low 2))) <|
    letx "v1" (choose (plus 8) (plus 4) (plus 2)) <|
    invoke "f2" [child 2 (localV 0),child 3 (localV 1),lit 4]⟩

def pairsDef : Def := ⟨"f18",["a0","a1"],
  letx "v1" (each (invoke "f19" [arg 0,arg 1,localV 0]) "v0" (lit 0) (lit 16)) (flatten 8)⟩

def lastChild (i gap : Nat) :=
  let offset := bin "*" (localV i) (lit 16)
  each (index (arg 0) (if gap == 0 then offset else bin "+" offset (lit gap)))
    ("v" ++ toString i) (lit 0) (lit 8)

def rightChild := ifx (bin ">=" (arg 2) (lit 4)) (lastChild 4 4) <|
  ifx (bin ">=" (arg 2) (lit 2)) (lastChild 3 2) (lastChild 2 1)

def finishDef : Def := ⟨"f17",["a0","a1","a2"],
  letx "v1" (lastChild 0 0) <| letx "v5" rightChild <|
  invoke "f2" [localV 1,localV 5,bin "+" (arg 1) (lit 4)]⟩

/-! ## Four quarters of four chunks -/

def over (k : Nat) (op : String) (m : Nat) := bin op (localV k) (lit m)
def backwards (x : SExpr) := invoke "f11" [x]

def quarterWords : Def :=
  let j := backwards (over 1 "%" 16)
  let atWord := bin "+" (bin "*" (lit 256) (bin "%" j (lit 4))) (over 1 "/" 16)
  ⟨"f16",["a0","a1","a2","a3"],
    letx "v0" (tuple ((List.range 4).map fun i => invoke "words" [arg i])) <|
    each (index (index (localV 0) (bin "/" j (lit 4))) atWord) "v1" (lit 0) (lit 256)⟩

def controlItems (k : Nat) (ctr fl : SExpr) :=
  each (ifx (over k "<" 32) ctr (ifx (over k "<" 48) (wordLit 64) (invoke "word" [fl])))
    ("v" ++ toString k) (lit 0) (lit 64)

def takeHalf (v k : Nat) :=
  each (index (localV v) (localV k)) ("v" ++ toString k) (lit 0) (lit 128)

def stepDef : Def :=
  ⟨"f13",["a0","a1","a2","a3","a4","a5","a6"],
    letx "v1" (controlItems 0 (index (arg 5) (localV 0)) (arg 6)) <|
    letx "v2" (invoke "f14" [arg 0,invoke "f16" [arg 1,arg 2,arg 3,arg 4],localV 1])
      (takeHalf 2 3)⟩

def slices (first off size : Nat) := (List.range 4).map fun i =>
  slice (arg (first+i)) (lit off) (lit (off+size))

def fourDef : Def :=
  let advance h off fl := invoke "f13" ([h] ++ slices 1 off 3136 ++ [arg 5,fl])
  ⟨"f12",["a0","a1","a2","a3","a4","a5","a6","a7"],
    letx "v0" (advance (arg 0) 0 (arg 6)) <|
    letx "v1" (advance (localV 0) 64 (lit 0)) <|
    letx "v2" (advance (localV 1) 128 (lit 0)) <|
    advance (localV 2) 192 (arg 7)⟩

/-! ## Four steps in each quarter -/

def spreadIV := each (index (localV 0) (over 1 "/" 16)) "v1" (lit 0) (lit 128)

def selectCounters :=
  let j := backwards (localV 4)
  each (invoke "counter" [bin "+" (index (localV 3) (bin "/" j (lit 4))) (bin "%" j (lit 4))])
    "v4" (lit 0) (lit 16)

def splitCounters :=
  each (ifx (over 6 "<" 16) (invoke "lo" [index (localV 5) (localV 6)])
    (invoke "hi" [index (localV 5) (over 6 "-" 16)])) "v6" (lit 0) (lit 32)

def sixteenDef : Def :=
  let advance prev off start stop :=
    invoke "f12" ([localV prev] ++ slices 0 off 3328 ++ [localV 7,lit start,lit stop])
  ⟨"f10", ["a0","a1","a2","a3","a4","a5","a6","a7"], lets [
    ("v0",initialCV), ("v2",spreadIV), ("v3",tuple [arg 4,arg 5,arg 6,arg 7]),
    ("v5",selectCounters), ("v7",splitCounters),
    ("v8",advance 2 0 1 0), ("v9",advance 8 256 0 0),
    ("v10",advance 9 512 0 0), ("v11",advance 10 768 0 2)] (localV 11)⟩

/-! ## Short groups of whole chunks -/

def combine (a b : SExpr) (h : Nat) :=
  let step vs w := invoke "f18" [vs,lit w]
  let done vs gap := invoke "f17" [vs,b,lit gap]
  let first := step a 8
  let next := step first 4
  if h = 2 then done first 4 else if h = 3 then done next 2 else done (step next 2) 1

def quarterDef : Def :=
  let ctr k := bin "+" (localV 0) (lit k)
  let edge n := bin "+" (arg 1) (lit n)
  let read i := slice (arg 0) (edge (4096*i)) (edge (4096*(i+1)))
  let first := localV 1
  let base := localV 0
  ⟨"f9",["a0","a1","a2","a3"],
    letx "v0" (bin "/" (arg 1) (lit 1024)) <|
    letx "v1" (slice (arg 0) (arg 1) (edge 4096)) <|
    ifx (bin ">=" (arg 2) (lit 16384))
      (letx "v5" (read 1) <| letx "v6" (read 2) <| letx "v7" (read 3) <|
       letx "v8" (invoke "f10" [first,localV 5,localV 6,localV 7,base,ctr 4,ctr 8,ctr 12]) <|
       combine (localV 8) (arg 3) 4)
      (ifx (bin ">=" (arg 2) (lit 8192))
        (letx "v3" (read 1) <| letx "v4" (invoke "f10" [first,localV 3,first,localV 3,base,ctr 4,base,ctr 4]) <|
         combine (localV 4) (arg 3) 3)
        (letx "v2" (invoke "f10" [first,first,first,first,base,base,base,base]) <|
         combine (localV 2) (arg 3) 2))⟩

/-! ## Even and odd chunks -/

def sideCV := each (index (arg 0) (bin "+" (bin "*" (lit 128) (arg 4)) (localV 1))) "v1" (lit 0) (lit 128)

def sideBlock :=
  let j := bin "+" (bin "*" (lit 2) (backwards (over 3 "%" 16))) (arg 4)
  each (index (localV 0) (bin "+" (bin "*" j (lit 256)) (over 3 "/" 16))) "v3" (lit 0) (lit 256)

def sideCtr := controlItems 5 (index (arg 2) (bin "+" (bin "*" (lit 32) (arg 4)) (localV 5))) (arg 3)

def sideDef : Def :=
  ⟨"f28",["a0","a1","a2","a3","a4"], letx "v0" (invoke "words" [arg 1]) <|
    letx "v2" sideCV <| letx "v4" sideBlock <| letx "v6" sideCtr <|
    invoke "f14" [localV 2,localV 4,localV 6]⟩

def twoSides := each (ifx (over 2 "<" 128) (index (localV 0) (localV 2))
  (index (localV 1) (over 2 "-" 128))) "v2" (lit 0) (lit 256)

def dualDef : Def :=
  let one i := invoke "f28" [arg 0,arg 1,arg 2,arg 3,lit i]
  ⟨"f27",["a0","a1","a2","a3"],letx "v0" (one 0) (letx "v1" (one 1) twoSides)⟩

/-! ## A full group of 32 chunks -/

def twice (name f : String) (count : Nat) : Def :=
  let block off := slice (arg 1) (lit off) (lit (off+31744+64*count))
  let first := if count == 1 then [arg 3] else [arg 3,lit 0]
  let last := if count == 1 then [arg 4] else [lit 0,arg 4]
  ⟨name,["a0","a1","a2","a3","a4"],
    letx "v0" (invoke f ([arg 0,block 0,arg 2] ++ first))
      (invoke f ([localV 0,block (64*count),arg 2] ++ last))⟩

def repeatBoth := each (index (localV 0) (bin "%" (over 1 "/" 16) (lit 8))) "v1" (lit 0) (lit 256)

def pairNumbers :=
  let even := bin "*" (lit 2) (backwards (over 3 "%" 16))
  each (invoke "counter" [bin "+" (bin "+" (arg 1) even) (over 3 "/" 16)]) "v3" (lit 0) (lit 32)

def pairCounters :=
  let atIndex := bin "+" (bin "*" (over 5 "/" 32) (lit 16)) (over 5 "%" 16)
  let load op := invoke op [index (localV 4) atIndex]
  let even := bin "==" (bin "%" (over 5 "/" 16) (lit 2)) (lit 0)
  each (ifx even (load "lo") (load "hi")) "v5" (lit 0) (lit 64)

def fullDef : Def :=
  let process cv off a b := invoke "f24" [localV cv, slice (arg 0) (lit off) (lit (off+32256)),
      localV 6,lit a,lit b]
  ⟨"f23",["a0","a1"], letx "v0" initialCV <| letx "v2" repeatBoth <|
    letx "v4" pairNumbers <| letx "v6" pairCounters <|
    letx "v7" (process 2 0 1 0) (process 7 512 0 2)⟩

def firstParents : Def :=
  ⟨"f22",["a0"],letx "v0" initialCV <| letx "v2" spreadIV <|
    letx "v4" (controlItems 3 (wordLit 0) (lit 4)) <|
    letx "v5" (invoke "f14" [localV 2,arg 0,localV 4]) (takeHalf 5 6)⟩

def firstLevel : Def := ⟨"f21",["a0","a1"],invoke "f22" [invoke "f23" [arg 0,arg 1]]⟩

def doubleDef : Def := ⟨"f20",["a0","a1","a2"],
  letx "v0" (invoke "f21" [arg 0,arg 1]) (combine (localV 0) (arg 2) 5)⟩
end Syntax

open Syntax
abbrev Has (ds : List Def) (d : Def) := findDef ds d.name = some d

structure Layout (ds : List Def) : Prop where
  core : Blocks ds
  small : Has ds quarterDef
  sixteen : Has ds sixteenDef
  backwards : Has ds reversing
  four : Has ds fourDef
  step : Has ds stepDef
  all : Has ds allLanes
  one : Has ds oneLane
  quarter : Has ds quarterWords
  top : Has ds finishDef
  parents : Has ds pairsDef
  parent : Has ds pairDef
  last : Has ds doubleDef
  joined : Has ds firstLevel
  first : Has ds firstParents
  chunkRows : Has ds fullDef
  eightBoth : Has ds (twice "f24" "f25" 4)
  fourBoth : Has ds (twice "f25" "f26" 2)
  two : Has ds (twice "f26" "f27" 1)
  both : Has ds dualDef
  side : Has ds sideDef

private def requireDef (ds : List Def) (d : Def) : Except String (PLift (Has ds d)) :=
  if found : Has ds d then .ok ⟨found⟩ else .error ("equations: " ++ d.name)

def readLayout (ds : List Def) (core : Blocks ds) : Except String (PLift (Layout ds)) := do
  return ⟨{
    core := core
    small := (← requireDef ds quarterDef).down
    sixteen := (← requireDef ds sixteenDef).down
    backwards := (← requireDef ds reversing).down
    four := (← requireDef ds fourDef).down
    step := (← requireDef ds stepDef).down
    all := (← requireDef ds allLanes).down
    one := (← requireDef ds oneLane).down
    quarter := (← requireDef ds quarterWords).down
    top := (← requireDef ds finishDef).down
    parents := (← requireDef ds pairsDef).down
    parent := (← requireDef ds pairDef).down
    last := (← requireDef ds doubleDef).down
    joined := (← requireDef ds firstLevel).down
    first := (← requireDef ds firstParents).down
    chunkRows := (← requireDef ds fullDef).down
    eightBoth := (← requireDef ds (twice "f24" "f25" 4)).down
    fourBoth := (← requireDef ds (twice "f25" "f26" 2)).down
    two := (← requireDef ds (twice "f26" "f27" 1)).down
    both := (← requireDef ds dualDef).down
    side := (← requireDef ds sideDef).down
  }⟩

end AccordBlake
