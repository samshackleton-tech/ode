import Decode
/-!
# The file that is delivered

It has a function or a program, with a contract and a proof. A linker, or the system, acts on more of a file than its
instructions: flags, tables of relocations, sections of code in other forms. So for given parts there is one file, which
`Object.file` writes, and `Object.read` takes no other. (`Object.find` looks for the parts, and nothing relies on it: the file has to be
the one that `file` writes for them.)

A file that exports `_start` and requires nothing is a program that the system can start. There the calls are in place. In any
other file they are for a linker to fill, and relocations say where they are.
-/
namespace Ode

structure Object where
  arm : Bool
  fns : List (String × ByteArray)   -- its functions, each with its code, and with zeros where a call says how far; the last is the one it exports
  needs : List String               -- the functions that it calls and does not have
  calls : List (Nat × Nat)          -- each place in the code where a call says how far, in order, and which of `fns` and then `needs` is called
  contract : ByteArray
  proof : ByteArray

namespace Object

open Enc

/-- The system can start it. -/
def program (o : Object) : Bool := o.needs.isEmpty && o.fns.getLast?.map Prod.fst == some "_start"

def number (size n : Nat) : ByteArray := ⟨((bytesOf size n).map UInt8.ofNat).toArray⟩
def join (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) .empty
def repeated (n : Nat) (b : ByteArray) : ByteArray := join (List.replicate n b)
def gap (align size : Nat) : Nat := (align - size % align) % align

/-- The code: every function starts at a multiple of 16, after instructions that do nothing. With it, where each starts. -/
def text (o : Object) : ByteArray × List Nat :=
  o.fns.foldl (fun (t, starts) (_, code) =>
    let t := t ++ if o.arm then repeated (gap 16 t.size / 4) (number 4 3573751839) else repeated (gap 16 t.size) (number 1 144)
    (t ++ code, starts ++ [t.size])) (.empty, [])

/-- The bytes with the number `n` in the four from a place on. -/
def put (b : ByteArray) (place n : Nat) : ByteArray :=
  (bytesOf 4 n).zipIdx.foldl (fun b (x, i) => b.set! (place + i) (UInt8.ofNat x)) b

/-- The code with every call in place: on x86-64 the distance from the end of the call, on AArch64 how many instructions from it,
in the lowest 26 bits of the word. -/
def linked (o : Object) : ByteArray :=
  let (t, starts) := o.text
  o.calls.foldl (fun t (place, k) =>
    let ahead : Int := (starts.getD k 0 : Int) - place
    put t place (if o.arm then (le t place 4).getD 0 + (ahead / 4 % 67108864).toNat else ((ahead - 4) % 4294967296).toNat)) t

/-- The address of the first function, once a program has been loaded. The page before it holds the head of the file. -/
def base (o : Object) : Nat := if o.program then 4198400 else 0

/-- Names, each closed by a zero, after a first zero; with where each starts. -/
def names (l : List String) : ByteArray × List Nat :=
  l.foldl (fun (t, starts) n => (t ++ n.toUTF8 ++ number 1 0, starts ++ [t.size])) (number 1 0, [])

/-- Name, kind, section, value and size. -/
def symbol (name kind section_ value size : Nat) : ByteArray := join [number 4 name, number 1 kind, number 1 0, number 2 section_, number 8 value, number 8 size]

def symbols (o : Object) : ByteArray :=
  let starts := o.text.2
  let (_, at_) := names (o.fns.map Prod.fst ++ o.needs)
  let own := (o.fns.zip (at_.zip starts)).zipIdx.map fun (((_, code), name, start), k) => symbol name (if k + 1 == o.fns.length then 18 else 2) 1 (o.base + start) code.size
  join (symbol 0 0 0 0 0 :: own ++ (at_.drop o.fns.length).map fun name => symbol name 16 0 0 0)

/-- What a linker is to do: put in how far it is to the function called. On AArch64 a jump to a function has another kind than a call. -/
def relocations (o : Object) : ByteArray :=
  let (t, _) := o.text
  join (o.calls.map fun (place, k) =>
    let kind := if !o.arm then 4 else if (le t place 4).getD 0 / 67108864 == 37 then 283 else 282
    join [number 8 place, number 8 ((k + 1) * 4294967296 + kind), number 8 (if o.arm then 0 else 18446744073709551612)])

/-- The function that is called at a place of the function that starts at `start`. -/
def calledAt (o : Object) (start at_ : Nat) : Option String := (o.calls.lookup (start + at_)).bind fun k => (o.fns.map Prod.fst ++ o.needs)[k]?

structure Section where
  name : String
  kind : Nat := 1
  flags : Nat := 0
  addr : Nat := 0
  link : Nat := 0
  info : Nat := 0
  align : Nat := 1
  entry : Nat := 0
  bytes : ByteArray := .empty

def sections (o : Object) : List Section :=
  let first : List Section := if o.program then [{ name := ".text", flags := 6, addr := o.base, align := 16, bytes := o.linked }]
    else [{ name := ".text", flags := 6, align := 16, bytes := o.text.1 }, { name := ".note.GNU-stack" }]
  let k := first.length + 1 + if o.program || o.calls.isEmpty then 0 else 1          -- the number of `.symtab`
  let first := first ++ if o.program || o.calls.isEmpty then []
    else [{ name := ".rela.text", kind := 4, flags := 64, link := k, info := 1, align := 8, entry := 24, bytes := o.relocations }]
  first ++
    [{ name := ".symtab", kind := 2, link := k + 1, info := o.fns.length, align := 8, entry := 24, bytes := o.symbols },
     { name := ".strtab", kind := 3, bytes := (names (o.fns.map Prod.fst ++ o.needs)).1 },
     { name := ".shstrtab", kind := 3, bytes := (names (first.map Section.name ++ [".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"])).1 },
     { name := ".accord", bytes := o.contract }, { name := ".accord.proof", bytes := o.proof }]

/-- What the system loads: kind, flags, the place in the file, the address, how many bytes, and the unit. -/
def segment (kind flags place addr size align : Nat) : ByteArray :=
  join [number 4 kind, number 4 flags, number 8 place, number 8 addr, number 8 addr, number 8 size, number 8 size, number 8 align]

/-- The file for these parts. -/
def file (o : Object) : ByteArray :=
  let l := o.sections
  let (_, at_) := names (l.map Section.name)
  let (body, headers) := (l.zip at_).foldl (fun (body, headers) (s, name) =>
    let body := body ++ repeated (gap s.align body.size) (number 1 0)
    (body ++ s.bytes, headers ++ [join [number 4 name, number 4 s.kind, number 8 s.flags, number 8 s.addr, number 8 body.size, number 8 s.bytes.size,
      number 4 s.link, number 4 s.info, number 8 s.align, number 8 s.entry]]))
    (repeated (if o.program then 4096 else 64) (number 1 0), [repeated 64 (number 1 0)])
  let body := body ++ repeated (gap 8 body.size) (number 1 0)
  -- a program: the first page, to read; the code, to read and to run; and a stack that is not to run
  let loads := if o.program then [segment 1 4 0 4194304 4096 4096, segment 1 5 4096 o.base o.text.1.size 4096, segment 1685382481 6 0 0 0 16] else []
  let head := join ([number 8 282584257676671, number 8 0, number 2 (if o.program then 2 else 1), number 2 (if o.arm then 183 else 62), number 4 1,
    number 8 (if o.program then o.base + o.text.2.getLast?.getD 0 else 0), number 8 (if o.program then 64 else 0), number 8 body.size, number 4 0,
    number 2 64, number 2 (if o.program then 56 else 0), number 2 loads.length, number 2 64, number 2 (l.length + 1), number 2 (l.length - 2)] ++ loads)
  head ++ body.extract head.size body.size ++ join headers

/-! ## Reading -/

/-- The calls in a function of a program, and its code with zeros where they say how far: found by reading its instructions.
`code`: the function's own, which starts at `start`. (A jump to a function is a call only from another: Ode writes no jump of a function to its own
start for a call.) -/
def uncall (table : MachineTable) (arm : Bool) (starts : List Nat) (code : ByteArray) (start : Nat) :
    Nat → Nat → ByteArray × List (Nat × Nat) → ByteArray × List (Nat × Nat)
  | 0, _, found => found
  | fuel + 1, at_, (blank, calls) =>
    if at_ ≥ code.size then (blank, calls)
    else
      let place := if arm then at_ else at_ + 1
      let (first, n) := ((le code at_ 1).getD 0, (le code place 4).getD 0)
      let kind := if arm then n / 67108864 else first
      let field := if arm then n % 67108864 else n
      let half := if arm then 33554432 else 2147483648
      let ahead : Int := if field < half then field else (field : Int) - 2 * half
      let to : Int := start + place + if arm then 4 * ahead else ahead + 4
      let leaves := kind == (if arm then 37 else 232) || kind == (if arm then 5 else 233) && (to < start || start + code.size ≤ to)
      match if leaves then starts.idxOf? to.toNat else none with
      | some k =>
        let rest := if arm then kind * 67108864 else 0
        uncall table arm starts code start fuel (place + 4) (put blank place rest, calls ++ [(start + place, k)])
      | none =>
        let size := match Decode.instrAt table arm (fun _ => none) code at_ with | some (_, n) => n | none => 1
        uncall table arm starts code start fuel (at_ + size) (blank, calls)

/-- The number that may be at a place, and the bytes that may be in a section. -/
def at_ (b : ByteArray) (place size : Nat) : Nat := (le b place size).getD 0
def sectionOf (file_ : ByteArray) (k : Nat) : ByteArray :=
  let h := at_ file_ 40 8 + 64 * k
  file_.extract (at_ file_ (h + 24) 8) (at_ file_ (h + 24) 8 + at_ file_ (h + 32) 8)

/-- The name that may start at a place. -/
def nameAt (names : ByteArray) (start : Nat) : Option String := do String.fromUTF8? (names.extract start (← names.findIdx? (· == 0) start))

/-- A first look at a file: is it for AArch64, and what is its contract? -/
def glance (file_ : ByteArray) : Bool × ByteArray := (at_ file_ 18 2 == 183, sectionOf file_ (at_ file_ 60 2 - 2))

/-- And which function does it export? The symbols of a file are its functions, after an empty one, and then those that it requires; `.symtab` says how
many it has. -/
def exported (file_ : ByteArray) : Option String :=
  let symtab := at_ file_ 60 2 - 5
  nameAt (sectionOf file_ (symtab + 1)) (at_ (sectionOf file_ symtab) (24 * at_ file_ (at_ file_ 40 8 + 64 * symtab + 44) 4) 4)

/-- What the functions of a file may be, those that it requires, and its calls. -/
def functions (table : MachineTable) (file_ : ByteArray) : Except String (List (String × ByteArray) × List String × List (Nat × Nat)) := do
  let count := at_ file_ 60 2
  let section_ := sectionOf file_
  if count < 7 then throw "refused: this is no Accord file"
  let (t, symtab, strings) := (section_ 1, section_ (count - 5), section_ (count - 4))
  let (program, base) := if at_ file_ 16 2 == 2 then (true, 4198400) else (false, 0)
  let mut (fns, needs, starts) : List (String × ByteArray) × List String × List Nat := ([], [], [])
  let mut size := 0
  for i in List.range (symtab.size / 24 - 1) do
    let s := 24 * (i + 1)
    let some n := nameAt strings (at_ symtab s 4) | throw "refused: a name in the file"
    let start := at_ symtab (s + 8) 8 - base
    if at_ symtab (s + 6) 2 == 1 then
      size := size + at_ symtab (s + 16) 8
      if size > t.size then throw "refused: the functions of this file are more than its code"
      fns := fns ++ [(n, t.extract start (start + at_ symtab (s + 16) 8))]
      starts := starts ++ [start]
    else needs := needs ++ [n]
  if program then
    let (codes, calls) := (fns.zip starts).foldl (fun (codes, calls) ((_, code), start) =>
      let (code, calls) := uncall table (glance file_).1 starts code start (code.size + 1) 0 (code, calls)
      (codes ++ [code], calls)) ([], [])
    return ((fns.map Prod.fst).zip codes, needs, calls)
  let r := if count == 9 then section_ 3 else .empty
  return (fns, needs, (List.range (r.size / 24)).map fun i => (at_ r (24 * i) 8, at_ r (24 * i + 12) 4 - 1))

/-- What the parts of a file may be. Nothing relies on it. -/
def find (table : MachineTable) (file_ : ByteArray) : Except String Object := do
  let (fns, needs, calls) ← functions table file_
  let (arm, contract) := glance file_
  return { arm, fns, needs, calls, contract, proof := sectionOf file_ (at_ file_ 60 2 - 1) }

/-- The parts of a file. (No distance in it is too long for a call: at most 128 MiB of code.) -/
def read (table : MachineTable) (file_ : ByteArray) : Except String Object := do
  let o ← find table file_
  if !(o.calls.zip (o.calls.drop 1)).all fun (a, b) => a.1 < b.1 then throw "refused: the relocations of this file are not in the order of the code"
  if o.text.1.size ≥ 134217728 then throw "refused: more than 128 MiB of code"
  if o.file != file_ then throw "refused: the bytes of this file are not the ones that its code, contract and proof determine"
  return o

end Object

end Ode
