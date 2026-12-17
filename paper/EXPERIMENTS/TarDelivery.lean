import TarMeaning
import Substitution
import SoundExec

/-! A provider-independent tar reader. Supply a legal entry for every
input, including short slices. For every legal placement of the buffers,
compare the result register and all 256 output bytes with the buyer's
functions. As elsewhere this concerns the decoded machine, not an ELF
parser, a loader or a physical processor. -/
namespace Tar
open Ode

private def result := SExpr.call "f5" (.cons (.name "a1") .nil)
private def path := SExpr.call "f0" (.cons (.name "a1") .nil)
private def writePath : Ensure := ⟨"a0", .num 0, .num 256, path⟩

/-- The entry interface, selected apart from either implementation. -/
def order (arm : Bool) : Contract :=
  { arm64 := arm, args := [("a0",.out 256), ("a1",.bytes "a1_len"), ("a1_len",.number)],
    bounds := [("a1_len",513)], disjoint := [("a0","a1",1)], stack := 768,
    returns := some result, retRange := { hi := some 8589934593 }, ensures := [writePath] }

private def dst (arm : Bool) : Nat := if arm then 0 else 7
private def src (arm : Bool) : Nat := if arm then 1 else 6
private def sp (arm : Bool) : Nat := if arm then 32768 else 32776

/-- A legal layout for *every* input up to 512 bytes. Code ends by 8192;
output begins at 12288, input at 16384, stack near 32768. -/
def start (arm : Bool) (p : Program) (n : Nat) (x : Nat → Byte) : State :=
  { rip := p.base, zf := false, cf := false, vec := fun _ _ => 0, data := fun _ => 0,
    reg := fun r => if r = dst arm then 12288 else if r = src arm then 16384 else
                    if r = 2 then n else if r = RSP then sp arm else 0,
    mem := fun a => if 16384 ≤ a ∧ a < 16384 + n then x (a - 16384) else 0 }

def inputs (n : Nat) (x : Nat → Byte) : List (String × Val) :=
  [("a1", input x n), ("a1_len", .int n)]

def Fits (w : List Program) : Prop := ∀ p ∈ w, ∀ i ∈ p.code, p.base + i.2.next ≤ 8192

structure Library (ds : List Def) (w : List Program) (arm : Bool) (p : Program) : Prop where
  fit : p.fits
  low : Fits w
  meet : Meets w [] (order arm) ds p
  trace : ∀ a b : State,
    Loaded [] a → (order arm).clear w [] a → (order arm).pre p a →
    Loaded [] b → (order arm).clear w [] b → (order arm).pre p b →
    (order arm).traceAgree ds a b →
    ∀ u v, EndsP w p a.plain u → EndsP w p b.plain v → u.trace = v.trace

variable {n : Nat} {x : Header} {arm : Bool} {p : Program} {w : List Program}
  {ds : List Def} {s t : State}

private theorem regs (arm : Bool) (p : Program) (n : Nat) (x : Nat → Byte) :
    let s := start arm p n x
    s.reg (dst arm) = 12288 ∧ s.reg (src arm) = 16384 ∧ s.reg 2 = n ∧ s.reg RSP = sp arm := by
  cases arm <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem env (arm : Bool) (p : Program) (n : Nat) (x : Nat → Byte) :
    (order arm).env (start arm p n x) = inputs n x := by
  let s := start arm p n x
  have form : (order arm).env s = [("a1", .bytes ((List.range (s.reg 2)).map fun k =>
      (s.mem (s.reg (src arm) + k)).val)), ("a1_len", .int (s.reg 2))] := by cases arm <;> rfl
  obtain ⟨_,base,len,_⟩ := regs arm p n x
  rw [form, base, len]
  have data : (List.range n).map (fun k => (s.mem (16384 + k)).val) =
      (List.range n).map (fun k => (x k).val) := by
    apply List.map_congr_left
    intro k mem
    have h := List.mem_range.mp mem
    simp [s, start, h]
  rw [data]; rfl

private theorem outs (arm : Bool) : (order arm).outs = [("a0",dst arm,256)] := by cases arm <;> rfl

private theorem clear (low : Fits w) : (order arm).clear w [] (start arm p n x) := by
  intro a h
  have small : a < 8192 := by
    rcases h with h | ⟨q,hq,i,hi,_,lt⟩
    · simp [inPieces] at h
    exact Nat.lt_of_lt_of_le lt (low q hq i hi)
  obtain ⟨out,_,_,ptr⟩ := regs arm p n x
  have room : 32768 ≤ sp arm := by cases arm <;> decide
  simp [Contract.inFrame, Contract.inOut, outs, out, ptr, show (order arm).stackAt (start arm p n x) = 768 from rfl]
  all_goals omega

private theorem legal (fit : p.fits) (hn : n ≤ 512) : (order arm).pre p (start arm p n x) := by
  let s := start arm p n x
  obtain ⟨out,base,len,ptr⟩ := regs arm p n x
  have free : 32768 ≤ sp arm ∧ sp arm ≤ 32776 := by cases arm <;> decide
  have slot : (order arm).slot ≤ 8 := by cases arm <;> decide
  have small (r : Nat) : s.reg r < M64 := by
    simp only [s,start,M64]
    repeat' first | split | omega
  have room : (order arm).stackAt (start arm p n x) = 768 := rfl
  have input : (order arm).regions = [(src arm, RegionLen.reg 2)] := by cases arm <;> rfl
  have fixed : (order arm).fixeds = [] := by cases arm <;> rfl
  have arrays : (order arm).valArrays = [] := by cases arm <;> rfl
  have spOK : (start arm p n x).reg RSP % (if (order arm).arm64 then 16 else 8) = 0 := by
    rw [ptr]; cases arm <;> decide
  have read : (order arm).bufSpan (start arm p n x) "a1" = some (16384,n) := by cases arm <;> rfl
  have write : (order arm).bufSpan (start arm p n x) "a0" = some (12288,256) := by cases arm <;> rfl
  have lenReg : (order arm).regOf "a1_len" = some 2 := by cases arm <;> rfl
  refine ⟨rfl,small,?_,?_,fit,?_,?_,?_,?_,?_,?_,?_,?_,spOK,?_,?_,?_,?_,?_⟩
  · rw [room, ptr]; omega
  · rw [ptr]; unfold M64; omega
  · intro r l atR
    rw [input] at atR
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp atR)
    simp only [RegionLen.val, base, len, ptr, room, M64]; omega
  · intro k r m atR
    rw [outs] at atR
    have eq := List.mem_singleton.mp atR
    cases eq
    simp [input, out, ptr, room, RegionLen.val, base, len, M64]
    all_goals omega
  · simp [outs]
  · simp [fixed]
  · simp [show (order arm).bounds = [("a1_len",513)] from rfl, lenReg, len]; omega
  · simp [order]
  · simp [Contract.tableAt, fixed]
  · simp [order]
  · simp [order]
  · simp [arrays]
  · simp [order]
  · intro a b g member _ u l v m left right i hi j hj
    change (a,b,g) ∈ [("a0","a1",1)] at member
    cases List.mem_singleton.mp member
    rw [write] at left
    rw [read] at right
    cases left
    cases right
    simp only [Nat.div_one]; omega
  · simp [order]

def Observed (arm : Bool) (s t : State) (size : Nat) (bytes : List Nat) : Prop :=
  t.reg 0 = size ∧ size ≤ bad ∧ bytes.length = 256 ∧
  (∀ k (h : k < bytes.length), (t.mem (s.reg (dst arm) + k)).val = bytes[k]) ∧
    ∀ a, (order arm).inFrame s a = false → (order arm).inOut s a = false → t.mem a = s.mem a

private theorem extract (matchesOrder : Matches ds) (post : (order arm).post ds s t)
    (given : (order arm).env s = inputs n x) :
    Observed arm s t.plain (fileSize n x) (pathname n x) := by
  have ret := post.2.2.2.2.1 result rfl
  have bound := post.2.2.2.2.2.2.2.2.1.2 8589934593 rfl
  have same : (order arm).retReg = 0 := by cases arm <;> rfl
  rw [same, given] at ret
  rw [same] at bound
  have pre : (order arm).preVals ds s := by
    simp [Contract.preVals, show (order arm).valArrays = [] by cases arm <;> rfl]
  obtain ⟨r,m,a,b,bs,atR,lo,hi,vals,_,length,_,wrote⟩ :=
    (post.2.2.2.2.2.2.1 pre).1 writePath (by simp [order])
  rw [outs] at atR
  cases List.mem_singleton.mp atR
  have left : a = 0 := Val.int.inj (lo.unique (Value.num (by decide)))
  have right : b = 256 := Val.int.inj (hi.unique (Value.num (by decide)))
  subst a; subst b
  change Value ds ((order arm).env s) path (.bytes bs) at vals
  rw [given] at vals
  have buf : Meaning.Buf ds (inputs n x) (.name "a1") x n := Value.name rfl
  have number : t.reg 0 = fileSize n x :=
    Int.ofNat_inj.mp (Val.int.inj (ret.unique (Meaning.sizeValue matchesOrder buf)))
  have dest := SoundExec.val_bytes_inj (vals.unique (Meaning.pathValue matchesOrder buf))
  subst bs
  exact ⟨number,by unfold bad; omega,by omega,wrote,post.2.2.2.1⟩

/-- A documented layout works for every input. Every execution, including
one with different legal addresses or initial output bytes, gives the same
answer. The right side mentions neither a supplier nor its definitions. -/
def ReadsTar (w : List Program) (arm : Bool) (p : Program) : Prop :=
  ∀ n (x : Header), n ≤ 512 →
    let first := start arm p n x
    (order arm).pre p first ∧ (order arm).clear w [] first ∧ (order arm).env first = inputs n x ∧
    (∃ t, EndsP w p first.plain t) ∧
    ∀ s t, (order arm).clear w [] s → (order arm).pre p s → (order arm).env s = inputs n x →
      EndsP w p s.plain t → Observed arm s t (fileSize n x) (pathname n x)

theorem meaning (matchesOrder : Matches ds) (lib : Library ds w arm p) : ReadsTar w arm p := by
  intro n x small
  refine ⟨legal lib.fit small,clear lib.low,env arm p n x,?_,?_⟩
  · obtain ⟨t, _, done⟩ := Reduction.returns
      (lib.meet (start arm p n x) (by simp [Loaded]) (clear lib.low) (legal lib.fit small))
    exact ⟨t.plain, done⟩
  · intro s t safe admitted given exec
    obtain ⟨t', h, rfl⟩ := runsPlain_endsP (lib.meet s (by simp [Loaded]) safe admitted) exec
    exact extract matchesOrder h given

#print axioms Tar.meaning

open Substitution

private def name := "ode_x5w2xjlt3kjw3tmt5qzxhsze7nvglwyqtv4mli5ptea2ogoqwcjq"

private def located (w : List Program) (f : Fn) : Bool :=
  match findProgram w f.name with
  | none => false
  | some p => decide (p.code = f.code) && p.code.all (fun i => decide (p.base + i.2.next < M64))

private theorem linked {w : List Program} {fs : List Fn}
    (check : fs.all (located w) = true) : Linked w fs := by
  intro f hf
  have h := List.all_eq_true.mp check f hf
  unfold located at h
  cases eq : findProgram w f.name with
  | none => simp [eq] at h
  | some p =>
    simp only [eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, rfl, h.1, fun i hi => of_decide_eq_true (List.all_eq_true.mp h.2 i hi)⟩

private def low (w : List Program) : Bool :=
  w.all fun p => p.code.all fun i => decide (p.base + i.2.next ≤ 8192)

private theorem below {w : List Program} (h : low w = true) : Fits w :=
  fun p hp i hi => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) i hi)

/-- Only a complete supplier and the exact client functions that were
checked early. The job includes every instruction, obligation and proof item. -/
def Certified (ds : List Def) (w : List Program) (arm : Bool) (fs : List Fn) : Prop :=
  verdictAll [] ds fs = none ∧ ∃ p, findProgram w name = some p ∧ Library ds w arm p ∧ ReadsTar w arm p

theorem certify {ds : List Def} {w : List Program} {fs client : List Fn} {arm : Bool}
    {needed supplied entry : Fn}
    (spec : Matches ds)
    (early : verdictFrom [] ds [(needed.name,needed.contract)] client = none)
    (proof : verdictAll [] ds [supplied] = none)
    (bind : (supplied.name,supplied.contract) = (needed.name,needed.contract))
    (same : fs = supplied :: client) (placed : Linked w fs) (layout : Fits w)
    (last : fs.getLast? = some entry) (who : entry.name = name) (ask : entry.contract = order arm) :
    Certified ds w arm fs := by
  have complete := deliver w [] ds _ [supplied] client fs early proof (by simp [exportsOf,bind]) same placed
  have mem := List.mem_of_getLast? last
  obtain ⟨p,find,meet,trace⟩ := complete.2 entry mem
  obtain ⟨q,found,_,fit⟩ := placed entry mem
  rw [find] at found; cases found
  rw [ask] at meet trace
  rw [who] at find
  have lib : Library ds w arm p := ⟨fit,layout,meet,trace⟩
  exact ⟨complete.1, p,find,lib,meaning spec lib⟩

#print axioms Tar.certify

/-- Carry the proof of each successful test to the next step. -/
private def confirm (claim : Prop) [Decidable claim] (why : String) : Except String (PLift claim) :=
  if h : claim then .ok ⟨h⟩ else .error why

private def applyTo (arm : Bool) (world : List Program) (before after : Job) :
    Except String (PLift (Certified after.defs world arm after.fns)) := do
  let ds := after.defs
  let pending :: client := before.fns | throw "no premise"
  let supplied :: _ := after.fns | throw "no delivery"
  let some entry := after.fns.getLast? | throw "no entry"
  unless pending.code.isEmpty && pending.proof.isEmpty && pending.checks.isEmpty && pending.places.isEmpty &&
      !before.sections.contains pending.name && !client.isEmpty && !supplied.code.isEmpty &&
      before.pieces.isEmpty && after.pieces.isEmpty do throw "expected one premise and no data pieces"
  { before with fns := client }.checkSections none
  after.checkSections none
  unless before.defs = ds do throw "definitions"
  let ⟨spec⟩ ← confirm (Matches ds) "meaning"
  let ⟨early⟩ ← confirm (verdictFrom [] ds [(pending.name,pending.contract)] client = none) "premise"
  let ⟨same⟩ ← confirm (after.fns = supplied :: client) "client"
  let ⟨bind⟩ ← confirm ((supplied.name,supplied.contract) = (pending.name,pending.contract)) "promise"
  let ⟨shape⟩ ← confirm (after.fns.getLast? = some entry ∧ entry.name = name ∧ entry.contract = order arm) "order"
  let ⟨link⟩ ← confirm (after.fns.all (located world) = true ∧ low world = true) "placement"
  let ⟨yes⟩ ← confirm (verdictAll [] ds [supplied] = none) "supplier"
  return ⟨certify spec early yes bind same (linked link.1) (below link.2) shape.1 shape.2.1 shape.2.2⟩

/-- Test only: compare the two snapshots decoded by the driver. The ordinary
object audit, with no pending declarations, is required separately. -/
private def trial (arm : Bool) (tab : MachineTable) (dir label : String) (offsets : List Nat) : IO Unit := do
  let read (which : String) := do
    let stem := dir ++ "/" ++ label ++ "-" ++ which
    IO.ofExcept (← Job.readPair tab (stem ++ ".st") (stem ++ ".items"))
  let before ← read "before"
  let after ← read "after"
  unless after.fns.length == offsets.length do throw (IO.userError "wrong number of offsets")
  let world := List.zipWith place after.fns offsets
  match applyTo arm world before after with
  | .ok _ => IO.println s!"CLOSED {label}"
  | .error why => IO.println s!"STOP {label} {why}"

end Tar

def main (args : List String) : IO UInt32 := do
  let dir :: x86 :: arm :: cases := args | return 2
  let tx ← IO.ofExcept (Ode.readTable (← IO.FS.readFile x86))
  let ta ← IO.ofExcept (Ode.readTable (← IO.FS.readFile arm))
  if cases.isEmpty then return 2
  for item in cases do
    let [isa,label,placement] := item.splitOn ":" | return 2
    let some offsets := (placement.splitOn ",").mapM String.toNat? | return 2
    match isa with
    | "arm64" => Tar.trial true ta dir label offsets
    | "x86_64" => Tar.trial false tx dir label offsets
    | _ => return 2
  return 0
