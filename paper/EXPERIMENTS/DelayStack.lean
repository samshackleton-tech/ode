import DelayMiddle

/-! Account for the stack instructions and their trace events. -/
namespace DelayStack
open Ode CallRuns DelayCode DelayMiddle

variable {p : Program} {perm : Perm} {s : State} {u : Nat → Nat}

def touch (s : State) (a : Nat) := { s with trace := s.trace ++ [(a, 8)] }

def storeAt (p : Program) (n : Nat) (s : State) (a v : Nat) :=
  touch { seen p n s with mem := store s.mem a v 8 } a

def fetchAt (p : Program) (n : Nat) (s : State) (r a : Nat) :=
  touch (write p n s r (load s.mem a 8)) a

private theorem next {t : State} {i : Instr} (pc : t.rip = p.base+i.next)
    (did : execP perm p i u s.plain = some (.next t)) : advance p perm i s u = some t := by
  unfold advance; rw [did]; exact ite_eq_left pc

private theorem sp : regIndex "sp" = some RSP := rfl
private theorem x30 : regIndex "x30" = some LINK := rfl
private theorem x19 : regIndex "x19" = some 19 := rfl
private theorem rsp : regIndex "rsp" = some RSP := rfl
private theorem rbx : regIndex "rbx" = some 3 := rfl
private theorem zero : readInt "0x0" = some 0 := by decide
private theorem eight : readInt "0x8" = some 8 := by decide

private theorem offset {a off : Nat} (h : a + off < M64) : (↑off % (M64 : Int)).toNat = off := by
  rw [← Int.natCast_emod, Nat.mod_eq_of_lt (by omega : off < M64), Int.toNat_natCast]

private theorem save {r k : String} {reg off n : Nat}
    (num : regIndex r = some reg) (lit : readInt k = some (off : Int))
    (al : s.reg RSP % 16 = 0) (lo : s.reg RSP + off < M64)
    (ok : allowed perm.write (s.reg RSP+off) 8 = true) :
    advance p perm (spill r k n) s u = some (storeAt p n s (s.reg RSP+off) (s.reg reg)) := by
  apply next rfl
  simp [spill, cell, execP, execAllP, execStmt, isUnknown, value, values, prim, memSize,
    isNumberLetter, flagVal, List.lookup, sp, num, lit, offset lo, al, ok, Nat.mod_eq_of_lt lo,
    regOf, isRegisterLetter, notedP, storeAt, touch, seen, State.plain, observed,
    touchedAll, touched, addrOf, sumList, memWidth, placeWidth, stmtParts]

private theorem restoreCell {r k : String} {reg off n : Nat}
    (num : regIndex r = some reg) (lit : readInt k = some (off : Int))
    (al : s.reg RSP % 16 = 0) (lo : s.reg RSP + off < M64)
    (ok : allowed perm.read (s.reg RSP+off) 8 = true) :
    advance p perm (reload r k n) s u = some (fetchAt p n s reg (s.reg RSP+off)) := by
  apply next rfl
  simp [reload, cell, execP, execAllP, execStmt, isUnknown, value, values, prim, memSize,
    isNumberLetter, flagVal, List.lookup, sp, num, lit, offset lo, al, ok, Nat.mod_eq_of_lt lo,
    regOf, isRegisterLetter, notedP, fetchAt, touch, write, setReg, seen, State.plain, observed,
    touchedAll, touched, addrOf, sumList, memWidth, stmtParts]

private theorem lower {sp : Nat} (small : sp < M64) (room : 8 ≤ sp) :
    (sp + (M64 - 8 % M64)) % M64 = sp-8 := by
  have h := subtract small room
  rwa [diff, Nat.mod_mod] at h

section
variable (stackReg : regIndex "rsp" = some RSP)
include stackReg

private theorem x0 (lo : s.reg RSP < M64) (room : 8 ≤ s.reg RSP)
    (ok : allowed perm.write (s.reg RSP-8) 8 = true) :
    advance p perm push s u =
      some (setReg (storeAt p 1 s (s.reg RSP-8) (s.reg 3)) RSP (s.reg RSP-8)) := by
  apply next rfl
  have reduce := lower lo room
  have addr := Nat.mod_eq_of_lt (by omega : s.reg RSP - 8 < M64)
  simp [push, execP, execAllP, execStmt, isUnknown, value, values, prim, memSize,
    isNumberLetter, flagVal, List.lookup, stackReg, rbx, ok, addr, reduce, show 3 ≠ RSP by decide,
    regOf, isRegisterLetter, notedP, storeAt, touch, setReg, seen, State.plain, observed,
    touchedAll, touched, addrOf, sumList, memWidth, placeWidth, stmtParts]

private theorem x57 (lo : s.reg RSP < M64) (ok : allowed perm.read (s.reg RSP) 8 = true) :
    advance p perm DelayCode.pop s u =
      some (setReg (fetchAt p 58 s 3 (s.reg RSP)) RSP (s.reg RSP+8)) := by
  apply next rfl
  simp [DelayCode.pop, execP, execAllP, execStmt, isUnknown, value, values, prim, memSize,
    isNumberLetter, flagVal, List.lookup, stackReg, rbx, ok, Nat.mod_eq_of_lt lo, show RSP ≠ 3 by decide,
    regOf, isRegisterLetter, notedP, fetchAt, touch, write, setReg, seen, State.plain, observed,
    touchedAll, touched, addrOf, sumList, memWidth, stmtParts]

end

private theorem x1 : advance p perm (move "rbx" "rdi" 4) s u =
    some (write p 4 s 3 (s.reg 7)) := simple rfl rfl

private theorem x4 : advance p perm (move "rdi" "rbx" 7) s u =
    some (write p 7 s 7 (s.reg 3)) := simple rfl rfl

private theorem a12 : advance p perm (move "x19" "x0" 16) s u =
    some (write p 16 s 19 (s.reg 0)) := simple rfl rfl

private theorem a16 : advance p perm (move "x0" "x19" 20) s u =
    some (write p 20 s 0 (s.reg 19)) := simple rfl rfl

private def lowered (p : Program) (s : State) : State :=
  { seen p 4 s with reg := fun j => if j = RSP then s.reg RSP - 16 else s.reg j }

private theorem a0 (lo : s.reg RSP < M64) (room : 16 ≤ s.reg RSP) :
    advance p perm (adjust "sub64" 4) s u = some (lowered p s) := by
  have e : advance p perm (adjust "sub64" 4) s u =
      some (write p 4 s RSP (diff (s.reg RSP) 16)) := simple rfl rfl
  rw [e]
  simp only [lowered, write, setReg, subtract lo room]
  rfl

private theorem a72 : advance p perm (adjust "add64" 76) s u =
    some (write p 76 s RSP ((s.reg RSP + 16) % M64)) := simple rfl rfl

variable {arm : Bool}

abbrev space (arm : Bool) (s : State) := (DelayCaller.wait arm).perm [] s

theorem room (pre : (DelayCaller.wait arm).pre p s) : 32 ≤ s.reg RSP := pre.2.2.1

theorem slot (arm : Bool) {a : Nat}
    (lo : s.reg RSP - 32 ≤ a) (hi : a+8 ≤ s.reg RSP) :
    allowed (space arm s).read a 8 = true ∧ allowed (space arm s).write a 8 = true := by
  have inside (b : Nat) (le : a ≤ b) (lt : b < a+8) : (DelayCaller.wait arm).inFrame s b = true := by
    change (decide (s.reg RSP - 32 ≤ b) && decide (b < s.reg RSP)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  constructor <;> apply allowed_of <;> intro b le lt <;> simp [space, Contract.perm, inside b le lt]

theorem lowerAligned (pre : (DelayCaller.wait true).pre p s) : (s.reg RSP - 16) % 16 = 0 := by
  have := room pre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, al, _⟩ := pre
  change s.reg RSP % 16 = 0 at al
  omega

/-- Saving and restoring registers needs only the top sixteen bytes of
the caller's frame. The counter can use the next sixteen. -/
def Top (s : State) (grant : Nat → Bool) :=
  ∀ a, s.reg RSP - 16 ≤ a → a+8 ≤ s.reg RSP → allowed grant a 8 = true

theorem access (arm : Bool) (s : State) :
    Top s (space arm s).read ∧ Top s (space arm s).write := by
  constructor
  · intro a low high; exact (slot (s := s) (a := a) arm (by omega) (by omega)).1
  · intro a low high; exact (slot (s := s) (a := a) arm (by omega) (by omega)).2

open CallGuard (arg)

def level (arm : Bool) (s : State) := s.reg RSP - (if arm then 16 else 8)

def savedBytes (arm : Bool) (s : State) :=
  let mem := if arm then store s.mem (s.reg RSP-16) (s.reg LINK) 8 else s.mem
  store mem (s.reg RSP-8) (s.reg (saved arm)) 8

def firstEvents (p : Program) (arm : Bool) (sp : Nat) : List (Nat × Nat) :=
  let b := p.base
  if arm then [(b,0), (b+4,0), (sp-16,8), (b+8,0), (sp-8,8), (b+12,0), (b+16,0)]
  else [(b,0), (sp-8,8), (b+1,0), (b+4,0)]

/-- At the call the ordinary argument register and a preserved register
both hold the input. Its predecessor in the latter register is on the stack. -/
def before (p : Program) (arm : Bool) (s : State) : State :=
  { s.plain with
    reg := fun j => if j = saved arm then s.reg (arg arm) else if j = RSP then level arm s else s.reg j
    rip := p.base + site arm
    mem := savedBytes arm s
    trace := s.trace ++ firstEvents p arm (s.reg RSP) }

theorem opening (pre : (DelayCaller.wait arm).pre p s) (grant : Top s perm.write) (us : Choices) :
    line p perm (front arm) s us = some (before p arm s) := by
  have pc := pre.1
  have low := room pre
  have hi := pre.2.1 RSP
  have top := Nat.mod_eq_of_lt (by omega : s.reg RSP-8 < M64)
  have avail := grant (s.reg RSP-8) (by omega) (by omega)
  cases arm
  · have step := x0 rsp (p := p) (u := us 0) hi (by omega) avail
    simp only [front, Bool.false_eq_true, ↓reduceIte, line, Option.bind_some, step, x1, x4]
    have input := Nat.mod_eq_of_lt (pre.2.1 7)
    simp [write, setReg, seen, State.plain, storeAt, touch, before, savedBytes, saved,
      pc, level, site, arg, firstEvents, input, top, show 7 ≠ RSP by decide]
    funext j
    by_cases h : j = 7 <;> simp [h, RSP]
  · let a := lowered p s
    let b := storeAt p 8 a (a.reg RSP) (a.reg LINK)
    have al := lowerAligned pre
    have high : s.reg RSP - 16 < M64 := by omega
    have put := grant (s.reg RSP-16) (by omega) (by omega)
    have plus : s.reg RSP - 16 + 8 = s.reg RSP - 8 := by omega
    have w4 := save (u := us 1) (p := p) (n := 8) (s := a) (off := 0) x30 zero al high put
    have w8 := save (perm := perm) (u := us 2) (p := p) (n := 12) (s := b)
      (off := 8) x19 eight al (show s.reg RSP-16+8 < M64 by omega) (by rw [← plus] at avail; exact avail)
    have begin := a0 (p := p) (perm := perm) (u := us 0) hi (by omega)
    change advance _ _ _ s _ = some a at begin
    change advance _ _ _ a _ = some b at w4
    simp only [front, ↓reduceIte, line, Option.bind_some, begin, w4, w8, a12, a16, Nat.reduceAdd]
    have input := Nat.mod_eq_of_lt (pre.2.1 0)
    simp [write, setReg, seen, State.plain, storeAt, touch, before, savedBytes, saved, a, b, lowered,
      pc, level, site, arg, firstEvents, input, plus, show 0 ≠ RSP by decide,
      show 19 ≠ RSP by decide, show LINK ≠ RSP by decide]
    funext j
    by_cases h : j = 0 <;> simp [h, RSP]

/-- The stack facts needed after the arithmetic. -/
structure Intact (arm : Bool) (s t : State) : Prop where
  sp : t.reg RSP = level arm s
  value : load t.mem (s.reg RSP-8) 8 = s.reg (saved arm)
  link : arm = true → load t.mem (s.reg RSP-16) 8 = s.reg LINK
  addr : arm = false → load t.mem (s.reg RSP) 8 = load s.mem (s.reg RSP) 8

def lastEvents (p : Program) (arm : Bool) (sp : Nat) : List (Nat × Nat) :=
  if arm then [(p.base+64,0), (sp-16,8), (p.base+68,0), (sp-8,8), (p.base+72,0)]
  else [(p.base+57,0), (sp-8,8)]

def regs (arm : Bool) (s t : State) (top : Nat) := fun j =>
  if j = RSP then top else if j = saved arm then s.reg (saved arm)
  else if arm ∧ j = LINK then s.reg LINK else t.reg j

def atReturn (p : Program) (arm : Bool) (s t : State) : State :=
  { t.plain with
    reg := regs arm s t (s.reg RSP)
    rip := p.base + last arm
    trace := t.trace ++ lastEvents p arm (s.reg RSP) }

variable {t : State}

theorem closing (pre : (DelayCaller.wait arm).pre p s) (pc : t.rip = p.base + restore arm)
    (stack : Intact arm s t) (grant : Top s perm.read) (us : Choices) :
    line p perm (back arm) t us = some (atReturn p arm s t) := by
  have low := room pre
  have hi := pre.2.1 RSP
  have avail := grant (s.reg RSP-8) (by omega) (by omega)
  have val := stack.value
  have bound := Nat.mod_eq_of_lt (pre.2.1 (saved arm))
  have top := Nat.mod_eq_of_lt hi
  cases arm
  · have position : t.reg RSP = s.reg RSP - 8 := stack.sp
    rw [← position] at avail
    have step := x57 rsp (s := t) (p := p) (u := us 0) (by omega) avail
    simp only [back, Bool.false_eq_true, ↓reduceIte, line, Option.bind_some, step]
    simp only [saved, Bool.false_eq_true, ↓reduceIte] at val bound
    simp [fetchAt, write, seen, touch, setReg, State.plain, atReturn, last,
      lastEvents, position, val, bound, pc, restore, Nat.sub_add_cancel (by omega : 8 ≤ s.reg RSP), top]
    funext k; simp [regs, saved]
  · have position : t.reg RSP = s.reg RSP - 16 := stack.sp
    have al : t.reg RSP % 16 = 0 := by rw [position]; exact lowerAligned pre
    have read := grant (t.reg RSP) (by omega) (by omega)
    let a := fetchAt p 68 t LINK (t.reg RSP)
    have plus : t.reg RSP+8 = s.reg RSP-8 := by omega
    have high : t.reg RSP+8 < M64 := by omega
    rw [← plus] at avail
    have r0 := restoreCell (u := us 0) (p := p) (n := 68) (s := t) (off := 0) x30 zero
      al (by omega) read
    change advance _ _ _ t _ = some a at r0
    have r8 := restoreCell (perm := perm) (u := us 1) (p := p) (n := 72) (s := a)
      (off := 8) x19 eight al high avail
    simp only [back, ↓reduceIte, line, Option.bind_some, r0, r8, a72, Nat.reduceAdd]
    simp only [saved, ↓reduceIte] at val bound
    have link := stack.link rfl
    have fits := Nat.mod_eq_of_lt (pre.2.1 LINK)
    simp [a, write, setReg, seen, fetchAt, touch, State.plain, atReturn, last,
      lastEvents, position, val, bound, pc, restore, show s.reg RSP-16+8 = s.reg RSP-8 by omega,
      Nat.sub_add_cancel (by omega : 16 ≤ s.reg RSP), top, link, fits,
      show RSP ≠ LINK by decide, show RSP ≠ 19 by decide]
    funext k; simp [regs, saved]

def exitEvents (p : Program) (arm : Bool) (sp : Nat) :=
  lastEvents p arm sp ++ [(p.base + last arm, 0)] ++ if arm then [] else [(sp, 8)]

def finish (p : Program) (arm : Bool) (s t : State) : State :=
  { t.plain with
    reg := regs arm s t (s.reg RSP + (DelayCaller.wait arm).slot)
    rip := (DelayCaller.wait arm).backTo s
    trace := t.trace ++ exitEvents p arm (s.reg RSP) }

theorem exits (pre : (DelayCaller.wait arm).pre p s) (stack : Intact arm s t) :
    execP (space arm s) p (leave arm) u (atReturn p arm s t).plain =
      some (.returned (finish p arm s t)) := by
  cases arm
  · have top : s.reg RSP + 8 < M64 := pre.2.2.2.1
    have sz : (DelayCaller.wait false).slot = 8 := rfl
    have allow : allowed (space false s).read (s.reg RSP) 8 = true := by
      apply allowed_of
      intro a low high
      simp [space, Contract.perm, sz, low, high]
    have addr : (DelayCaller.wait false).backTo s = load s.mem (s.reg RSP) 8 := rfl
    simp [leave, execP, execAllP, atReturn, regs, finish, exitEvents, setReg, State.plain,
      allow, Nat.mod_eq_of_lt top, sz, addr, stack.addr rfl]
    funext j; simp [regs, saved]
    simp (config := { contextual := true })
  · have sz : (DelayCaller.wait true).slot = 0 := rfl
    have addr : (DelayCaller.wait true).backTo s = s.reg LINK := rfl
    simp [leave, execP, execAllP, atReturn, regs, finish, exitEvents, State.plain,
      x30, sz, addr, show LINK ≠ RSP by decide, show LINK ≠ saved true by decide]

variable {w : List Program} {dep : String} {Q : State → Prop}

theorem complete (code : Parts p arm dep) (pre : (DelayCaller.wait arm).pre p s)
    (pc : t.rip = p.base + restore arm) (stack : Intact arm s t) (ok : Q (finish p arm s t)) :
    Run w (space arm s) p Q t := by
  apply segment (rows := back arm) (by rw [pc]; exact code.closing)
  intro us
  refine ⟨_, closing pre pc stack (access arm s).1 us, ?_⟩
  apply instruction (i := leave arm) code.ret
  exact fun _ => ⟨_, exits pre stack, ok⟩

end DelayStack

#print axioms DelayStack.slot
#print axioms DelayStack.access
#print axioms DelayStack.opening
#print axioms DelayStack.closing
#print axioms DelayStack.exits
#print axioms DelayStack.complete
