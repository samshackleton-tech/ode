import Contract
/-!
# Static Linux Executable Process & Minimal I/O Semantics

Operational semantics for standalone static Linux ELF64 executables on x86-64 and AArch64 with zero libc,
issuing only `read(0, ...)`, `write(1, ...)`, and `exit_group(...)`.

Pure library functions (`Meets` in `Contract.lean`) remain intact and provably syscall-free: `execStmt`
returns `none` on `Stmt.syscall`. An executable's entry point `_start` runs under `RunsExec`, which steps
pure instructions via `exec`, calls verified pure functions via `RunsPlain` without changing `IoState`,
and handles exactly the three permitted Linux system calls across all legal kernel outcomes (short reads,
short writes, EOF, and negative error returns).
-/
namespace Ode

/-- The external I/O state of a running static Linux executable. -/
structure IoState where
  stdin  : List Byte      -- remaining bytes of stdin (head is the next byte to read)
  stdout : List Byte      -- bytes written to stdout so far (oldest first)
  failed : Bool := false  -- true iff the kernel returned a negative errno from read or write

/-- Write a list of bytes sequentially into memory starting at address `a`. -/
def storeBytes (mem : Nat → Byte) (a : Nat) : List Byte → Nat → Byte
  | [], x => mem x
  | b :: bs, x => if x = a then b else storeBytes mem (a + 1) bs x

/-- Read `n` consecutive bytes from memory starting at address `a`. -/
def loadBytes (mem : Nat → Byte) (a : Nat) : Nat → List Byte
  | 0 => []
  | n + 1 => mem a :: loadBytes mem (a + 1) n

theorem storeBytes_out (mem : Nat → Byte) (a : Nat) :
    ∀ (bs : List Byte) (x : Nat), (x < a ∨ a + bs.length ≤ x) → storeBytes mem a bs x = mem x
  | [], _, _ => rfl
  | _ :: bs, x, hx => by
    simp only [storeBytes, List.length_cons] at hx ⊢
    have hne : x ≠ a := by omega
    rw [if_neg hne]
    exact storeBytes_out mem (a + 1) bs x (by omega)

theorem storeBytes_in (mem : Nat → Byte) (a : Nat) :
    ∀ (bs : List Byte) (k : Nat) (hk : k < bs.length), storeBytes mem a bs (a + k) = bs[k]
  | b :: bs, 0, _ => by simp [storeBytes]
  | b :: bs, k + 1, hk => by
    simp only [storeBytes]
    have hne : a + (k + 1) ≠ a := by omega
    rw [if_neg hne, show a + (k + 1) = (a + 1) + k by omega]
    exact storeBytes_in mem (a + 1) bs k (by simpa using hk)

theorem loadBytes_length (mem : Nat → Byte) : ∀ (a n : Nat), (loadBytes mem a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [loadBytes, loadBytes_length mem (a + 1) n]

theorem loadBytes_getElem (mem : Nat → Byte) :
    ∀ (a n k : Nat) (hk : k < n), (loadBytes mem a n)[k]'(by rw [loadBytes_length]; exact hk) = mem (a + k)
  | a, _ + 1, 0, _ => by simp [loadBytes]
  | a, n + 1, k + 1, hk => by
    simp only [loadBytes, List.getElem_cons_succ]
    rw [show a + (k + 1) = (a + 1) + k by omega]
    exact loadBytes_getElem mem (a + 1) n k (by omega)

/-! ## Linux Syscall Register ABI (x86-64 and AArch64) -/

/-- Register holding the Linux syscall number (`rax` = 0 on x86-64, `x8` = 8 on AArch64). -/
def sysNrReg (arm : Bool) : Nat := if arm then 8 else 0

/-- Register holding syscall argument 0 (`rdi` = 7 on x86-64, `x0` = 0 on AArch64). -/
def sysArg0 (arm : Bool) : Nat := if arm then 0 else 7

/-- Register holding syscall argument 1 (`rsi` = 6 on x86-64, `x1` = 1 on AArch64). -/
def sysArg1 (arm : Bool) : Nat := if arm then 1 else 6

/-- Register holding syscall argument 2 (`rdx` = 2 on x86-64, `x2` = 2 on AArch64). -/
def sysArg2 (arm : Bool) : Nat := 2

/-- Register receiving the Linux syscall return value (`rax` = 0 on x86-64, `x0` = 0 on AArch64). -/
def sysRetReg (_arm : Bool) : Nat := 0

/-- Linux `SYS_read` number (`0` on x86-64, `63` on AArch64). -/
def sysReadNr (arm : Bool) : Nat := if arm then 63 else 0

/-- Linux `SYS_write` number (`1` on x86-64, `64` on AArch64). -/
def sysWriteNr (arm : Bool) : Nat := if arm then 64 else 1

/-- Linux `SYS_exit_group` number (`231` on x86-64, `94` on AArch64). -/
def sysExitGroupNr (arm : Bool) : Nat := if arm then 94 else 231

/-- Machine state immediately after a returning Linux system call (`read` or `write`):
advances `rip` to `p.base + i.next`, installs `mem'` and return value `ret % M64`,
sets flags arbitrarily from `u`, and on x86-64 clobbers `rcx` (1) and `r11` (11). -/
def afterSyscall (arm : Bool) (p : Program) (i : Instr) (s : State) (mem' : Nat → Byte)
    (ret : Nat) (u : Nat → Nat) : State :=
  { s with
    reg := fun r =>
      if r = sysRetReg arm then ret % M64
      else if !arm && r = 1 then u 2 % M64
      else if !arm && r = 11 then u 3 % M64
      else s.reg r
    zf := u 0 != 0
    cf := u 1 != 0
    mem := mem'
    rip := p.base + i.next }

/-! ## Executable Permissions, Entry, and Operational Semantics -/

/-- Whether address `a` lies inside the executable's declared stack frame `[sp - stack, sp)`. -/
def inExecFrame (stack : Nat) (s : State) (a : Nat) : Bool :=
  s.reg RSP - stack ≤ a && a < s.reg RSP

/-- Permissions of a static Linux executable at entry: read stack and read-only data; write only stack. -/
def execPerm (stack : Nat) (pieces : List Piece) (s : State) : Perm where
  read a := inExecFrame stack s a || inPieces pieces s a
  write a := inExecFrame stack s a

/-- The executable's writable stack does not overlap loaded code or read-only data. -/
def ExecClear (world : List Program) (pieces : List Piece) (stack : Nat) (s : State) : Prop :=
  ∀ a, Fixed world pieces s a → inExecFrame stack s a = false

/-- Linux ELF64 process entry conditions at `_start` (`e_entry = p.base`). -/
def ExecEntry (stack : Nat) (p : Program) (s : State) : Prop :=
  s.rip = p.base ∧ (∀ r, s.reg r < M64) ∧
  stack ≤ s.reg RSP ∧ s.reg RSP < M64 ∧ s.reg RSP % 16 = 0 ∧ p.fits

/-- Execution of a static Linux executable entry function `p` from `(s, io)` until `exit_group`,
satisfying `Q exitCode finalIo` across all legal nondeterministic machine and kernel outcomes. -/
inductive RunsExec (world : List Program) (pieces : List Piece) (arm : Bool) :
    Perm → Program → (Nat → IoState → Prop) → State → IoState → Prop where
  | step (perm : Perm) (p : Program) (Q : Nat → IoState → Prop) (s : State) (io : IoState) (i : Instr) :
      p.fetch s.rip = some i →
      (∀ u, exec perm p i u s ≠ none) →
      (∀ u s', exec perm p i u s = some (.returned s') → False) →
      (∀ u s', exec perm p i u s = some (.next s') → RunsExec world pieces arm perm p Q s' io) →
      RunsExec world pieces arm perm p Q s io
  | call (perm : Perm) (p : Program) (Q : Nat → IoState → Prop) (s : State) (io : IoState) (i : Instr)
      (name : String) (q : Program) (inner : Perm) (R : State → Prop) (kept : List Nat) :
      p.fetch s.rip = some i → callTarget i = some name → findProgram world name = some q →
      (callLink i = none → 8 ≤ s.reg RSP ∧ allowed perm.write (s.reg RSP - 8) 8 = true) →
      (∀ a, inner.read a = true → perm.read a = true) → (∀ a, inner.write a = true → perm.write a = true) →
      RunsPlain world inner q R (afterCall p q i s) →
      (∀ s', R s' → ∀ r ∈ kept, s'.reg r = s.reg r) →
      (∀ s', R s' → RunsExec world pieces arm perm p Q (backFrom kept s s') io) →
      RunsExec world pieces arm perm p Q s io
  | sysRead (perm : Perm) (p : Program) (Q : Nat → IoState → Prop) (s : State) (io : IoState) (i : Instr) :
      p.fetch s.rip = some i → i.effect = [.syscall] →
      s.reg (sysNrReg arm) = sysReadNr arm → s.reg (sysArg0 arm) = 0 →
      s.reg (sysArg1 arm) + s.reg (sysArg2 arm) ≤ M64 →
      allowed perm.write (s.reg (sysArg1 arm)) (s.reg (sysArg2 arm)) = true →
      ((io.stdin = [] ∨ s.reg (sysArg2 arm) = 0) →
        ∀ u, RunsExec world pieces arm perm p Q (afterSyscall arm p i s s.mem 0 u) io) →
      (io.stdin ≠ [] → 0 < s.reg (sysArg2 arm) →
        ∀ k, 1 ≤ k → k ≤ min (s.reg (sysArg2 arm)) io.stdin.length →
          ∀ u, RunsExec world pieces arm perm p Q
            (afterSyscall arm p i s (storeBytes s.mem (s.reg (sysArg1 arm)) (io.stdin.take k)) k u)
            { io with stdin := io.stdin.drop k }) →
      (∀ e, 1 ≤ e → e ≤ 4095 →
        ∀ errMem : Nat → Byte,
          (∀ x, x < s.reg (sysArg1 arm) ∨ s.reg (sysArg1 arm) + s.reg (sysArg2 arm) ≤ x → errMem x = s.mem x) →
          ∀ u, RunsExec world pieces arm perm p Q
            (afterSyscall arm p i s errMem (M64 - e) u) { io with failed := true }) →
      RunsExec world pieces arm perm p Q s io
  | sysWrite (perm : Perm) (p : Program) (Q : Nat → IoState → Prop) (s : State) (io : IoState) (i : Instr) :
      p.fetch s.rip = some i → i.effect = [.syscall] →
      s.reg (sysNrReg arm) = sysWriteNr arm → s.reg (sysArg0 arm) = 1 →
      s.reg (sysArg1 arm) + s.reg (sysArg2 arm) ≤ M64 →
      allowed perm.read (s.reg (sysArg1 arm)) (s.reg (sysArg2 arm)) = true →
      (s.reg (sysArg2 arm) = 0 →
        ∀ u, RunsExec world pieces arm perm p Q (afterSyscall arm p i s s.mem 0 u) io) →
      (0 < s.reg (sysArg2 arm) →
        ∀ k, 1 ≤ k → k ≤ s.reg (sysArg2 arm) →
          ∀ u, RunsExec world pieces arm perm p Q
            (afterSyscall arm p i s s.mem k u)
            { io with stdout := io.stdout ++ loadBytes s.mem (s.reg (sysArg1 arm)) k }) →
      (∀ e, 1 ≤ e → e ≤ 4095 →
        ∀ u, RunsExec world pieces arm perm p Q
          (afterSyscall arm p i s s.mem (M64 - e) u) { io with failed := true }) →
      RunsExec world pieces arm perm p Q s io
  | sysExit (perm : Perm) (p : Program) (Q : Nat → IoState → Prop) (s : State) (io : IoState) (i : Instr) :
      p.fetch s.rip = some i → i.effect = [.syscall] →
      s.reg (sysNrReg arm) = sysExitGroupNr arm →
      Q (s.reg (sysArg0 arm) % 256) io →
      RunsExec world pieces arm perm p Q s io

/-- Specification of a standalone `stdin`-to-`stdout` Linux executable. -/
structure ExecSpec where
  arm64 : Bool := false
  stack : Nat := 0
  maxStdin : Option Nat := none
  outExpr : SExpr
  needs : List String := []

/-- Executable postcondition: when no kernel I/O error occurred, the process exits `0`, has consumed all
of `stdin`, and has written `spec.outExpr` applied to `input` onto `stdout`; when a kernel I/O error
occurred, the process exits with a nonzero status in `[1, 255]`. -/
def ExecPost (spec : ExecSpec) (defs : List Def) (input : List Byte) (code : Nat) (io : IoState) : Prop :=
  if io.failed then 1 ≤ code ∧ code < 256
  else code = 0 ∧ io.stdin = [] ∧
    ∃ out : List Nat,
      Value defs [("stdin", .bytes (input.map (·.val)))] spec.outExpr (.bytes out) ∧
      io.stdout.map (·.val) = out

/-- An executable entry function `p` meets `spec` (with pure helpers in `world` and read-only data
`pieces`) if, from every legal Linux entry state and every finite input respecting `spec.maxStdin`,
it runs under `RunsExec` to `ExecPost`. -/
def MeetsExec (world : List Program) (pieces : List Piece) (spec : ExecSpec) (defs : List Def)
    (p : Program) : Prop :=
  ∀ (input : List Byte) (s : State),
    (∀ m, spec.maxStdin = some m → input.length ≤ m) →
    Loaded pieces s →
    ExecClear world pieces spec.stack s →
    ExecEntry spec.stack p s →
    RunsExec world pieces spec.arm64 (execPerm spec.stack pieces s) p
      (ExecPost spec defs input) s { stdin := input, stdout := [], failed := false }

/-! ## Structural Properties -/

/-- No pure instruction step can execute a `Stmt.syscall`. -/
theorem pure_no_syscall {perm : Perm} {p : Program} {i : Instr} {u : Nat → Nat} {s : State} {o : Outcome}
    (heff : i.effect = [.syscall]) (h : exec perm p i u s = some o) : False := by
  simp [exec, heff, execAll, execStmt] at h

/-- When no kernel I/O error occurred, `ExecPost` forces exit code `0` and complete consumption of `stdin`. -/
theorem execPost_no_fake_error {spec : ExecSpec} {defs : List Def} {input rem out : List Byte} {code : Nat}
    (h : ExecPost spec defs input code { stdin := rem, stdout := out, failed := false }) :
    code = 0 ∧ rem = [] := by
  simp only [ExecPost, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.1, h.2.1⟩

/-- Postcondition monotonicity for `RunsExec`. -/
theorem RunsExec.weaken {world : List Program} {pieces : List Piece} {arm : Bool} {perm : Perm}
    {p : Program} {Q Q' : Nat → IoState → Prop} {s : State} {io : IoState}
    (hw : ∀ c io', Q c io' → Q' c io') (h : RunsExec world pieces arm perm p Q s io) :
    RunsExec world pieces arm perm p Q' s io := by
  induction h with
  | step s io i hf hn hnr _ ih =>
    exact RunsExec.step perm p Q' s io i hf hn hnr (fun u s' hx => ih u s' hx)
  | call s io i name q inner R kept hf hc hq hsp hir hiw hr hk _ ih =>
    exact RunsExec.call perm p Q' s io i name q inner R kept hf hc hq hsp hir hiw hr hk (fun s' hR => ih s' hR)
  | sysRead s io i hf he hnr ha0 hfit hal _ _ _ ih0 ihk ihe =>
    exact RunsExec.sysRead perm p Q' s io i hf he hnr ha0 hfit hal
      (fun h0 u => ih0 h0 u) (fun hne hl k hk1 hkm u => ihk hne hl k hk1 hkm u)
      (fun e he1 he2 em hem u => ihe e he1 he2 em hem u)
  | sysWrite s io i hf he hnr ha0 hfit hal _ _ _ ih0 ihk ihe =>
    exact RunsExec.sysWrite perm p Q' s io i hf he hnr ha0 hfit hal
      (fun h0 u => ih0 h0 u) (fun hl k hk1 hkm u => ihk hl k hk1 hkm u)
      (fun e he1 he2 u => ihe e he1 he2 u)
  | sysExit s io i hf he hnr hq =>
    exact RunsExec.sysExit perm p Q' s io i hf he hnr (hw _ _ hq)

/-- Any pure library function proved under `Meets` composes directly into `RunsExec.call`, preserving `io`. -/
theorem RunsExec.callMeets {world : List Program} {pieces : List Piece} {arm : Bool} {perm : Perm}
    {p q : Program} {Q : Nat → IoState → Prop} {s : State} {io : IoState} {i : Instr}
    {name : String} {c : Contract} {defs : List Def}
    (hfetch : p.fetch s.rip = some i)
    (hcall : callTarget i = some name)
    (hfind : findProgram world name = some q)
    (hsp : callLink i = none → 8 ≤ s.reg RSP ∧ allowed perm.write (s.reg RSP - 8) 8 = true)
    (hir : ∀ a, (c.perm pieces (afterCall p q i s)).read a = true → perm.read a = true)
    (hiw : ∀ a, (c.perm pieces (afterCall p q i s)).write a = true → perm.write a = true)
    (hmeets : Meets world pieces c defs q)
    (hloaded : Loaded pieces (afterCall p q i s))
    (hclear : c.clear world pieces (afterCall p q i s))
    (hpre : c.pre q (afterCall p q i s))
    (hkept : ∀ r ∈ c.keeps, (afterCall p q i s).reg r = s.reg r)
    (hcont : ∀ s', c.post defs (afterCall p q i s) s' →
      RunsExec world pieces arm perm p Q (backFrom c.keeps s s') io) :
    RunsExec world pieces arm perm p Q s io :=
  RunsExec.call perm p Q s io i name q (c.perm pieces (afterCall p q i s))
    (c.post defs (afterCall p q i s)) c.keeps
    hfetch hcall hfind hsp hir hiw
    (hmeets (afterCall p q i s) hloaded hclear hpre)
    (fun _ hpost r hr => (hpost.2.2.1 r hr).trans (hkept r hr))
    hcont

end Ode
