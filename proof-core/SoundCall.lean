import SoundPlace
import SoundList
/-!
# Why the verifier's yes is right, 7: a call, by the called function's contract

At a call the verifier shows what the called function's contract asks of its caller, and goes on from what
the contract leaves. Here: that the machine's call then goes as `Runs` says a call goes, given that the
called function meets that contract (`CalleesMeet`).
-/
namespace Ode
open Arithmetic

/-- The function meets its contract for all entry states whose recursion measure (when `bound = some (r, m)`)
is strictly below `m`. When `bound = none`, this is equivalent to `Meets`. -/
def MeetsBelow (world : List Program) (pieces : List Piece) (c : Contract) (defs : List Def) (p : Program)
    (bound : Option (Nat × Nat)) : Prop :=
  ∀ s, (∀ r m, bound = some (r, m) → s.reg r < m) →
    Loaded pieces s → c.clear world pieces s → c.pre p s → RunsPlain world (c.perm pieces s) p (c.post defs s) s

theorem Meets.below {world : List Program} {pieces : List Piece} {c : Contract} {defs : List Def} {p : Program}
    (M : Meets world pieces c defs p) (bound : Option (Nat × Nat)) : MeetsBelow world pieces c defs p bound :=
  fun s _ hl hc hp => M s hl hc hp

/-- When `name` is this function itself (`ctx.selfName = some name`), the strict upper bound on its
`decreases` register at entry `s0`. For any non-self callee, `none`. -/
def Ctx.recBound (ctx : Ctx) (name : String) (c : Contract) (s0 : State) : Option (Nat × Nat) :=
  if ctx.selfName == some name then
    c.decreases.bind fun d => (c.regOf d).map fun r => (r, s0.reg r)
  else none

/-- Every function this one calls is among the functions there are, lies in memory, and meets the contract
its call is taken by (for a direct recursive self-call, on all strictly smaller values of `decreases`). -/
def CalleesMeet (world : List Program) (ctx : Ctx) : Prop :=
  ∀ name c, ctx.callees.lookup name = some c →
    ∃ q, findProgram world name = some q ∧ q.fits ∧ Meets world ctx.pieces c ctx.defs q

/-- Every function this one calls is among the functions there are, lies in memory, and meets the contract
its call is taken by (for a direct recursive self-call, on all strictly smaller values of `decreases`). -/
def CalleesMeetAt (world : List Program) (ctx : Ctx) (s0 : State) : Prop :=
  ∀ name c, ctx.callees.lookup name = some c →
    ∃ q, findProgram world name = some q ∧ q.fits ∧ MeetsBelow world ctx.pieces c ctx.defs q (ctx.recBound name c s0)

/-- Callee entry preconditions checked uniformly by `callPreOk`: stack fit, `mbounds`, `atLeast`,
`preLines`, `aligns`, and `disjoint`. -/
structure CallExtra (ctx : Ctx) (s0 st : State) (c : Contract) (st1 : State) : Prop where
  stack : (st.reg RSP : Int) ≤ s0.reg RSP ∧ -(ctx.contract.stackAt s0 : Int) ≤ (st.reg RSP : Int) - s0.reg RSP - c.slot - (c.stackAt st1 : Int)
  mbounds : ∀ x off b, (x, off, b) ∈ c.mbounds → ∀ r n, (x, r, n) ∈ c.fixeds → load st1.mem (st1.reg r + off) 8 < b
  atLeast : ∀ x k, (x, k) ∈ c.atLeast → ∀ r, c.regOf x = some r → k ≤ st1.reg r
  preLines : ∀ k ts, (k, ts) ∈ c.preLines → 0 ≤ preLineVal c st1 k ts
  aligns : ∀ x al, (x, al) ∈ c.aligns → 0 < al → ∀ r, c.regOf x = some r → st1.reg r % al = 0
  disjoint : ∀ x y L, (x, y, L) ∈ c.disjoint → 0 < L →
    ∀ bx lx by_ ly, c.bufSpan st1 x = some (bx, lx) → c.bufSpan st1 y = some (by_, ly) →
      ∀ i < lx, ∀ j < ly, (bx + i) / L ≠ (by_ + j) / L
  regBounds : ∀ x off sz b, (x, off, sz, b) ∈ c.regBounds → ∀ r n, (x, r, n) ∈ c.bytesConsts → off + sz ≤ n → load st1.mem (st1.reg r + off) sz < b

theorem bitsNat_le_of_lt_pow {n d : Nat} (h : n < 2 ^ d) : bitsNat n ≤ d := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hlog : Nat.log2 (m + 1) < d := (Nat.log2_lt (Nat.succ_ne_zero m)).mpr h
    simp only [bitsNat]; omega

theorem le_bitsNat_of_pow_le {n d : Nat} (h : 2 ^ d ≤ n) : d + 1 ≤ bitsNat n := by
  cases n with
  | zero =>
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    omega
  | succ m =>
    have hlog : d ≤ Nat.log2 (m + 1) := (Nat.le_log2 (Nat.succ_ne_zero m)).mpr h
    simp only [bitsNat]; omega

theorem bitsNat_mono {a b : Nat} (h : a ≤ b) : bitsNat a ≤ bitsNat b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ m =>
    cases b with
    | zero => omega
    | succ k =>
      simp only [bitsNat]
      have hpow : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_self_le (Nat.succ_ne_zero m)
      exact Nat.add_le_add_right ((Nat.le_log2 (Nat.succ_ne_zero k)).mpr (Nat.le_trans hpow h)) 1

theorem bitsNat_succ_le_of_double {a b : Nat} (hb : 0 < b) (h : 2 * a ≤ b) : bitsNat a + 1 ≤ bitsNat b := by
  cases a with
  | zero =>
    exact le_bitsNat_of_pow_le (n := b) (d := 0) (by simp only [Nat.pow_zero]; omega)
  | succ m =>
    have hpow : 2 ^ Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_self_le (Nat.succ_ne_zero m)
    have hpow2 : 2 ^ (Nat.log2 (m + 1) + 1) ≤ b := by rw [Nat.pow_succ]; omega
    have hle := le_bitsNat_of_pow_le hpow2
    show (Nat.log2 (m + 1) + 1) + 1 ≤ bitsNat b
    omega

theorem div_lt_of_sub_lt {a sub div k : Nat} (hdiv : 0 < div) (hk : 0 < k) (h : a < sub + div * k) : (a - sub) / div < k := by
  have hpos : 0 < div * k := Nat.mul_pos hdiv hk
  rw [Nat.div_lt_iff_lt_mul hdiv, Nat.mul_comm]
  omega

theorem le_div_of_le_sub {a sub div k : Nat} (hdiv : 0 < div) (h : sub + div * k ≤ a) : k ≤ (a - sub) / div := by
  rw [Nat.le_div_iff_mul_le hdiv, Nat.mul_comm]
  omega

theorem ev_preLineRow_go (c : Contract) (val : Nat → Row) (ρ : Nat → Int) :
    ∀ (ts : List (String × Int)) (init : Row),
      ev ρ (ts.foldl (fun acc (x, a) => match c.regOf x with | some r => Lin.add acc (Lin.scale a (val r)) | none => acc) init) =
      ev ρ init + ts.foldl (fun acc (x, a) => match c.regOf x with | some r => acc + a * ev ρ (val r) | none => acc) 0
  | [], init => by simp
  | (x, a) :: rest, init => by
    simp only [List.foldl_cons]
    cases hr : c.regOf x with
    | none =>
      simp only [hr]
      exact ev_preLineRow_go c val ρ rest init
    | some r =>
      simp only [hr]
      rw [ev_preLineRow_go c val ρ rest (Lin.add init (Lin.scale a (val r)))]
      have hfold : ∀ (l : List (String × Int)) (z1 z2 : Int),
          l.foldl (fun acc (x, a) => match c.regOf x with | some r => acc + a * ev ρ (val r) | none => acc) (z1 + z2) =
          z1 + l.foldl (fun acc (x, a) => match c.regOf x with | some r => acc + a * ev ρ (val r) | none => acc) z2 := by
        intro l; induction l with
        | nil => intro z1 z2; simp
        | cons p ps ih =>
          intro z1 z2; simp only [List.foldl_cons]
          cases hr' : c.regOf p.1 with
          | none => simp only [hr']; exact ih z1 z2
          | some r' =>
            simp only [hr']
            have : z1 + z2 + p.2 * ev ρ (val r') = z1 + (z2 + p.2 * ev ρ (val r')) := by omega
            rw [this]; exact ih z1 _
      have := hfold rest (a * ev ρ (val r)) 0
      simp only [Int.add_zero, Int.zero_add] at this ⊢
      rw [this, ev_add, ev_scale]; omega

theorem ev_preLineRow (c : Contract) (val : Nat → Row) (ρ : Nat → Int) (k : Int) (ts : List (String × Int)) :
    ev ρ (preLineRow c val k ts) =
    k + ts.foldl (fun acc (x, a) => match c.regOf x with | some r => acc + a * ev ρ (val r) | none => acc) 0 := by
  unfold preLineRow
  have h := ev_preLineRow_go c val ρ ts (Lin.const k)
  rw [ev_const] at h
  exact h

theorem preLineRow_bounded_go (c : Contract) (val : Nat → Row) (n : Nat)
    (hv : ∀ x r, c.regOf x = some r → bounded n (val r)) :
    ∀ (ts : List (String × Int)) (init : Row), bounded n init →
      bounded n (ts.foldl (fun acc (x, a) => match c.regOf x with | some r => Lin.add acc (Lin.scale a (val r)) | none => acc) init)
  | [], init, hi => hi
  | (x, a) :: rest, init, hi => by
    simp only [List.foldl_cons]
    cases hr : c.regOf x with
    | none => simp only [hr]; exact preLineRow_bounded_go c val n hv rest init hi
    | some r => simp only [hr]; exact preLineRow_bounded_go c val n hv rest _ (bounded_add hi (bounded_scale a (hv x r hr)))

theorem preLineRow_bounded (c : Contract) (val : Nat → Row) (n : Nat)
    (hv : ∀ x r, c.regOf x = some r → bounded n (val r)) (k : Int) (ts : List (String × Int)) :
    bounded n (preLineRow c val k ts) :=
  preLineRow_bounded_go c val n hv ts (Lin.const k) (bounded_const n k)

theorem foldl_preLine_congr (c : Contract) (f g : Nat → Int) (heq : ∀ x r, c.regOf x = some r → f r = g r) :
    ∀ (ts : List (String × Int)) (init : Int),
      ts.foldl (fun acc (x, a) => match c.regOf x with | some r => acc + a * f r | none => acc) init =
      ts.foldl (fun acc (x, a) => match c.regOf x with | some r => acc + a * g r | none => acc) init
  | [], _ => rfl
  | (x, a) :: rest, init => by
    simp only [List.foldl_cons]
    cases hr : c.regOf x with
    | none => simp only [hr]; exact foldl_preLine_congr c f g heq rest init
    | some r => simp only [hr, heq x r hr]; exact foldl_preLine_congr c f g heq rest _

theorem findRun_spec {s : Sym} {b : Nat} {lenRow : Row} : ∀ {regs : List (Nat × RegionLen)} {k j : Nat}, findRun s b lenRow regs k = some j →
    ∃ b0 l0, k ≤ j ∧ regs[j - k]? = some (b0, l0) ∧ s.reg b = Lin.var b0 ∧ lenRow = l0.row
  | [], _, _, h => by simp [findRun] at h
  | (b0, l0) :: more, k, j, h => by
    simp only [findRun] at h
    split at h
    next hc =>
      injection h with h; subst h
      have hc' : s.reg b = Lin.var b0 ∧ lenRow = l0.row := by simpa using hc
      exact ⟨b0, l0, Nat.le_refl _, by simp, hc'.1, hc'.2⟩
    next =>
      obtain ⟨b1, l1, hk, hr, e1, e2⟩ := findRun_spec h
      refine ⟨b1, l1, by omega, ?_, e1, e2⟩
      have : j - k = (j - (k + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]; exact hr

theorem regions_args {c : Contract} {b : Nat} {l : RegionLen} (h : (b, l) ∈ c.regions) :
    b ∈ c.argRegs ∧ ∀ lr, l = .reg lr → lr ∈ c.argRegs := by
  obtain ⟨hb, hl⟩ := regionsIn_mem c c.args c.argRegs b l h
  refine ⟨hb, fun lr hlr => ?_⟩
  obtain ⟨len, hlen⟩ := hl lr hlr
  exact regOfIn_mem len c.args c.argRegs lr hlen

/-! ## A call, on either machine

`callFits` has seen to it that the call is one the function's machine makes of a function for the same
machine: the instruction puts the address to come back to where the called function's contract has it,
below the stack pointer (x86-64) or in the register x30 (AArch64). The lemmas here say what such a call
does in the words of the contract (`slot`: how many bytes of that address lie at the stack pointer, eight
or none), so that each rule for a call is shown once, for both machines. -/

/-- A register a call instruction leaves as it is: neither the stack pointer nor the register that holds
the address to come back to on AArch64. (A word of its own, so that `omega` does not take the two
inequalities for facts to split on: with three such registers in sight it took eight times as long.) -/
def CallKeeps (r : Nat) : Prop := r ≠ RSP ∧ r ≠ LINK

theorem callKeeps {r : Nat} (h1 : r ≠ RSP) (h2 : r ≠ LINK) : CallKeeps r := ⟨h1, h2⟩

/-- What `callFits` has seen to, at a call of a function with the contract `c`, `st` being the machine's
state at the call: the called function is for this function's machine; the call instruction puts the
address to come back to where the called function's contract has it; and on AArch64 the stack pointer is
a multiple of 16. -/
structure Fits (ctx : Ctx) (st : State) (i : Instr) (c : Contract) : Prop where
  machine : c.arm64 = ctx.contract.arm64
  link : callLink i = c.link
  aligned : st.reg RSP % (if c.arm64 then 16 else 8) = 0

/-- At a call the stack pointer is aligned to the ABI requirement (`16` on AArch64, `8` on x86-64):
it has moved by a multiple of that alignment from entry, where it was already aligned. -/
theorem callFits_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s : Sym} {ρ : Nat → Int} {st : State}
    (H : Holds ctx s0 ρ s st) {i : Instr} {c : Contract} (h : callFits ctx s i c = true) : Fits ctx st i c := by
  unfold callFits at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  cases hs : s.sp with
  | none => rw [hs] at h3; cases h3
  | some sp =>
    rw [hs] at h3
    have hal_sp : sp % (if c.arm64 then 16 else 8) = 0 := by simpa using h3
    have e := ev_isConst (ρ := ρ) hs
    simp only [ev_sub, ev_var] at e
    have r1 := H.reg RSP ctx.rsp_lt
    have r2 := H.entry RSP ctx.rsp_lt
    have al := E.alignedSp
    rw [← h1] at al
    cases ha : c.arm64 <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hal_sp al ⊢ <;> omega

namespace Fits
variable {ctx : Ctx} {st : State} {i : Instr} {c : Contract} (F : Fits ctx st i c)
include F
/-- The called function's machine has the registers this function's has. -/
theorem regs : c.regs = ctx.nreg := by unfold Ctx.nreg Contract.regs; rw [F.machine]
theorem slot : c.slot = ctx.contract.slot := by unfold Contract.slot; rw [F.machine]
/-- A register an argument of the called function is in: one of this function's machine's, and neither the
stack pointer nor the register that holds the address to come back to. -/
theorem arg {r : Nat} (h : r ∈ c.argRegs) : r < ctx.nreg ∧ CallKeeps r :=
  ⟨F.regs ▸ (argRegs_spec h).1, (argRegs_spec h).2⟩
end Fits

theorem Contract.link_none {c : Contract} (h : c.link = none) : c.arm64 = false ∧ c.slot = 8 := by
  cases ha : c.arm64
  · exact ⟨rfl, by simp only [Contract.slot, ha, Bool.false_eq_true, ↓reduceIte]⟩
  · simp only [Contract.link, ha, ↓reduceIte] at h; cases h

theorem Contract.link_some {c : Contract} {l : Nat} (h : c.link = some l) : c.arm64 = true ∧ l = LINK ∧ c.slot = 0 := by
  cases ha : c.arm64
  · simp only [Contract.link, ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [Contract.link, ha, ↓reduceIte] at h
    injection h with h
    exact ⟨rfl, h.symm, by simp only [Contract.slot, ha, ↓reduceIte]⟩

/-- The stack pointer the called function starts with: below the caller's by the bytes of the address to
come back to. -/
theorem afterCall_rsp {c : Contract} {p q : Program} {i : Instr} {st : State} (hl : callLink i = c.link) :
    (afterCall p q i st).reg RSP = st.reg RSP - c.slot := by
  cases h : c.link with
  | none =>
    rw [afterCall_stack (hl.trans h), (Contract.link_none h).2]
    show (if RSP = RSP then st.reg RSP - 8 else st.reg RSP) = st.reg RSP - 8
    rw [if_pos rfl]
  | some l =>
    obtain ⟨_, rfl, e⟩ := Contract.link_some h
    rw [afterCall_link (hl.trans h), e]
    show (if RSP = LINK then (p.base + i.next) % M64 else st.reg RSP) = st.reg RSP - 0
    rw [if_neg (by decide)]; rfl

/-- Every other register, but the one that holds the address to come back to on AArch64, is as it was. -/
theorem afterCall_reg {c : Contract} {p q : Program} {i : Instr} {st : State} (hl : callLink i = c.link)
    {r : Nat} (hrk : CallKeeps r) : (afterCall p q i st).reg r = st.reg r := by
  obtain ⟨hr, hk⟩ := hrk
  cases h : c.link with
  | none =>
    rw [afterCall_stack (hl.trans h)]
    show (if r = RSP then st.reg RSP - 8 else st.reg r) = st.reg r
    rw [if_neg hr]
  | some l =>
    obtain ⟨_, rfl, _⟩ := Contract.link_some h
    rw [afterCall_link (hl.trans h)]
    show (if r = LINK then (p.base + i.next) % M64 else st.reg r) = st.reg r
    rw [if_neg hk]

/-- Memory is as it was, but for the bytes of the address to come back to below the stack pointer. -/
theorem afterCall_mem {c : Contract} {p q : Program} {i : Instr} {st : State} (hl : callLink i = c.link)
    (h8 : c.slot ≤ st.reg RSP) {x : Nat} (hx : x < st.reg RSP - c.slot ∨ st.reg RSP ≤ x) :
    (afterCall p q i st).mem x = st.mem x := by
  cases h : c.link with
  | none =>
    rw [afterCall_stack (hl.trans h)]
    rw [(Contract.link_none h).2] at hx h8
    show store st.mem (st.reg RSP - 8) (p.base + i.next) 8 x = st.mem x
    exact store_other _ _ _ _ _ (by omega)
  | some l => rw [afterCall_link (hl.trans h)]

/-- The stack pointer the called function starts with satisfies the ABI stack alignment (`16` on AArch64,
`8` on x86-64, where `call` subtracts `slot = 8`). -/
theorem afterCall_aligned {ctx : Ctx} {st : State} {i : Instr} {c : Contract} (F : Fits ctx st i c) (p q : Program) :
    (afterCall p q i st).reg RSP % (if c.arm64 then 16 else 8) = 0 := by
  rw [afterCall_rsp F.link]
  have hal := F.aligned
  cases ha : c.arm64
  · simp only [Contract.slot, ha, Bool.false_eq_true, ↓reduceIte] at hal ⊢
    omega
  · simp only [Contract.slot, ha, ↓reduceIte] at hal ⊢
    simpa using hal

/-- The registers hold numbers below 2^64 in the state the called function starts in. -/
theorem afterCall_small {c : Contract} {p q : Program} {i : Instr} {st : State} (hl : callLink i = c.link)
    (hs : ∀ r, st.reg r < M64) (r : Nat) : (afterCall p q i st).reg r < M64 := by
  cases h : c.link with
  | none =>
    rw [afterCall_stack (hl.trans h)]
    show (if r = RSP then st.reg RSP - 8 else st.reg r) < M64
    split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hs RSP)
    · exact hs r
  | some l =>
    rw [afterCall_link (hl.trans h)]
    show (if r = l then (p.base + i.next) % M64 else st.reg r) < M64
    split
    · exact Nat.mod_lt _ (by decide)
    · exact hs r

/-- The address the called function's contract has it return to is the instruction after the call. -/
theorem afterCall_back {c : Contract} {p q : Program} {i : Instr} {st : State} (hl : callLink i = c.link)
    (hret : p.base + i.next < M64) (h8 : c.slot ≤ st.reg RSP) : c.backTo (afterCall p q i st) = p.base + i.next := by
  cases h : c.link with
  | none =>
    obtain ⟨ha, hs⟩ := Contract.link_none h
    rw [hs] at h8
    simp only [Contract.backTo, ha, Bool.false_eq_true, ↓reduceIte]
    rw [afterCall_stack (hl.trans h)]
    show load (store st.mem (st.reg RSP - 8) (p.base + i.next) 8) (if RSP = RSP then st.reg RSP - 8 else st.reg RSP) 8 = p.base + i.next
    rw [if_pos rfl]
    exact load_store_same _ _ _ _ (by unfold M64 at hret; omega)
  | some l =>
    obtain ⟨ha, rfl, _⟩ := Contract.link_some h
    simp only [Contract.backTo, ha, ↓reduceIte]
    rw [afterCall_link (hl.trans h)]
    show (if LINK = LINK then (p.base + i.next) % M64 else st.reg LINK) = p.base + i.next
    rw [if_pos rfl, Nat.mod_eq_of_lt hret]

theorem findRunSlice_spec {ctx : Ctx} {s : Sym} {b j : Nat} {lenRow off slen : Row}
    (h : findRunSlice ctx s b lenRow = some (j, off, slen)) :
    ∃ b0 l0, ctx.contract.regions[j]? = some (b0, l0) ∧
      off = Lin.sub (s.reg b) (Lin.var b0) ∧ slen = lenRow ∧
      plain s.facts off = true ∧ plain s.facts lenRow = true ∧
      plain s.facts (Lin.sub l0.row (Lin.add off lenRow)) = true := by
  unfold findRunSlice at h
  cases hfr : findRegion (s.reg b) ctx.contract.regions 0 with
  | none => simp [hfr] at h
  | some w =>
    obtain ⟨r, o, b0, l0, rfl, _, hr, ho⟩ := findRegion_spec hfr
    have hr' : ctx.contract.regions[r]? = some (b0, l0) := by simpa using hr
    simp only [hfr, hr'] at h
    split at h
    next hc =>
      injection h with h
      injection h with h1 h2
      injection h2 with h2 h3
      subst h1 h2 h3
      simp only [Bool.and_eq_true] at hc
      exact ⟨b0, l0, hr', ho, rfl, hc.1.1, hc.1.2, hc.2⟩
    next => simp at h

theorem callerMutAt_spec {ctx : Ctx} {s : Sym} {r n : Nat} {k : MutKey} {mv : SVal} {bc : Bool}
    (h : callerMutAt ctx s r n = some (k, mv, bc)) :
    s.muts.lookup k = some (mv, bc) ∧
    (match k with
     | .out w =>
       ∃ nm r0, ctx.contract.outs[w]? = some (nm, r0, n) ∧ mutRun ctx w = true ∧
         ∀ {ρ : Nat → Int} {s0 : State}, (∀ r', r' < ctx.nreg → ρ r' = s0.reg r') →
           ev ρ (s.reg r) = s0.reg r0
     | .frame cw n' =>
       n' = n ∧ 0 < n ∧ ∃ sp, s.sp = some sp ∧ -(ctx.contract.stack : Int) ≤ cw ∧
         sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) = some cw) := by
  unfold callerMutAt at h
  cases hf : findOut (s.reg r) ctx.contract.outs 0 with
  | some wh =>
    cases wh with
    | out w' off =>
      simp only [hf] at h
      split at h
      next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hmr, hoff⟩ := hcond
        cases hout : ctx.contract.outs[w']? with
        | none => simp [hout] at h
        | some entry =>
          rcases entry with ⟨nm, r0, n0⟩
          cases hlk : s.muts.lookup (.out w') with
          | none => simp [hout, hlk] at h
          | some mb =>
            rcases mb with ⟨mv', bc'⟩
            simp only [hout, hlk] at h
            split at h
            next hne =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hneq : n0 = n := beq_iff_eq.mp hne
              subst hneq
              refine ⟨hlk, nm, r0, hout, hmr, fun {ρ} {s0} hentry => ?_⟩
              obtain ⟨w1, o1, nm1, b1, n1, hwh, _, hout1, hsub⟩ := findOut_spec hf
              injection hwh with hweq hoeq
              subst hweq hoeq
              simp only [Nat.sub_zero] at hout1
              rw [hout] at hout1; injection hout1 with h1; injection h1 with _ h2; injection h2 with hb1 _
              subst hb1
              have hlt : r0 < ctx.nreg := outs_lt (List.mem_of_getElem? hout)
              have e0 := ev_isConst (ρ := ρ) hoff
              rw [hsub, ev_sub, ev_var, hentry r0 hlt] at e0
              omega
            next => simp at h
      next => simp at h
    | frame _ | region _ _ | data _ =>
      simp only [hf] at h
      cases hfa : frameAt s r with
      | none => simp [hfa] at h
      | some cw =>
        cases hsp : s.sp with
        | none => simp [hfa, hsp] at h
        | some sp =>
          simp only [hfa, hsp] at h
          split at h
          next hbd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            cases hlk : s.muts.lookup (.frame cw n) with
            | none => simp [hlk] at h
            | some mb =>
              rcases mb with ⟨mv', bc'⟩
              simp only [hlk, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨hlk, rfl, hbd.2, sp, rfl, hbd.1.1.1, hbd.1.1.2, hbd.1.2, hfa⟩
          next => simp at h
  | none =>
    simp only [hf] at h
    cases hfa : frameAt s r with
    | none => simp [hfa] at h
    | some cw =>
      cases hsp : s.sp with
      | none => simp [hfa, hsp] at h
      | some sp =>
        simp only [hfa, hsp] at h
        split at h
        next hbd =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
          cases hlk : s.muts.lookup (.frame cw n) with
          | none => simp [hlk] at h
          | some mb =>
            rcases mb with ⟨mv', bc'⟩
            simp only [hlk, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hlk, rfl, hbd.2, sp, rfl, hbd.1.1.1, hbd.1.1.2, hbd.1.2, hfa⟩
        next => simp at h

private theorem frameBytesVal_spec {s : Sym} {cw : Int} {cnt : Nat} {sv : SVal}
    (h : frameBytesVal s cw cnt = some sv) :
    (∃ fr ∈ s.frameRuns, fr.off = cw ∧ fr.byteLen = cnt ∧ sv = .seq fr.len fr.f fr.args fr.elemBytes) ∨
    (∃ bc, (.frame cw cnt, (sv, bc)) ∈ s.muts) := by
  unfold frameBytesVal at h
  split at h
  next fr hfd =>
    injection h with h; subst h
    have hmem := List.mem_of_find?_eq_some hfd
    have hpred := List.find?_some hfd
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact Or.inl ⟨fr, hmem, hpred.1.1, hpred.1.2, rfl⟩
  next =>
    cases hlk : s.muts.lookup (.frame cw cnt) with
    | some mb =>
      rcases mb with ⟨mv, bc⟩
      simp only [hlk, Option.some.injEq] at h; subst h
      exact Or.inr ⟨bc, lookup_mem hlk⟩
    | none =>
      simp only [hlk] at h
      split at h
      next fr hfd =>
        injection h with h; subst h
        have hmem := List.mem_of_find?_eq_some hfd
        have hpred := List.find?_some hfd
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        exact Or.inl ⟨fr, hmem, hpred.1, hpred.2, rfl⟩
      next => cases h

theorem outMutReadSafe_ne {ctx : Ctx} {c : Contract} {s : Sym} {w w' : Nat} {run : String} {ro n : Nat}
    (hs : outMutReadSafe ctx c s w = true) (hmem : (run, ro, n) ∈ c.outs)
    (hcm : ∃ mv bc, callerMutAt ctx s ro n = some (.out w', mv, bc)) : w' ≠ w := by
  have hall := List.all_eq_true.mp hs (run, ro, n) hmem
  rcases hcm with ⟨mv, bc, hcm⟩
  unfold callerMutAt at hcm
  have hno_out : ∀ (hf_res : (match frameAt s ro, s.sp with
      | some cw, some sp =>
        if decide (-(ctx.contract.stack : Int) ≤ cw) && decide (sp ≤ cw) && decide (cw + (n : Int) ≤ 0) && decide (0 < n) then
          match s.muts.lookup (MutKey.frame cw n) with
          | some (mv, bc) => some (MutKey.frame cw n, mv, bc)
          | none => none
        else none
      | _, _ => none) = some (MutKey.out w', mv, bc)), False := by
    intro h0
    cases hfa : frameAt s ro <;> cases hsp : s.sp <;> simp [hfa, hsp] at h0
    split at h0 <;> exact nomatch h0.2
  cases hf : findOut (s.reg ro) ctx.contract.outs 0 with
  | none => simp only [hf] at hcm; exact (hno_out hcm).elim
  | some wh =>
    cases wh with
    | out w0 off =>
      simp only [hf] at hcm hall
      split at hcm
      · cases hout : ctx.contract.outs[w0]? <;> cases hlk : s.muts.lookup (.out w0) <;> simp [hout, hlk] at hcm
        obtain ⟨_, rfl, _, _⟩ := hcm
        simpa [bne_iff_ne] using hall
      · cases hcm
    | frame _ | region _ _ | data _ => simp only [hf] at hcm; exact (hno_out hcm).elim

/-- Each run of bytes a called function is given lies inside one of this function's own runs,
a tracked local stack buffer, or a disjoint caller byte-mode mutable run reborrowed read-only. -/
theorem calleeEnv_regions {ctx : Ctx} {c : Contract} {s : Sym} : ∀ (args : List (String × Kind)) (regs : List Nat) {env : List (String × SVal)},
    calleeEnv ctx c s args regs = some env → ∀ (r : Nat) (l : RegionLen), (r, l) ∈ regionsIn c args regs →
    (∃ (j b0 : Nat) (l0 : RegionLen), ctx.contract.regions[j]? = some (b0, l0) ∧
      ∀ ρ, (∀ g ∈ s.facts, g.holds ρ) →
        ρ b0 ≤ ev ρ (s.reg r) ∧ ev ρ (s.reg r) + ev ρ (match l with | .reg lr => s.reg lr | .const n => Lin.const n) ≤ ρ b0 + ev ρ l0.row) ∨
    (∃ (cnt : Nat) (cw sp : Int), l = .const cnt ∧ s.sp = some sp ∧
      sp ≤ cw ∧ cw + (cnt : Int) ≤ 0 ∧ 0 < cnt ∧
      Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) = some cw) ∨
    (∃ (cnt w : Nat) (nm : String) (r0 : Nat), l = .const cnt ∧
      ctx.contract.outs[w]? = some (nm, r0, cnt) ∧ mutRun ctx w = true ∧
      outMutReadSafe ctx c s w = true ∧
      ∀ {ρ : Nat → Int} {s0 : State}, (∀ r', r' < ctx.nreg → ρ r' = s0.reg r') →
        ev ρ (s.reg r) = s0.reg r0)
  | [], _, _, _, r, l, m => by simp [regionsIn] at m
  | _ :: _, [], _, _, r, l, m => by simp [regionsIn] at m
  | (_, .out _) :: args, _ :: regs, env, h, r, l, m =>
    calleeEnv_regions args regs h r l m
  | (_, .inout cnt) :: args, x :: regs, env, h, r, l, m => by
    simp only [calleeEnv] at h
    cases hcm : callerMutAt ctx s x cnt with
    | none => simp [hcm] at h
    | some _ =>
      cases hrec : calleeEnv ctx c s args regs with
      | none => simp [hcm, hrec] at h
      | some _ =>
        simp only [regionsIn] at m
        exact calleeEnv_regions args regs hrec r l m
  | (n, .number) :: args, x :: regs, env, h, r, l, m => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none => simp [hrec] at h
    | some env' =>
      simp only [regionsIn] at m
      exact calleeEnv_regions args regs hrec r l m
  | (n, .bytesConst cnt) :: args, x :: regs, env, h, r, l, m => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none =>
      cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 <;> simp [hf, hrec] at h
    | some env' =>
      simp only [regionsIn, List.mem_cons] at m
      rcases m with m | m
      · injection m with m1 m2
        subst m1 m2
        cases hf : findRun s r (Lin.const cnt) ctx.contract.regions 0 with
        | some j =>
          obtain ⟨b0, l0, _, hr, e1, e2⟩ := findRun_spec hf
          refine Or.inl ⟨j, b0, l0, by simpa using hr, fun ρ _ => ?_⟩
          dsimp only; rw [e1, ← e2, ev_var]; omega
        | none =>
          simp only [hf, hrec] at h
          cases hfs : findRunSlice ctx s r (Lin.const cnt) with
          | some joo =>
            obtain ⟨j, off, slen⟩ := joo
            obtain ⟨b0, l0, hr, hoff, _, hp1, _, hp3⟩ := findRunSlice_spec hfs
            refine Or.inl ⟨j, b0, l0, hr, fun ρ hfacts => ?_⟩
            have p1 := plain_sound hp1 ρ hfacts
            have p3 := plain_sound hp3 ρ hfacts
            simp only [Row.holds, hoff, ev_sub, ev_add, ev_var] at p1 p3
            dsimp only; omega
          | none =>
            simp only [hfs] at h
            split at h
            next res hfr =>
              cases hcw : Lin.isConst (Lin.sub (s.reg r) (Lin.var RSP)) with
              | none => simp [hcw] at hfr
              | some cw =>
                cases hsp : s.sp with
                | none => simp [hcw, hsp] at hfr
                | some sp =>
                  simp only [hcw, hsp] at hfr
                  split at hfr
                  next hbd => exact Or.inr (Or.inl ⟨cnt, cw, sp, rfl, rfl, hbd.1, hbd.2.1, hbd.2.2, rfl⟩)
                  next => simp at hfr
            next =>
              cases hcm : callerMutAt ctx s r cnt with
              | none => simp [hcm] at h
              | some kmb =>
                rcases kmb with ⟨k, mv, bc⟩
                cases k with
                | frame _ _ => simp [hcm] at h
                | out w =>
                  simp only [hcm] at h
                  split at h
                  next hsafe =>
                    obtain ⟨_, nm, r0, hout, hmr, hev⟩ := callerMutAt_spec hcm
                    exact Or.inr (Or.inr ⟨cnt, w, nm, r0, rfl, hout, hmr, hsafe, hev⟩)
                  next => cases h
      · exact calleeEnv_regions args regs hrec r l m
  | (n, .bytes len) :: args, x :: regs, env, h, r, l, m => by
    simp only [calleeEnv] at h
    cases hl : c.regOf len with
    | none =>
      simp only [hl] at h
      simp only [regionsIn, hl] at m
      exact calleeEnv_regions args regs h r l m
    | some l1 =>
      simp only [hl] at h
      cases hrec : calleeEnv ctx c s args regs with
      | none =>
        cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 <;> simp [hf, hrec] at h
      | some env' =>
        simp only [regionsIn, hl, List.mem_cons] at m
        rcases m with m | m
        · injection m with m1 m2
          subst m1 m2
          cases hf : findRun s r (s.reg l1) ctx.contract.regions 0 with
          | some j =>
            obtain ⟨b0, l0, _, hr, e1, e2⟩ := findRun_spec hf
            refine Or.inl ⟨j, b0, l0, by simpa using hr, fun ρ _ => ?_⟩
            dsimp only; rw [e1, e2, ev_var]; omega
          | none =>
            simp only [hf, hrec] at h
            cases hfs : findRunSlice ctx s r (s.reg l1) with
            | none => simp [hfs] at h
            | some joo =>
              obtain ⟨j, off, slen⟩ := joo
              obtain ⟨b0, l0, hr, hoff, _, hp1, _, hp3⟩ := findRunSlice_spec hfs
              refine Or.inl ⟨j, b0, l0, hr, fun ρ hfacts => ?_⟩
              have p1 := plain_sound hp1 ρ hfacts
              have p3 := plain_sound hp3 ρ hfacts
              simp only [Row.holds, hoff, ev_sub, ev_add, ev_var] at p1 p3
              dsimp only; omega
        · exact calleeEnv_regions args regs hrec r l m

theorem calleeEnv_bounded {ctx : Ctx} {c : Contract} {s : Sym} (wf : WF ctx s)
    (hargs : ∀ r ∈ c.argRegs, r < ctx.nreg) :
    ∀ (args : List (String × Kind)) (regs : List Nat) {env : List (String × SVal)},
    (∀ r ∈ regs, r ∈ c.argRegs) → calleeEnv ctx c s args regs = some env → EnvB s.nvars env
  | [], _, env, _, h => by
    simp only [calleeEnv] at h; injection h with h; subst h; exact fun nv m => nomatch m
  | _ :: _, [], env, _, h => by
    simp only [calleeEnv] at h; injection h with h; subst h; exact fun nv m => nomatch m
  | (n, .number) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none => simp [hrec] at h
    | some env' =>
      simp only [hrec, Option.map] at h
      injection h with h
      subst h
      intro nv m
      cases m with
      | head => exact wf.reg x (hargs x (hr x (List.mem_cons_self ..)))
      | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
  | (n, .bytesConst cnt) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none =>
      cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 <;> simp [hf, hrec] at h
    | some env' =>
      cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 with
      | some j =>
        simp only [hf, hrec] at h
        injection h with h
        subst h
        intro nv m
        cases m with
        | head => trivial
        | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
      | none =>
        simp only [hf, hrec] at h
        cases hfs : findRunSlice ctx s x (Lin.const cnt) with
        | some joo =>
          obtain ⟨j, off, slen⟩ := joo
          simp only [hfs] at h
          injection h with h
          subst h
          obtain ⟨b0, l0, hreg, hoff, hslen, _, _, _⟩ := findRunSlice_spec hfs
          have hlt := regions_lt (List.mem_of_getElem? hreg)
          intro nv m
          cases m with
          | head =>
            rw [hoff, hslen]
            exact ⟨bounded_sub (wf.reg x (hargs x (hr x (List.mem_cons_self ..))))
                     (bounded_var (Nat.lt_of_lt_of_le hlt.1 wf.regs)),
                   bounded_const _ _⟩
          | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
        | none =>
          simp only [hfs] at h
          split at h
          next res hfr =>
            injection h with h; subst h
            cases hcw : Lin.isConst (Lin.sub (s.reg x) (Lin.var RSP)) with
            | none => simp [hcw] at hfr
            | some cw =>
              cases hsp : s.sp with
              | none => simp [hcw, hsp] at hfr
              | some sp =>
                simp only [hcw, hsp] at hfr
                split at hfr
                next =>
                  cases hfb : frameBytesVal s cw cnt with
                  | none => simp [hfb] at hfr
                  | some sv =>
                    simp only [hfb, Option.map_some, Option.some.injEq] at hfr; subst hfr
                    intro nv m
                    cases m with
                    | head =>
                      rcases frameBytesVal_spec hfb with ⟨fr, hmem, _, _, rfl⟩ | ⟨bc, hmem⟩
                      · exact SVal.boundedArgs_iff.mpr (wf.frameRuns fr hmem)
                      · exact wf.muts (.frame cw cnt) sv bc hmem
                    | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
                next => simp at hfr
          next =>
            cases hcm : callerMutAt ctx s x cnt with
            | none => simp [hcm] at h
            | some kmb =>
              rcases kmb with ⟨k, mv, bc⟩
              cases k with
              | frame _ _ => simp [hcm] at h
              | out w =>
                simp only [hcm] at h
                split at h
                next =>
                  injection h with h; subst h
                  intro nv m
                  cases m with
                  | head => exact wf.muts (.out w) mv bc (lookup_mem (callerMutAt_spec hcm).1)
                  | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
                next => cases h
  | (_, .out _) :: args, _ :: regs, env, hr, h =>
    calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) h
  | (_, .inout cnt) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hcm : callerMutAt ctx s x cnt with
    | none => simp [hcm] at h
    | some kmb =>
      rcases kmb with ⟨k, mv, bc⟩
      cases hrec : calleeEnv ctx c s args regs with
      | none => simp [hcm, hrec] at h
      | some env' =>
        simp only [hcm, hrec, Option.some.injEq] at h
        subst h
        obtain ⟨hlk, _⟩ := callerMutAt_spec hcm
        intro nv m
        cases m with
        | head => exact wf.muts k mv bc (lookup_mem hlk)
        | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
  | (n, .bytes len) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hl : c.regOf len with
    | none =>
      simp only [hl] at h
      exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) h
    | some l1 =>
      simp only [hl] at h
      cases hrec : calleeEnv ctx c s args regs with
      | none =>
        cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 <;> simp [hf, hrec] at h
      | some env' =>
        cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 with
        | some j =>
          simp only [hf, hrec] at h
          injection h with h
          subst h
          intro nv m
          cases m with
          | head => trivial
          | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m
        | none =>
          simp only [hf, hrec] at h
          cases hfs : findRunSlice ctx s x (s.reg l1) with
          | none => simp [hfs] at h
          | some joo =>
            obtain ⟨j, off, slen⟩ := joo
            simp only [hfs] at h
            injection h with h
            subst h
            obtain ⟨b0, l0, hreg, hoff, hslen, _, _, _⟩ := findRunSlice_spec hfs
            have hlt := regions_lt (List.mem_of_getElem? hreg)
            intro nv m
            cases m with
            | head =>
              rw [hoff, hslen]
              exact ⟨bounded_sub (wf.reg x (hargs x (hr x (List.mem_cons_self ..))))
                       (bounded_var (Nat.lt_of_lt_of_le hlt.1 wf.regs)),
                     wf.reg l1 (hargs l1 (regOfIn_mem len c.args c.argRegs l1 hl))⟩
            | tail _ m => exact calleeEnv_bounded wf hargs args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec nv m

theorem seqByteVal_eq {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {f : String} {args : List (Option SVal)} {k b : Nat}
    (h : CallValue ctx s0 ρ ⟨f, args.map (fun a => a.getD (.lin (Lin.const (k : Int))))⟩ (.int b)) :
    seqByteVal ctx.defs f (semvArgs ctx s0 ρ args) k = b := by
  have hevaled : (args.map (fun a => a.getD (.lin (Lin.const (k : Int))))).map (semv ctx s0 ρ) =
      (semvArgs ctx s0 ρ args).map (·.getD (.int k)) := by
    rw [semvArgs_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun oa _ => by cases oa <;> simp [semv]
  unfold CallValue at h
  cases hfd : findDef ctx.defs f with
  | none => rw [hfd] at h; cases h
  | some d =>
    simp only [hfd, hevaled] at h
    have hex : ∃ b' : Nat, Value ctx.defs (d.params.zip ((semvArgs ctx s0 ρ args).map (·.getD (.int k)))) d.body (.int b') := ⟨b, h⟩
    have hseq : seqByteVal ctx.defs f (semvArgs ctx s0 ρ args) k = hex.choose := by
      unfold seqByteVal; simp only [hfd, hex, ↓reduceDIte]
    have heq := Value.unique hex.choose_spec h
    injection heq with heq
    omega

theorem calleeEnv_valid {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {c : Contract} {st : State}
    (H : Holds ctx s0 ρ s st) :
    ∀ (args : List (String × Kind)) (regs : List Nat) {env : List (String × SVal)},
    calleeEnv ctx c s args regs = some env → EnvV ctx s0 ρ env
  | [], _, env, h => by
    simp only [calleeEnv] at h; injection h with h; subst h; exact fun _ m => nomatch m
  | _ :: _, [], env, h => by
    simp only [calleeEnv] at h; injection h with h; subst h; exact fun _ m => nomatch m
  | (n, .number) :: args, x :: regs, env, h => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none => simp [hrec] at h
    | some env' =>
      simp only [hrec, Option.map] at h
      injection h with h; subst h
      intro nv m
      cases m with
      | head => trivial
      | tail _ m => exact calleeEnv_valid H args regs hrec nv m
  | (n, .bytesConst cnt) :: args, x :: regs, env, h => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none => cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 <;> simp [hf, hrec] at h
    | some env' =>
      cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 with
      | some j =>
        simp only [hf, hrec] at h; injection h with h; subst h
        intro nv m
        cases m with
        | head => trivial
        | tail _ m => exact calleeEnv_valid H args regs hrec nv m
      | none =>
        simp only [hf, hrec] at h
        cases hfs : findRunSlice ctx s x (Lin.const cnt) with
        | some joo =>
          simp only [hfs] at h; injection h with h; subst h
          intro nv m
          cases m with
          | head => trivial
          | tail _ m => exact calleeEnv_valid H args regs hrec nv m
        | none =>
          simp only [hfs] at h
          split at h
          next res hfr =>
            injection h with h; subst h
            cases hcw : Lin.isConst (Lin.sub (s.reg x) (Lin.var RSP)) with
            | none => simp [hcw] at hfr
            | some cw =>
              cases hsp : s.sp with
              | none => simp [hcw, hsp] at hfr
              | some sp =>
                simp only [hcw, hsp] at hfr
                split at hfr
                next =>
                  cases hfb : frameBytesVal s cw cnt with
                  | none => simp [hfb] at hfr
                  | some sv =>
                    simp only [hfb, Option.map_some, Option.some.injEq] at hfr; subst hfr
                    intro nv m
                    cases m with
                    | head =>
                      rcases frameBytesVal_spec hfb with ⟨fr, hmem, _, _, rfl⟩ | ⟨bc, hmem⟩
                      · obtain ⟨_, _, heb_or, hfr_valid, hfr_val, _⟩ := H.frameRuns fr hmem
                        have hpow : 256 ^ fr.elemBytes = 2 ^ (8 * fr.elemBytes) := by
                          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
                        refine ⟨heb_or, SVal.validArgs_iff.mpr hfr_valid, fun k hk =>
                          ⟨load st.mem ((s0.reg RSP : Int) + fr.off + (k * fr.elemBytes : Nat)).toNat fr.elemBytes,
                           hpow ▸ load_lt_pow256 st.mem _ _, ?_⟩⟩
                        have hv := hfr_val k hk
                        unfold CallValue FrameRun.callAt at hv
                        cases hfd : findDef ctx.defs fr.f with
                        | none => rw [hfd] at hv; exact hv
                        | some d =>
                          simp only [hfd] at hv ⊢
                          refine Eq.mp ?_ hv
                          congr 2
                          rw [List.map_map]
                          exact List.map_congr_left fun oa _ => by cases oa <;> simp [semv]
                      · obtain ⟨_, _, _, _, _, hval, _, _, _⟩ := H.muts (.frame cw cnt) sv bc hmem
                        exact hval
                    | tail _ m => exact calleeEnv_valid H args regs hrec nv m
                next => simp at hfr
          next =>
            cases hcm : callerMutAt ctx s x cnt with
            | none => simp [hcm] at h
            | some kmb =>
              rcases kmb with ⟨k, mv, bc⟩
              cases k with
              | frame _ _ => simp [hcm] at h
              | out w =>
                simp only [hcm] at h
                split at h
                next =>
                  injection h with h; subst h
                  obtain ⟨_, _, _, _, _, hval, _, _, _⟩ := H.muts (.out w) mv bc (lookup_mem (callerMutAt_spec hcm).1)
                  intro nv m
                  cases m with
                  | head => exact hval
                  | tail _ m => exact calleeEnv_valid H args regs hrec nv m
                next => cases h
  | (_, .out _) :: args, _ :: regs, env, h =>
    calleeEnv_valid H args regs h
  | (_, .inout cnt) :: args, x :: regs, env, h => by
    simp only [calleeEnv] at h
    cases hcm : callerMutAt ctx s x cnt with
    | none => simp [hcm] at h
    | some kmb =>
      rcases kmb with ⟨k, mv, bc⟩
      cases hrec : calleeEnv ctx c s args regs with
      | none => simp [hcm, hrec] at h
      | some env' =>
        simp only [hcm, hrec, Option.some.injEq] at h
        subst h
        obtain ⟨hlk, _⟩ := callerMutAt_spec hcm
        obtain ⟨_, _, _, _, _, hval, _, _, _⟩ := H.muts k mv bc (lookup_mem hlk)
        intro nv m
        cases m with
        | head => exact hval
        | tail _ m => exact calleeEnv_valid H args regs hrec nv m
  | (n, .bytes len) :: args, x :: regs, env, h => by
    simp only [calleeEnv] at h
    cases hl : c.regOf len with
    | none => simp only [hl] at h; exact calleeEnv_valid H args regs h
    | some l1 =>
      simp only [hl] at h
      cases hrec : calleeEnv ctx c s args regs with
      | none => cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 <;> simp [hf, hrec] at h
      | some env' =>
        cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 with
        | some j =>
          simp only [hf, hrec] at h; injection h with h; subst h
          intro nv m
          cases m with
          | head => trivial
          | tail _ m => exact calleeEnv_valid H args regs hrec nv m
        | none =>
          simp only [hf, hrec] at h
          cases hfs : findRunSlice ctx s x (s.reg l1) with
          | none => simp [hfs] at h
          | some joo =>
            simp only [hfs] at h; injection h with h; subst h
            intro nv m
            cases m with
            | head => trivial
            | tail _ m => exact calleeEnv_valid H args regs hrec nv m

/-- A called function's names on symbols mean its names in the state it starts in. -/
theorem semEnv_calleeEnv {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {c : Contract} {st s1 : State}
    (hentry : ∀ r, r < ctx.nreg → ρ r = s0.reg r)
    (hfacts : ∀ g ∈ s.facts, g.holds ρ)
    (hreg : ∀ r ∈ c.argRegs, (s1.reg r : Int) = ev ρ (s.reg r))
    (hmem : ∀ b0 l0, (b0, l0) ∈ ctx.contract.regions → ∀ k, k < l0.val s0 → s1.mem (s0.reg b0 + k) = s0.mem (s0.reg b0 + k))
    (hfr : ∀ fr ∈ s.frameRuns, fr.holds ctx s0 ρ st.mem)
    (hmemF : ∀ sp cw (cnt : Nat), s.sp = some sp → sp ≤ cw → cw + (cnt : Int) ≤ 0 → 0 < cnt →
      ∀ k, k < cnt → s1.mem ((s0.reg RSP : Int) + cw + k).toNat = st.mem ((s0.reg RSP : Int) + cw + k).toNat)
    (hmuts : ∀ k mv bc, (k, (mv, bc)) ∈ s.muts → ∃ base n bs,
      k.loc ctx s0 base n ∧ mutValLen ctx mv = some n ∧ mv.valid ctx s0 ρ ∧
      semv ctx s0 ρ mv = .bytes bs ∧ bs.length = n ∧ ∀ j (h : j < bs.length), (st.mem (base + j)).val = bs[j])
    (hmemM : ∀ w nm r n, ctx.contract.outs[w]? = some (nm, r, n) → mutRun ctx w = true →
      ∀ k, k < n → s1.mem (s0.reg r + k) = st.mem (s0.reg r + k)) :
    ∀ (args : List (String × Kind)) (regs : List Nat) {env : List (String × SVal)}, (∀ r ∈ regs, r ∈ c.argRegs) →
    calleeEnv ctx c s args regs = some env → semEnv ctx s0 ρ env = envIn c s1 args regs
  | [], _, env, _, h => by
    simp only [calleeEnv] at h; injection h with h; subst h; simp [semEnv, envIn]
  | _ :: _, [], env, _, h => by
    simp only [calleeEnv] at h; injection h with h; subst h; simp [semEnv, envIn]
  | (n, .number) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none => simp [hrec] at h
    | some env' =>
      simp only [hrec, Option.map] at h
      injection h with h
      subst h
      have ih := semEnv_calleeEnv hentry hfacts hreg hmem hfr hmemF hmuts hmemM args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec
      simp only [semEnv, List.map_cons, envIn, semv] at ih ⊢
      rw [ih, hreg x (hr x (List.mem_cons_self ..))]
  | (n, .bytesConst cnt) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hrec : calleeEnv ctx c s args regs with
    | none =>
      cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 <;> simp [hf, hrec] at h
    | some env' =>
      have ih := semEnv_calleeEnv hentry hfacts hreg hmem hfr hmemF hmuts hmemM args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec
      cases hf : findRun s x (Lin.const cnt) ctx.contract.regions 0 with
      | some j =>
        simp only [hf, hrec] at h
        injection h with h
        subst h
        obtain ⟨b0, l0, _, hreg0, e1, e2⟩ := findRun_spec hf
        have hreg0' : ctx.contract.regions[j]? = some (b0, l0) := by simpa using hreg0
        have hm := List.mem_of_getElem? hreg0'
        have lt := regions_lt hm
        have rx : s1.reg x = s0.reg b0 := by
          have := hreg x (hr x (List.mem_cons_self ..))
          rw [e1, ev_var, hentry b0 lt.1] at this
          omega
        have rl : cnt = l0.val s0 := by
          have hl0 := RegionLen.ev_row hentry l0 lt.2
          rw [← e2, ev_const] at hl0
          omega
        have hbytes : (List.range (l0.val s0)).map (fun k => (s1.mem (s0.reg b0 + k)).val) = (List.range (l0.val s0)).map (fun k => (s0.mem (s0.reg b0 + k)).val) :=
          List.map_congr_left fun k hk => congrArg Fin.val (hmem b0 l0 hm k (List.mem_range.mp hk))
        simp only [semEnv, List.map_cons, envIn, semv, hreg0', runBytes] at ih ⊢
        rw [ih, rx, rl, hbytes]
      | none =>
        simp only [hf, hrec] at h
        cases hfs : findRunSlice ctx s x (Lin.const cnt) with
        | some joo =>
          obtain ⟨j, off, slen⟩ := joo
          simp only [hfs] at h
          injection h with h
          subst h
          obtain ⟨b0, l0, hreg0, hoff, hslen, hp1, hp2, hp3⟩ := findRunSlice_spec hfs
          have hm := List.mem_of_getElem? hreg0
          have lt := regions_lt hm
          have p1 := plain_sound hp1 ρ hfacts
          have p2 := plain_sound hp2 ρ hfacts
          have p3 := plain_sound hp3 ρ hfacts
          simp only [Row.holds, hoff, ev_sub, ev_add, ev_var, ev_const] at p1 p2 p3
          have hx := hreg x (hr x (List.mem_cons_self ..))
          have hb0 := hentry b0 lt.1
          have hl0 := RegionLen.ev_row hentry l0 lt.2
          have rx : s0.reg b0 + (ev ρ off).toNat = s1.reg x := by
            rw [hoff, ev_sub, ev_var]; omega
          have rl : (ev ρ slen).toNat = cnt := by
            rw [hslen, ev_const]; omega
          have hbytes : sliceBytes s0.mem (s0.reg b0) (ev ρ off).toNat (ev ρ slen).toNat =
              (List.range cnt).map (fun k => (s1.mem (s1.reg x + k)).val) := by
            unfold sliceBytes
            rw [rl]
            apply List.map_congr_left
            intro k hk
            have hk' := List.mem_range.mp hk
            have hmemk := hmem b0 l0 hm ((ev ρ off).toNat + k) (by rw [hoff, ev_sub, ev_var] at *; omega)
            rw [← rx, Nat.add_assoc]
            exact congrArg Fin.val hmemk.symm
          simp only [semEnv, List.map_cons, envIn, semv, hreg0] at ih ⊢
          rw [ih, hbytes]
        | none =>
          simp only [hfs] at h
          split at h
          next res hfr_o =>
            injection h with h; subst h
            cases hcw : Lin.isConst (Lin.sub (s.reg x) (Lin.var RSP)) with
            | none => simp [hcw] at hfr_o
            | some cw =>
              cases hsp : s.sp with
              | none => simp [hcw, hsp] at hfr_o
              | some sp =>
                simp only [hcw, hsp] at hfr_o
                split at hfr_o
                next hbd =>
                  cases hfb : frameBytesVal s cw cnt with
                  | none => simp [hfb] at hfr_o
                  | some sv =>
                    simp only [hfb, Option.map_some, Option.some.injEq] at hfr_o; subst hfr_o
                    rcases frameBytesVal_spec hfb with ⟨fr, hmemfr, hoff, hblen, rfl⟩ | ⟨bc, hmem_m⟩
                    · obtain ⟨hfr1, _, heb_or, _, hfr_val, _⟩ := hfr fr hmemfr
                      have heb_pos : 0 < fr.elemBytes := by rcases heb_or with h1 | h1 | h1 | h1 <;> omega
                      have hx := hreg x (hr x (List.mem_cons_self ..))
                      have ecw := ev_isConst (ρ := ρ) hcw
                      simp only [ev_sub, ev_var] at ecw
                      have hrsp := hentry RSP ctx.rsp_lt
                      have hbytes : (List.range (fr.len * fr.elemBytes)).map
                          (fun k => (seqByteVal ctx.defs fr.f (semvArgs ctx s0 ρ fr.args) (k / fr.elemBytes) / 256 ^ (k % fr.elemBytes)) % 256) =
                          (List.range cnt).map (fun k => (s1.mem (s1.reg x + k)).val) := by
                        have hlen' : fr.len * fr.elemBytes = cnt := hblen
                        rw [hlen']
                        apply List.map_congr_left
                        intro k hk
                        have hk' := List.mem_range.mp hk
                        have hq_lt : k / fr.elemBytes < fr.len :=
                          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlen'.symm ▸ hk')
                        have hvalk := hfr_val (k / fr.elemBytes) hq_lt
                        rw [seqByteVal_eq hvalk, hoff]
                        rw [load_byteAt_gen fr.elemBytes _ (k % fr.elemBytes) st.mem (Nat.mod_lt k heb_pos)]
                        have hm' := hmemF sp cw cnt hsp hbd.1 hbd.2.1 hbd.2.2 k hk'
                        have hdm : (k / fr.elemBytes) * fr.elemBytes + k % fr.elemBytes = k := by
                          have := Nat.div_add_mod k fr.elemBytes
                          rw [Nat.mul_comm] at this
                          exact this
                        have haddr : ((s0.reg RSP : Int) + cw + ((k / fr.elemBytes * fr.elemBytes : Nat) : Int)).toNat + k % fr.elemBytes =
                            ((s0.reg RSP : Int) + cw + (k : Int)).toNat := by
                          have h1 : 0 ≤ (s0.reg RSP : Int) + cw := by omega
                          omega
                        have haddr2 : s1.reg x + k = ((s0.reg RSP : Int) + cw + (k : Int)).toNat := by omega
                        rw [haddr, haddr2, hm']
                      simp only [semEnv, List.map_cons, envIn, semv] at ih ⊢
                      rw [ih, hbytes]
                    · obtain ⟨base, n1, bs, hloc, _, _, hsem, hblen, hmemst⟩ := hmuts (.frame cw cnt) sv bc hmem_m
                      obtain ⟨hn1, _, hcw1, hcw2, hbase⟩ := hloc
                      rw [hn1] at hblen; rw [hbase] at hmemst
                      have hx := hreg x (hr x (List.mem_cons_self ..))
                      have ecw := ev_isConst (ρ := ρ) hcw
                      simp only [ev_sub, ev_var] at ecw
                      have hrsp := hentry RSP ctx.rsp_lt
                      have hbytes : bs = (List.range cnt).map (fun k => (s1.mem (s1.reg x + k)).val) := by
                        apply List.ext_getElem (by simp [hblen])
                        intro k h1 h2
                        simp only [List.getElem_map, List.getElem_range]
                        have hm' := hmemF sp cw cnt hsp hbd.1 hbd.2.1 hbd.2.2 k (by omega)
                        have hpos_base : 0 ≤ (s0.reg RSP : Int) + cw := by omega
                        have ha1 : s1.reg x + k = ((s0.reg RSP : Int) + cw + (k : Int)).toNat := by omega
                        have ha2 : ((s0.reg RSP : Int) + cw).toNat + k = ((s0.reg RSP : Int) + cw + (k : Int)).toNat := by omega
                        rw [ha1, hm', ← ha2, hmemst k h1]
                      simp only [semEnv, List.map_cons, envIn] at ih ⊢
                      rw [ih, hsem, hbytes]
                next => simp at hfr_o
          next =>
            cases hcm : callerMutAt ctx s x cnt with
            | none => simp [hcm] at h
            | some kmb =>
              rcases kmb with ⟨k, mv, bc⟩
              cases k with
              | frame _ _ => simp [hcm] at h
              | out w =>
                simp only [hcm] at h
                split at h
                next =>
                  injection h with h; subst h
                  obtain ⟨hlk, nm, r0, hout, hmr, hev⟩ := callerMutAt_spec hcm
                  obtain ⟨base, n1, bs, hloc, _, _, hsem, hblen, hmemst⟩ := hmuts (.out w) mv bc (lookup_mem hlk)
                  obtain ⟨_, nm', r0', hout', hbase⟩ := hloc
                  rw [hout] at hout'; injection hout' with heq; injection heq with _ heq; injection heq with hr0 hn1
                  subst hr0 hn1 hbase
                  have hx := hreg x (hr x (List.mem_cons_self ..))
                  have hev' := hev hentry
                  have hx_eq : s1.reg x = s0.reg r0 := by omega
                  have hbytes : bs = (List.range cnt).map (fun k => (s1.mem (s1.reg x + k)).val) := by
                    apply List.ext_getElem (by simp [hblen])
                    intro k h1 h2
                    simp only [List.getElem_map, List.getElem_range]
                    rw [hx_eq, hmemM w nm r0 cnt hout hmr k (by omega), hmemst k h1]
                  simp only [semEnv, List.map_cons, envIn] at ih ⊢
                  rw [ih, hsem, hbytes]
                next => cases h
  | (_, .out _) :: args, _ :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    exact semEnv_calleeEnv hentry hfacts hreg hmem hfr hmemF hmuts hmemM args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) h
  | (n, .inout cnt) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hcm : callerMutAt ctx s x cnt with
    | none => simp [hcm] at h
    | some kmb =>
      rcases kmb with ⟨k, mv, bc⟩
      cases hrec : calleeEnv ctx c s args regs with
      | none => simp [hcm, hrec] at h
      | some env' =>
        simp only [hcm, hrec, Option.some.injEq] at h
        subst h
        have ih := semEnv_calleeEnv hentry hfacts hreg hmem hfr hmemF hmuts hmemM args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec
        obtain ⟨hlk, hkspec⟩ := callerMutAt_spec hcm
        obtain ⟨base, n1, bs, hloc, _, _, hsem, hblen, hmemst⟩ := hmuts k mv bc (lookup_mem hlk)
        have hbytes : bs = (List.range cnt).map (fun j => (s1.mem (s1.reg x + j)).val) := by
          cases k with
          | out w =>
            obtain ⟨nm, r0, hout, hmr, hev⟩ := hkspec
            obtain ⟨_, nm1, r1, hout1, rfl⟩ := hloc
            rw [hout] at hout1; injection hout1 with h1; injection h1 with _ h2; injection h2 with hr1 hn1
            subst hr1 hn1
            have hrx : s1.reg x = s0.reg r0 := by
              have h1 := hreg x (hr x (List.mem_cons_self ..))
              have h2 := hev hentry
              omega
            apply List.ext_getElem (by simp [hblen])
            intro j h1 h2
            simp only [List.getElem_map, List.getElem_range]
            rw [hrx, hmemM w nm r0 cnt hout hmr j (by omega), hmemst j h1]
          | frame cw fn =>
            obtain ⟨hfn, hpos, sp, hsp, hcw1, hspcw, hcw2, hcw⟩ := hkspec
            obtain ⟨hn1, _, _, _, hbase⟩ := hloc
            rw [hfn] at hn1; rw [hn1] at hblen; rw [hbase] at hmemst
            have hx := hreg x (hr x (List.mem_cons_self ..))
            have ecw := ev_isConst (ρ := ρ) hcw
            simp only [ev_sub, ev_var] at ecw
            have hrsp := hentry RSP ctx.rsp_lt
            apply List.ext_getElem (by simp [hblen])
            intro j h1 h2
            simp only [List.getElem_map, List.getElem_range]
            have hm' := hmemF sp cw cnt hsp hspcw hcw2 hpos j (by omega)
            have hpos_base : 0 ≤ (s0.reg RSP : Int) + cw := by omega
            have ha1 : s1.reg x + j = ((s0.reg RSP : Int) + cw + (j : Int)).toNat := by omega
            have ha2 : ((s0.reg RSP : Int) + cw).toNat + j = ((s0.reg RSP : Int) + cw + (j : Int)).toNat := by omega
            rw [ha1, hm', ← ha2, hmemst j h1]
        simp only [semEnv, List.map_cons, envIn] at ih ⊢
        rw [ih, hsem, hbytes]
  | (n, .bytes len) :: args, x :: regs, env, hr, h => by
    simp only [calleeEnv] at h
    cases hl : c.regOf len with
    | none =>
      simp only [hl] at h
      have ih := semEnv_calleeEnv hentry hfacts hreg hmem hfr hmemF hmuts hmemM args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) h
      simp only [envIn, hl]
      exact ih
    | some l1 =>
      simp only [hl] at h
      cases hrec : calleeEnv ctx c s args regs with
      | none =>
        cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 <;> simp [hf, hrec] at h
      | some env' =>
        have ih := semEnv_calleeEnv hentry hfacts hreg hmem hfr hmemF hmuts hmemM args regs (fun r m => hr r (List.mem_cons_of_mem _ m)) hrec
        have hl1 : l1 ∈ c.argRegs := regOfIn_mem len c.args c.argRegs l1 hl
        cases hf : findRun s x (s.reg l1) ctx.contract.regions 0 with
        | some j =>
          simp only [hf, hrec] at h
          injection h with h
          subst h
          obtain ⟨b0, l0, _, hreg0, e1, e2⟩ := findRun_spec hf
          have hreg0' : ctx.contract.regions[j]? = some (b0, l0) := by simpa using hreg0
          have hm := List.mem_of_getElem? hreg0'
          have lt := regions_lt hm
          have rx : s1.reg x = s0.reg b0 := by
            have := hreg x (hr x (List.mem_cons_self ..))
            rw [e1, ev_var, hentry b0 lt.1] at this
            omega
          have rl : s1.reg l1 = l0.val s0 := by
            have := hreg l1 hl1
            rw [e2, RegionLen.ev_row hentry l0 lt.2] at this
            omega
          have hbytes : (List.range (l0.val s0)).map (fun k => (s1.mem (s0.reg b0 + k)).val) = (List.range (l0.val s0)).map (fun k => (s0.mem (s0.reg b0 + k)).val) :=
            List.map_congr_left fun k hk => congrArg Fin.val (hmem b0 l0 hm k (List.mem_range.mp hk))
          simp only [semEnv, List.map_cons, envIn, hl, semv, hreg0', runBytes] at ih ⊢
          rw [ih, rx, rl, hbytes]
        | none =>
          simp only [hf, hrec] at h
          cases hfs : findRunSlice ctx s x (s.reg l1) with
          | none => simp [hfs] at h
          | some joo =>
            obtain ⟨j, off, slen⟩ := joo
            simp only [hfs] at h
            injection h with h
            subst h
            obtain ⟨b0, l0, hreg0, hoff, hslen, hp1, hp2, hp3⟩ := findRunSlice_spec hfs
            have hm := List.mem_of_getElem? hreg0
            have lt := regions_lt hm
            have p1 := plain_sound hp1 ρ hfacts
            have p2 := plain_sound hp2 ρ hfacts
            have p3 := plain_sound hp3 ρ hfacts
            simp only [Row.holds, hoff, ev_sub, ev_add, ev_var] at p1 p2 p3
            have hx := hreg x (hr x (List.mem_cons_self ..))
            have hl' := hreg l1 hl1
            have hb0 := hentry b0 lt.1
            have hl0 := RegionLen.ev_row hentry l0 lt.2
            have rx : s0.reg b0 + (ev ρ off).toNat = s1.reg x := by
              rw [hoff, ev_sub, ev_var]; omega
            have rl : (ev ρ slen).toNat = s1.reg l1 := by
              rw [hslen]; omega
            have hbytes : sliceBytes s0.mem (s0.reg b0) (ev ρ off).toNat (ev ρ slen).toNat =
                (List.range (s1.reg l1)).map (fun k => (s1.mem (s1.reg x + k)).val) := by
              unfold sliceBytes
              rw [rl]
              apply List.map_congr_left
              intro k hk
              have hk' := List.mem_range.mp hk
              have hmemk := hmem b0 l0 hm ((ev ρ off).toNat + k) (by rw [hoff, ev_sub, ev_var] at *; omega)
              rw [← rx, Nat.add_assoc]
              exact congrArg Fin.val hmemk.symm
            simp only [semEnv, List.map_cons, envIn, hl, semv, hreg0] at ih ⊢
            rw [ih, hbytes]

/-! ## The state after a call -/

/-- What the unknowns are after a call: those made for the registers (`m` of them, from `n` on) are what
the registers then hold. -/
def afterRho (m n : Nat) (ρ : Nat → Int) (s2 : State) : Nat → Int :=
  fun k => if n ≤ k ∧ k < n + m then (s2.reg (k - n) : Int) else ρ k

theorem afterRho_agree (m n : Nat) (ρ : Nat → Int) (s2 : State) : Agree n ρ (afterRho m n ρ s2) := by
  intro k hk
  show ρ k = if n ≤ k ∧ k < n + m then (s2.reg (k - n) : Int) else ρ k
  rw [if_neg (by omega)]

theorem afterRho_new (m n : Nat) (ρ : Nat → Int) (s2 : State) {r : Nat} (hr : r < m) : afterRho m n ρ s2 (n + r) = s2.reg r := by
  show (if n ≤ n + r ∧ n + r < n + m then (s2.reg (n + r - n) : Int) else ρ (n + r)) = s2.reg r
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

theorem afterCall_wf {ctx : Ctx} {s : Sym} (wf : WF ctx s) (c : Contract) (hm : c.regs = ctx.nreg) (sp : Int) : WF ctx (s.afterCall c sp) := by
  refine ⟨Nat.le_trans wf.base (Nat.le_add_right _ _), ?_, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨wf.words.table, fun j r h => bounded_mono (Nat.le_add_right _ _) (wf.words.atoms j r h), fun x ids h => by simp [Sym.afterCall] at h,
     wf.words.rotrs, wf.words.wrote, fun _ _ h => nomatch h⟩,
    fun k m => Known.wf_mono (Nat.le_add_right _ _) (Nat.le_refl _) (wf.known k m),
    fun rg h => let ⟨b1, b2⟩ := wf.range rg h; ⟨bounded_mono (Nat.le_add_right _ _) b1, fun v mv => SVal.bounded_mono (Nat.le_add_right _ _) (b2 v mv)⟩,
    fun k mv bc m => SVal.bounded_mono (Nat.le_add_right _ _) (wf.muts k mv bc (pruneFrameMutsBelow_mem m).1),
    fun v mv o m => ⟨Nat.lt_of_lt_of_le (wf.mutBytes v mv o m).1 (Nat.le_add_right _ _), SVal.bounded_mono (Nat.le_add_right _ _) (wf.mutBytes v mv o m).2.1, bounded_mono (Nat.le_add_right _ _) (wf.mutBytes v mv o m).2.2⟩,
    wf.noMutWrote, wf.noMutWroteW, wf.noMutRange⟩
  · intro r hr
    show bounded (s.nvars + c.regs) (if c.scratch.contains r = true then Lin.var (s.nvars + r) else s.reg r)
    split
    · exact bounded_var (by omega)
    · exact bounded_mono (Nat.le_add_right _ _) (wf.reg r hr)
  · intro o v m
    exact bounded_mono (Nat.le_add_right _ _) (wf.frame o v (List.mem_filter.mp m).1)
  · intro o i m
    exact wf.frameW o i (List.mem_filter.mp m).1
  · intro o v m
    exact bounded_mono (Nat.le_add_right _ _) (wf.frameB o v (List.mem_filter.mp m).1)
  · intro fr m
    exact FrameRun.bounded_mono (Nat.le_add_right _ _) (wf.frameRuns fr (List.mem_filter.mp m).1)
  · intro f m
    simp only [Sym.afterCall, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := scratch_lt hr
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show s.nvars + r < s.nvars + c.regs by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show s.nvars + r < s.nvars + c.regs by omega))
    · exact bounded_mono (Nat.le_add_right _ _) (wf.facts f m)
  · intro v r o m
    have := wf.bytes v r o m
    exact ⟨Nat.lt_of_lt_of_le this.1 (Nat.le_add_right _ _), bounded_mono (Nat.le_add_right _ _) this.2⟩
  · intro f m
    exact SFact.bounded_mono (Nat.le_add_right _ _) (wf.spec f m)
  · intro w o x m
    exact ⟨bounded_mono (Nat.le_add_right _ _) (wf.wrote w o x m).1, bounded_mono (Nat.le_add_right _ _) (wf.wrote w o x m).2⟩

theorem each_bounds_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    {i : Instr} (F : Fits ctx st i c) (p q : Program) (H : Holds ctx s0 ρ s st) :
    ∀ (bs : List (String × Nat)) {items rest : Items},
    each (fun (xb : String × Nat) =>
      match c.regOf xb.1 with
      | some rb => entail s.facts (Lin.sub (Lin.const ((xb.2 : Int) - 1)) (s.reg rb))
      | none => pure ()) bs items = .ok ((), rest) →
    ∀ x b, (x, b) ∈ bs → ∀ r, c.regOf x = some r → (afterCall p q i st).reg r < b
  | [], _, _, _, _, _, m, _, _ => nomatch m
  | (x0, b0) :: more, items, rest, h, x, b, m, r, hr => by
    simp only [each] at h
    obtain ⟨_, r1, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      rw [hr] at e1
      have hok := entail_sound e1 ρ H.facts
      simp only [holds_iff, ev_sub, ev_const] at hok
      have rarg : r ∈ c.argRegs := regOfIn_mem x0 c.args c.argRegs r hr
      obtain ⟨r16, rne⟩ := F.arg rarg
      have hreg := H.reg r r16
      rw [afterCall_reg F.link rne]; omega
    | tail _ mt => exact each_bounds_sound F p q H more e2 x b mt r hr

theorem each_atLeast_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    {i : Instr} (F : Fits ctx st i c) (p q : Program) (H : Holds ctx s0 ρ s st) :
    ∀ (al : List (String × Nat)) {items rest : Items},
    each (fun (xk : String × Nat) =>
      match c.regOf xk.1 with
      | some rb => entail s.facts (Lin.sub (s.reg rb) (Lin.const xk.2))
      | none => pure ()) al items = .ok ((), rest) →
    ∀ x k, (x, k) ∈ al → ∀ r, c.regOf x = some r → k ≤ (afterCall p q i st).reg r
  | [], _, _, _, _, _, m, _, _ => nomatch m
  | (x0, k0) :: more, items, rest, h, x, k, m, r, hr => by
    simp only [each] at h
    obtain ⟨_, r1, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      rw [hr] at e1
      have hok := entail_sound e1 ρ H.facts
      simp only [holds_iff, ev_sub, ev_const] at hok
      have rarg : r ∈ c.argRegs := regOfIn_mem x0 c.args c.argRegs r hr
      obtain ⟨r16, rne⟩ := F.arg rarg
      have hreg := H.reg r r16
      rw [afterCall_reg F.link rne]; omega
    | tail _ mt => exact each_atLeast_sound F p q H more e2 x k mt r hr

theorem each_preLines_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    {i : Instr} (F : Fits ctx st i c) (p q : Program) (H : Holds ctx s0 ρ s st) :
    ∀ (pl : List (Int × List (String × Int))) {items rest : Items},
    each (fun (kt : Int × List (String × Int)) =>
      entail s.facts (preLineRow c s.reg kt.1 kt.2)) pl items = .ok ((), rest) →
    ∀ k ts, (k, ts) ∈ pl → 0 ≤ preLineVal c (afterCall p q i st) k ts
  | [], _, _, _, _, _, m => nomatch m
  | (k0, ts0) :: more, items, rest, h, k, ts, m => by
    simp only [each] at h
    obtain ⟨_, r1, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      have hok := entail_sound e1 ρ H.facts
      simp only [ev_preLineRow] at hok
      unfold preLineVal
      have hcongr := foldl_preLine_congr c (fun r => ev ρ (s.reg r)) (fun r => ((afterCall p q i st).reg r : Int))
        (fun x r hr => by
          have rarg : r ∈ c.argRegs := regOfIn_mem x c.args c.argRegs r hr
          obtain ⟨r16, rne⟩ := F.arg rarg
          rw [afterCall_reg F.link rne, H.reg r r16]) ts0 0
      exact (congrArg (0 ≤ k0 + ·) hcongr).mp hok
    | tail _ mt => exact each_preLines_sound F p q H more e2 k ts mt

theorem stackAt_afterCall {ctx : Ctx} {st : State} {i : Instr} {c : Contract} (F : Fits ctx st i c) (p q : Program) :
    c.stackAt (afterCall p q i st) = c.stackAt st := by
  unfold Contract.stackAt
  cases hsb : c.stackBits with
  | none => rfl
  | some sb =>
    cases hr : c.regOf sb.arg with
    | none => simp only [hr]
    | some r =>
      have rarg : r ∈ c.argRegs := regOfIn_mem sb.arg c.args c.argRegs r hr
      simp only [hr, afterCall_reg F.link (F.arg rarg).2]

private theorem div_le_of_lt_succ {a sub div d : Nat} (hd : 0 < div) (h : a < sub + div * (d + 1)) :
    (a - sub) / div ≤ d := by
  have hpos : 0 < div * (d + 1) := Nat.mul_pos hd (Nat.succ_pos d)
  have : (a - sub) / div < d + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; omega)
  omega

private theorem div_succ_le_of_sub {a b sub div : Nat} (hd : 0 < div) (h1 : a + div ≤ b) (h2 : sub + div ≤ b) :
    (a - sub) / div + 1 ≤ (b - sub) / div := by
  have hle : a - sub + div ≤ b - sub := by omega
  have : (a - sub) / div + 1 = (a - sub + div) / div := by rw [Nat.add_div_right _ hd]
  rw [this]; exact Nat.div_le_div_right hle

private theorem stack_below {b : StackBits} {d x : Nat} {a : Row} {ρ : Nat → Int}
    (hd : 0 < b.div) (ha : ev ρ a = (x : Int)) (h : 0 ≤ ev ρ (b.below a d)) : b.units x ≤ d := by
  simp only [StackBits.below, ev_sub, ev_const, ha] at h
  have hx : x < b.edge d := by omega
  unfold StackBits.units
  unfold StackBits.edge at hx
  split
  next hl =>
    rw [ite_eq_left hl] at hx
    exact div_le_of_lt_succ hd hx
  next hl =>
    rw [ite_eq_right hl] at hx
    exact bitsNat_le_of_lt_pow (div_lt_of_sub_lt hd (Nat.two_pow_pos _) hx)

private theorem stack_above {b : StackBits} {d x : Nat} {a : Row} {ρ : Nat → Int}
    (hd : 0 < b.div) (ha : ev ρ a = (x : Int)) (h : 0 ≤ ev ρ (b.above a d)) : d + 1 ≤ b.units x := by
  simp only [StackBits.above, ev_sub, ev_const, ha] at h
  have hx : b.edge d ≤ x := by omega
  unfold StackBits.units
  unfold StackBits.edge at hx
  split
  next hl =>
    rw [ite_eq_left hl] at hx
    exact le_div_of_le_sub hd hx
  next hl =>
    rw [ite_eq_right hl] at hx
    exact le_bitsNat_of_pow_le (le_div_of_le_sub hd hx)

private theorem stack_drop {p c : StackBits} {x y : Nat} {a b : Row} {ρ : Nat → Int}
    (hd : 0 < c.div) (hl : p.linear = c.linear) (hv : c.div = p.div) (hs : c.sub = p.sub)
    (ha : ev ρ a = (x : Int)) (hb : ev ρ b = (y : Int))
    (h1 : 0 ≤ ev ρ (c.dropGoal a b)) (h2 : 0 ≤ ev ρ (p.above a 0)) : c.units y + 1 ≤ p.units x := by
  simp only [StackBits.units, hl, ← hv, ← hs]
  simp only [StackBits.above, StackBits.edge, ev_sub, ev_const, ha, hl, ← hv, ← hs] at h2
  unfold StackBits.dropGoal at h1
  split
  next lin =>
    simp [lin, ev_sub, ev_const, ha, hb] at h1 h2
    exact div_succ_le_of_sub hd (by omega) (by omega)
  next bits =>
    simp [bits, ev_sub, ev_const, ev_add, ev_scale, ha, hb] at h1 h2
    have pos : 0 < (x - c.sub) / c.div := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    apply bitsNat_succ_le_of_double pos
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_assoc, Nat.mul_comm _ c.div]
    have := Nat.mul_div_le (y - c.sub) c.div
    omega

/-- The choice of comparison needs no hypothesis. Check the arithmetic
for the chosen case against the two actual entry values. -/
private theorem stackCompare_sound {s : Sym} {room : Int} {p c : StackBits} {a b : Row} {ρ : Nat → Int}
    {x y : Nat} {items rest : Items} (hf : ∀ f ∈ s.facts, f.holds ρ)
    (ha : ev ρ a = (x : Int)) (hb : ev ρ b = (y : Int))
    (h : stackCompare s room p c a b items = .ok ((), rest)) :
    ((c.step * c.units y : Nat) : Int) ≤ room + (p.step * p.units x : Nat) := by
  unfold stackCompare at h
  split at h
  next hsc =>
      obtain ⟨hstep, hp, hc, hl⟩ := hsc
      have strict (hr : 0 ≤ room + p.step) (hu : c.units y + 1 ≤ p.units x) :
          ((c.step * c.units y : Nat) : Int) ≤ room + (p.step * p.units x : Nat) := by
        have h1 := Nat.mul_le_mul_right (c.units y) hstep
        have h2 := Nat.mul_le_mul_left p.step hu
        rw [Nat.mul_succ] at h2
        omega
      cases ho : stackOrder s room p c a b with
      | mono =>
        simp only [ho] at h
        split at h
        next hmono =>
          obtain ⟨hr, hv, hs⟩ := hmono
          have e := entail_sound h ρ hf
          simp only [ev_sub, ha, hb] at e
          have hq : (y - c.sub) / c.div ≤ (x - p.sub) / p.div := by
            rw [hv]; exact Nat.div_le_div_right (by omega)
          have hu : c.units y ≤ p.units x := by
            simp only [StackBits.units, hl]
            split
            · exact hq
            · exact bitsNat_mono hq
          have := Nat.mul_le_mul hstep hu
          omega
        next => exact (refuse_ok h).elim
      | drop =>
        simp only [ho] at h
        split at h
        next hdrop =>
          obtain ⟨hr, hv, hs⟩ := hdrop
          obtain ⟨_, _, e1, e2⟩ := V.bind_ok h
          exact strict hr (stack_drop hc hl hv hs ha hb (entail_sound e1 ρ hf) (entail_sound e2 ρ hf))
        next => exact (refuse_ok h).elim
      | split d =>
        simp only [ho] at h
        split at h
        next hcut =>
          obtain ⟨_, _, e1, e2⟩ := V.bind_ok h
          have lo := stack_below hc hb (entail_sound e1 ρ hf)
          have hi := stack_above hp ha (entail_sound e2 ρ hf)
          exact strict hcut.1 (by omega)
        next => exact (refuse_ok h).elim
  · exact (refuse_ok h).elim

private theorem stackFixed_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    {room : Int} {items rest : Items} (H : Holds ctx s0 ρ s st)
    (h : stackFixed ctx s room items = .ok ((), rest)) :
    (ctx.contract.stack : Int) ≤ room + ctx.contract.stackAt s0 := by
  unfold stackFixed at h
  split at h
  · have := Contract.stack_le_stackAt ctx.contract s0
    omega
  cases hp : ctx.contract.stackBits with
  | none => simp [hp] at h; exact (refuse_ok h).elim
  | some p =>
    simp only [hp] at h
    cases hr : ctx.contract.regOf p.arg with
    | none => simp [hr] at h; exact (refuse_ok h).elim
    | some r =>
      simp only [hr] at h
      split at h
      next hpos =>
        have arg := regOfIn_mem p.arg ctx.contract.args ctx.contract.argRegs r hr
        have entry : ev ρ (Lin.var r) = (s0.reg r : Int) := by rw [ev_var, H.entry r (argRegs_spec arg).1]
        have hu := stack_above hpos.2.1 entry (entail_sound h ρ H.facts)
        have hmore : (-room - 1).toNat < p.step * p.units (s0.reg r) := by
          rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hpos.1]
          exact hu
        simp only [Contract.stackAt, hp, hr]
        omega
      next => exact (refuse_ok h).elim

theorem stackFitsMAt_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {sp : Int} {extra : Nat} {c : Contract}
    (harm : c.arm64 = ctx.contract.arm64) (H : Holds ctx s0 ρ s st) {items rest : Items}
    (h : stackFitsMAt ctx s sp extra c items = .ok ((), rest)) :
    sp ≤ 0 ∧ -(ctx.contract.stackAt s0 : Int) ≤ sp - extra - (c.stackAt st : Int) := by
  have hregs : c.regs = ctx.nreg := by unfold Ctx.nreg Contract.regs; rw [harm]
  let room := (ctx.contract.stack : Int) + sp - extra - c.stack
  unfold stackFitsMAt at h
  split at h
  · exact (refuse_ok h).elim
  next hsp =>
    refine ⟨by simpa using hsp, ?_⟩
    cases hc : c.stackBits with
    | none =>
      simp only [hc] at h
      have := stackFixed_sound H h
      simp only [Contract.stackAt, hc] at this ⊢
      omega
    | some cb =>
      simp only [hc] at h
      cases hr : c.regOf cb.arg with
      | none => simp [hr] at h; exact (refuse_ok h).elim
      | some r =>
        simp only [hr] at h
        have child := regOfIn_mem cb.arg c.args c.argRegs r hr
        have hb := (H.reg r (hregs ▸ (argRegs_spec child).1)).symm
        split at h
        next hz =>
          have := stackFixed_sound H h
          simp only [Contract.stackAt, hc, hr, beq_iff_eq.mp hz, Nat.zero_mul] at this ⊢
          omega
        next =>
          split at h
          · exact (refuse_ok h).elim
          next hdiv =>
            have hd : 0 < cb.div := by simp at hdiv; omega
            let n := room.toNat / cb.step
            let goal := cb.below (s.reg r) (if cb.linear then n else min 64 n)
            by_cases hcap : 0 ≤ room ∧ (ctx.contract.stackBits.isNone ∨ plain s.facts goal)
            · rw [ite_eq_left hcap] at h
              have hu := stack_below hd hb (entail_sound h ρ H.facts)
              have hle : cb.units (st.reg r) ≤ room.toNat / cb.step := by
                split at hu
                · exact hu
                · exact Nat.le_trans hu (Nat.min_le_right _ _)
              have hmul := Nat.le_trans (Nat.mul_le_mul_left cb.step hle) (Nat.mul_div_le _ _)
              have hpos : 0 ≤ room := hcap.1
              have := Contract.stack_le_stackAt ctx.contract s0
              simp only [Contract.stackAt, hc, hr] at this ⊢
              dsimp only [room] at hmul hpos
              omega
            · rw [ite_eq_right hcap] at h
              cases hp : ctx.contract.stackBits with
              | none => simp [hp] at h; exact (refuse_ok h).elim
              | some pb =>
                simp only [hp] at h
                cases hpr : ctx.contract.regOf pb.arg with
                | none => simp [hpr] at h; exact (refuse_ok h).elim
                | some pr =>
                  simp only [hpr] at h
                  have parent := regOfIn_mem pb.arg ctx.contract.args ctx.contract.argRegs pr hpr
                  have ha : ev ρ (Lin.var pr) = (s0.reg pr : Int) := by rw [ev_var, H.entry pr (argRegs_spec parent).1]
                  have := stackCompare_sound H.facts ha hb h
                  simp only [Contract.stackAt, hc, hr, hp, hpr]
                  omega

theorem stackFitsM_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {sp : Int} {c : Contract}
    {i : Instr} (F : Fits ctx st i c) (p q : Program) (H : Holds ctx s0 ρ s st) {items rest : Items}
    (h : stackFitsM ctx s sp c items = .ok ((), rest)) :
    sp ≤ 0 ∧ -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot - (c.stackAt (afterCall p q i st) : Int) := by
  rw [stackAt_afterCall F p q]
  exact stackFitsMAt_sound F.machine H h

theorem fixedPart_of_fixeds {ctx : Ctx} {s : Sym} {r n j b0 c0 : Nat}
    (hfp : fixedPart ctx s r n = some (j, b0, c0))
    {x0 : String} {r0 n0 : Nat} (hj : ctx.contract.fixeds[j]? = some (x0, r0, n0)) :
    ∃ off : Row, findOut (s.reg r) ctx.contract.fixeds 0 = some (.out j off) ∧
      Lin.isConst off = some (c0 : Int) ∧ c0 + n ≤ n0 ∧ b0 = r0 := by
  unfold fixedPart at hfp
  cases hfo : findOut (s.reg r) ctx.contract.fixeds 0 with
  | none =>
    simp only [hfo] at hfp
    cases hfr : findRegion (s.reg r) ctx.contract.regions 0 with
    | none => simp only [hfr] at hfp; cases hfp
    | some loc =>
      cases loc with
      | out _ _ => simp only [hfr] at hfp; cases hfp
      | frame _ => simp only [hfr] at hfp; cases hfp
      | data _ => simp only [hfr] at hfp; cases hfp
      | region k off =>
        simp only [hfr] at hfp
        cases hc : Lin.isConst off with
        | none => simp only [hc] at hfp; cases hfp
        | some c1 =>
          cases hrg : ctx.contract.regions[k]? with
          | none => simp only [hc, hrg] at hfp; cases hfp
          | some bl =>
            simp only [hc, hrg] at hfp
            split at hfp
            next =>
              injection hfp with hfp; injection hfp with ej _
              have hlt := (List.getElem?_eq_some_iff.mp hj).1
              omega
            next => cases hfp
  | some loc =>
    obtain ⟨j', off, x'', r'', n'', rfl, _, hj', _⟩ := findOut_spec hfo
    simp only [hfo] at hfp
    have hj'' : ctx.contract.fixeds[j']? = some (x'', r'', n'') := by simpa using hj'
    simp only [hj''] at hfp
    cases hc : Lin.isConst off with
    | none => simp only [hc] at hfp; cases hfp
    | some c1 =>
      simp only [hc] at hfp
      split at hfp
      next hcc =>
        injection hfp with hfp; injection hfp with ej eb; injection eb with eb ec
        subst ej eb ec
        rw [hj] at hj''; injection hj'' with hfx; injection hfx with ex er; injection er with er en
        subst ex er en
        have hcc' : 0 ≤ c1 ∧ c1 + (n : Int) ≤ (n0 : Int) := by simpa using hcc
        refine ⟨off, rfl, ?_, by omega, rfl⟩
        rw [Int.toNat_of_nonneg hcc'.1]; exact hc
      next => cases hfp

theorem callMboundsItem_sound {ctx : Ctx} {p q : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {sp : Int}
    {c : Contract} {i : Instr} (E : Setting ctx p s0) (F : Fits ctx st i c) (H : Holds ctx s0 ρ s st)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hsp0 : sp ≤ 0)
    (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot)
    {x : String} {o bd r1 n1 : Nat} {items rest : Items}
    (hfxmem : (x, r1, n1) ∈ c.fixeds)
    (e1 : (if !(o + 8 ≤ n1) then refuse "a called function bounds bytes outside its fixed run"
      else
        match fixedPart ctx s r1 n1 with
        | some (j, _, c0) =>
          match ctx.contract.fixeds[j]? with
          | some (x0, _, _) =>
            if ctx.contract.mbounds.any fun (x', o', bd') => x' == x0 && o' == c0 + o && bd' ≤ bd then pure ()
            else refuse "a called function bounds a number in a fixed run that is not bounded in this function's contract"
          | none => refuse "a called function bounds a number in memory that is not known to lie below that bound"
        | none =>
          match frameAt s r1 with
          | some cf =>
            if sp ≤ cf + (o : Int) ∧ cf + (o : Int) + 8 ≤ 0 then
              match s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
              | some (_, row) => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) row)
              | none => refuse "a called function bounds a number in the frame that is not a known cell"
            else refuse "a called function bounds a number outside the frame"
          | none => refuse "a called function bounds a number in memory that is not known to lie below that bound") items = .ok ((), rest)) :
    load (afterCall p q i st).mem ((afterCall p q i st).reg r1 + o) 8 < bd := by
  split at e1
  next => exact (refuse_ok e1).elim
  next hon =>
    have hon' : o + 8 ≤ n1 := by simpa using hon
    have hrarg : r1 ∈ c.argRegs := fixedsIn_mem c.args c.argRegs x r1 n1 hfxmem
    obtain ⟨r16, rne⟩ := F.arg hrarg
    have hreg1 : (afterCall p q i st).reg r1 = st.reg r1 := afterCall_reg F.link rne
    have hreg := H.reg r1 r16
    cases hfp : fixedPart ctx s r1 n1 with
    | some p0 =>
      obtain ⟨j, b0, c0⟩ := p0
      simp only [hfp] at e1
      cases hj : ctx.contract.fixeds[j]? with
      | none => simp only [hj] at e1; exact (refuse_ok e1).elim
      | some fx0 =>
        obtain ⟨x0, r0, n0⟩ := fx0
        simp only [hj] at e1
        split at e1
        next hany =>
          clear e1
          obtain ⟨⟨x', o', bd'⟩, hmb, hcond⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨hx', ho'⟩, hbd⟩ := hcond
          rw [hx', ho'] at hmb
          obtain ⟨off, hfo, hc, hcn, _⟩ := fixedPart_of_fixeds hfp hj
          obtain ⟨j', off', x'', r'', n'', hloc, _, hj', hoff⟩ := findOut_spec hfo
          have ej' : j' = j := by cases hloc; rfl
          have eo' : off' = off := by cases hloc; rfl
          rw [ej', Nat.sub_zero, hj] at hj'
          have er' : r'' = r0 := by cases hj'; rfl
          rw [eo', er'] at hoff
          have hm0 : (x0, r0, n0) ∈ ctx.contract.fixeds := List.mem_of_getElem? hj
          obtain ⟨hfit, hapart, _, hout0⟩ := E.fixedAt hm0
          have hmb0 : load s0.mem (s0.reg r0 + (c0 + o)) 8 < bd' := E.mbound hmb hm0
          have eoff := ev_isConst (ρ := ρ) hc
          rw [hoff, ev_sub, ev_var, H.entry r0 (fixeds_lt hm0)] at eoff
          have hst_r : st.reg r1 = s0.reg r0 + c0 := by omega
          have hstack := E.stackAt
          have hmem_eq : load (afterCall p q i st).mem ((afterCall p q i st).reg r1 + o) 8 =
              load s0.mem (s0.reg r0 + (c0 + o)) 8 := by
            rw [hreg1, hst_r, Nat.add_assoc]
            refine load_congr _ _ _ _ fun a ha1 ha2 => ?_
            have hslot : a < st.reg RSP - c.slot ∨ st.reg RSP ≤ a := by omega
            rw [afterCall_mem F.link (by omega) hslot]
            refine H.mem a ?_ ?_
            · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            · unfold Contract.inOut; rw [List.any_eq_false]
              intro ⟨x', r', n'⟩ hm'
              have := hout0 x' r' n' hm'
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [hmem_eq]; omega
        next => exact (refuse_ok e1).elim
    | none =>
      simp only [hfp] at e1
      cases hfa : frameAt s r1 with
      | none => simp only [hfa] at e1; exact (refuse_ok e1).elim
      | some cf =>
        simp only [hfa] at e1
        split at e1
        next hfr =>
          cases hfnd : s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
          | none => simp only [hfnd] at e1; exact (refuse_ok e1).elim
          | some cell =>
            simp only [hfnd] at e1
            have hmem := List.mem_of_find?_eq_some hfnd
            have hcell : cell.1 = cf + (o : Int) := by simpa using List.find?_some hfnd
            obtain ⟨g1, g2, g3⟩ := H.frame cell.1 cell.2 hmem
            rw [hcell] at g1 g2 g3
            have hok := entail_sound e1 ρ H.facts
            clear e1
            simp only [holds_iff, ev_sub, ev_const] at hok
            unfold frameAt at hfa
            have ecf := ev_isConst (ρ := ρ) hfa
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecf
            have hstack := E.stackAt
            have haddr : (afterCall p q i st).reg r1 + o = ((s0.reg RSP : Int) + (cf + (o : Int))).toNat := by
              rw [hreg1]; omega
            rw [haddr]
            have hmem_eq : load (afterCall p q i st).mem ((s0.reg RSP : Int) + (cf + (o : Int))).toNat 8 =
                load st.mem ((s0.reg RSP : Int) + (cf + (o : Int))).toNat 8 :=
              load_congr _ _ _ _ fun a ha1 ha2 => afterCall_mem F.link (by omega) (Or.inr (by omega))
            rw [hmem_eq]; omega
        next => exact (refuse_ok e1).elim

theorem callMboundsOne_sound {ctx : Ctx} {p q : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {sp : Int}
    {c : Contract} {i : Instr} (E : Setting ctx p s0) (F : Fits ctx st i c) (H : Holds ctx s0 ρ s st)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hsp0 : sp ≤ 0)
    (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot)
    {x : String} {o bd : Nat} :
    ∀ (fxs : List (String × Nat × Nat)) {items rest : Items},
    (∀ x' r' n', (x', r', n') ∈ fxs → (x', r', n') ∈ c.fixeds) →
    each (fun (xrn : String × Nat × Nat) =>
      if xrn.1 != x then pure ()
      else
        let (_, r, n) := xrn
        if !(o + 8 ≤ n) then refuse "a called function bounds bytes outside its fixed run"
        else
          match fixedPart ctx s r n with
          | some (j, _, c0) =>
            match ctx.contract.fixeds[j]? with
            | some (x0, _, _) =>
              if ctx.contract.mbounds.any fun (x', o', bd') => x' == x0 && o' == c0 + o && bd' ≤ bd then pure ()
              else refuse "a called function bounds a number in a fixed run that is not bounded in this function's contract"
            | none => refuse "a called function bounds a number in memory that is not known to lie below that bound"
          | none =>
            match frameAt s r with
            | some cf =>
              if sp ≤ cf + (o : Int) ∧ cf + (o : Int) + 8 ≤ 0 then
                match s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
                | some (_, row) => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) row)
                | none => refuse "a called function bounds a number in the frame that is not a known cell"
              else refuse "a called function bounds a number outside the frame"
            | none => refuse "a called function bounds a number in memory that is not known to lie below that bound") fxs items = .ok ((), rest) →
    ∀ r n, (x, r, n) ∈ fxs → load (afterCall p q i st).mem ((afterCall p q i st).reg r + o) 8 < bd
  | [], _, _, _, _, _, _, m => nomatch m
  | (x1, r1, n1) :: more, items, rest, hsub, h, r, n, m => by
    simp only [each] at h
    obtain ⟨_, r_mid, e1, e2⟩ := V.bind_ok h
    cases m with
    | tail _ mt => exact callMboundsOne_sound E F H hsp hsp0 hlow more (fun a b d hm => hsub a b d (List.mem_cons_of_mem _ hm)) e2 r n mt
    | head =>
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at e1
      exact callMboundsItem_sound E F H hsp hsp0 hlow (hsub x r1 n1 (List.mem_cons_self ..)) e1

theorem callMboundsOk_sound {ctx : Ctx} {p q : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {sp : Int}
    {c : Contract} {i : Instr} (E : Setting ctx p s0) (F : Fits ctx st i c) (H : Holds ctx s0 ρ s st)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hsp0 : sp ≤ 0)
    (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot) :
    ∀ (mbs : List (String × Nat × Nat)) {items rest : Items},
    each (fun (xob : String × Nat × Nat) =>
      let (x, o, bd) := xob
      each (fun (xrn : String × Nat × Nat) =>
        if xrn.1 != x then pure ()
        else
          let (_, r, n) := xrn
          if !(o + 8 ≤ n) then refuse "a called function bounds bytes outside its fixed run"
          else
            match fixedPart ctx s r n with
            | some (j, _, c0) =>
              match ctx.contract.fixeds[j]? with
              | some (x0, _, _) =>
                if ctx.contract.mbounds.any fun (x', o', bd') => x' == x0 && o' == c0 + o && bd' ≤ bd then pure ()
                else refuse "a called function bounds a number in a fixed run that is not bounded in this function's contract"
              | none => refuse "a called function bounds a number in memory that is not known to lie below that bound"
            | none =>
              match frameAt s r with
              | some cf =>
                if sp ≤ cf + (o : Int) ∧ cf + (o : Int) + 8 ≤ 0 then
                  match s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
                  | some (_, row) => entail s.facts (Lin.sub (Lin.const ((bd : Int) - 1)) row)
                  | none => refuse "a called function bounds a number in the frame that is not a known cell"
                else refuse "a called function bounds a number outside the frame"
              | none => refuse "a called function bounds a number in memory that is not known to lie below that bound") c.fixeds) mbs items = .ok ((), rest) →
    ∀ x o bd, (x, o, bd) ∈ mbs → ∀ r n, (x, r, n) ∈ c.fixeds → load (afterCall p q i st).mem ((afterCall p q i st).reg r + o) 8 < bd
  | [], _, _, _, _, _, _, m, _, _, _ => nomatch m
  | (x0, o0, bd0) :: more, items, rest, h, x, o, bd, m, r, n, hfx => by
    simp only [each] at h
    obtain ⟨_, r1, e1, e2⟩ := V.bind_ok h
    cases m with
    | head => exact callMboundsOne_sound E F H hsp hsp0 hlow c.fixeds (fun _ _ _ hm => hm) e1 r n hfx
    | tail _ mt => exact callMboundsOk_sound E F H hsp hsp0 hlow more e2 x o bd mt r n hfx

theorem bytesConstPart_spec {ctx : Ctx} {s : Sym} {r n : Nat} {x0 : String} {r0 c0 : Nat}
    (h : bytesConstPart ctx s r n = some (x0, r0, c0)) :
    ∃ n0 c1, (x0, r0, n0) ∈ ctx.contract.bytesConsts ∧
      Lin.isConst (Lin.sub (s.reg r) (Lin.var r0)) = some c1 ∧ 0 ≤ c1 ∧ c1 + (n : Int) ≤ (n0 : Int) ∧ c1.toNat = c0 := by
  unfold bytesConstPart at h
  obtain ⟨⟨x0', r0', n0⟩, hmem, hfs⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hfs
  cases hc : Lin.isConst (Lin.sub (s.reg r) (Lin.var r0')) with
  | none => simp [hc] at hfs
  | some c1 =>
    simp only [hc] at hfs
    split at hfs
    next hcc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
      injection hfs with hfs
      obtain ⟨rfl, rfl, rfl⟩ : x0' = x0 ∧ r0' = r0 ∧ c1.toNat = c0 := by simpa using hfs
      exact ⟨n0, c1, hmem, hc, hcc.1, hcc.2, rfl⟩
    next => simp at hfs

theorem callRegBoundsOk_sound {ctx : Ctx} {p q : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {sp : Int}
    {c : Contract} {i : Instr} (E : Setting ctx p s0) (F : Fits ctx st i c) (H : Holds ctx s0 ρ s st)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hsp0 : sp ≤ 0)
    (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot)
    {items rest : Items} (h : callRegBoundsOk ctx s sp c items = .ok ((), rest)) :
    ∀ x o sz bd, (x, o, sz, bd) ∈ c.regBounds → ∀ r n, (x, r, n) ∈ c.bytesConsts → o + sz ≤ n →
      load (afterCall p q i st).mem ((afterCall p q i st).reg r + o) sz < bd := by
  intro x o sz bd hrb r n hbc hon
  obtain ⟨_, _, h1⟩ := each_mem h (x, o, sz, bd) hrb
  have hany_t : (c.bytesConsts.any fun p => p.1 == x) = true :=
    List.any_eq_true.mpr ⟨(x, r, n), hbc, by simp⟩
  simp only [hany_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨_, _, h2⟩ := each_mem h1 (x, r, n) hbc
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hon, decide_true, Bool.not_true] at h2
  have hrarg : r ∈ c.argRegs := bytesConstsIn_argRegs c.args c.argRegs x r n hbc
  obtain ⟨r16, rne⟩ := F.arg hrarg
  have hreg1 : (afterCall p q i st).reg r = st.reg r := afterCall_reg F.link rne
  have hreg := H.reg r r16
  have hstack := E.stackAt
  cases hbp : bytesConstPart ctx s r n with
  | some p0 =>
    obtain ⟨x0, r0, c0⟩ := p0
    simp only [hbp] at h2
    split at h2
    next hany =>
      clear h2
      obtain ⟨⟨x', o', sz', bd'⟩, hrb0, hcond⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hbd⟩ := hcond
      obtain ⟨n0, c1, hbc0, hc, hc0, hcn0, hc1⟩ := bytesConstPart_spec hbp
      subst hc1
      have hrm0 : (r0, .const n0) ∈ ctx.contract.regions :=
        bytesConstsIn_mem_regions ctx.contract ctx.contract.args ctx.contract.argRegs x' r0 n0 hbc0
      have hr0lt : r0 < ctx.nreg := (regions_lt hrm0).1
      obtain ⟨hfit, hapart⟩ := E.regionAt hrm0
      have eoff := ev_isConst (ρ := ρ) hc
      rw [ev_sub, ev_var, H.entry r0 hr0lt] at eoff
      have hst_r : st.reg r = s0.reg r0 + c1.toNat := by omega
      have hrb_lt : load s0.mem (s0.reg r0 + (c1.toNat + o)) sz' < bd' :=
        E.regBound hrb0 hbc0 (by omega)
      have hmem_eq : load (afterCall p q i st).mem ((afterCall p q i st).reg r + o) sz' =
          load s0.mem (s0.reg r0 + (c1.toNat + o)) sz' := by
        rw [hreg1, hst_r, Nat.add_assoc]
        refine load_congr _ _ _ _ fun a ha1 ha2 => ?_
        have hslot : a < st.reg RSP - c.slot ∨ st.reg RSP ≤ a := by
          simp only [RegionLen.val] at hapart; omega
        rw [afterCall_mem F.link (by omega) hslot]
        refine H.mem a ?_ ?_
        · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, RegionLen.val] at hapart ⊢; omega
        · exact E.region_notOut hrm0 (by omega) (by simp only [RegionLen.val]; omega)
      rw [hmem_eq]; omega
    next => exact (refuse_ok h2).elim
  | none =>
    simp only [hbp] at h2
    cases hfa : frameAt s r with
    | none => simp only [hfa] at h2; exact (refuse_ok h2).elim
    | some cf =>
      simp only [hfa] at h2
      split at h2
      next hfr =>
        unfold frameAt at hfa
        have ecf := ev_isConst (ρ := ρ) hfa
        rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecf
        have haddr : (afterCall p q i st).reg r + o = ((s0.reg RSP : Int) + (cf + (o : Int))).toNat := by
          rw [hreg1]; omega
        have hmem_eq : load (afterCall p q i st).mem ((s0.reg RSP : Int) + (cf + (o : Int))).toNat sz =
            load st.mem ((s0.reg RSP : Int) + (cf + (o : Int))).toNat sz :=
          load_congr _ _ _ _ fun a ha1 ha2 => afterCall_mem F.link (by omega) (Or.inr (by omega))
        split at h2
        next hany =>
          clear h2
          obtain ⟨fr, hfrm, hfrcond⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hfrcond
          obtain ⟨heb, hbdany⟩ := hfrcond
          obtain ⟨⟨bo, bd'⟩, hbom, hboc⟩ := List.any_eq_true.mp hbdany
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hboc
          obtain ⟨⟨hoffeq, hbole⟩, hbdle⟩ := hboc
          have hfrh := H.frameRuns fr hfrm
          have hlt := hfrh.2.2.2.2.2 bo bd' hbom hbole
          have heqpos : ((s0.reg RSP : Int) + fr.off + (bo : Int)).toNat = ((s0.reg RSP : Int) + (cf + (o : Int))).toNat := by omega
          rw [haddr, hmem_eq, ← heb, ← heqpos]
          omega
        next =>
          split at h2
          next hsz8 =>
            have hsz8' : sz = 8 := by simpa using hsz8
            subst hsz8'
            cases hfnd : s.frame.find? (fun cell => cell.1 == cf + (o : Int)) with
            | none => simp only [hfnd] at h2; exact (refuse_ok h2).elim
            | some cell =>
              simp only [hfnd] at h2
              have hmem := List.mem_of_find?_eq_some hfnd
              have hcell : cell.1 = cf + (o : Int) := by simpa using List.find?_some hfnd
              obtain ⟨g1, g2, g3⟩ := H.frame cell.1 cell.2 hmem
              rw [hcell] at g1 g2 g3
              have hok := entail_sound h2 ρ H.facts
              simp only [holds_iff, ev_sub, ev_const] at hok
              rw [haddr, hmem_eq]; omega
          next =>
            split at h2
            next hsz1 =>
              have hsz1' : sz = 1 := by simpa using hsz1
              subst hsz1'
              cases hfnd : s.frameB.find? (fun cell => cell.1 == cf + (o : Int)) with
              | none => simp only [hfnd] at h2; exact (refuse_ok h2).elim
              | some cell =>
                simp only [hfnd] at h2
                have hmem := List.mem_of_find?_eq_some hfnd
                have hcell : cell.1 = cf + (o : Int) := by simpa using List.find?_some hfnd
                obtain ⟨g1, g2, g3⟩ := H.frameB cell.1 cell.2 hmem
                rw [hcell] at g1 g2 g3
                have hok := entail_sound h2 ρ H.facts
                simp only [ev_sub, ev_const] at hok
                rw [haddr, hmem_eq]; omega
            next => exact (refuse_ok h2).elim
      next => exact (refuse_ok h2).elim

theorem bufSpanIn_regOf {c : Contract} {reg : Nat → Nat} {name : String} :
    ∀ {args : List (String × Kind)} {regs : List Nat} {b l : Nat},
      bufSpanIn c reg name args regs = some (b, l) → ∃ r, regOfIn name args regs = some r
  | [], _, _, _, h => by simp [bufSpanIn] at h
  | _, [], _, _, h => by simp [bufSpanIn] at h
  | (n, k) :: args, r :: regs, b, l, h => by
    unfold bufSpanIn at h
    unfold regOfIn
    split at h
    next heq => rw [if_pos heq]; exact ⟨r, rfl⟩
    next hne => rw [if_neg hne]; exact bufSpanIn_regOf h

theorem spanRowIn_sound {c : Contract} {st1 : State} {ρ : Nat → Int} {reg : Nat → Row} {name : String}
    (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (reg r)) :
    ∀ {args : List (String × Kind)} {regs : List Nat} {br lr : Row} {b l : Nat},
      (∀ r ∈ regs, r ∈ c.argRegs) →
      spanRowIn c reg name args regs = some (br, lr) →
      bufSpanIn c st1.reg name args regs = some (b, l) →
      (b : Int) = ev ρ br ∧ (l : Int) = ev ρ lr
  | [], _, _, _, _, _, _, h, _ => by simp [spanRowIn] at h
  | _, [], _, _, _, _, _, h, _ => by simp [spanRowIn] at h
  | (n, k) :: args, r :: regs, br, lr, b, l, hsub, hs, hb => by
    unfold spanRowIn at hs
    unfold bufSpanIn at hb
    split at hs
    next heq =>
      rw [if_pos heq] at hb
      cases k with
      | bytes len =>
        cases hl : c.regOf len with
        | none => simp [hl] at hs
        | some rl =>
          simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs hb
          obtain ⟨rfl, rfl⟩ := hs
          obtain ⟨rfl, rfl⟩ := hb
          exact ⟨hreg r (hsub r (List.mem_cons_self ..)), hreg rl (regOfIn_mem len c.args c.argRegs rl hl)⟩
      | bytesConst cnt | out cnt | fixed cnt | inout cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hs hb
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨hreg r (hsub r (List.mem_cons_self ..)), by rw [ev_const]⟩
      | valArray _ _ _ => simp at hs
      | number => simp at hs
    next hne =>
      rw [if_neg hne] at hb
      exact spanRowIn_sound hreg (fun r' mr' => hsub r' (List.mem_cons_of_mem _ mr')) hs hb

theorem spanRowIn_to_bufSpan {c : Contract} {st1 : State} {ρ : Nat → Int} {reg : Nat → Row} {name : String}
    (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (reg r)) :
    ∀ {args : List (String × Kind)} {regs : List Nat} {br lr : Row},
      (∀ r ∈ regs, r ∈ c.argRegs) →
      spanRowIn c reg name args regs = some (br, lr) →
      ∃ b l, bufSpanIn c st1.reg name args regs = some (b, l) ∧ (b : Int) = ev ρ br ∧ (l : Int) = ev ρ lr
  | [], _, _, _, _, h => by simp [spanRowIn] at h
  | _, [], _, _, _, h => by simp [spanRowIn] at h
  | (n, k) :: args, r :: regs, br, lr, hsub, hs => by
    unfold spanRowIn at hs
    unfold bufSpanIn
    split at hs
    next heq =>
      rw [if_pos heq]
      cases k with
      | bytes len =>
        cases hl : c.regOf len with
        | none => simp [hl] at hs
        | some rl =>
          simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨st1.reg r, st1.reg rl, by simp [hl], hreg r (hsub r (List.mem_cons_self ..)),
                 hreg rl (regOfIn_mem len c.args c.argRegs rl hl)⟩
      | bytesConst cnt | out cnt | fixed cnt | inout cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨st1.reg r, cnt, rfl, hreg r (hsub r (List.mem_cons_self ..)), by rw [ev_const]⟩
      | valArray _ _ _ => simp at hs
      | number => simp at hs
    next hne =>
      rw [if_neg hne]
      exact spanRowIn_to_bufSpan hreg (fun r' mr' => hsub r' (List.mem_cons_of_mem _ mr')) hs

theorem line_disjoint_of_aligned_hi {rx nx ry ny L : Nat} (hL : 0 < L)
    (hle : rx + nx ≤ ry) (hal : ry % L = 0) :
    ∀ i < nx, ∀ j < ny, (rx + i) / L ≠ (ry + j) / L := by
  intro i hi j _
  have h1 : (rx + i) / L < ry / L := by
    have hmul := Nat.div_add_mod ry L
    rw [hal, Nat.add_zero] at hmul
    exact Nat.div_lt_of_lt_mul (by omega)
  have h2 : ry / L ≤ (ry + j) / L := Nat.div_le_div_right (Nat.le_add_right _ _)
  omega

theorem div_ne_of_dvd {a b L L' : Nat} (hL : 0 < L) (hdvd : L' % L = 0) (hne : a / L' ≠ b / L') :
    a / L ≠ b / L := by
  intro heq
  have hk : L' = L * (L' / L) := by
    have := Nat.div_add_mod L' L; rw [hdvd, Nat.add_zero] at this; exact this.symm
  rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq] at hne
  exact hne rfl

theorem subSpanOf_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) {b l : Row} {name : String} {bv lv : Nat}
    (hb : (bv : Int) = ev ρ b) (hl : (lv : Int) = ev ρ l)
    (h : subSpanOf ctx s b l name = true) :
    ∃ bu lu, ctx.contract.bufSpan s0 name = some (bu, lu) ∧ bu ≤ bv ∧ bv + lv ≤ bu + lu := by
  unfold subSpanOf at h
  cases hsp : spanRow ctx.contract Lin.var name with
  | none => simp [hsp] at h
  | some bl =>
    obtain ⟨buR, luR⟩ := bl
    simp only [hsp, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hreg0 : ∀ r ∈ ctx.contract.argRegs, (s0.reg r : Int) = ev ρ (Lin.var r) := by
      intro r hr
      have hrlt : r < ctx.nreg := argRegs_lt hr
      rw [ev_var, H.entry r hrlt]
    obtain ⟨bu, lu, hbu, hbe, hle⟩ := spanRowIn_to_bufSpan hreg0 (fun _ m => m) hsp
    have p1 := plain_sound h1 ρ H.facts
    have p2 := plain_sound h2 ρ H.facts
    simp only [ev_sub, ev_add] at p1 p2
    exact ⟨bu, lu, hbu, by omega, by omega⟩

theorem inFrameSpan_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st)
    (hspBound : ∀ sp, s.sp = some sp → -(ctx.contract.stackAt s0 : Int) ≤ sp)
    {b l : Row} {vx nx : Nat}
    (hb : (vx : Int) = ev ρ b) (hl : (nx : Int) = ev ρ l)
    (h : inFrameSpan s b l = true) :
    s0.reg RSP - ctx.contract.stackAt s0 ≤ vx ∧ vx + nx ≤ s0.reg RSP := by
  unfold inFrameSpan at h
  cases hsp : s.sp with
  | none => simp [hsp] at h
  | some sp =>
    cases hcf : Lin.isConst (Lin.sub b (Lin.var RSP)) with
    | none => simp [hsp, hcf] at h
    | some cf =>
      simp only [hsp, hcf, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hspcf, hle⟩ := h
      have hstack := hspBound sp hsp
      have hcfEq := ev_isConst (ρ := ρ) hcf
      simp only [ev_sub, ev_var] at hcfEq
      have hrsp := H.entry RSP ctx.rsp_lt
      have hpl := plain_sound hle ρ H.facts
      simp only [ev_sub, ev_const] at hpl
      have hfit := E.pre.2.2.1
      omega

theorem spanRowIn_apart_frame {c : Contract} {s0 : State} {ρ : Nat → Int} {name : String} {bR lR : Row} {bu lu : Nat}
    (hreg : ∀ r l, (r, l) ∈ c.regions → s0.reg r + l.val s0 ≤ s0.reg RSP - c.stackAt s0 ∨ s0.reg RSP + c.slot ≤ s0.reg r)
    (hout : ∀ x r n, (x, r, n) ∈ c.outs → s0.reg r + n ≤ s0.reg RSP - c.stackAt s0 ∨ s0.reg RSP + c.slot ≤ s0.reg r)
    (hfix : ∀ x r n, (x, r, n) ∈ c.fixeds → s0.reg r + n ≤ s0.reg RSP - c.stackAt s0 ∨ s0.reg RSP + c.slot ≤ s0.reg r)
    (he : ∀ r ∈ c.argRegs, (s0.reg r : Int) = ev ρ (Lin.var r)) :
    ∀ (args : List (String × Kind)) (regs : List Nat),
      (∀ r ∈ regs, r ∈ c.argRegs) →
      (∀ r l, (r, l) ∈ regionsIn c args regs → (r, l) ∈ c.regions) →
      (∀ x r n, (x, r, n) ∈ outsIn args regs → (x, r, n) ∈ c.outs) →
      (∀ x r n, (x, r, n) ∈ fixedsIn args regs → (x, r, n) ∈ c.fixeds) →
      spanRowIn c Lin.var name args regs = some (bR, lR) →
      (bu : Int) = ev ρ bR → (lu : Int) = ev ρ lR →
      bu + lu ≤ s0.reg RSP - c.stackAt s0 ∨ s0.reg RSP + c.slot ≤ bu
  | [], _, _, _, _, _, h, _, _ => by simp [spanRowIn] at h
  | _, [], _, _, _, _, h, _, _ => by simp [spanRowIn] at h
  | (n, k) :: args, r :: regs, hrm, hrM, hoM, hfM, h, hbu, hlu => by
    simp only [spanRowIn] at h
    split at h
    next _ =>
      cases k with
      | number | valArray _ _ _ => simp at h
      | bytes len =>
        cases hl : c.regOf len with
        | none => simp [hl] at h
        | some l =>
          simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have e1 := he r (hrm r (by simp))
          have e2 := he l (regOfIn_mem len c.args c.argRegs l hl)
          have hdisj := hreg r (.reg l) (hrM r (.reg l) (by simp [regionsIn, hl]))
          simp only [RegionLen.val] at hdisj
          omega
      | bytesConst cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have e1 := he r (hrm r (by simp))
        have hdisj := hreg r (.const cnt) (hrM r (.const cnt) (by simp [regionsIn]))
        simp only [RegionLen.val] at hdisj
        simp only [ev_const] at hlu
        omega
      | out cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have e1 := he r (hrm r (by simp))
        have hdisj := hout n r cnt (hoM n r cnt (by simp [outsIn]))
        simp only [ev_const] at hlu
        omega
      | inout cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have e1 := he r (hrm r (by simp))
        have hdisj := hout n r cnt (hoM n r cnt (by simp [outsIn]))
        simp only [ev_const] at hlu
        omega
      | fixed cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have e1 := he r (hrm r (by simp))
        have hdisj := hfix n r cnt (hfM n r cnt (by simp [fixedsIn]))
        simp only [ev_const] at hlu
        omega
    next =>
      apply spanRowIn_apart_frame hreg hout hfix he args regs
      · intro r' m; exact hrm r' (List.mem_cons_of_mem _ m)
      · intro r' l' m; apply hrM
        cases k with
        | bytes len => simp only [regionsIn]; cases hl : c.regOf len <;> simp [m]
        | _ => simp [regionsIn, m]
      · intro x' r' n' m; apply hoM; cases k <;> simp [outsIn, m]
      · intro x' r' n' m; apply hfM; cases k <;> simp [fixedsIn, m]
      · exact h
      · exact hbu
      · exact hlu

theorem anyBufSubSpan_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st)
    {b l : Row} {vy ny : Nat}
    (hb : (vy : Int) = ev ρ b) (hl : (ny : Int) = ev ρ l)
    (h : anyBufSubSpan ctx s b l = true) :
    vy + ny ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ vy := by
  unfold anyBufSubSpan at h
  simp only [List.any_eq_true] at h
  obtain ⟨⟨nm, k⟩, _, hk⟩ := h
  have hsub : subSpanOf ctx s b l nm = true := by
    cases k <;> simp at hk <;> exact hk
  unfold subSpanOf at hsub
  cases hsr : spanRow ctx.contract Lin.var nm with
  | none => simp [hsr] at hsub
  | some bl =>
    obtain ⟨buR, luR⟩ := bl
    simp only [hsr, Bool.and_eq_true] at hsub
    obtain ⟨h1, h2⟩ := hsub
    have hreg0 : ∀ r ∈ ctx.contract.argRegs, (s0.reg r : Int) = ev ρ (Lin.var r) := by
      intro r hr
      rw [ev_var, H.entry r (argRegs_lt hr)]
    obtain ⟨bu, lu, _, hbe, hle⟩ := spanRowIn_to_bufSpan hreg0 (fun _ m => m) hsr
    have p1 := plain_sound h1 ρ H.facts
    have p2 := plain_sound h2 ρ H.facts
    simp only [ev_sub, ev_add] at p1 p2
    have hapart := spanRowIn_apart_frame
      (fun r l m => (E.pre.2.2.2.2.2.1 r l m).2)
      (fun x r n m => (E.pre.2.2.2.2.2.2.1 x r n m).2.1)
      (fun x r n m => (E.pre.2.2.2.2.2.2.2.2.1 x r n m).2.1)
      hreg0 ctx.contract.args ctx.contract.argRegs
      (fun _ m => m) (fun _ _ m => m) (fun _ _ _ m => m) (fun _ _ _ m => m)
      hsr hbe hle
    omega

theorem disjointPairOk_sound {ctx : Ctx} {p : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st)
    (hspBound : ∀ sp, s.sp = some sp → -(ctx.contract.stackAt s0 : Int) ≤ sp)
    {bx lx by_ ly : Row} {vx nx vy ny L : Nat} (hL : 0 < L)
    (hbx : (vx : Int) = ev ρ bx) (hlx : (nx : Int) = ev ρ lx)
    (hby : (vy : Int) = ev ρ by_) (hly : (ny : Int) = ev ρ ly)
    (h : disjointPairOk ctx s bx lx by_ ly L = true) :
    ∀ i < nx, ∀ j < ny, (vx + i) / L ≠ (vy + j) / L := by
  unfold disjointPairOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((((h0 | h0) | ⟨hal, hle⟩) | ⟨hal, hle⟩) | ⟨hL1, hfr⟩) | ⟨⟨u, v, L'⟩, hm, ⟨hL', hdvd⟩, hsub⟩
  · have e := ev_isConst (ρ := ρ) h0; intro i hi; omega
  · have e := ev_isConst (ρ := ρ) h0; intro _ _ j hj; omega
  · have ⟨_, hmod⟩ := isAligned_sound E H hal
    have hle' := plain_sound hle ρ H.facts
    simp only [ev_sub, ev_add] at hle'
    have hmodN : vy % L = 0 := by rw [← hby] at hmod; exact_mod_cast hmod
    exact line_disjoint_of_aligned_hi hL (by omega) hmodN
  · have ⟨_, hmod⟩ := isAligned_sound E H hal
    have hle' := plain_sound hle ρ H.facts
    simp only [ev_sub, ev_add] at hle'
    have hmodN : vx % L = 0 := by rw [← hbx] at hmod; exact_mod_cast hmod
    intro i hi j hj
    exact Ne.symm (line_disjoint_of_aligned_hi hL (by omega) hmodN j hj i hi)
  · subst hL1
    rcases hfr with ⟨hinf, hany⟩ | ⟨hinf, hany⟩
    · have ⟨hf1, hf2⟩ := inFrameSpan_sound E H hspBound hbx hlx hinf
      have ha := anyBufSubSpan_sound E H hby hly hany
      intro i hi j hj; simp only [Nat.div_one]; omega
    · have ⟨hf1, hf2⟩ := inFrameSpan_sound E H hspBound hby hly hinf
      have ha := anyBufSubSpan_sound E H hbx hlx hany
      intro i hi j hj; simp only [Nat.div_one]; omega
  · rcases hsub with ⟨hsu, hsv⟩ | ⟨hsv, hsu⟩
    · obtain ⟨bu, lu, hbu, hbu1, hbu2⟩ := subSpanOf_sound H hbx hlx hsu
      obtain ⟨bv, lv, hbv, hbv1, hbv2⟩ := subSpanOf_sound H hby hly hsv
      intro i hi j hj
      have hne := E.disjoint hm hL' hbu hbv (vx - bu + i) (by omega) (vy - bv + j) (by omega)
      have e1 : bu + (vx - bu + i) = vx + i := by omega
      have e2 : bv + (vy - bv + j) = vy + j := by omega
      rw [e1, e2] at hne
      exact div_ne_of_dvd hL hdvd hne
    · obtain ⟨bv, lv, hbv, hbv1, hbv2⟩ := subSpanOf_sound H hbx hlx hsv
      obtain ⟨bu, lu, hbu, hbu1, hbu2⟩ := subSpanOf_sound H hby hly hsu
      intro i hi j hj
      have hne := E.disjoint hm hL' hbu hbv (vy - bu + j) (by omega) (vx - bv + i) (by omega)
      have e1 : bu + (vy - bu + j) = vy + j := by omega
      have e2 : bv + (vx - bv + i) = vx + i := by omega
      rw [e1, e2] at hne
      exact Ne.symm (div_ne_of_dvd hL hdvd hne)

theorem valArrayAtIn_to_bufSpan {c : Contract} {reg : Nat → Nat} {name : String} {r l ch el : Nat} :
    ∀ (args : List (String × Kind)) (regs : List Nat),
      (∀ r' ∈ regs, r' ∈ c.argRegs) →
      valArrayAtIn c name args regs = some (r, l, ch, el) →
      bufSpanIn c reg name args regs = some (reg r, el * (reg l / ch)) ∧ r ∈ c.argRegs ∧ l ∈ c.argRegs
  | [], _, _, h => by simp [valArrayAtIn] at h
  | _, [], _, h => by simp [valArrayAtIn] at h
  | (n, k) :: args, r0 :: regs, hrm, h => by
    simp only [valArrayAtIn] at h
    split at h
    next hnm =>
      cases k with
      | valArray len ch0 el0 =>
        cases hl : c.regOf len with
        | none => simp [hl] at h
        | some l0 =>
          simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨by simp [bufSpanIn, hnm, hl], hrm r0 (by simp), regOfIn_mem len c.args c.argRegs l0 hl⟩
      | _ => simp at h
    next hne =>
      obtain ⟨hb, hr, hl⟩ := valArrayAtIn_to_bufSpan (reg := reg) args regs (fun r' m => hrm r' (List.mem_cons_of_mem _ m)) h
      have hneF : (n == name) = false := by simp [hne]
      exact ⟨by simp [bufSpanIn, hneF, hb], hr, hl⟩

private theorem findValArray_mem {addr : Row} : ∀ (vas : List (String × Nat × Nat × Nat × Nat)) (start k : Nat)
    {x : String} {r l ch el : Nat} {c : Int},
    findValArray addr vas start = some (k, x, r, l, ch, el, c) →
    (x, r, l, ch, el) ∈ vas ∧ Lin.isConst (Lin.sub addr (Lin.var r)) = some c ∧ 0 ≤ c
  | [], _, _, _, _, _, _, _, _, h => by simp [findValArray] at h
  | (x0, r0, l0, ch0, el0) :: more, start, k, x, r, l, ch, el, c, h => by
    simp only [findValArray] at h
    cases hc : Lin.isConst (Lin.sub addr (Lin.var r0)) with
    | none =>
      simp only [hc] at h
      obtain ⟨h1, h2, h3⟩ := findValArray_mem more (start + 1) k h
      exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
    | some c0 =>
      simp only [hc] at h
      split at h
      next hok =>
        injection h with h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨List.mem_cons_self .., hc, hok.1⟩
      next =>
        obtain ⟨h1, h2, h3⟩ := findValArray_mem more (start + 1) k h
        exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩

theorem valArraySpanDisjointOk_sound {ctx : Ctx} {p : Program} {s0 st st1 : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st)
    (hspBound : ∀ sp, s.sp = some sp → -(ctx.contract.stackAt s0 : Int) ≤ sp)
    (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (s.reg r))
    {vaName : String} {by_ ly : Row} {vx nx vy ny L : Nat} (hL : 0 < L)
    (hbx : c.bufSpan st1 vaName = some (vx, nx))
    (hby : (vy : Int) = ev ρ by_) (hly : (ny : Int) = ev ρ ly)
    (h : valArraySpanDisjointOk ctx s c vaName by_ ly L = true) :
    ∀ i < nx, ∀ j < ny, (vx + i) / L ≠ (vy + j) / L := by
  unfold valArraySpanDisjointOk at h
  cases hva : valArrayAtIn c vaName c.args c.argRegs with
  | none => simp [hva] at h
  | some q =>
    obtain ⟨rx, rl, ch, el⟩ := q
    simp only [hva] at h
    obtain ⟨hbuf, hrxM, hrlM⟩ := valArrayAtIn_to_bufSpan (reg := st1.reg) c.args c.argRegs (fun _ m => m) hva
    rw [Contract.bufSpan, hbuf] at hbx
    simp only [Option.some.injEq, Prod.mk.injEq] at hbx
    rcases hbx with ⟨rfl, rfl⟩
    have hrxEq := hreg rx hrxM
    have hrlEq := hreg rl hrlM
    by_cases hpos : (0 < ch && 0 < el) = true
    · simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
      obtain ⟨hch, hel⟩ := hpos
      by_cases hly0 : (Lin.isConst ly == some 0) = true
      · have e0 : Lin.isConst ly = some 0 := beq_iff_eq.mp hly0
        have ec := ev_isConst (ρ := ρ) e0; intro _ _ j hj; omega
      · simp only [hly0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
        rcases h with hslice | hframe
        · cases hfv : findValArray (s.reg rx) ctx.contract.valArrays 0 with
          | none => simp [hfv] at hslice
          | some t =>
            obtain ⟨k, x0, r0, l0, ch0, el0, d⟩ := t
            simp only [hfv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hslice
            obtain ⟨⟨⟨⟨⟨⟨hva0, hcheq⟩, heleq⟩, hd0⟩, hdmod⟩, hlen⟩, hdisj⟩ := hslice
            subst hcheq; subst heleq
            obtain ⟨hmem, hdiff, _⟩ := findValArray_mem ctx.contract.valArrays 0 k hfv
            obtain ⟨hbuf0, hr0M, hl0M⟩ := valArrayAtIn_to_bufSpan (reg := s0.reg) ctx.contract.args ctx.contract.argRegs (fun _ m => m) hva0
            have hdiffEq := ev_isConst (ρ := ρ) hdiff
            simp only [ev_sub, ev_var] at hdiffEq
            have hr0Eq := H.entry r0 (argRegs_lt hr0M)
            have hl0Eq := H.entry l0 (argRegs_lt hl0M)
            have hlenP := plain_sound hlen ρ H.facts
            simp only [ev_sub, ev_add, ev_var, ev_const] at hlenP
            have hdMul : el * (d.toNat / el) = d.toNat := by
              have hmodI : ((d.toNat : Int) % (el : Int)) = 0 := by rw [Int.toNat_of_nonneg hd0]; exact hdmod
              have hmodN : d.toNat % el = 0 := by exact_mod_cast hmodI
              have := Nat.div_add_mod d.toNat el
              omega
            have hsumDiv : d.toNat / el + st1.reg rl / ch ≤ s0.reg l0 / ch := by
              have h1 : (d.toNat / el + st1.reg rl / ch) * ch ≤ s0.reg l0 := by
                have h2 : (st1.reg rl / ch) * ch ≤ st1.reg rl := Nat.div_mul_le_self _ _
                have hcast : (((d.toNat / el) * ch : Nat) : Int) = ((d.toNat : Int) / (el : Int)) * (ch : Int) := by
                  rw [Int.natCast_mul, Int.natCast_ediv]
                have h3 : (d.toNat / el) * ch + st1.reg rl ≤ s0.reg l0 := by omega
                rw [Nat.add_mul]; omega
              exact (Nat.le_div_iff_mul_le hch).mpr h1
            have hsubHi : d.toNat + el * (st1.reg rl / ch) ≤ el * (s0.reg l0 / ch) := by
              have := Nat.mul_le_mul_left el hsumDiv
              rw [Nat.mul_add, hdMul] at this
              exact this
            have hrxVal : st1.reg rx = s0.reg r0 + d.toNat := by omega
            rcases hdisj with ⟨hL1, hinf⟩ | ⟨⟨u, v, L'⟩, hm, ⟨hL', hdvd⟩, hpair⟩
            · subst hL1
              have ⟨hf1, hf2⟩ := inFrameSpan_sound E H hspBound hby hly hinf
              have hvaF := (E.valArray hmem).2.1
              intro i hi j hj; simp only [Nat.div_one]; omega
            · rcases hpair with ⟨rfl, hsubv⟩ | ⟨rfl, hsubu⟩
              · obtain ⟨bv, lv, hbv, hbv1, hbv2⟩ := subSpanOf_sound H hby hly hsubv
                intro i hi j hj
                have hne := E.disjoint hm hL' hbuf0 hbv (d.toNat + i) (by omega) (vy - bv + j) (by omega)
                have e1 : s0.reg r0 + (d.toNat + i) = st1.reg rx + i := by omega
                have e2 : bv + (vy - bv + j) = vy + j := by omega
                rw [e1, e2] at hne
                exact div_ne_of_dvd hL hdvd hne
              · obtain ⟨bu, lu, hbu, hbu1, hbu2⟩ := subSpanOf_sound H hby hly hsubu
                intro i hi j hj
                have hne := E.disjoint hm hL' hbu hbuf0 (vy - bu + j) (by omega) (d.toNat + i) (by omega)
                have e1 : bu + (vy - bu + j) = vy + j := by omega
                have e2 : s0.reg r0 + (d.toNat + i) = st1.reg rx + i := by omega
                rw [e1, e2] at hne
                exact Ne.symm (div_ne_of_dvd hL hdvd hne)
        · by_cases hL1 : L = 1
          · subst hL1
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hframe
            cases hsp : s.sp with
            | none => simp [hsp] at hframe
            | some sp =>
              cases hcf : frameAt s rx with
              | none => simp [hsp, hcf] at hframe
              | some cf =>
                simp only [hsp, hcf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hframe
                obtain ⟨⟨hspcf, hcf0⟩, hcases⟩ := hframe
                have hstack := hspBound sp hsp
                have hcfEq := ev_isConst (ρ := ρ) hcf
                simp only [ev_sub, ev_var] at hcfEq
                have hrsp := H.entry RSP ctx.rsp_lt
                have hfit := E.pre.2.2.1
                rcases hcases with ⟨hfits, hany⟩ | hslot
                · have hpl := plain_sound hfits ρ H.facts
                  simp only [ev_sub, ev_const] at hpl
                  have hdiv : st1.reg rl / ch ≤ (-cf).toNat / el := by
                    have hlt : st1.reg rl < ((-cf).toNat / el + 1) * ch := by
                      have hcast : ((((-cf).toNat / el + 1 : Nat) * ch : Nat) : Int) =
                          ((((-cf).toNat / el : Nat) : Int) + 1) * (ch : Int) := by push_cast; rfl
                      omega
                    have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
                    omega
                  have hmul : el * (st1.reg rl / ch) ≤ (-cf).toNat :=
                    Nat.le_trans (Nat.mul_le_mul_left el hdiv) (Nat.mul_div_le _ _)
                  have ha := anyBufSubSpan_sound E H hby hly hany
                  intro i hi j hj; simp only [Nat.div_one]; omega
                · cases hcf2 : Lin.isConst (Lin.sub by_ (Lin.var RSP)) with
                  | none => simp [hcf2] at hslot
                  | some cf2 =>
                    simp only [hcf2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hslot
                    have hcf2Eq := ev_isConst (ρ := ρ) hcf2
                    simp only [ev_sub, ev_var] at hcf2Eq
                    rcases hslot with ⟨⟨_, _⟩, hbelow⟩ | ⟨⟨hcfle, _⟩, habove⟩
                    · have hpl := plain_sound hbelow ρ H.facts
                      simp only [ev_sub, ev_const] at hpl
                      intro i hi j hj; simp only [Nat.div_one]; omega
                    · have hpl := plain_sound habove ρ H.facts
                      simp only [ev_sub, ev_const] at hpl
                      have hdiv : st1.reg rl / ch ≤ (cf2 - cf).toNat / el := by
                        have hlt : st1.reg rl < ((cf2 - cf).toNat / el + 1) * ch := by
                          have hcast : ((((cf2 - cf).toNat / el + 1 : Nat) * ch : Nat) : Int) =
                              ((((cf2 - cf).toNat / el : Nat) : Int) + 1) * (ch : Int) := by push_cast; rfl
                          omega
                        have := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
                        omega
                      have hmul : el * (st1.reg rl / ch) ≤ (cf2 - cf).toNat :=
                        Nat.le_trans (Nat.mul_le_mul_left el hdiv) (Nat.mul_div_le _ _)
                      intro i hi j hj; simp only [Nat.div_one]; omega
          · have hne1 : (L != 1) = true := by simp [hL1]
            simp [hne1] at hframe
    · simp [hpos] at h

theorem callAlignsOk_sound_of {ctx : Ctx} {p : Program} {s0 st st1 : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st)
    (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (s.reg r)) :
    ∀ (als : List (String × Nat)) {items rest : Items},
      each (fun (x, al) =>
        if al == 0 then pure ()
        else match c.regOf x with
        | some r =>
          if isAligned ctx.contract (s.reg r) al then pure ()
          else refuse s!"argument `{x}` is not shown to be {al}-byte aligned"
        | none => pure ()) als items = .ok ((), rest) →
      ∀ x al, (x, al) ∈ als → 0 < al → ∀ r, c.regOf x = some r → st1.reg r % al = 0
  | [], _, _, _, _, _, m, _, _, _ => by cases m
  | (x0, al0) :: more, items, rest, h, x, al, m, hpos, r, hr => by
    simp only [each] at h
    obtain ⟨_, _, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      have hne : (al0 == 0) = false := by simp; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hr] at e1
      split at e1
      next hal =>
        have ⟨_, hmod⟩ := isAligned_sound E H hal
        have hrr := hreg r (regOfIn_mem x0 c.args c.argRegs r hr)
        rw [← hrr] at hmod
        exact_mod_cast hmod
      next => exact (refuse_ok e1).elim
    | tail _ mt => exact callAlignsOk_sound_of E H hreg more e2 x al mt hpos r hr

theorem callDisjointOk_sound_of {ctx : Ctx} {p : Program} {s0 st st1 : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st)
    (hspBound : ∀ sp, s.sp = some sp → -(ctx.contract.stackAt s0 : Int) ≤ sp)
    (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (s.reg r)) :
    ∀ (lds : List (String × String × Nat)) {items rest : Items},
      each (fun (x, y, L) =>
        if L == 0 then pure ()
        else match spanRow c s.reg x, spanRow c s.reg y with
        | some (bx, lx), some (by_, ly) =>
          if disjointPairOk ctx s bx lx by_ ly L then pure ()
          else refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
        | none, some (by_, ly) =>
          if (c.regOf x).isNone || (c.regOf y).isNone then pure ()
          else if valArraySpanDisjointOk ctx s c x by_ ly L then pure ()
          else refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
        | some (bx, lx), none =>
          if (c.regOf x).isNone || (c.regOf y).isNone then pure ()
          else if valArraySpanDisjointOk ctx s c y bx lx L then pure ()
          else refuse s!"arguments `{x}` and `{y}` are not shown to be {L}-byte disjoint"
        | none, none =>
          if (c.regOf x).isNone || (c.regOf y).isNone then pure ()
          else refuse s!"arguments `{x}` and `{y}` have extents not handled for {L}-byte disjointness") lds items = .ok ((), rest) →
      ∀ x y L, (x, y, L) ∈ lds → 0 < L →
        ∀ bx lx by_ ly, c.bufSpan st1 x = some (bx, lx) → c.bufSpan st1 y = some (by_, ly) →
          ∀ i < lx, ∀ j < ly, (bx + i) / L ≠ (by_ + j) / L
  | [], _, _, _, _, _, _, m, _, _, _, _, _, _, _ => by cases m
  | (x0, y0, L0) :: more, items, rest, h, x, y, L, m, hL, bx, lx, by_, ly, hbx, hby => by
    simp only [each] at h
    obtain ⟨_, _, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      have hne : (L0 == 0) = false := by simp; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at e1
      obtain ⟨rx, hrx⟩ := bufSpanIn_regOf hbx
      obtain ⟨ry, hry⟩ := bufSpanIn_regOf hby
      have hrx' : c.regOf x0 = some rx := hrx
      have hry' : c.regOf y0 = some ry := hry
      cases hsx : spanRow c s.reg x0 with
      | none =>
        cases hsy : spanRow c s.reg y0 with
        | none =>
          simp only [hsx, hsy, hrx', hry', Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at e1
          exact (refuse_ok e1).elim
        | some p2 =>
          obtain ⟨byR, lyR⟩ := p2
          simp only [hsx, hsy, hrx', hry', Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at e1
          split at e1
          next hok =>
            obtain ⟨ey1, ey2⟩ := spanRowIn_sound hreg (fun _ m => m) hsy hby
            exact valArraySpanDisjointOk_sound E H hspBound hreg hL hbx ey1 ey2 hok
          next => exact (refuse_ok e1).elim
      | some p1 =>
        obtain ⟨bxR, lxR⟩ := p1
        cases hsy : spanRow c s.reg y0 with
        | none =>
          simp only [hsx, hsy, hrx', hry', Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at e1
          split at e1
          next hok =>
            obtain ⟨ex1, ex2⟩ := spanRowIn_sound hreg (fun _ m => m) hsx hbx
            intro i hi j hj
            exact Ne.symm (valArraySpanDisjointOk_sound E H hspBound hreg hL hby ex1 ex2 hok j hj i hi)
          next => exact (refuse_ok e1).elim
        | some p2 =>
          obtain ⟨byR, lyR⟩ := p2
          simp only [hsx, hsy] at e1
          split at e1
          next hok =>
            obtain ⟨ex1, ex2⟩ := spanRowIn_sound hreg (fun _ m => m) hsx hbx
            obtain ⟨ey1, ey2⟩ := spanRowIn_sound hreg (fun _ m => m) hsy hby
            exact disjointPairOk_sound E H hspBound hL ex1 ex2 ey1 ey2 hok
          next => exact (refuse_ok e1).elim
    | tail _ mt => exact callDisjointOk_sound_of E H hspBound hreg more e2 x y L mt hL bx lx by_ ly hbx hby

theorem callPreOk_sound {ctx : Ctx} {p q : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract}
    {i : Instr} (E : Setting ctx p s0) (F : Fits ctx st i c) (H : Holds ctx s0 ρ s st) {items rest items_dj rest_dj : Items}
    (h : callPreOk ctx s name c items = .ok ((), rest))
    (hdj : callDisjointOk ctx s c items_dj = .ok ((), rest_dj)) :
    CallExtra ctx s0 st c (afterCall p q i st) ∧
    (ctx.selfName = some name → ∀ d r, c.decreases = some d → c.regOf d = some r → (afterCall p q i st).reg r < s0.reg r) := by
  unfold callPreOk at h
  cases hsp : s.sp with
  | none =>
    simp only [hsp] at h
    obtain ⟨_, _, e0, _⟩ := V.bind_ok h
    exact (refuse_ok e0).elim
  | some sp =>
    simp only [hsp] at h
    obtain ⟨_, r0, e0, h⟩ := V.bind_ok h
    obtain ⟨_, rm, em, h⟩ := V.bind_ok h
    obtain ⟨_, rrb, erb, h⟩ := V.bind_ok h
    obtain ⟨_, rsc, esc, h⟩ := V.bind_ok h
    unfold callScalarPreOk at esc
    obtain ⟨_, r1, e1, esc⟩ := V.bind_ok esc
    obtain ⟨_, r2, e2, e3⟩ := V.bind_ok esc
    have hg := stackFitsM_sound F p q H e0
    have esp := ev_isConst (ρ := ρ) hsp
    simp only [ev_sub, ev_var] at esp
    have h1 := H.reg RSP ctx.rsp_lt
    have h2 := H.entry RSP ctx.rsp_lt
    have hst : (st.reg RSP : Int) ≤ s0.reg RSP ∧
        -(ctx.contract.stackAt s0 : Int) ≤ (st.reg RSP : Int) - s0.reg RSP - c.slot - (c.stackAt (afterCall p q i st) : Int) := by
      omega
    have hmb := callMboundsOk_sound (q := q) E F H (by omega) hg.1 (by omega) c.mbounds em
    have hrb := callRegBoundsOk_sound (q := q) E F H (by omega) hg.1 (by omega) erb
    have hreg : ∀ r ∈ c.argRegs, ((afterCall p q i st).reg r : Int) = ev ρ (s.reg r) := by
      intro r hr
      obtain ⟨r16, rne⟩ := F.arg hr
      rw [afterCall_reg F.link rne]
      exact H.reg r r16
    have hal := callAlignsOk_sound_of E H hreg c.aligns e3
    have hspBound : ∀ sp', s.sp = some sp' → -(ctx.contract.stackAt s0 : Int) ≤ sp' := by
      intro sp' h'; rw [hsp] at h'; cases h'; omega
    have hld := callDisjointOk_sound_of E H hspBound hreg c.disjoint hdj
    refine ⟨⟨hst, hmb, each_atLeast_sound F p q H c.atLeast e1, each_preLines_sound F p q H c.preLines e2, hal, hld, hrb⟩, ?_⟩
    intro hself d r hdec hr
    have hbeq : (ctx.selfName == some name) = true := by simp [hself]
    simp only [hbeq, ↓reduceIte, hdec, hr] at h
    have hok := entail_sound h ρ H.facts
    simp only [ev_sub, ev_sub, ev_var, ev_const] at hok
    have rarg : r ∈ c.argRegs := regOfIn_mem d c.args c.argRegs r hr
    obtain ⟨r16, rne⟩ := F.arg rarg
    have hreg := H.reg r r16
    have hent := H.entry r r16
    rw [afterCall_reg F.link rne]; omega

/-- Of the machine's state when the called function has returned, what the verifier holds after the call is
so: given that the registers a callee keeps and the stack pointer are as before the call, and memory is as
before but in the called function's frame and at the address it returned to (where that is in memory). -/
theorem afterCall_holds {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st s2 : State} {sp : Int} (c : Contract) (cst : Nat)
    (hm : c.regs = ctx.nreg) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - cst) (hsp0 : sp ≤ 0)
    (hstack : ctx.contract.stackAt s0 ≤ s0.reg RSP)
    (hkeep : ∀ r, r < ctx.nreg → c.scratch.contains r = false → s2.reg r = st.reg r)
    (hsmall : ∀ r, s2.reg r < M64)
    (hmem : ∀ a, a + cst < st.reg RSP ∨ st.reg RSP ≤ a → s2.mem a = st.mem a)
    (hout : ∀ x r n, (x, r, n) ∈ ctx.contract.outs →
      s0.reg r + n ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ s0.reg r)
    (hdata : s2.data = st.data)
    (hvec : ∀ r ∈ c.keepsVec, s2.vec r = st.vec r) :
    Holds ctx s0 (afterRho c.regs s.nvars ρ s2) (s.afterCall c sp) s2 := by
  have ag := afterRho_agree c.regs s.nvars ρ s2
  have H' := H.agree wf ag
  refine ⟨H'.entry, ⟨H'.data.1, hdata.trans H.data.2⟩, ?_, hsmall, trivial, trivial, ?_, ?_, ?_,
    (fun fr m => by
      obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      obtain ⟨hfr1, hfr2, heb, hfr_valid, hfrv, hfrb⟩ := H'.frameRuns fr m1
      have hge : sp ≤ fr.off := by simpa using m2
      refine ⟨hfr1, hfr2, heb, hfr_valid, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
      · show CallValue ctx s0 _ _ (.int (load s2.mem _ fr.elemBytes))
        rw [load_congr _ _ _ _ (fun x hx1 hx2 => hmem x (Or.inr (by omega)))]
        exact hfrv k hk
      · rw [load_congr _ _ _ _ (fun x hx1 hx2 => hmem x (Or.inr (by omega)))]
        exact hfrb o bd hbm hole),
    ?_, H'.bytes, H'.spec, ?_, ?_,
    ⟨(fun x ids h => by simp [Sym.afterCall] at h), ?_, ?_, fun _ _ h => nomatch h⟩,
    H'.known,
    (fun rg hrg => by
      obtain ⟨name, r, n, params, x, b, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := H'.range rg hrg
      refine ⟨name, r, n, params, x, b, hi, g1, g2, heb, g3, g4, gv, (fun j hj1 hj2 => ?_), (fun o bd hbm hon hfs hle => ?_)⟩
      · have ho := hout name r n (List.mem_of_getElem? g1)
        have hbound : j * rg.elemBytes + rg.elemBytes ≤ hi * rg.elemBytes := by
          have := Nat.mul_le_mul_right rg.elemBytes (Nat.succ_le_of_lt hj2); rw [Nat.succ_mul] at this; exact this
        rw [load_congr _ _ _ _ (fun x hx1 hx2 => hmem x (by omega))]
        exact g5 j hj1 hj2
      · have ho := hout name r n (List.mem_of_getElem? g1)
        have hm_eq : ∀ x, s0.reg r + o ≤ x → x < s0.reg r + o + rg.elemBytes → s2.mem x = st.mem x :=
          fun x hx1 hx2 => hmem x (by omega)
        rw [load_congr _ _ _ _ hm_eq]
        exact g6 o bd hbm hon hfs hle),
    fun r hr => by
      obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
      rw [hvec r (List.contains_iff_mem.mp hr2)]
      exact H'.vecIntact r hr1,
    fun k mv bc m => by
      obtain ⟨m1, hsurv⟩ := pruneFrameMutsBelow_mem m
      obtain ⟨base, n, bs, hloc, hml, hval, hsem, hblen, hmem'⟩ := H'.muts k mv bc m1
      refine ⟨base, n, bs, hloc, hml, hval, hsem, hblen, fun j hj => ?_⟩
      cases k with
      | out w =>
        obtain ⟨_, nm, r, ho, rfl⟩ := hloc
        have hout' := hout nm r n (List.mem_of_getElem? ho)
        rw [hmem (s0.reg r + j) (by omega)]
        exact hmem' j hj
      | frame cw n' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc
        simp only [MutKey.survivesSp, decide_eq_true_eq] at hsurv
        rw [hmem (((s0.reg RSP : Int) + cw).toNat + j) (Or.inr (by omega))]
        exact hmem' j hj,
    H'.mutBytes⟩
  · intro r hr
    show (s2.reg r : Int) = ev _ (if c.scratch.contains r = true then Lin.var (s.nvars + r) else s.reg r)
    cases hc : c.scratch.contains r with
    | true => rw [if_pos rfl, ev_var, afterRho_new _ _ _ _ (hm ▸ hr)]
    | false =>
      rw [if_neg (by decide), hkeep r hr hc]
      exact H'.reg r hr
  · intro o v m
    obtain ⟨m1, m2⟩ := List.mem_filter.mp m
    have m2' : sp ≤ o := by simpa using m2
    obtain ⟨h1, h2, h3⟩ := H'.frame o v m1
    refine ⟨h1, h2, ?_⟩
    have e : load s2.mem ((s0.reg RSP : Int) + o).toNat 8 = load st.mem ((s0.reg RSP : Int) + o).toNat 8 :=
      load_congr _ _ _ _ (fun x hx1 hx2 => hmem x (Or.inr (by omega)))
    rw [e]; exact h3
  · intro o i m
    obtain ⟨m1, m2⟩ := List.mem_filter.mp m
    have m2' : sp ≤ o := by simpa using m2
    obtain ⟨h1, h2, h3⟩ := H'.frameW o i m1
    refine ⟨h1, h2, ?_⟩
    have e : load s2.mem ((s0.reg RSP : Int) + o).toNat 4 = load st.mem ((s0.reg RSP : Int) + o).toNat 4 :=
      load_congr _ _ _ _ (fun x hx1 hx2 => hmem x (Or.inr (by omega)))
    rw [e]; exact h3
  · intro o v m
    obtain ⟨m1, m2⟩ := List.mem_filter.mp m
    have m2' : sp ≤ o := by simpa using m2
    obtain ⟨h1, h2, h3⟩ := H'.frameB o v m1
    refine ⟨h1, h2, ?_⟩
    have e : load s2.mem ((s0.reg RSP : Int) + o).toNat 1 = load st.mem ((s0.reg RSP : Int) + o).toNat 1 :=
      load_congr _ _ _ _ (fun x hx1 hx2 => hmem x (Or.inr (by omega)))
    rw [e]; exact h3
  · intro f m
    simp only [Sym.afterCall, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := scratch_lt hr
      have sm := hsmall r
      unfold M64 at sm
      have val := afterRho_new c.regs s.nvars ρ s2 hr
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · rw [holds_iff, ev_var, val]; omega
      · rw [holds_iff, ev_sub, ev_const, ev_var, val]; simp only [top]; omega
    · exact H'.facts f m
  · intro a ha ho
    have hfr : a + cst < st.reg RSP ∨ st.reg RSP ≤ a := by
      simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
      omega
    rw [hmem a hfr]
    exact H.mem a ha ho
  · -- what this function wrote for its caller lies outside its own frame, so outside the called function's
    intro w o x m
    obtain ⟨name, r, n, g1, g2, g3, g4⟩ := H'.wrote w o x m
    refine ⟨name, r, n, g1, g2, g3, ?_⟩
    have ho := hout name r n (List.mem_of_getElem? g1)
    rw [hmem _ (by omega)]
    exact g4
  · intro w m x r n how k hk
    have := hout x r n (List.mem_of_getElem? how)
    rw [hmem _ (by omega)]
    exact H'.words.intact w m x r n how k hk
  · intro w j i m x r n how
    have := hout x r n (List.mem_of_getElem? how)
    obtain ⟨fit, vals⟩ := H'.words.wrote w j i m x r n how
    exact ⟨fit, fun k hk => by rw [hmem _ (by omega)]; exact vals k hk⟩

theorem envIn_nonneg (c : Contract) (s : State) : ∀ args regs, EnvNonneg (envIn c s args regs)
  | (_, .number) :: args, r :: regs => by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact Int.natCast_nonneg _
    · exact envIn_nonneg c s args regs kv hkv
  | (_, .bytes len) :: args, r :: regs => by
    simp only [envIn]
    cases c.regOf len with
    | none => exact envIn_nonneg c s args regs
    | some l =>
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hkv
      · exact Val.nonneg_bytes _
      · exact envIn_nonneg c s args regs kv hkv
  | (_, .bytesConst _) :: args, r :: regs => by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact Val.nonneg_bytes _
    · exact envIn_nonneg c s args regs kv hkv
  | (_, .out _) :: args, _ :: regs => envIn_nonneg c s args regs
  | (_, .fixed _) :: args, _ :: regs => envIn_nonneg c s args regs
  | (_, .inout _) :: args, r :: regs => by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact Val.nonneg_bytes _
    · exact envIn_nonneg c s args regs kv hkv
  | (_, .valArray _ _ _) :: args, _ :: regs => envIn_nonneg c s args regs
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [EnvNonneg, envIn]

theorem Contract.env_nonneg (c : Contract) (s : State) : EnvNonneg (c.env s) :=
  envIn_nonneg c s c.args c.argRegs

/-- Reading the rows as facts and checking them as goals are inverse uses of
one statement about the concrete result. Zero needs no row: registers are naturals. -/
theorem ResultRange.rows_spec (b : ResultRange) {ρ : Nat → Int} {v : Row} {n : Nat}
    (value : ev ρ v = (n : Int)) : (∀ r ∈ b.rows v, r.holds ρ) ↔ b.contains n := by
  cases hi : b.hi <;> by_cases lo : b.lo = 0 <;>
    simp [ResultRange.rows, ResultRange.contains, hi, lo, holds_iff, ev_sub, ev_const, value] <;> omega

theorem ResultRange.rows_bounded (b : ResultRange) {m : Nat} {v : Row} (bv : bounded m v) :
    ∀ r ∈ b.rows v, bounded m r := by
  intro r hr
  unfold ResultRange.rows at hr
  rcases List.mem_append.mp hr with up | down
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp up
    exact bounded_sub (bounded_const _ _) bv
  · split at down
    · contradiction
    · rw [List.mem_singleton.mp down]
      exact bounded_sub bv (bounded_const _ _)

/-- Ordinary and tail calls have different entry states. Once the arguments
agree with that entry, they transport the very same result and equation. -/
theorem assumeCallRet_of_env {ctx : Ctx} {p : Program} {s0 st s2 entry : State} (E : Setting ctx p s0)
    {s s1 s' : Sym} {c : Contract} {items rest : Items} {ρ ρ1 : Nat → Int} {answer : Nat}
    (h : assumeCallRet ctx c s s1 items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (harg : ∀ r ∈ c.argRegs, r < ctx.nreg)
    (H1 : Holds ctx s0 ρ1 s1 s2) (wf1 : WF ctx s1)
    (ag : Agree s.nvars ρ ρ1) (hnv : s.nvars + c.regs ≤ s1.nvars)
    (hretv : ρ1 (s.nvars + c.retReg) = (answer : Int))
    (pret : ∀ e, c.returns = some e → Value ctx.defs (c.env entry) e (.int answer))
    (pretb : c.retRange.contains answer)
    (args : ∀ env, calleeEnv ctx c s c.args c.argRegs = some env → semEnv ctx s0 ρ env = c.env entry) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 := by
  unfold assumeCallRet at h
  have pos0 : c.retReg < c.regs := (retReg_spec c).1
  have hlt_rv : s.nvars + c.retReg < s1.nvars := by omega
  have hle_nv : s.nvars ≤ s1.nvars := by omega
  have value : ev ρ1 (Lin.var (s.nvars + c.retReg)) = (answer : Int) := by rw [ev_var, hretv]
  have Hafter1 := H1.more _ ((c.retRange.rows_spec value).mpr pretb)
  have wafter1 := wf1.more _ (c.retRange.rows_bounded (bounded_var hlt_rv))
  cases hret' : c.returns with
  | none =>
    simp only [hret'] at h
    have := V.pure_ok h
    injection this with h1 _
    subst h1
    exact ⟨ρ1, ag, hle_nv, Hafter1, wafter1⟩
  | some e =>
    simp only [hret'] at h
    cases henv : calleeEnv ctx c s c.args c.argRegs with
    | none => simp only [henv] at h; exact (refuse_ok h).elim
    | some env =>
      simp only [henv] at h
      obtain ⟨⟨res, s3⟩, r1, e1, h⟩ := V.bind_ok h
      have envb := calleeEnv_bounded wf harg c.args c.argRegs (fun r m => m) henv
      have envv : EnvV ctx s0 ρ1 env := (calleeEnv_valid H c.args c.argRegs henv).agree envb ag
      have henv1 : semEnv ctx s0 ρ1 env = c.env entry := by rw [← semEnv_agree envb ag, args env henv]
      have val := pret e hret'
      obtain ⟨ρ3, c3, sem, bd, rv⟩ := sevalAssume_sound_v E env e e1 Hafter1 wafter1
        (envb.mono hle_nv) envv
        (by rw [henv1]; exact Contract.env_nonneg c entry)
        (by rw [henv1]; exact ⟨.int answer, val, trivial⟩)
      have ag3 : Agree s.nvars ρ ρ3 := Agree.trans hle_nv ag c3.agree
      have henv3 : semEnv ctx s0 ρ3 env = c.env entry := by
        rw [← semEnv_agree (envb.mono hle_nv) c3.agree, henv1]
      rw [henv3] at sem
      have hnew : ev ρ3 (Lin.var (s.nvars + c.retReg)) = answer := by
        rw [ev_var, ← c3.agree (s.nvars + c.retReg) hlt_rv, hretv]
      have bvar : bounded s3.nvars (Lin.var (s.nvars + c.retReg)) :=
        bounded_var (Nat.lt_of_lt_of_le hlt_rv c3.mono)
      cases res with
      | list _ | bit _ => exact (refuse_ok h).elim
      | tail call _ =>
        simp only at h
        have := V.pure_ok h
        injection this with h1 _
        subst h1
        have hv : SFact.holds ctx s0 ρ3 (.value call (Lin.var (s.nvars + c.retReg))) := by
          refine ⟨rv, ?_⟩
          show CallValue ctx s0 ρ3 call (.int (ev ρ3 (Lin.var (s.nvars + c.retReg))))
          rw [hnew]
          exact (sem.1 _).mp val
        have hdn : SFact.holds ctx s0 ρ3 (.definedNat call c.retRange.hi) :=
          ⟨rv, answer, pretb.2, (sem.1 _).mp val⟩
        cases hk : knownValue s3.spec call with
        | none =>
          simp only [List.nil_append]
          exact ⟨ρ3, ag3, Nat.le_trans hle_nv c3.mono,
            (c3.holds.withSpec (.definedNat call c.retRange.hi) hdn).withSpec _ hv,
            (c3.wf.withSpec (.definedNat call c.retRange.hi) bd).withSpec _ ⟨bd, bvar⟩⟩
        | some v0 =>
          have hm := knownValue_mem hk
          have hv0 : CallValue ctx s0 ρ3 call (.int (ev ρ3 v0)) := (c3.holds.spec _ hm).2
          have bv0 : bounded s3.nvars v0 := (c3.wf.spec _ hm).2
          have heq := CallValue.unique hv0 hv.2
          injection heq with heq
          exact ⟨ρ3, ag3, Nat.le_trans hle_nv c3.mono,
            ((c3.holds.more _ (all_two (by rw [holds_iff, ev_sub]; omega) (by rw [holds_iff, ev_sub]; omega))).withSpec (.definedNat call c.retRange.hi) hdn).withSpec _ hv,
            ((c3.wf.more _ (all_two (bounded_sub bv0 bvar) (bounded_sub bvar bv0))).withSpec (.definedNat call c.retRange.hi) bd).withSpec _ ⟨bd, bvar⟩⟩
      | val v =>
        cases v with
        | region _ | slice _ _ _ | bool _ | seq _ _ _ | inRun _ | put _ _ _ _ | mutCall _ _ _ => exact (refuse_ok h).elim
        | lin v =>
          simp only at h
          have := V.pure_ok h
          injection this with h1 _
          subst h1
          have same := Value.unique sem val
          simp only [semv] at same
          injection same with same
          exact ⟨ρ3, ag3, Nat.le_trans hle_nv c3.mono,
            c3.holds.more _ (all_two (by rw [holds_iff, ev_sub, hnew]; omega) (by rw [holds_iff, ev_sub, hnew]; omega)),
            c3.wf.more _ (all_two (bounded_sub bd bvar) (bounded_sub bvar bd))⟩

/-- The callee writes nothing, or a fixed interval of a caller output.
    The postcondition names every byte in that interval. -/
def ByteDestination (ctx : Ctx) (s0 entry : State) (c : Contract) : Option CallBytes → Prop
  | none => c.outs = []
  | some t => ∃ x r name b n,
      c.outs = [(x, r, t.count)] ∧ c.result = none ∧
      ⟨x, .num 0, .num t.count, t.value⟩ ∈ c.ensures ∧
      ctx.contract.outs[t.w]? = some (name, b, n) ∧ mutRun ctx t.w = false ∧ t.first + t.count ≤ n ∧
      entry.reg r = s0.reg b + t.first

theorem byteDestination_spec {ctx : Ctx} {s0 entry st : State} {s : Sym} {ρ : Nat → Int}
    {c : Contract} {dst : Option CallBytes} (H : Holds ctx s0 ρ s st)
    (reg : ∀ r ∈ c.argRegs, (entry.reg r : Int) = ev ρ (s.reg r))
    (h : byteDestination ctx s c = .ok dst) : ByteDestination ctx s0 entry c dst := by
  unfold byteDestination at h
  split at h
  next ho _ => injection h with h; subst dst; exact ho
  next run r n x a b e ho he =>
    split at h
    · cases h
    next ok =>
      simp at ok
      obtain ⟨⟨⟨hx, ha⟩, hb⟩, res⟩ := ok
      subst x a b
      split at h
      next w off hf =>
        split at h
        next i name base size hi hw =>
          split at h
          next fit =>
            injection h with h; subst dst
            obtain ⟨_, _, _, _, _, ee, _, ho', heq⟩ := findOut_spec hf
            injection ee with e1 e2; subst e1 e2
            simp only [Nat.sub_zero, hw, Option.some.injEq, Prod.mk.injEq] at ho'
            obtain ⟨rfl, rfl, rfl⟩ := ho'
            have m : (run, r, n) ∈ c.outs := by rw [ho]; simp
            have hr := reg r (outsIn_mem c.args c.argRegs run r n m)
            have evb := H.entry _ (outs_lt (List.mem_of_getElem? hw))
            have evd := ev_isConst (ρ := ρ) hi
            rw [heq, ev_sub, ev_var] at evd
            exact ⟨run, r, _, _, _, ho, res, by rw [he]; simp, hw, fit.1, by dsimp; omega, by dsimp; omega⟩
          next => cases h
        next => cases h
      next => cases h
  next => cases h

theorem ByteDestination.covers {ctx : Ctx} {s0 entry : State} {c : Contract} {dst : Option CallBytes}
    (h : ByteDestination ctx s0 entry c dst) :
    (∀ x r n, (x, r, n) ∈ c.outs → ∃ y b m, (y, b, m) ∈ ctx.contract.outs ∧
      s0.reg b ≤ entry.reg r ∧ entry.reg r + n ≤ s0.reg b + m) ∧
    (c.outs.Pairwise fun (_, r, n) (_, r', n') => entry.reg r + n ≤ entry.reg r' ∨ entry.reg r' + n' ≤ entry.reg r) := by
  cases dst with
  | none => simp [ByteDestination] at h; simp [h]
  | some t =>
    obtain ⟨x, r, name, b, n, ho, _, _, hw, _, fit, addr⟩ := h
    rw [ho]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro y a k m
    obtain ⟨rfl, rfl, rfl⟩ : y = x ∧ a = r ∧ k = t.count := by simpa using m
    exact ⟨name, b, n, List.mem_of_getElem? hw, by omega, by omega⟩

theorem ByteDestination.write {ctx : Ctx} {s0 entry : State} {c : Contract} {dst : Option CallBytes}
    (h : ByteDestination ctx s0 entry c dst) (a : Nat) (ha : c.inOut entry a = true) :
    ctx.contract.inOut s0 a = true := by
  obtain ⟨⟨x, r, n⟩, m, hin⟩ := List.any_eq_true.mp ha
  obtain ⟨y, b, k, hm, lo, hi⟩ := h.covers.1 x r n m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  exact List.any_eq_true.mpr ⟨(y, b, k), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

/-- Separate register effects from the output effect in the proof. The
    intermediate state has the old bytes on the callee's output only. -/
def beforeWrites (c : Contract) (entry st final : State) : State :=
  { final with mem := fun a => if c.inOut entry a then st.mem a else final.mem a }

theorem CallBytes.record_wf {ctx : Ctx} {s : Sym} (d : CallBytes) {rows : List Row}
    (wf : WF ctx s) (bd : ∀ x ∈ rows, bounded s.nvars x) (hnm : mutRun ctx d.w = false) : WF ctx (d.record s rows) := by
  refine ⟨wf.base, wf.reg, wf.zf, wf.cf, wf.frame, wf.frameW, wf.frameB, wf.frameRuns, wf.facts, wf.bytes, wf.spec,
    ?_, ⟨wf.words.table, wf.words.atoms, wf.words.vec, wf.words.rotrs,
      fun w j i m => wf.words.wrote w j i (List.mem_filter.mp m).1, fun _ _ h => nomatch h⟩,
    wf.known, (fun _ h => nomatch h), wf.muts, wf.mutBytes, ?_,
    (fun w j i m => wf.noMutWroteW w j i (List.mem_filter.mp m).1), fun _ h => nomatch h⟩
  · intro w o x h
    rcases List.mem_append.mp h with m | m
    · obtain ⟨⟨v, i⟩, hv, eq⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨bounded_const _ _, bd v (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hv))⟩
    · exact wf.wrote w o x (List.mem_filter.mp m).1
  · intro w o x h
    rcases List.mem_append.mp h with m | m
    · obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at eq; obtain ⟨rfl, _, _⟩ := eq; exact hnm
    · exact wf.noMutWrote w o x (List.mem_filter.mp m).1

theorem CallBytes.record_holds {ctx : Ctx} {p : Program} {s0 final : State} (E : Setting ctx p s0)
    {d : CallBytes} {ρ : Nat → Int} {s : Sym} {mem : Nat → Byte} {rows : List Row} {name : String} {b n : Nat}
    (H : Holds ctx s0 ρ s { final with mem := mem })
    (hw : ctx.contract.outs[d.w]? = some (name, b, n)) (hnm : mutRun ctx d.w = false) (fit : d.first + d.count ≤ n) (len : rows.length = d.count)
    (other : ∀ a, a < s0.reg b + d.first ∨ s0.reg b + d.first + d.count ≤ a → mem a = final.mem a)
    (get : ∀ i (hi : i < rows.length), (final.mem (s0.reg b + d.first + i) : Int) = ev ρ rows[i]) :
    Holds ctx s0 ρ (d.record s rows) final := by
  have hout := (E.outAt (List.mem_of_getElem? hw)).2
  have hs := E.stackAt
  have frame : ∀ (o : Int) (sz : Nat), -(ctx.contract.stackAt s0 : Int) ≤ o → o + sz ≤ 0 →
      load final.mem ((s0.reg RSP : Int) + o).toNat sz = load mem ((s0.reg RSP : Int) + o).toNat sz := by
    intro o sz lo hi
    exact load_congr _ _ _ _ (fun a h1 h2 => (other a (by omega)).symm)
  refine ⟨H.entry, H.data, H.reg, H.small, H.zf, H.cf, ?_, ?_, ?_, ?_, H.facts, H.bytes, H.spec, ?_, ?_,
    ⟨H.words.vec, ?_, ?_, fun _ _ h => nomatch h⟩, H.known, (fun _ h => nomatch h), H.vecIntact,
    (fun k' mv' bc' m => by
      obtain ⟨base', n', bs', hloc', hml', hval', hsem', hblen', hmem'⟩ := H.muts k' mv' bc' m
      have hdisj : s0.reg b + d.first + d.count ≤ base' ∨ base' + n' ≤ s0.reg b + d.first := by
        cases k' with
        | out w' =>
          obtain ⟨hmr', nm', r', ho', rfl⟩ := hloc'
          have hne : w' ≠ d.w := by intro he; subst he; rw [hnm] at hmr'; cases hmr'
          have := E.outOut ho' hw hne; omega
        | frame cw' n'' =>
          obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
          have hle := Contract.stack_le_stackAt ctx.contract s0
          omega
      refine ⟨base', n', bs', hloc', hml', hval', hsem', hblen', fun k hk => ?_⟩
      rw [← other (base' + k) (by omega)]
      exact hmem' k hk),
    H.mutBytes⟩
  · intro o x m
    obtain ⟨lo, hi, v⟩ := H.frame o x m
    exact ⟨lo, hi, by rw [frame o 8 lo hi]; exact v⟩
  · intro o x m
    obtain ⟨lo, hi, v⟩ := H.frameW o x m
    exact ⟨lo, hi, by rw [frame o 4 lo hi]; exact v⟩
  · intro o x m
    obtain ⟨lo, hi, v⟩ := H.frameB o x m
    exact ⟨lo, hi, by rw [frame o 1 lo hi]; exact v⟩
  · intro fr m
    obtain ⟨lo, hi, eb, valid, vals, bounds⟩ := H.frameRuns fr m
    refine ⟨lo, hi, eb, valid, fun k hk => ?_, fun o bd hm he => ?_⟩
    · have le : k * fr.elemBytes + fr.elemBytes ≤ fr.byteLen := by
        have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk)
        rw [Nat.succ_mul] at this; exact this
      show CallValue ctx s0 ρ _ (.int (load final.mem _ fr.elemBytes))
      rw [load_congr final.mem mem _ _ (fun a h1 h2 => (other a (by omega)).symm)]
      exact vals k hk
    · rw [load_congr final.mem mem _ _ (fun a h1 h2 => (other a (by omega)).symm)]
      exact bounds o bd hm he
  · intro a hf ho
    have outside : a < s0.reg b + d.first ∨ s0.reg b + d.first + d.count ≤ a := by
      apply Decidable.byContradiction; intro h
      have : ctx.contract.inOut s0 a = true := List.any_eq_true.mpr
        ⟨(name, b, n), List.mem_of_getElem? hw, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
      rw [ho] at this; contradiction
    exact (other a outside).symm.trans (H.mem a hf ho)
  · intro w o x h
    rcases List.mem_append.mp h with m | m
    · obtain ⟨⟨v, i⟩, hv, eq⟩ := List.mem_map.mp m
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      have hget : rows[i]? = some v := List.mem_zipIdx_iff_getElem?.mp hv
      obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp hget
      refine ⟨name, b, n, hw, ?_, ?_, ?_⟩
      · rw [ev_const]; omega
      · rw [ev_const]; omega
      · rw [ev_const, Int.toNat_natCast, ← Nat.add_assoc, ← hi']; exact get i hi
    · obtain ⟨hm, hk⟩ := List.mem_filter.mp m
      obtain ⟨nm, r, size, hr, lo, hi, val⟩ := H.wrote w o x hm
      refine ⟨nm, r, size, hr, lo, hi, ?_⟩
      rw [← other _ ?_]; exact val
      by_cases e : w = d.w
      · subst w
        rw [hw] at hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        simp only [CallBytes.keep, bne_self_eq_false, Bool.false_or] at hk
        split at hk
        next i ei =>
          have := ev_isConst (ρ := ρ) ei
          rw [decide_eq_true_eq] at hk; omega
        next => cases hk
      · have := E.outOut hr hw e; omega
  · intro w m x r size hr k hk
    obtain ⟨hm, hn⟩ := List.mem_filter.mp m
    have := E.outOut hr hw (by simpa using hn)
    rw [← other _ (by omega)]
    exact H.words.intact w hm x r size hr k hk
  · intro w j i m x r size hr
    obtain ⟨hm, hn⟩ := List.mem_filter.mp m
    have := E.outOut hr hw (by simpa using hn)
    obtain ⟨le, vals⟩ := H.words.wrote w j i hm x r size hr
    exact ⟨le, fun k hk => by rw [← other _ (by omega)]; exact vals k hk⟩

theorem callBytes_sound {ctx : Ctx} {p : Program} {s0 entry st actual final : State} (E : Setting ctx p s0)
    {c : Contract} {dst : Option CallBytes} {env : List (String × SVal)} {s t u : Sym} {ρ τ : Nat → Int}
    {items rest : Items} (loc : ByteDestination ctx s0 entry c dst)
    (args : semEnv ctx s0 ρ env = c.env entry) (eb : EnvB s.nvars env) (evv : EnvV ctx s0 ρ env)
    (post : ∀ e ∈ c.ensures, e.holds c ctx.defs entry actual) (hm : final.mem = actual.mem)
    (carry : Carried ctx s0 ρ s τ t (beforeWrites c entry st final))
    (h : callBytes ctx env t dst items = .ok (u, rest)) : ∃ ρ', Carried ctx s0 ρ s ρ' u final := by
  cases dst with
  | none =>
    simp only [ByteDestination] at loc
    have eq : beforeWrites c entry st final = final := by simp [beforeWrites, Contract.inOut, loc]
    rw [eq] at carry
    simp only [callBytes] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (V.pure_ok h)
    exact ⟨τ, carry⟩
  | some d =>
    obtain ⟨x, r, name, b, n, ho, nr, he, hw, hnm, fit, addr⟩ := loc
    simp only [callBytes] at h
    obtain ⟨⟨rows, y⟩, _, hrows, h⟩ := V.bind_ok h
    simp only at h
    split at h
    next len =>
      have len : rows.length = d.count := by simpa using len
      obtain ⟨rfl, _⟩ := Prod.mk.inj (V.pure_ok h)
      obtain ⟨σ, cy, bd, nn, value⟩ := slist_sound E LIST env d.value hrows carry.holds carry.wf
        (eb.mono carry.mono) (evv.agree eb carry.agree)
      have carried := carry.then cy
      rw [← semEnv_agree eb carried.agree, args] at value
      obtain ⟨r', n', start, stop, l, mem, lo, _, vl, _, _, _, get⟩ := post _ he
      simp only [ho, List.mem_singleton, Prod.mk.injEq, true_and] at mem
      obtain ⟨rfl, rfl⟩ := mem
      have hs : start = 0 := Val.int.inj (Value.unique lo (show Value _ _ _ (.int 0) from ⟨1, rfl⟩))
      simp only [Contract.envAfter, nr] at vl
      have same := Value.unique vl value
      simp only [Val.bytes, Val.list.injEq] at same
      have leq : l = listOf σ rows := by
        have z := congrArg (List.map fun v : Val => match v with | .int k => k.toNat | _ => 0) same
        simpa [List.map_map, Function.comp_def] using z
      subst l start
      refine ⟨σ, carried.agree, carried.mono, ?_, d.record_wf cy.wf bd hnm⟩
      apply CallBytes.record_holds (final := final) E cy.holds hw hnm fit len
      · intro a ha
        have out : c.inOut entry a = false := by
          simp only [Contract.inOut, ho, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, addr]; omega
        simp [out]
      · intro i hi
        have g := get i (by simpa [listOf] using hi)
        simp only [addr, Int.toNat_zero, Nat.add_zero, listOf, List.getElem_map] at g
        rw [hm, g, Int.toNat_of_nonneg (nn _ (List.getElem_mem hi))]
    next => exact (refuse_ok h).elim

theorem callArgs {ctx : Ctx} {p q : Program} {s0 st : State} (E : Setting ctx p s0)
    {s : Sym} {c : Contract} {sp : Int} {ρ : Nat → Int} {i : Instr}
    (H : Holds ctx s0 ρ s st) (hsp : s.sp = some sp) (F : Fits ctx st i c)
    (s1reg : ∀ r, CallKeeps r → (afterCall p q i st).reg r = st.reg r)
    (s1mem : ∀ x, x < st.reg RSP - c.slot ∨ st.reg RSP ≤ x → (afterCall p q i st).mem x = st.mem x)
    (hrsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hg1 : sp ≤ 0) (hg2 : -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot) (hslot : c.slot ≤ st.reg RSP) :
    ∀ env, calleeEnv ctx c s c.args c.argRegs = some env → semEnv ctx s0 ρ env = c.env (afterCall p q i st) := by
  intro env henv
  have hstack := E.stackAt
  exact semEnv_calleeEnv H.entry H.facts
    (fun r m => by rw [s1reg r (F.arg m).2]; exact H.reg r (F.arg m).1)
    (fun b0 l0 hm k hk => by
      obtain ⟨fit, apart⟩ := E.regionAt hm
      rw [s1mem _ (by omega)]
      exact H.mem _ (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
        (E.region_notOut hm (Nat.le_add_right _ _) (by omega)))
    H.frameRuns
    (fun sp' cw cnt hsp' hge hle0 hpos k hk => by
      have hsp_eq : sp = sp' := Option.some.inj (hsp.symm.trans hsp')
      subst hsp_eq
      exact s1mem _ (by omega))
    H.muts
    (fun w nm r n hout _ k hk => by
      obtain ⟨_, apart⟩ := E.outAt (List.mem_of_getElem? hout)
      exact s1mem _ (by omega))
    c.args c.argRegs (fun r m => m) henv

/-- Soundness of `assumeCallRet`: shared by `symCallPlain_sound` and `symCallB'_sound`. -/
theorem assumeCallRet_sound {ctx : Ctx} {p q : Program} {s0 st s2 : State} (E : Setting ctx p s0)
    {s s1 s' : Sym} {c : Contract} {sp : Int} {items rest : Items} {ρ ρ1 : Nat → Int} {i : Instr}
    (h : assumeCallRet ctx c s s1 items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (hsp : s.sp = some sp) (F : Fits ctx st i c)
    (s1reg : ∀ r, CallKeeps r → (afterCall p q i st).reg r = st.reg r)
    (s1mem : ∀ x, x < st.reg RSP - c.slot ∨ st.reg RSP ≤ x → (afterCall p q i st).mem x = st.mem x)
    (hrsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hg1 : sp ≤ 0) (hg2 : -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot) (hslot : c.slot ≤ st.reg RSP)
    (H1 : Holds ctx s0 ρ1 s1 s2) (wf1 : WF ctx s1)
    (ag : Agree s.nvars ρ ρ1) (hnv : s.nvars + c.regs ≤ s1.nvars)
    (hretv : ρ1 (s.nvars + c.retReg) = s2.reg c.retReg)
    (pret : ∀ e, c.returns = some e → Value ctx.defs (c.env (afterCall p q i st)) e (.int (s2.reg c.retReg)))
    (pretb : c.retRange.contains (s2.reg c.retReg)) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 := by
  refine assumeCallRet_of_env (entry := afterCall p q i st) E h H wf (fun r m => (F.arg m).1)
    H1 wf1 ag hnv hretv pret pretb (callArgs E H hsp F s1reg s1mem hrsp hg1 hg2 hslot)

/-- A callee's stack frame and output runs are disjoint from every tracked `MutKey` in `muts`. -/
def CallMutDisj (ctx : Ctx) (s0 : State) (c : Contract) (entry : State) (muts : List (MutKey × (SVal × Bool))) : Prop :=
  ∀ k mv bc base n, (k, (mv, bc)) ∈ muts → k.loc ctx s0 base n →
    ∀ j, j < n → c.inFrame entry (base + j) = false ∧ c.inOut entry (base + j) = false

/-- Post-call relationship between `s.muts`, `s'.muts`, and callee `c`'s write footprint:
either every surviving `s'.muts` entry was in `s.muts` and is disjoint from `c.inFrame` and `c.inOut`,
or a single `MutKey` (`k = .out w` or `k = .frame cw n`) was updated/initialized while every other
surviving entry was in `s.muts` and is disjoint from `c.inFrame` and `c.inOut`. -/
def CallMutPost (ctx : Ctx) (s0 : State) (c : Contract) (entry : State) (s s' : Sym) : Prop :=
  ((∀ k mv bc, (k, (mv, bc)) ∈ s'.muts → (k, (mv, bc)) ∈ s.muts) ∧
    CallMutDisj ctx s0 c entry s'.muts) ∨
  ∃ k base n mvPost bc',
    k.loc ctx s0 base n ∧
    (∀ k' mv' bc'', (k', (mv', bc'')) ∈ s'.muts →
      (k' = k ∧ mv' = setMutPutClean bc' mvPost ∧ bc'' = bc') ∨
      ((k', (mv', bc'')) ∈ s.muts ∧ k' ≠ k ∧
        ∀ base' n', k'.loc ctx s0 base' n' →
          ∀ j, j < n' → c.inFrame entry (base' + j) = false ∧ c.inOut entry (base' + j) = false)) ∧
    (bc' = true →
      (∀ j, j < n → c.inFrame entry (base + j) = false ∧ c.inOut entry (base + j) = true) ∧
      ((callCleanFrameOut ctx s c).isSome = true ∨ (callCleanMutOut ctx s c).isSome = true))

theorem assumeCallRet_muts {ctx : Ctx} {c : Contract} {s0 s1 s2 : Sym} {items rest : Items}
    (h : assumeCallRet ctx c s0 s1 items = .ok (s2, rest)) : s2.muts = s1.muts := by
  unfold assumeCallRet at h
  cases hr : c.returns with
  | none => simp only [hr] at h; cases V.pure_ok h; rfl
  | some e =>
    simp only [hr] at h
    cases henv : calleeEnv ctx c s0 c.args c.argRegs with
    | none => simp only [henv] at h; exact (refuse_ok h).elim
    | some env =>
      simp only [henv] at h
      obtain ⟨⟨res, s'⟩, _, he, h⟩ := V.bind_ok h
      have hm := sevalAssume_muts he
      cases res with
      | val v =>
        cases v with
        | lin _ => cases V.pure_ok h; exact hm
        | _ => exact (refuse_ok h).elim
      | tail _ _ => cases V.pure_ok h; exact hm
      | list _ => exact (refuse_ok h).elim
      | bit _ => exact (refuse_ok h).elim

private theorem callBytes_muts {ctx : Ctx} {env : List (String × SVal)} {dst : Option CallBytes}
    {s s' : Sym} {items rest : Items}
    (h : callBytes ctx env s dst items = .ok (s', rest)) : s'.muts = s.muts := by
  cases dst with
  | none => unfold callBytes at h; cases V.pure_ok h; rfl
  | some d =>
    unfold callBytes at h
    obtain ⟨⟨rows, s1⟩, _, hl, h⟩ := V.bind_ok h
    by_cases hlen : (rows.length == d.count) = true
    · simp only [hlen, ↓reduceIte] at h; cases V.pure_ok h
      have h1 : (d.record s1 rows).muts = s1.muts := rfl
      exact h1.trans (slist_muts LIST hl)
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h; exact (refuse_ok h).elim

/-- **A call returning a number or a list of bytes.** If the verifier has gone
through such a call, then of the machine at the call: the
address to come back to can be written; the state the called function starts in is one its contract's
caller has seen to; what the called function may touch, this function may touch; and of every state the
contract lets it return in, what the verifier holds after the call is so, at the next instruction. -/
theorem symCallPlain_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallPlain ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (shape : c.fixeds = [] ∧ c.inouts = [] ∧ c.ensuresW = [])
    (q : Program) (hq : q.fits) (i : Instr) (F : Fits ctx st i c) (hret : p.base + i.next < M64)
    (hl : c.lanes = []) (hva : c.valArrays = []) (hex : CallExtra ctx s0 st c (afterCall p q i st)) :
    CallMutPost ctx s0 c (afterCall p q i st) s s' ∧
    c.slot ≤ st.reg RSP ∧ allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true ∧
    c.pre q (afterCall p q i st) ∧
    (∀ a, (c.perm ctx.pieces (afterCall p q i st)).read a = true → (ctx.contract.perm ctx.pieces s0).read a = true) ∧
    (∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true) ∧
    ∀ s2, c.post ctx.defs (afterCall p q i st) s2 → s2.data = st.data →
      s2.rip = p.base + i.next ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 := by
  cases hsp : s.sp with
  | none => simp only [symCallPlain, hsp] at h; exact (refuse_ok h).elim
  | some sp =>
    simp only [symCallPlain, hsp] at h
    obtain ⟨hfx, hio, _⟩ := shape
    have hnf : ∀ (x : State) (a : Nat), c.inFixed x a = false := fun x a => by simp [Contract.inFixed, hfx, hio]
    cases hd : byteDestination ctx s c with
    | error _ => simp only [hd] at h; exact (refuse_ok h).elim
    | ok dst =>
      simp only [hd] at h
      cases henv : calleeEnv ctx c s c.args c.argRegs with
      | none => simp only [henv] at h; exact (refuse_ok h).elim
      | some env =>
        simp only [henv] at h
        obtain ⟨_, _, hbounds, hr⟩ := V.bind_ok h
        obtain ⟨t, _, hret', hbytes⟩ := V.bind_ok hr
        have hbd := each_bounds_sound F p q H c.bounds hbounds
        have e := ev_isConst (ρ := ρ) hsp
        simp only [ev_sub, ev_var] at e
        have h1 := H.reg RSP ctx.rsp_lt
        have h2 := H.entry RSP ctx.rsp_lt
        have hrsp : (st.reg RSP : Int) = s0.reg RSP + sp := by omega
        have hg : sp ≤ 0 ∧ -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot - (c.stackAt (afterCall p q i st) : Int) := by
          have := hex.stack; omega
        have hstack := E.stackAt
        have habove := E.above
        have hsmallsp := H.small RSP
        have hslot := F.slot
        have h8 : c.slot ≤ st.reg RSP := by omega
        have s1rsp : (afterCall p q i st).reg RSP = st.reg RSP - c.slot := afterCall_rsp F.link
        have s1reg : ∀ r, CallKeeps r → (afterCall p q i st).reg r = st.reg r := fun r hr => afterCall_reg F.link hr
        have s1mem : ∀ x, x < st.reg RSP - c.slot ∨ st.reg RSP ≤ x → (afterCall p q i st).mem x = st.mem x :=
          fun x hx => afterCall_mem F.link h8 hx
        have hregion : ∀ r l, (r, l) ∈ c.regions →
            (∃ b0 l0, (b0, l0) ∈ ctx.contract.regions ∧
              s0.reg b0 ≤ (afterCall p q i st).reg r ∧
              (afterCall p q i st).reg r + l.val (afterCall p q i st) ≤ s0.reg b0 + l0.val s0) ∨
            (∃ (cnt : Nat) (cw : Int), l = .const cnt ∧ sp ≤ cw ∧ cw + (cnt : Int) ≤ 0 ∧ 0 < cnt ∧
              ((afterCall p q i st).reg r : Int) = s0.reg RSP + cw) ∨
            (∃ (cnt w : Nat) (nm : String) (r0 : Nat), l = .const cnt ∧
              ctx.contract.outs[w]? = some (nm, r0, cnt) ∧ mutRun ctx w = true ∧
              (afterCall p q i st).reg r = s0.reg r0) := by
          intro r l m
          obtain ⟨ar, al⟩ := regions_args m
          obtain ⟨r16, rne⟩ := F.arg ar
          have hr1 := H.reg r r16
          rcases calleeEnv_regions c.args c.argRegs henv r l m with ⟨j, b0, l0, hj, hle⟩ | ⟨cnt, cw, sp', hl', hsp', hge, hle0, hpos, hcw⟩ | ⟨cnt, w, nm, r0, hl', hout, hmr, _, hev⟩
          · have hm := List.mem_of_getElem? hj
            have lt := regions_lt hm
            obtain ⟨hlo, hhi⟩ := hle ρ H.facts
            have hb0 := H.entry b0 lt.1
            have hl0 := RegionLen.ev_row H.entry l0 lt.2
            cases l with
            | reg lr =>
              dsimp only at hhi
              obtain ⟨l16, lne⟩ := F.arg (al lr rfl)
              have hlr1 := H.reg lr l16
              refine Or.inl ⟨b0, l0, hm, ?_, ?_⟩
              · rw [s1reg r rne]; omega
              · rw [s1reg r rne, RegionLen.val, s1reg lr lne]; omega
            | const n =>
              simp only [ev_const] at hhi
              refine Or.inl ⟨b0, l0, hm, ?_, ?_⟩
              · rw [s1reg r rne]; omega
              · rw [s1reg r rne, RegionLen.val]; omega
          · rw [hsp] at hsp'; injection hsp' with hsp'; subst hsp'
            have ecw := ev_isConst (ρ := ρ) hcw
            simp only [ev_sub, ev_var] at ecw
            refine Or.inr (Or.inl ⟨cnt, cw, hl', hge, hle0, hpos, ?_⟩)
            rw [s1reg r rne]; omega
          · have hev' := hev H.entry
            refine Or.inr (Or.inr ⟨cnt, w, nm, r0, hl', hout, hmr, ?_⟩)
            rw [s1reg r rne]; omega
        have loc := byteDestination_spec (entry := afterCall p q i st) H
          (fun r m => by rw [s1reg r (F.arg m).2]; exact H.reg r (F.arg m).1) hd
        have hpre : c.pre q (afterCall p q i st) := by
          refine ⟨afterCall_rip p q i st, ?_, ?_, ?_, hq, ?_, ?_, loc.covers.2,
            (fun x r n m => by rw [hfx] at m; cases m),
            hbd, (fun x off b m r n mf => by rw [hfx] at mf; cases mf),
            (fun j x r count l m => by rw [tableAt_none hl] at m; cases m), hex.atLeast,
            afterCall_aligned F p q, hex.preLines, (fun x r l ch el m => by rw [hva] at m; cases m), hex.aligns, hex.disjoint, hex.regBounds⟩
          · exact afterCall_small F.link H.small
          · rw [s1rsp]; omega
          · rw [s1rsp]; omega
          · intro r l m
            rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw, hl', hge, hle0, hpos, hr_eq⟩ | ⟨cnt, w, nm, r0, hl', hout, _, hr_eq⟩
            · obtain ⟨fit, apart⟩ := E.regionAt hm
              rw [s1rsp]
              exact ⟨by omega, by omega⟩
            · subst hl'
              simp only [RegionLen.val]
              rw [s1rsp]
              exact ⟨by omega, by omega⟩
            · subst hl'
              obtain ⟨fit, apart⟩ := E.outAt (List.mem_of_getElem? hout)
              simp only [RegionLen.val, hr_eq, s1rsp]
              exact ⟨fit, by omega⟩
          · intro x r n m
            obtain ⟨y, b, count, hm, lo, hi⟩ := loc.covers.1 x r n m
            obtain ⟨fit, apart⟩ := E.outAt hm
            refine ⟨by omega, by rw [s1rsp]; omega, ?_⟩
            intro rr l mr
            rcases hregion rr l mr with ⟨base, len, hreg, low, high⟩ | ⟨cnt, off, len, low, high, addr⟩ | ⟨cnt, w, nm, r0, hl', hout, hmr, addr⟩
            · have := E.outRegion hm hreg; omega
            · subst len; simp only [RegionLen.val]; omega
            · subst hl'; simp only [RegionLen.val, addr]
              cases dst with
              | none => simp [ByteDestination] at loc; rw [loc] at m; cases m
              | some dt =>
                obtain ⟨_, _, _, _, _, ho, _, _, hdw, hnm, hfit, haddr'⟩ := loc
                have hne : w ≠ dt.w := by intro he; subst he; rw [hnm] at hmr; cases hmr
                have hdisj := E.outOut hout hdw hne
                rw [ho, List.mem_singleton] at m
                injection m with _ m'; injection m' with hr' hn'; subst hr' hn'
                rw [haddr']; omega
        have hread : ∀ a, (c.perm ctx.pieces (afterCall p q i st)).read a = true → (ctx.contract.perm ctx.pieces s0).read a = true := by
          intro a ha
          rw [perm_read_split, Bool.or_eq_true] at ha
          refine ha.elim (fun ha => ?_) (fun ha => read_pieces H p q i ha)
          have hnv : c.inValArray (afterCall p q i st) a = false := by simp [Contract.inValArray, hva]
          simp only [Contract.perm, hnf, inLane_false hl, hnv, inPieces_nil, Bool.or_false, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
          left; left; left
          rcases ha with (ha | ha) | ha
          · left; left; left; omega
          · left; left; left; omega
          · obtain ⟨⟨r, l⟩, m, hin⟩ := List.any_eq_true.mp ha
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
            rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw, hl', hge, hle0, hpos, hr_eq⟩ | ⟨cnt, w, nm, r0, hl', hout, hmr, hr_eq⟩
            · left; right
              exact List.any_eq_true.mpr ⟨(b0, l0), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
            · subst hl'
              simp only [RegionLen.val] at hin
              left; left; left; omega
            · subst hl'
              simp only [RegionLen.val, hr_eq] at hin
              right
              have hio_c : (nm, r0, cnt) ∈ ctx.contract.inouts := by
                unfold mutRun at hmr; simp only [hout, Bool.and_eq_true] at hmr
                exact List.contains_iff_mem.mp hmr.1.1.1.1
              exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr ⟨(nm, r0, cnt), hio_c, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hin⟩))
        have hwrite : ∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true := by
          intro a ha
          simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
          exact ha.elim (fun _ => Or.inl (by omega)) (fun ha => Or.inr (loc.write a ha))
        have hwr : allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true := by
          apply allowed_of
          intro x hx1 hx2
          simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; omega
        have hmuts_eq : s'.muts = pruneFrameMutsBelow s.muts sp :=
          ((callBytes_muts hbytes).trans (assumeCallRet_muts hret')).trans rfl
        have hmp : CallMutPost ctx s0 c (afterCall p q i st) s s' := Or.inl ⟨
          fun k mv bc hm => (pruneFrameMutsBelow_mem (hmuts_eq ▸ hm)).1,
          fun k mv bc base n hm hloc j hj => by
            obtain ⟨_, hsurv⟩ := pruneFrameMutsBelow_mem (hmuts_eq ▸ hm)
            cases k with
            | out w =>
              obtain ⟨hmr, nm, r, hw, rfl⟩ := hloc
              have hout := (E.outAt (List.mem_of_getElem? hw)).2
              refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
              cases dst with
              | none => simp [ByteDestination] at loc; simp [Contract.inOut, loc]
              | some dt =>
                obtain ⟨x, rr, name, b, nb, ho, _, _, hdw, hnm, fit, addr⟩ := loc
                have hne : w ≠ dt.w := by intro he; subst he; rw [hnm] at hmr; cases hmr
                have hdisj := E.outOut hw hdw hne
                simp only [Contract.inOut, ho, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not, addr]
                omega
            | frame cw fn =>
              obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc
              simp only [MutKey.survivesSp, decide_eq_true_eq] at hsurv
              have hle := Contract.stack_le_stackAt ctx.contract s0
              refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
              cases dst with
              | none => simp [ByteDestination] at loc; simp [Contract.inOut, loc]
              | some dt =>
                obtain ⟨x, rr, name, b, nb, ho, _, _, hdw, hnm, fit, addr⟩ := loc
                have hout := (E.outAt (List.mem_of_getElem? hdw)).2
                simp only [Contract.inOut, ho, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not, addr]
                omega⟩
        refine ⟨hmp, h8, hwr, hpre, hread, hwrite, ?_⟩
        intro s2 post hdata2
        obtain ⟨prip, prsp, psaved, pmem, pret, psmall, written, pvec, pretb, _⟩ := post
        have hrip : s2.rip = p.base + i.next := by
          rw [prip]
          exact afterCall_back F.link hret h8
        have hkeep : ∀ r, r < ctx.nreg → c.scratch.contains r = false → s2.reg r = st.reg r := by
          intro r hr hc
          by_cases h4 : r = RSP
          · rw [h4, prsp, s1rsp]; omega
          · have hmemr : r ∈ c.keeps := kept_of_not_scratch (F.regs ▸ hr) h4 hc
            rw [psaved r hmemr, s1reg r (callKeeps h4 (keeps_spec hmemr).2.2)]
        let prior := beforeWrites c (afterCall p q i st) st s2
        have hmem2 : ∀ a, a + c.slot + c.stackAt (afterCall p q i st) < st.reg RSP ∨ st.reg RSP ≤ a → prior.mem a = st.mem a := by
          intro a ha
          simp only [prior, beforeWrites]
          split
          · rfl
          next hn =>
            rw [pmem a (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega) (by simpa using hn)]
            exact s1mem a (by omega)
        have hvec2 : ∀ r ∈ c.keepsVec, s2.vec r = st.vec r := fun r hr =>
          (pvec r hr).trans (congrFun (afterCall_vec p q i st) r)
        have Hafter := afterCall_holds (s2 := prior) c (c.slot + c.stackAt (afterCall p q i st)) F.regs H wf hrsp
          (by omega) hg.1 hstack hkeep psmall (fun a ha => hmem2 a (by omega)) (fun x r n m => (E.outAt m).2) hdata2 hvec2
        have wafter := afterCall_wf wf c F.regs sp
        obtain ⟨τ, carry⟩ := assumeCallRet_sound E hret' H wf hsp F s1reg s1mem hrsp hg.1 (by omega) h8 Hafter wafter
          (afterRho_agree c.regs s.nvars ρ prior) (by simp only [Sym.afterCall]; omega)
          (afterRho_new c.regs s.nvars ρ prior (retReg_spec c).1) pret pretb
        have args := callArgs E H hsp F s1reg s1mem hrsp hg.1 (by omega) h8 env henv
        have eb := calleeEnv_bounded wf (fun r m => (F.arg m).1) c.args c.argRegs (fun _ m => m) henv
        have hv := calleeEnv_valid H c.args c.argRegs henv
        have hpv : c.preVals ctx.defs (afterCall p q i st) := fun _ _ _ _ _ m => by rw [hva] at m; cases m
        exact ⟨hrip, callBytes_sound E loc args eb hv (written hpv).1 rfl carry hbytes⟩

theorem inoutsIn_argRegs : ∀ (args : List (String × Kind)) (regs : List Nat) (x : String) (r n : Nat),
    (x, r, n) ∈ inoutsIn args regs → r ∈ regs
  | [], _, _, _, _, h => by simp [inoutsIn] at h
  | _ :: _, [], _, _, _, h => by simp [inoutsIn] at h
  | (_, .inout _) :: args, r0 :: regs, x, r, n, h => by
    simp only [inoutsIn, List.mem_cons] at h
    rcases h with h1 | h2
    · injection h1 with _ h1; injection h1 with h1 _; subst h1; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (inoutsIn_argRegs args regs x r n h2)
  | (_, .number) :: args, _ :: regs, x, r, n, h | (_, .bytes _) :: args, _ :: regs, x, r, n, h
  | (_, .bytesConst _) :: args, _ :: regs, x, r, n, h | (_, .out _) :: args, _ :: regs, x, r, n, h
  | (_, .fixed _) :: args, _ :: regs, x, r, n, h | (_, .valArray _ _ _) :: args, _ :: regs, x, r, n, h => by
    simp only [inoutsIn] at h; exact List.mem_cons_of_mem _ (inoutsIn_argRegs args regs x r n h)

theorem mutCalleeOf_spec {c : Contract} {run : String} {ro n : Nat} {e : Ensure}
    (h : mutCalleeOf c = some (run, ro, n, e)) :
    c.ensuresW = [] ∧ c.fixeds = [] ∧ c.valArrays = [] ∧ c.mbounds = [] ∧
    c.lanes = [] ∧ c.tables = [] ∧ c.outBounds = [] ∧ c.result = none ∧
    c.inouts = [(run, ro, n)] ∧ c.outs = [(run, ro, n)] ∧ c.ensures = [e] ∧
    0 < n ∧ e.run = run ∧ e.lo = .num 0 ∧ e.hi = .num (n : Int) := by
  unfold mutCalleeOf at h
  split at h
  next hcond =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hcond
    cases hio : c.inouts with
    | nil => simp [hio] at h
    | cons io0 io_more =>
      cases io_more with
      | cons _ _ => simp [hio] at h
      | nil =>
        rcases io0 with ⟨r1, ro1, n1⟩
        cases ho : c.outs with
        | nil => simp [hio, ho] at h
        | cons o0 o_more =>
          cases o_more with
          | cons _ _ => simp [hio, ho] at h
          | nil =>
            rcases o0 with ⟨r2, ro2, n2⟩
            cases he : c.ensures with
            | nil => simp [hio, ho, he] at h
            | cons e0 e_more =>
              cases e_more with
              | cons _ _ => simp [hio, ho, he] at h
              | nil =>
                simp only [hio, ho, he] at h
                split at h
                next heq =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at heq
                  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpos⟩, her⟩, helo⟩, hehi⟩ := heq
                  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl, rfl, hpos, her, helo, hehi⟩
                next => simp at h
  next => simp at h

theorem frameOutCalleeOf_spec {c : Contract} {run : String} {ro n : Nat} {e : Ensure}
    (h : frameOutCalleeOf c = some (run, ro, n, e)) :
    c.inouts = [] ∧ c.ensuresW = [] ∧ c.fixeds = [] ∧ c.valArrays = [] ∧ c.mbounds = [] ∧
    c.lanes = [] ∧ c.tables = [] ∧ c.outBounds = [] ∧ c.result = none ∧
    c.outs = [(run, ro, n)] ∧ c.ensures = [e] ∧
    0 < n ∧ e.run = run ∧ e.lo = .num 0 ∧ e.hi = .num (n : Int) := by
  unfold frameOutCalleeOf at h
  split at h
  next hcond =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hcond
    cases ho : c.outs with
    | nil => simp [ho] at h
    | cons o0 o_more =>
      cases o_more with
      | cons _ _ => simp [ho] at h
      | nil =>
        rcases o0 with ⟨r1, ro1, n1⟩
        cases he : c.ensures with
        | nil => simp [ho, he] at h
        | cons e0 e_more =>
          cases e_more with
          | cons _ _ => simp [ho, he] at h
          | nil =>
            simp only [ho, he] at h
            split at h
            next heq =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at heq
              obtain ⟨⟨⟨hpos, her⟩, helo⟩, hehi⟩ := heq
              exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl, hpos, her, helo, hehi⟩
            next => simp at h
  next => simp at h

theorem frameReadDisjoint_sound {c : Contract} {s : Sym} {cw : Int} {n : Nat}
    (h : frameReadDisjoint c s cw n = true) {ri ni : Nat} {cf : Int}
    (hm : (ri, .const ni) ∈ c.regions) (hfa : frameAt s ri = some cf) :
    cf + (ni : Int) ≤ cw ∨ cw + (n : Int) ≤ cf := by
  unfold frameReadDisjoint at h
  have hall := List.all_eq_true.mp h (ri, .const ni) hm
  simp only [hfa, Bool.or_eq_true, decide_eq_true_eq] at hall
  exact hall

private theorem afterCallMut_wf {ctx : Ctx} {s : Sym} (wf : WF ctx s) (c : Contract) (hm : c.regs = ctx.nreg) (sp : Int) (w : Nat) :
    WF ctx { s.afterCall c sp with
      wrote := s.wrote.filter (·.1 != w),
      wroteW := s.wroteW.filter (·.1 != w),
      intact := s.intact.filter (· != w),
      range := s.range.bind fun rg => if rg.w == w then none else some rg,
      muts := (pruneFrameMutsBelow s.muts sp).filter (·.1 != .out w) } := by
  have wa := afterCall_wf wf c hm sp
  refine ⟨wa.base, wa.reg, wa.zf, wa.cf, wa.frame, wa.frameW, wa.frameB, wa.frameRuns, wa.facts, wa.bytes, wa.spec,
    fun w' o v m => wa.wrote w' o v (List.mem_filter.mp m).1,
    ⟨wa.words.table, wa.words.atoms, wa.words.vec, wa.words.rotrs,
     fun w' j i m => wa.words.wrote w' j i (List.mem_filter.mp m).1, wa.words.spill⟩,
    wa.known,
    fun rg hrg => by
      cases hsr : s.range with
      | none => simp [hsr] at hrg
      | some rg0 =>
        simp only [hsr, Option.bind_some] at hrg
        split at hrg
        · cases hrg
        · injection hrg with hrg; subst hrg; exact wa.range rg0 hsr,
    fun k' mv bc m => wa.muts k' mv bc (List.mem_filter.mp m).1,
    wa.mutBytes,
    fun w' o x m => wa.noMutWrote w' o x (List.mem_filter.mp m).1,
    fun w' j i m => wa.noMutWroteW w' j i (List.mem_filter.mp m).1,
    fun rg hrg => by
      cases hsr : s.range with
      | none => simp [hsr] at hrg
      | some rg0 =>
        simp only [hsr, Option.bind_some] at hrg
        split at hrg
        · cases hrg
        · injection hrg with hrg; subst hrg; exact wa.noMutRange rg0 hsr⟩

private theorem afterCallMut_holds {ctx : Ctx} {p : Program} {s0 st s2 : State} (E : Setting ctx p s0)
    {ρ1 : Nat → Int} {s : Sym} {c : Contract} {sp : Int} {w : Nat} {nm : String} {r0 n : Nat}
    {entry : State}
    (Hafter : Holds ctx s0 ρ1 (s.afterCall c sp) (beforeWrites c entry st s2))
    (hout : ctx.contract.outs[w]? = some (nm, r0, n))
    (hcout : ∀ a, c.inOut entry a = true → s0.reg r0 ≤ a ∧ a < s0.reg r0 + n)
    (hcout_in : ∀ a, c.inOut entry a = true → ctx.contract.inOut s0 a = true) :
    Holds ctx s0 ρ1 { s.afterCall c sp with
      wrote := s.wrote.filter (·.1 != w),
      wroteW := s.wroteW.filter (·.1 != w),
      intact := s.intact.filter (· != w),
      range := s.range.bind fun rg => if rg.w == w then none else some rg,
      muts := (pruneFrameMutsBelow s.muts sp).filter (·.1 != .out w) } s2 := by
  have hm_eq : ∀ a, c.inOut entry a = false → s2.mem a = (beforeWrites c entry st s2).mem a := fun a h => by
    simp [beforeWrites, h]
  have hout_apart := (E.outAt (List.mem_of_getElem? hout)).2
  have hnotOut_frame : ∀ a, s0.reg RSP - ctx.contract.stackAt s0 ≤ a → a < s0.reg RSP → c.inOut entry a = false := by
    intro a h1 h2
    cases hc : c.inOut entry a with
    | false => rfl
    | true => have := hcout a hc; omega
  have hnotOut_other : ∀ {w' nm' r' n'}, w' ≠ w → ctx.contract.outs[w']? = some (nm', r', n') →
      ∀ a, s0.reg r' ≤ a → a < s0.reg r' + n' → c.inOut entry a = false := by
    intro w' nm' r' n' hne hw' a h1 h2
    have hdisj := E.outOut hw' hout hne
    cases hc : c.inOut entry a with
    | false => rfl
    | true => have := hcout a hc; omega
  have hstack := E.stackAt
  refine ⟨Hafter.entry, Hafter.data, Hafter.reg, Hafter.small, Hafter.zf, Hafter.cf,
    (fun o v m => by
      obtain ⟨h1, h2, h3⟩ := Hafter.frame o v m
      refine ⟨h1, h2, ?_⟩
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_frame x (by omega) (by omega)))]
      exact h3),
    (fun o id m => by
      obtain ⟨h1, h2, h3⟩ := Hafter.frameW o id m
      refine ⟨h1, h2, ?_⟩
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_frame x (by omega) (by omega)))]
      exact h3),
    (fun o v m => by
      obtain ⟨h1, h2, h3⟩ := Hafter.frameB o v m
      refine ⟨h1, h2, ?_⟩
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_frame x (by omega) (by omega)))]
      exact h3),
    (fun fr m => by
      obtain ⟨h1, h2, heb, hv, hval, hbd⟩ := Hafter.frameRuns fr m
      have hbl : fr.byteLen = fr.len * fr.elemBytes := rfl
      rw [hbl] at h2
      refine ⟨h1, h2, heb, hv, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
      · have hkb : k * fr.elemBytes + fr.elemBytes ≤ fr.len * fr.elemBytes := by
          have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; exact this
        rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_frame x (by omega) (by omega)))]
        exact hval k hk
      · rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_frame x (by omega) (by omega)))]
        exact hbd o bd hbm hole),
    Hafter.facts, Hafter.bytes, Hafter.spec,
    (fun a hf ho => by
      have hc : c.inOut entry a = false := by
        cases h : c.inOut entry a with
        | false => rfl
        | true => rw [hcout_in a h] at ho; cases ho
      rw [hm_eq a hc]; exact Hafter.mem a hf ho),
    (fun w' o v m => by
      obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      have hne : w' ≠ w := by simpa [bne_iff_ne] using m2
      obtain ⟨nm', r', n', ho', h1, h2, h3⟩ := Hafter.wrote w' o v m1
      refine ⟨nm', r', n', ho', h1, h2, ?_⟩
      rw [hm_eq _ (hnotOut_other hne ho' _ (by omega) (by omega))]; exact h3),
    ⟨Hafter.words.vec,
     (fun w' m nm' r' n' ho' k hk => by
       obtain ⟨m1, m2⟩ := List.mem_filter.mp m
       have hne : w' ≠ w := by simpa [bne_iff_ne] using m2
       rw [hm_eq _ (hnotOut_other hne ho' _ (by omega) (by omega))]
       exact Hafter.words.intact w' m1 nm' r' n' ho' k hk),
     (fun w' j id m nm' r' n' ho' => by
       obtain ⟨m1, m2⟩ := List.mem_filter.mp m
       have hne : w' ≠ w := by simpa [bne_iff_ne] using m2
       obtain ⟨h1, h2⟩ := Hafter.words.wrote w' j id m1 nm' r' n' ho'
       refine ⟨h1, fun b hb => ?_⟩
       rw [hm_eq _ (hnotOut_other hne ho' _ (by omega) (by omega))]
       exact h2 b hb),
     fun _ _ h => nomatch h⟩,
    Hafter.known,
    (fun rg hrg => by
      cases hsr : s.range with
      | none => simp [hsr] at hrg
      | some rg0 =>
        simp only [hsr, Option.bind_some] at hrg
        split at hrg
        · cases hrg
        next hne' =>
          injection hrg with hrg; subst hrg
          have hne : rg0.w ≠ w := by simpa [beq_iff_eq] using hne'
          obtain ⟨nm', r', n', params, x, b, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := Hafter.range rg0 hsr
          refine ⟨nm', r', n', params, x, b, hi, g1, g2, heb, g3, g4, gv, (fun j hj1 hj2 => ?_), (fun o bd hbm hon hfs hle => ?_)⟩
          · have hjb : j * rg0.elemBytes + rg0.elemBytes ≤ hi * rg0.elemBytes := by
              have := Nat.mul_le_mul_right rg0.elemBytes (Nat.succ_le_of_lt hj2); rw [Nat.succ_mul] at this; exact this
            rw [load_congr _ _ _ _ (fun a ha1 ha2 => hm_eq a (hnotOut_other hne g1 a (by omega) (by omega)))]
            exact g5 j hj1 hj2
          · rw [load_congr _ _ _ _ (fun a ha1 ha2 => hm_eq a (hnotOut_other hne g1 a (by omega) (by omega)))]
            exact g6 o bd hbm hon hfs hle),
    Hafter.vecIntact,
    (fun k' mv bc m => by
      obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      have hne : k' ≠ .out w := by simpa [bne_iff_ne] using m2
      obtain ⟨base', n', bs, hloc', hml, hval, hsem, hblen, hmem'⟩ := Hafter.muts k' mv bc m1
      refine ⟨base', n', bs, hloc', hml, hval, hsem, hblen, fun j hj => ?_⟩
      cases k' with
      | out w' =>
        obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
        have hnew : w' ≠ w := fun he => hne (congrArg MutKey.out he)
        rw [hm_eq _ (hnotOut_other hnew ho' _ (by omega) (by omega))]; exact hmem' j hj
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1, hcw2, rfl⟩ := hloc'
        have hle := Contract.stack_le_stackAt ctx.contract s0
        rw [hm_eq _ (hnotOut_frame _ (by omega) (by omega))]; exact hmem' j hj),
    Hafter.mutBytes⟩

private theorem afterCallFrameMut_wf {ctx : Ctx} {s : Sym} (wf : WF ctx s) (c : Contract) (hm : c.regs = ctx.nreg) (sp cw : Int) (n : Nat) :
    WF ctx ((s.afterCall c sp).killFrameOverlap cw n) := by
  have wa := afterCall_wf wf c hm sp
  refine ⟨wa.base, wa.reg, wa.zf, wa.cf,
    fun o v m => wa.frame o v (List.mem_filter.mp m).1,
    fun o i m => wa.frameW o i (List.mem_filter.mp m).1,
    fun o v m => wa.frameB o v (List.mem_filter.mp m).1,
    fun fr m => wa.frameRuns fr (List.mem_filter.mp m).1,
    wa.facts, wa.bytes, wa.spec, wa.wrote,
    ⟨wa.words.table, wa.words.atoms, wa.words.vec, wa.words.rotrs, wa.words.wrote, fun _ _ h => nomatch h⟩,
    wa.known, wa.range,
    fun k' mv bc m => wa.muts k' mv bc (dropFrameMutsOverlap_mem m).1,
    wa.mutBytes, wa.noMutWrote, wa.noMutWroteW, wa.noMutRange⟩

private theorem afterCallFrameMut_holds {ctx : Ctx} {p : Program} {s0 st s2 : State} (E : Setting ctx p s0)
    {ρ1 : Nat → Int} {s : Sym} {c : Contract} {sp cw : Int} {n : Nat} {entry : State}
    (Hafter : Holds ctx s0 ρ1 (s.afterCall c sp) (beforeWrites c entry st s2))
    (hcw1 : -(ctx.contract.stack : Int) ≤ cw) (hcw2 : cw + (n : Int) ≤ 0)
    (hcout : ∀ a, c.inOut entry a = true → ((s0.reg RSP : Int) + cw).toNat ≤ a ∧ a < ((s0.reg RSP : Int) + cw).toNat + n) :
    Holds ctx s0 ρ1 ((s.afterCall c sp).killFrameOverlap cw n) s2 := by
  have hm_eq : ∀ a, c.inOut entry a = false → s2.mem a = (beforeWrites c entry st s2).mem a := fun a h => by
    simp [beforeWrites, h]
  have hstack := E.stackAt
  have hle := Contract.stack_le_stackAt ctx.contract s0
  have hnotOut_out : ∀ {w' : Nat} {nm' : String} {r' n' : Nat}, ctx.contract.outs[w']? = some (nm', r', n') →
      ∀ a, s0.reg r' ≤ a → a < s0.reg r' + n' → c.inOut entry a = false := by
    intro w' nm' r' n' hw' a h1 h2
    have ho := (E.outAt (List.mem_of_getElem? hw')).2
    cases hc : c.inOut entry a with
    | false => rfl
    | true => have := hcout a hc; omega
  have hnotOut_apart : ∀ a, a < ((s0.reg RSP : Int) + cw).toNat ∨ ((s0.reg RSP : Int) + cw).toNat + n ≤ a →
      c.inOut entry a = false := by
    intro a hap
    cases hc : c.inOut entry a with
    | false => rfl
    | true => have := hcout a hc; omega
  refine ⟨Hafter.entry, Hafter.data, Hafter.reg, Hafter.small, Hafter.zf, Hafter.cf,
    (fun o v m => by
      obtain ⟨m1, hap⟩ := List.mem_filter.mp m
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hap
      obtain ⟨h1, h2, h3⟩ := Hafter.frame o v m1
      refine ⟨h1, h2, ?_⟩
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_apart x (by omega)))]
      exact h3),
    (fun o id m => by
      obtain ⟨m1, hap⟩ := List.mem_filter.mp m
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hap
      obtain ⟨h1, h2, h3⟩ := Hafter.frameW o id m1
      refine ⟨h1, h2, ?_⟩
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_apart x (by omega)))]
      exact h3),
    (fun o v m => by
      obtain ⟨m1, hap⟩ := List.mem_filter.mp m
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hap
      obtain ⟨h1, h2, h3⟩ := Hafter.frameB o v m1
      refine ⟨h1, h2, ?_⟩
      rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_apart x (by omega)))]
      exact h3),
    (fun fr m => by
      obtain ⟨m1, hap⟩ := List.mem_filter.mp m
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hap
      obtain ⟨h1, h2, heb, hv, hval, hbd⟩ := Hafter.frameRuns fr m1
      have hbl : fr.byteLen = fr.len * fr.elemBytes := rfl
      rw [hbl] at h2 hap
      refine ⟨h1, h2, heb, hv, (fun k hk => ?_), (fun o bd hbm hole => ?_)⟩
      · have hkb : k * fr.elemBytes + fr.elemBytes ≤ fr.len * fr.elemBytes := by
          have := Nat.mul_le_mul_right fr.elemBytes (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this; exact this
        rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_apart x (by omega)))]
        exact hval k hk
      · rw [load_congr _ _ _ _ (fun x hx1 hx2 => hm_eq x (hnotOut_apart x (by omega)))]
        exact hbd o bd hbm hole),
    Hafter.facts, Hafter.bytes, Hafter.spec,
    (fun a hf ho => by
      have hc : c.inOut entry a = false := by
        cases h : c.inOut entry a with
        | false => rfl
        | true =>
          have := hcout a h
          have : ctx.contract.inFrame s0 a = true := by
            simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [this] at hf; cases hf
      rw [hm_eq a hc]; exact Hafter.mem a hf ho),
    (fun w' o v m => by
      obtain ⟨nm', r', n', ho', h1, h2, h3⟩ := Hafter.wrote w' o v m
      refine ⟨nm', r', n', ho', h1, h2, ?_⟩
      rw [hm_eq _ (hnotOut_out ho' _ (by omega) (by omega))]; exact h3),
    ⟨Hafter.words.vec,
     (fun w' m nm' r' n' ho' k hk => by
       rw [hm_eq _ (hnotOut_out ho' _ (by omega) (by omega))]
       exact Hafter.words.intact w' m nm' r' n' ho' k hk),
     (fun w' j id m nm' r' n' ho' => by
       obtain ⟨h1, h2⟩ := Hafter.words.wrote w' j id m nm' r' n' ho'
       refine ⟨h1, fun b hb => ?_⟩
       rw [hm_eq _ (hnotOut_out ho' _ (by omega) (by omega))]
       exact h2 b hb),
     fun _ _ h => nomatch h⟩,
    Hafter.known,
    (fun rg hrg => by
      obtain ⟨nm', r', n', params, x, b, hi, g1, g2, heb, g3, g4, gv, g5, g6⟩ := Hafter.range rg hrg
      refine ⟨nm', r', n', params, x, b, hi, g1, g2, heb, g3, g4, gv, (fun j hj1 hj2 => ?_), (fun o bd hbm hon hfs hle' => ?_)⟩
      · have hjb : j * rg.elemBytes + rg.elemBytes ≤ hi * rg.elemBytes := by
          have := Nat.mul_le_mul_right rg.elemBytes (Nat.succ_le_of_lt hj2); rw [Nat.succ_mul] at this; exact this
        rw [load_congr _ _ _ _ (fun a ha1 ha2 => hm_eq a (hnotOut_out g1 a (by omega) (by omega)))]
        exact g5 j hj1 hj2
      · rw [load_congr _ _ _ _ (fun a ha1 ha2 => hm_eq a (hnotOut_out g1 a (by omega) (by omega)))]
        exact g6 o bd hbm hon hfs hle'),
    Hafter.vecIntact,
    (fun k' mv bc m => by
      obtain ⟨m1, hap⟩ := dropFrameMutsOverlap_mem m
      obtain ⟨base', n', bs, hloc', hml, hval, hsem, hblen, hmem'⟩ := Hafter.muts k' mv bc m1
      refine ⟨base', n', bs, hloc', hml, hval, hsem, hblen, fun j hj => ?_⟩
      cases k' with
      | out w' =>
        obtain ⟨_, nm', r', ho', rfl⟩ := hloc'
        rw [hm_eq _ (hnotOut_out ho' _ (by omega) (by omega))]; exact hmem' j hj
      | frame cw' n'' =>
        obtain ⟨rfl, _, hcw1', hcw2', rfl⟩ := hloc'
        simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
        rw [hm_eq _ (hnotOut_apart _ (by omega))]; exact hmem' j hj),
    Hafter.mutBytes⟩

/-- **A call of a single byte-mode `&mut [u8; N]` helper (`symCallMut`), on either `.out w` or `.frame cw n`.** -/
theorem symCallMut_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {run : String} {ro n : Nat} {e : Ensure} {tgt : MutKey} {mvCur : SVal} {bcCur : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (hmc : mutCalleeOf c = some (run, ro, n, e))
    (hcm : callerMutAt ctx s ro n = some (tgt, mvCur, bcCur))
    (h : symCallMut ctx s c n e tgt items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (q : Program) (hq : q.fits) (i : Instr) (F : Fits ctx st i c) (hret : p.base + i.next < M64)
    (hex : CallExtra ctx s0 st c (afterCall p q i st)) :
    CallMutPost ctx s0 c (afterCall p q i st) s s' ∧
    c.slot ≤ st.reg RSP ∧ allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true ∧
    c.pre q (afterCall p q i st) ∧
    (∀ a, (c.perm ctx.pieces (afterCall p q i st)).read a = true → (ctx.contract.perm ctx.pieces s0).read a = true) ∧
    (∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true) ∧
    ∀ s2, c.post ctx.defs (afterCall p q i st) s2 → s2.data = st.data →
      s2.rip = p.base + i.next ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 := by
  obtain ⟨hEw, hfx, hva, hmb, hl, htb, hob, hres, hio, ho, hens, hnpos, herun, helo, hehi⟩ := mutCalleeOf_spec hmc
  obtain ⟨hlk, hkspec⟩ := callerMutAt_spec hcm
  have hro_arg : ro ∈ c.argRegs := inoutsIn_argRegs c.args c.argRegs run ro n (show (run, ro, n) ∈ c.inouts by rw [hio]; exact List.mem_cons_self ..)
  cases hsp : s.sp with
  | none => simp only [symCallMut, hsp] at h; exact (refuse_ok h).elim
  | some sp =>
    simp only [symCallMut, hsp] at h
    have hdisj_ok : match tgt with | .out _ => True | .frame cw fn => fn = n ∧ frameReadDisjoint c s cw n = true := by
      cases tgt with
      | out _ => trivial
      | frame cw fn =>
        cases hd : ((fn == n) && frameReadDisjoint c s cw n) with
        | true => simpa [Bool.and_eq_true, beq_iff_eq] using hd
        | false => simp only [hd, Bool.not_false, ↓reduceIte] at h; exact (refuse_ok h).elim
    let t0 : Sym := match (generalizing := false) tgt with
      | .out w =>
        { s.afterCall c sp with
          wrote := s.wrote.filter (·.1 != w),
          wroteW := s.wroteW.filter (·.1 != w),
          intact := s.intact.filter (· != w),
          range := s.range.bind fun rg => if rg.w == w then none else some rg,
          muts := (pruneFrameMutsBelow s.muts sp).filter (·.1 != MutKey.out w) }
      | .frame cw fn => (s.afterCall c sp).killFrameOverlap cw fn
    have h : (match calleeEnv ctx c s c.args c.argRegs with
        | none => refuse "a called function is given a run of bytes that is not one this function was given, whole"
        | some env => do
          callBoundsOk s c
          let t ← assumeCallRet ctx c s t0
          let (mvPost, s1) ← evalPlaceMut ctx n true MUT_FUEL env t e.value
          let cleanPost := (callCleanMutOut ctx s c).isSome
          let mvPost' := setMutPutClean cleanPost mvPost
          pure { s1 with muts := setMut s1.muts tgt mvPost' cleanPost }) items = .ok (s', rest) := by
      cases tgt with
      | out _ => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact h
      | frame cw fn =>
        obtain ⟨hfn, hfrd⟩ := hdisj_ok
        subst fn
        simp only [beq_self_eq_true, hfrd, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact h
    cases henv : calleeEnv ctx c s c.args c.argRegs with
      | none => simp only [henv] at h; exact (refuse_ok h).elim
      | some env =>
        simp only [henv] at h
        obtain ⟨_, _, hbounds, h⟩ := V.bind_ok h
        obtain ⟨t, _, hret', h⟩ := V.bind_ok h
        obtain ⟨⟨mvPost, s1⟩, _, hepm, h⟩ := V.bind_ok h
        have hp := V.pure_ok h; injection hp with hs' _; subst hs'
        have hbd := each_bounds_sound F p q H c.bounds hbounds
        have esp := ev_isConst (ρ := ρ) hsp
        simp only [ev_sub, ev_var] at esp
        have h1 := H.reg RSP ctx.rsp_lt
        have h2 := H.entry RSP ctx.rsp_lt
        have hrsp : (st.reg RSP : Int) = s0.reg RSP + sp := by omega
        have hg : sp ≤ 0 ∧ -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot - (c.stackAt (afterCall p q i st) : Int) := by
          have := hex.stack; omega
        have hstack := E.stackAt
        have hle := Contract.stack_le_stackAt ctx.contract s0
        have habove := E.above
        have hsmallsp := H.small RSP
        have hslot := F.slot
        have h8 : c.slot ≤ st.reg RSP := by omega
        have s1rsp := afterCall_rsp (p := p) (q := q) (st := st) F.link
        have s1reg : ∀ r, CallKeeps r → (afterCall p q i st).reg r = st.reg r := fun _ rk => afterCall_reg F.link rk
        have s1mem : ∀ x, x < st.reg RSP - c.slot ∨ st.reg RSP ≤ x → (afterCall p q i st).mem x = st.mem x :=
          fun _ h => afterCall_mem F.link h8 h
        have hregion : ∀ r l, (r, l) ∈ c.regions →
            (∃ b0 l0, (b0, l0) ∈ ctx.contract.regions ∧
              s0.reg b0 ≤ (afterCall p q i st).reg r ∧
              (afterCall p q i st).reg r + l.val (afterCall p q i st) ≤ s0.reg b0 + l0.val s0) ∨
            (∃ (cnt : Nat) (cw : Int), l = .const cnt ∧ sp ≤ cw ∧ cw + (cnt : Int) ≤ 0 ∧ 0 < cnt ∧
              frameAt s r = some cw ∧
              ((afterCall p q i st).reg r : Int) = s0.reg RSP + cw) ∨
            (∃ (cnt w' : Nat) (nm' : String) (r0' : Nat), l = .const cnt ∧
              ctx.contract.outs[w']? = some (nm', r0', cnt) ∧ mutRun ctx w' = true ∧
              outMutReadSafe ctx c s w' = true ∧
              (afterCall p q i st).reg r = s0.reg r0') := by
          intro r l m
          obtain ⟨ra, la⟩ := regions_args m
          rcases calleeEnv_regions c.args c.argRegs henv r l m with ⟨j, b0, l0, hreg0, hb⟩ | ⟨cnt, cw, sp', hl', hsp', hge, hle0, hpos, hcw⟩ | ⟨cnt, w', nm', r0', hl', hout', hmr', hsafe', hev'⟩
          · left
            have hm := List.mem_of_getElem? hreg0
            have lt := regions_lt hm
            obtain ⟨hlo, hhi⟩ := hb ρ H.facts
            rw [H.entry b0 lt.1, ← H.reg r (F.arg ra).1, ← s1reg r (F.arg ra).2] at hlo hhi
            rw [RegionLen.ev_row H.entry l0 lt.2] at hhi
            cases l with
            | reg lr =>
              simp only [RegionLen.val] at hhi ⊢
              rw [← H.reg lr (F.arg (la lr rfl)).1] at hhi
              rw [s1reg lr (F.arg (la lr rfl)).2]
              exact ⟨b0, l0, hm, by omega, by omega⟩
            | const cnt =>
              simp only [RegionLen.val, ev_const] at hhi ⊢
              exact ⟨b0, l0, hm, by omega, by omega⟩
          · right; left
            have hsp_eq : sp = sp' := Option.some.inj (hsp.symm.trans hsp')
            subst hsp_eq
            have ecw := ev_isConst (ρ := ρ) hcw
            rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt, ← H.reg r (F.arg ra).1, ← s1reg r (F.arg ra).2] at ecw
            exact ⟨cnt, cw, hl', hge, hle0, hpos, hcw, by omega⟩
          · right; right
            have hev'' := hev' H.entry
            rw [← H.reg r (F.arg ra).1, ← s1reg r (F.arg ra).2] at hev''
            exact ⟨cnt, w', nm', r0', hl', hout', hmr', hsafe', by omega⟩
        have hwr : allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true := by
          apply allowed_of
          intro x hx1 hx2
          simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          left; omega
        have htgt : ∃ base : Nat,
            tgt.loc ctx s0 base n ∧
            (afterCall p q i st).reg ro = base ∧
            c.pre q (afterCall p q i st) ∧
            (∀ a, (c.perm ctx.pieces (afterCall p q i st)).read a = true → (ctx.contract.perm ctx.pieces s0).read a = true) ∧
            (∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true) ∧
            CallMutPost ctx s0 c (afterCall p q i st) s
              { s1 with muts := setMut s1.muts tgt (setMutPutClean (callCleanMutOut ctx s c).isSome mvPost) (callCleanMutOut ctx s c).isSome } ∧
            ∀ s2,
              Holds ctx s0 (afterRho c.regs s.nvars ρ (beforeWrites c (afterCall p q i st) st s2)) (s.afterCall c sp) (beforeWrites c (afterCall p q i st) st s2) →
              Holds ctx s0 (afterRho c.regs s.nvars ρ (beforeWrites c (afterCall p q i st) st s2)) t0 s2 ∧
              WF ctx t0 := by
          cases tgt with
          | out w =>
            obtain ⟨nm, r0, hout, hmr, hev_ro⟩ := hkspec
            have hro_eq : (afterCall p q i st).reg ro = s0.reg r0 := by
              have h1 := s1reg ro (F.arg hro_arg).2
              have h2 := H.reg ro (F.arg hro_arg).1
              have h3 := hev_ro H.entry
              omega
            have hout_mem := List.mem_of_getElem? hout
            obtain ⟨hout_fit, hout_apart⟩ := E.outAt hout_mem
            have hcout_iff : ∀ a, c.inOut (afterCall p q i st) a = true ↔ s0.reg r0 ≤ a ∧ a < s0.reg r0 + n := fun a => by
              simp [Contract.inOut, ho, hro_eq]
            have hcout_in : ∀ a, c.inOut (afterCall p q i st) a = true → ctx.contract.inOut s0 a = true := fun a ha => by
              have ⟨h1, h2⟩ := (hcout_iff a).mp ha
              exact List.any_eq_true.mpr ⟨(nm, r0, n), hout_mem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩⟩
            have hio_caller : (nm, r0, n) ∈ ctx.contract.inouts := by
              unfold mutRun at hmr; simp only [hout, Bool.and_eq_true] at hmr
              exact List.contains_iff_mem.mp hmr.1.1.1.1
            have hs1m : s1.muts = (pruneFrameMutsBelow s.muts sp).filter (·.1 != .out w) :=
              (evalPlaceMut_muts true MUT_FUEL hepm).trans (assumeCallRet_muts hret')
            refine ⟨s0.reg r0, ⟨hmr, nm, r0, hout, rfl⟩, hro_eq, ?_, ?_, ?_, ?_, fun s2 Hafter_p =>
              ⟨afterCallMut_holds E Hafter_p hout (fun a ha => (hcout_iff a).mp ha) hcout_in, afterCallMut_wf wf c F.regs sp w⟩⟩
            · refine ⟨afterCall_rip p q i st, afterCall_small F.link H.small, by rw [s1rsp]; omega, by rw [s1rsp]; omega, hq, ?_, ?_, ?_,
                (fun x r n m => by rw [hfx] at m; cases m),
                hbd, (fun x off b m r n mf => by rw [hfx] at mf; cases mf),
                (fun j x r count l m => by rw [tableAt_none hl] at m; cases m), hex.atLeast,
                afterCall_aligned F p q, hex.preLines, (fun x r l ch el m => by rw [hva] at m; cases m), hex.aligns, hex.disjoint, hex.regBounds⟩
              · intro r l m
                rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw, hl', hge, hle0, hpos, _, hr_eq⟩ | ⟨cnt, w', nm', r0', hl', hout', _, _, hr_eq⟩
                · obtain ⟨fit, apart⟩ := E.regionAt hm; rw [s1rsp]; exact ⟨by omega, by omega⟩
                · subst hl'; simp only [RegionLen.val]; rw [s1rsp]; exact ⟨by omega, by omega⟩
                · subst hl'; obtain ⟨fit, apart⟩ := E.outAt (List.mem_of_getElem? hout'); simp only [RegionLen.val, hr_eq, s1rsp]; exact ⟨fit, by omega⟩
              · intro x r n' m
                rw [ho, List.mem_singleton] at m
                injection m with _ m; injection m with hr hn; subst hr hn
                rw [hro_eq]
                refine ⟨hout_fit, by rw [s1rsp]; omega, ?_⟩
                intro rr l mr
                rcases hregion rr l mr with ⟨base, len, hreg, low, high⟩ | ⟨cnt, off, len, low, high, _, _, addr⟩ | ⟨cnt, w', nm', r0', hl', hout', _, hsafe', addr⟩
                · have := E.outRegion hout_mem hreg; omega
                · subst len; simp only [RegionLen.val]; omega
                · subst hl'; simp only [RegionLen.val, addr]
                  have hne : w ≠ w' := outMutReadSafe_ne hsafe' (by rw [ho]; exact List.mem_cons_self ..) ⟨mvCur, bcCur, hcm⟩
                  have := E.outOut hout hout' hne; omega
              · rw [ho]; exact List.Pairwise.cons (fun _ hm => by cases hm) List.Pairwise.nil
            · intro a ha
              rw [perm_read_split, Bool.or_eq_true] at ha
              refine ha.elim (fun ha => ?_) (fun ha => read_pieces H p q i ha)
              have hnv : c.inValArray (afterCall p q i st) a = false := by simp [Contract.inValArray, hva]
              simp only [Contract.perm, inLane_false hl, hnv, inPieces_nil, Bool.or_false, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
              left; left; left
              rcases ha with ((ha | ha) | ha) | hfixa
              · left; left; left; omega
              · left; left; left; omega
              · obtain ⟨⟨r, l⟩, m, hin⟩ := List.any_eq_true.mp ha
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
                rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw, hl', hge, hle0, hpos, _, hr_eq⟩ | ⟨cnt, w', nm', r0', hl', hout', hmr', _, hr_eq⟩
                · left; right; exact List.any_eq_true.mpr ⟨(b0, l0), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
                · subst hl'; simp only [RegionLen.val] at hin; left; left; left; omega
                · subst hl'; simp only [RegionLen.val, hr_eq] at hin; right
                  have hio_c : (nm', r0', cnt) ∈ ctx.contract.inouts := by
                    unfold mutRun at hmr'; simp only [hout', Bool.and_eq_true] at hmr'
                    exact List.contains_iff_mem.mp hmr'.1.1.1.1
                  exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr ⟨(nm', r0', cnt), hio_c, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hin⟩))
              · right
                unfold Contract.inFixed at hfixa ⊢
                simp only [hfx, hio, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, hro_eq] at hfixa
                exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr ⟨(nm, r0, n), hio_caller, hfixa⟩))
            · intro a ha
              simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
              exact ha.elim (fun _ => Or.inl (by omega)) (fun ha => Or.inr (hcout_in a ha))
            · right
              refine ⟨.out w, s0.reg r0, n, mvPost, (callCleanMutOut ctx s c).isSome, ⟨hmr, nm, r0, hout, rfl⟩, ?_, ?_⟩
              · intro k' mv' bc'' hm
                simp only [setMut, hs1m, List.mem_cons] at hm
                rcases hm with h1 | h2
                · injection h1 with hk' h2; injection h2 with hmv' hbc''; exact Or.inl ⟨hk', hmv', hbc''⟩
                · have hf1 := (List.mem_filter.mp h2).1
                  have hf2 := (List.mem_filter.mp hf1).1
                  have hne : k' ≠ .out w := by simpa [bne_iff_ne] using (List.mem_filter.mp h2).2
                  obtain ⟨hm_s, hsurv⟩ := pruneFrameMutsBelow_mem hf2
                  refine Or.inr ⟨hm_s, hne, fun base' n' hloc' j hj => ?_⟩
                  cases k' with
                  | out w' =>
                    obtain ⟨_, nm', r', hw', rfl⟩ := hloc'
                    have hout' := (E.outAt (List.mem_of_getElem? hw')).2
                    have hdisj := E.outOut hw' hout (fun he => hne (congrArg MutKey.out he))
                    refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
                    cases hc : c.inOut (afterCall p q i st) (s0.reg r' + j) with
                    | false => rfl
                    | true => have := (hcout_iff _).mp hc; omega
                  | frame cw' fn' =>
                    obtain ⟨rfl, _, hcw1', hcw2', rfl⟩ := hloc'
                    simp only [MutKey.survivesSp, decide_eq_true_eq] at hsurv
                    refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
                    cases hc : c.inOut (afterCall p q i st) (((s0.reg RSP : Int) + cw').toNat + j) with
                    | false => rfl
                    | true => have := (hcout_iff _).mp hc; omega
              · intro hbc
                refine ⟨fun j hj => ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega,
                  (hcout_iff (s0.reg r0 + j)).mpr ⟨by omega, by omega⟩⟩, Or.inr hbc⟩
          | frame cw fn =>
            obtain ⟨hfn, hpos, sp', hsp', hcw1, hspcw, hcw2, hfa_ro⟩ := hkspec
            subst fn
            have hsp_eq : sp = sp' := Option.some.inj (hsp.symm.trans hsp')
            subst hsp_eq
            have hfrd := hdisj_ok.2
            have hro_eq : (afterCall p q i st).reg ro = ((s0.reg RSP : Int) + cw).toNat := by
              have h1 := s1reg ro (F.arg hro_arg).2
              have h2 := H.reg ro (F.arg hro_arg).1
              have ecw := ev_isConst (ρ := ρ) hfa_ro
              rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
              omega
            have hcout_iff : ∀ a, c.inOut (afterCall p q i st) a = true ↔
                ((s0.reg RSP : Int) + cw).toNat ≤ a ∧ a < ((s0.reg RSP : Int) + cw).toNat + n := fun a => by
              simp [Contract.inOut, ho, hro_eq]
            have hs1m : s1.muts = dropFrameMutsOverlap (pruneFrameMutsBelow s.muts sp) cw n :=
              (evalPlaceMut_muts true MUT_FUEL hepm).trans (assumeCallRet_muts hret')
            refine ⟨((s0.reg RSP : Int) + cw).toNat, ⟨rfl, hpos, hcw1, hcw2, rfl⟩, hro_eq, ?_, ?_, ?_, ?_, fun s2 Hafter_p =>
              ⟨afterCallFrameMut_holds E Hafter_p hcw1 hcw2 (fun a ha => (hcout_iff a).mp ha), afterCallFrameMut_wf wf c F.regs sp cw n⟩⟩
            · refine ⟨afterCall_rip p q i st, afterCall_small F.link H.small, by rw [s1rsp]; omega, by rw [s1rsp]; omega, hq, ?_, ?_, ?_,
                (fun x r n m => by rw [hfx] at m; cases m),
                hbd, (fun x off b m r n mf => by rw [hfx] at mf; cases mf),
                (fun j x r count l m => by rw [tableAt_none hl] at m; cases m), hex.atLeast,
                afterCall_aligned F p q, hex.preLines, (fun x r l ch el m => by rw [hva] at m; cases m), hex.aligns, hex.disjoint, hex.regBounds⟩
              · intro r l m
                rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw', hl', hge, hle0, hpos', _, hr_eq⟩ | ⟨cnt, w', nm', r0', hl', hout', _, _, hr_eq⟩
                · obtain ⟨fit, apart⟩ := E.regionAt hm; rw [s1rsp]; exact ⟨by omega, by omega⟩
                · subst hl'; simp only [RegionLen.val]; rw [s1rsp]; exact ⟨by omega, by omega⟩
                · subst hl'; obtain ⟨fit, apart⟩ := E.outAt (List.mem_of_getElem? hout'); simp only [RegionLen.val, hr_eq, s1rsp]; exact ⟨fit, by omega⟩
              · intro x r n' m
                rw [ho, List.mem_singleton] at m
                injection m with _ m; injection m with hr hn; subst hr hn
                rw [hro_eq]
                refine ⟨by have := E.small RSP; unfold M64 at this ⊢; omega, by rw [s1rsp]; omega, ?_⟩
                intro rr l mr
                rcases hregion rr l mr with ⟨base, len, hreg, low, high⟩ | ⟨cnt, off, len, low, high, _, hfa_rr, addr⟩ | ⟨cnt, w', nm', r0', hl', hout', _, _, addr⟩
                · have apart := (E.regionAt hreg).2; omega
                · subst len; simp only [RegionLen.val]
                  have hd := frameReadDisjoint_sound hfrd mr hfa_rr
                  omega
                · subst hl'; simp only [RegionLen.val, addr]
                  have apart := (E.outAt (List.mem_of_getElem? hout')).2; omega
              · rw [ho]; exact List.Pairwise.cons (fun _ hm => by cases hm) List.Pairwise.nil
            · intro a ha
              rw [perm_read_split, Bool.or_eq_true] at ha
              refine ha.elim (fun ha => ?_) (fun ha => read_pieces H p q i ha)
              have hnv : c.inValArray (afterCall p q i st) a = false := by simp [Contract.inValArray, hva]
              simp only [Contract.perm, inLane_false hl, hnv, inPieces_nil, Bool.or_false, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
              left; left; left
              rcases ha with ((ha | ha) | ha) | hfixa
              · left; left; left; omega
              · left; left; left; omega
              · obtain ⟨⟨r, l⟩, m, hin⟩ := List.any_eq_true.mp ha
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
                rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw', hl', hge, hle0, hpos', _, hr_eq⟩ | ⟨cnt, w', nm', r0', hl', hout', hmr', _, hr_eq⟩
                · left; right; exact List.any_eq_true.mpr ⟨(b0, l0), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
                · subst hl'; simp only [RegionLen.val] at hin; left; left; left; omega
                · subst hl'; simp only [RegionLen.val, hr_eq] at hin; right
                  have hio_c : (nm', r0', cnt) ∈ ctx.contract.inouts := by
                    unfold mutRun at hmr'; simp only [hout', Bool.and_eq_true] at hmr'
                    exact List.contains_iff_mem.mp hmr'.1.1.1.1
                  exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr ⟨(nm', r0', cnt), hio_c, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hin⟩))
              · left; left; left
                unfold Contract.inFixed at hfixa
                simp only [hfx, hio, List.any_cons, List.any_nil, Bool.or_false, Bool.false_or, hro_eq, Bool.and_eq_true, decide_eq_true_eq] at hfixa
                omega
            · intro a ha
              simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
              rcases ha with ha | ha
              · exact Or.inl (by omega)
              · exact Or.inl (by have := (hcout_iff a).mp ha; omega)
            · right
              refine ⟨.frame cw n, ((s0.reg RSP : Int) + cw).toNat, n, mvPost, (callCleanMutOut ctx s c).isSome,
                ⟨rfl, hpos, hcw1, hcw2, rfl⟩, ?_, ?_⟩
              · intro k' mv' bc'' hm
                simp only [setMut, hs1m, List.mem_cons] at hm
                rcases hm with h1 | h2
                · injection h1 with hk' h2; injection h2 with hmv' hbc''; exact Or.inl ⟨hk', hmv', hbc''⟩
                · have hf1 := (List.mem_filter.mp h2).1
                  have hne : k' ≠ .frame cw n := by simpa [bne_iff_ne] using (List.mem_filter.mp h2).2
                  obtain ⟨hf2, hap⟩ := dropFrameMutsOverlap_mem hf1
                  obtain ⟨hm_s, hsurv⟩ := pruneFrameMutsBelow_mem hf2
                  refine Or.inr ⟨hm_s, hne, fun base' n' hloc' j hj => ?_⟩
                  cases k' with
                  | out w' =>
                    obtain ⟨_, nm', r', hw', rfl⟩ := hloc'
                    have hout' := (E.outAt (List.mem_of_getElem? hw')).2
                    refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
                    cases hc : c.inOut (afterCall p q i st) (s0.reg r' + j) with
                    | false => rfl
                    | true => have := (hcout_iff _).mp hc; omega
                  | frame cw' fn' =>
                    obtain ⟨rfl, _, hcw1', hcw2', rfl⟩ := hloc'
                    simp only [MutKey.survivesSp, decide_eq_true_eq] at hsurv
                    simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
                    refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
                    cases hc : c.inOut (afterCall p q i st) (((s0.reg RSP : Int) + cw').toNat + j) with
                    | false => rfl
                    | true => have := (hcout_iff _).mp hc; omega
              · intro hbc
                refine ⟨fun j hj => ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega,
                  (hcout_iff (((s0.reg RSP : Int) + cw).toNat + j)).mpr ⟨by omega, by omega⟩⟩, Or.inr hbc⟩
        obtain ⟨base, hloc_tgt, hro_eq, hpre, hread, hwrite, hmp, hpost_base⟩ := htgt
        refine ⟨hmp, h8, hwr, hpre, hread, hwrite, ?_⟩
        intro s2 post hdata2
        obtain ⟨prip, prsp, psaved, pmem, pret, psmall, written, pvec, pretb, _⟩ := post
        have hrip : s2.rip = p.base + i.next := by rw [prip]; exact afterCall_back F.link hret h8
        have hkeep : ∀ r, r < ctx.nreg → c.scratch.contains r = false → s2.reg r = st.reg r := by
          intro r hr hc
          by_cases h4 : r = RSP
          · rw [h4, prsp, s1rsp]; omega
          · have hmemr : r ∈ c.keeps := kept_of_not_scratch (F.regs ▸ hr) h4 hc
            rw [psaved r hmemr, s1reg r (callKeeps h4 (keeps_spec hmemr).2.2)]
        let prior := beforeWrites c (afterCall p q i st) st s2
        have hmem2 : ∀ a, a + c.slot + c.stackAt (afterCall p q i st) < st.reg RSP ∨ st.reg RSP ≤ a → prior.mem a = st.mem a := by
          intro a ha
          simp only [prior, beforeWrites]
          split
          · rfl
          next hn =>
            rw [pmem a (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega) (by simpa using hn)]
            exact s1mem a (by omega)
        have hvec2 : ∀ r ∈ c.keepsVec, s2.vec r = st.vec r := fun r hr =>
          (pvec r hr).trans (congrFun (afterCall_vec p q i st) r)
        have Hafter_p := afterCall_holds (s2 := prior) c (c.slot + c.stackAt (afterCall p q i st)) F.regs H wf hrsp
          (by omega) hg.1 hstack hkeep psmall (fun a ha => hmem2 a (by omega)) (fun x r n m => (E.outAt m).2) hdata2 hvec2
        obtain ⟨Hafter, wafter⟩ := hpost_base s2 Hafter_p
        obtain ⟨ρ1, c1⟩ := assumeCallRet_sound E hret' H wf hsp F s1reg s1mem hrsp hg.1 (by omega) h8 Hafter wafter
          (afterRho_agree c.regs s.nvars ρ prior) (by cases tgt <;> simp only [t0, Sym.afterCall, Sym.killFrameOverlap] <;> omega)
          (afterRho_new c.regs s.nvars ρ prior (retReg_spec c).1) pret pretb
        have args := callArgs E H hsp F s1reg s1mem hrsp hg.1 (by omega) h8 env henv
        have eb := calleeEnv_bounded wf (fun r m => (F.arg m).1) c.args c.argRegs (fun _ m => m) henv
        have hv := calleeEnv_valid H c.args c.argRegs henv
        have eb1 := eb.mono c1.mono
        have hv1 := hv.agree eb c1.agree
        have hpv : c.preVals ctx.defs (afterCall p q i st) := fun _ _ _ _ _ m => by rw [hva] at m; cases m
        have hwe := (written hpv).1 e (by rw [hens]; exact List.mem_cons_self ..)
        obtain ⟨ra, na, aa, ba, la, hma, hloa, hhia, hvala, _, hlena, _, hbytes_a⟩ := hwe
        rw [ho, List.mem_singleton] at hma
        injection hma with _ hma'; injection hma' with hra hna; subst ra na
        rw [helo] at hloa; rw [hehi] at hhia
        have haa : aa = 0 := by have := Value.unique hloa ⟨1, rfl⟩; injection this
        have hba : ba = (n : Int) := by have := Value.unique hhia ⟨1, rfl⟩; injection this
        have hlen_la : la.length = n := by omega
        have hltla : ∀ b ∈ la, b < 256 := fun b hb => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
          rw [← hbytes_a k hk]
          exact (s2.mem _).isLt
        have hvala' : Value ctx.defs (semEnv ctx s0 ρ1 env) e.value (.bytes la) := by
          rw [← semEnv_agree eb c1.agree, args]
          simpa [Contract.envAfter, hres] using hvala
        obtain ⟨ρ2, c2, hbmv, hvmv, hmlmv, hvpost⟩ :=
          evalPlaceMut_sound E true MUT_FUEL hepm c1.holds c1.wf eb1 hv1 (fun _ => ⟨la, hlen_la, hltla, hvala'⟩)
        have hvala2 : Value ctx.defs (semEnv ctx s0 ρ2 env) e.value (.bytes la) := by
          rw [← semEnv_agree eb1 c2.agree]; exact hvala'
        have hsem_eq : semv ctx s0 ρ2 mvPost = .bytes la := Value.unique hvpost hvala2
        let cleanPost := (callCleanMutOut ctx s c).isSome
        let mvPost' := setMutPutClean cleanPost mvPost
        have hHfinal : Holds ctx s0 ρ2 { s1 with muts := setMut s1.muts tgt mvPost' cleanPost } s2 :=
          ⟨c2.holds.entry, c2.holds.data, c2.holds.reg, c2.holds.small, c2.holds.zf, c2.holds.cf,
           c2.holds.frame, c2.holds.frameW, c2.holds.frameB, c2.holds.frameRuns, c2.holds.facts,
           c2.holds.bytes, c2.holds.spec, c2.holds.mem, c2.holds.wrote, c2.holds.words,
           c2.holds.known, c2.holds.range, c2.holds.vecIntact,
           fun k' mv' bc' hm => by
             unfold setMut at hm
             rcases List.mem_cons.mp hm with h1 | h2
             · injection h1 with hk' h2; injection h2 with hmv' hbc'; subst hk' hmv' hbc'
               refine ⟨base, n, la, hloc_tgt, by rw [setMutPutClean_len]; exact hmlmv,
                 setMutPutClean_valid cleanPost hvmv, by rw [setMutPutClean_semv]; exact hsem_eq, hlen_la,
                 fun k hk => ?_⟩
               have hbk := hbytes_a k hk
               rw [hro_eq, haa, Int.toNat_zero, Nat.add_zero] at hbk
               exact hbk
             · exact c2.holds.muts k' mv' bc' (List.mem_filter.mp h2).1,
           c2.holds.mutBytes⟩
        have hWfinal : WF ctx { s1 with muts := setMut s1.muts tgt mvPost' cleanPost } :=
          ⟨c2.wf.base, c2.wf.reg, c2.wf.zf, c2.wf.cf, c2.wf.frame, c2.wf.frameW, c2.wf.frameB,
           c2.wf.frameRuns, c2.wf.facts, c2.wf.bytes, c2.wf.spec, c2.wf.wrote,
           ⟨c2.wf.words.table, c2.wf.words.atoms, c2.wf.words.vec, c2.wf.words.rotrs, c2.wf.words.wrote, c2.wf.words.spill⟩,
           c2.wf.known, c2.wf.range,
           fun k' mv' bc' hm => by
             unfold setMut at hm
             rcases List.mem_cons.mp hm with h1 | h2
             · injection h1 with hk' h2; injection h2 with hmv' hbc'; subst hk' hmv' hbc'
               exact setMutPutClean_bounded cleanPost hbmv
             · exact c2.wf.muts k' mv' bc' (List.mem_filter.mp h2).1,
           c2.wf.mutBytes, c2.wf.noMutWrote, c2.wf.noMutWroteW, c2.wf.noMutRange⟩
        exact ⟨hrip, ρ2, Agree.trans c1.mono c1.agree c2.agree, Nat.le_trans c1.mono c2.mono, hHfinal, hWfinal⟩

/-- **Initializing a local stack mutable byte arena via a write-only `&out [u8; N]` callee (`symCallFrameInit`).** -/
theorem symCallFrameInit_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract}
    {run : String} {ro n : Nat} {e : Ensure} {cw sp : Int}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (hfo : frameOutCalleeOf c = some (run, ro, n, e))
    (hfa : frameAt s ro = some cw)
    (hsp : s.sp = some sp)
    (hcw1 : -(ctx.contract.stack : Int) ≤ cw) (hspcw : sp ≤ cw) (hcw2 : cw + (n : Int) ≤ 0)
    (hfrd : frameReadDisjoint c s cw n = true)
    (h : symCallFrameInit ctx s c cw n e items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (q : Program) (hq : q.fits) (i : Instr) (F : Fits ctx st i c) (hret : p.base + i.next < M64)
    (hex : CallExtra ctx s0 st c (afterCall p q i st)) :
    CallMutPost ctx s0 c (afterCall p q i st) s s' ∧
    c.slot ≤ st.reg RSP ∧ allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true ∧
    c.pre q (afterCall p q i st) ∧
    (∀ a, (c.perm ctx.pieces (afterCall p q i st)).read a = true → (ctx.contract.perm ctx.pieces s0).read a = true) ∧
    (∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true) ∧
    ∀ s2, c.post ctx.defs (afterCall p q i st) s2 → s2.data = st.data →
      s2.rip = p.base + i.next ∧ ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 := by
  obtain ⟨hio, hEw, hfx, hva, hmb, hl, htb, hob, hres, ho, hens, hnpos, herun, helo, hehi⟩ := frameOutCalleeOf_spec hfo
  have hro_arg : ro ∈ c.argRegs := outsIn_mem c.args c.argRegs run ro n (show (run, ro, n) ∈ c.outs by rw [ho]; exact List.mem_cons_self ..)
  simp only [symCallFrameInit, hsp] at h
  cases henv : calleeEnv ctx c s c.args c.argRegs with
  | none => simp only [henv] at h; exact (refuse_ok h).elim
  | some env =>
    simp only [henv] at h
    obtain ⟨_, _, hbounds, h⟩ := V.bind_ok h
    obtain ⟨t, _, hret', h⟩ := V.bind_ok h
    obtain ⟨⟨mvPost, s1⟩, _, hepm, h⟩ := V.bind_ok h
    have hp := V.pure_ok h; injection hp with hs' _; subst hs'
    have hbd := each_bounds_sound F p q H c.bounds hbounds
    have esp := ev_isConst (ρ := ρ) hsp
    simp only [ev_sub, ev_var] at esp
    have h1 := H.reg RSP ctx.rsp_lt
    have h2 := H.entry RSP ctx.rsp_lt
    have hrsp : (st.reg RSP : Int) = s0.reg RSP + sp := by omega
    have hg : sp ≤ 0 ∧ -(ctx.contract.stackAt s0 : Int) ≤ sp - c.slot - (c.stackAt (afterCall p q i st) : Int) := by
      have := hex.stack; omega
    have hstack := E.stackAt
    have hle := Contract.stack_le_stackAt ctx.contract s0
    have habove := E.above
    have hsmallsp := H.small RSP
    have hslot := F.slot
    have h8 : c.slot ≤ st.reg RSP := by omega
    have s1rsp := afterCall_rsp (p := p) (q := q) (st := st) F.link
    have s1reg : ∀ r, CallKeeps r → (afterCall p q i st).reg r = st.reg r := fun _ rk => afterCall_reg F.link rk
    have s1mem : ∀ x, x < st.reg RSP - c.slot ∨ st.reg RSP ≤ x → (afterCall p q i st).mem x = st.mem x :=
      fun _ h => afterCall_mem F.link h8 h
    have hro_eq : (afterCall p q i st).reg ro = ((s0.reg RSP : Int) + cw).toNat := by
      have h1 := s1reg ro (F.arg hro_arg).2
      have h2 := H.reg ro (F.arg hro_arg).1
      have ecw := ev_isConst (ρ := ρ) hfa
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
      omega
    have hcout_iff : ∀ a, c.inOut (afterCall p q i st) a = true ↔
        ((s0.reg RSP : Int) + cw).toNat ≤ a ∧ a < ((s0.reg RSP : Int) + cw).toNat + n := fun a => by
      simp [Contract.inOut, ho, hro_eq]
    have hregion : ∀ r l, (r, l) ∈ c.regions →
        (∃ b0 l0, (b0, l0) ∈ ctx.contract.regions ∧
          s0.reg b0 ≤ (afterCall p q i st).reg r ∧
          (afterCall p q i st).reg r + l.val (afterCall p q i st) ≤ s0.reg b0 + l0.val s0) ∨
        (∃ (cnt : Nat) (cw' : Int), l = .const cnt ∧ sp ≤ cw' ∧ cw' + (cnt : Int) ≤ 0 ∧ 0 < cnt ∧
          frameAt s r = some cw' ∧
          ((afterCall p q i st).reg r : Int) = s0.reg RSP + cw') ∨
        (∃ (cnt w' : Nat) (nm' : String) (r0' : Nat), l = .const cnt ∧
          ctx.contract.outs[w']? = some (nm', r0', cnt) ∧ mutRun ctx w' = true ∧
          (afterCall p q i st).reg r = s0.reg r0') := by
      intro r l m
      obtain ⟨ra, la⟩ := regions_args m
      rcases calleeEnv_regions c.args c.argRegs henv r l m with ⟨j, b0, l0, hreg0, hb⟩ | ⟨cnt, cw', sp', hl', hsp', hge, hle0, hpos', hcw'⟩ | ⟨cnt, w', nm', r0', hl', hout', hmr', _, hev'⟩
      · left
        have hm := List.mem_of_getElem? hreg0
        have lt := regions_lt hm
        obtain ⟨hlo, hhi⟩ := hb ρ H.facts
        rw [H.entry b0 lt.1, ← H.reg r (F.arg ra).1, ← s1reg r (F.arg ra).2] at hlo hhi
        rw [RegionLen.ev_row H.entry l0 lt.2] at hhi
        cases l with
        | reg lr =>
          simp only [RegionLen.val] at hhi ⊢
          rw [← H.reg lr (F.arg (la lr rfl)).1] at hhi
          rw [s1reg lr (F.arg (la lr rfl)).2]
          exact ⟨b0, l0, hm, by omega, by omega⟩
        | const cnt =>
          simp only [RegionLen.val, ev_const] at hhi ⊢
          exact ⟨b0, l0, hm, by omega, by omega⟩
      · right; left
        have hsp_eq : sp = sp' := Option.some.inj (hsp.symm.trans hsp')
        subst hsp_eq
        have ecw := ev_isConst (ρ := ρ) hcw'
        rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt, ← H.reg r (F.arg ra).1, ← s1reg r (F.arg ra).2] at ecw
        exact ⟨cnt, cw', hl', hge, hle0, hpos', hcw', by omega⟩
      · right; right
        have hev'' := hev' H.entry
        rw [← H.reg r (F.arg ra).1, ← s1reg r (F.arg ra).2] at hev''
        exact ⟨cnt, w', nm', r0', hl', hout', hmr', by omega⟩
    have hpre : c.pre q (afterCall p q i st) := by
      refine ⟨afterCall_rip p q i st, afterCall_small F.link H.small, by rw [s1rsp]; omega, by rw [s1rsp]; omega, hq, ?_, ?_, ?_,
        (fun x r n m => by rw [hfx] at m; cases m),
        hbd, (fun x off b m r n mf => by rw [hfx] at mf; cases mf),
        (fun j x r count l m => by rw [tableAt_none hl] at m; cases m), hex.atLeast,
        afterCall_aligned F p q, hex.preLines, (fun x r l ch el m => by rw [hva] at m; cases m), hex.aligns, hex.disjoint, hex.regBounds⟩
      · intro r l m
        rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw', hl', hge, hle0, hpos', _, hr_eq⟩ | ⟨cnt, w', nm', r0', hl', hout', _, hr_eq⟩
        · obtain ⟨fit, apart⟩ := E.regionAt hm; rw [s1rsp]; exact ⟨by omega, by omega⟩
        · subst hl'; simp only [RegionLen.val]; rw [s1rsp]; exact ⟨by omega, by omega⟩
        · subst hl'; obtain ⟨fit, apart⟩ := E.outAt (List.mem_of_getElem? hout'); simp only [RegionLen.val, hr_eq, s1rsp]; exact ⟨fit, by omega⟩
      · intro x r n' m
        rw [ho, List.mem_singleton] at m
        injection m with _ m; injection m with hr hn; subst hr hn
        rw [hro_eq]
        refine ⟨by have := E.small RSP; unfold M64 at this ⊢; omega, by rw [s1rsp]; omega, ?_⟩
        intro rr l mr
        rcases hregion rr l mr with ⟨base, len, hreg, low, high⟩ | ⟨cnt, off, len, low, high, _, hfa_rr, addr⟩ | ⟨cnt, w', nm', r0', hl', hout', _, addr⟩
        · have apart := (E.regionAt hreg).2; omega
        · subst len; simp only [RegionLen.val]
          have hd := frameReadDisjoint_sound hfrd mr hfa_rr
          omega
        · subst hl'; simp only [RegionLen.val, addr]
          have apart := (E.outAt (List.mem_of_getElem? hout')).2; omega
      · rw [ho]; exact List.Pairwise.cons (fun _ hm => by cases hm) List.Pairwise.nil
    have hread : ∀ a, (c.perm ctx.pieces (afterCall p q i st)).read a = true → (ctx.contract.perm ctx.pieces s0).read a = true := by
      intro a ha
      rw [perm_read_split, Bool.or_eq_true] at ha
      refine ha.elim (fun ha => ?_) (fun ha => read_pieces H p q i ha)
      have hnv : c.inValArray (afterCall p q i st) a = false := by simp [Contract.inValArray, hva]
      have hnf : c.inFixed (afterCall p q i st) a = false := by simp [Contract.inFixed, hfx, hio]
      simp only [Contract.perm, inLane_false hl, hnv, hnf, inPieces_nil, Bool.or_false, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
      left; left; left
      rcases ha with (ha | ha) | ha
      · left; left; left; omega
      · left; left; left; omega
      · obtain ⟨⟨r, l⟩, m, hin⟩ := List.any_eq_true.mp ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
        rcases hregion r l m with ⟨b0, l0, hm, hlo, hhi⟩ | ⟨cnt, cw', hl', hge, hle0, hpos', _, hr_eq⟩ | ⟨cnt, w', nm', r0', hl', hout', hmr', hr_eq⟩
        · left; right; exact List.any_eq_true.mpr ⟨(b0, l0), hm, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        · subst hl'; simp only [RegionLen.val] at hin; left; left; left; omega
        · subst hl'; simp only [RegionLen.val, hr_eq] at hin; right
          have hio_c : (nm', r0', cnt) ∈ ctx.contract.inouts := by
            unfold mutRun at hmr'; simp only [hout', Bool.and_eq_true] at hmr'
            exact List.contains_iff_mem.mp hmr'.1.1.1.1
          exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr ⟨(nm', r0', cnt), hio_c, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hin⟩))
    have hwrite : ∀ a, (c.perm ctx.pieces (afterCall p q i st)).write a = true → (ctx.contract.perm ctx.pieces s0).write a = true := by
      intro a ha
      simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, s1rsp] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl (by omega)
      · exact Or.inl (by have := (hcout_iff a).mp ha; omega)
    have hwr : allowed (ctx.contract.perm ctx.pieces s0).write (st.reg RSP - c.slot) c.slot = true := by
      apply allowed_of; intro x hx1 hx2
      simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; omega
    have hs1m : s1.muts = dropFrameMutsOverlap (pruneFrameMutsBelow s.muts sp) cw n :=
      (evalPlaceMut_muts true MUT_FUEL hepm).trans (assumeCallRet_muts hret')
    have hmp : CallMutPost ctx s0 c (afterCall p q i st) s
        { s1 with muts := setMut s1.muts (.frame cw n) (setMutPutClean (callCleanFrameOut ctx s c).isSome mvPost) (callCleanFrameOut ctx s c).isSome } := by
      right
      refine ⟨.frame cw n, ((s0.reg RSP : Int) + cw).toNat, n, mvPost, (callCleanFrameOut ctx s c).isSome,
        ⟨rfl, hnpos, hcw1, hcw2, rfl⟩, ?_, ?_⟩
      · intro k' mv' bc'' hm
        simp only [setMut, hs1m, List.mem_cons] at hm
        rcases hm with h1 | h2
        · injection h1 with hk' h2; injection h2 with hmv' hbc''; exact Or.inl ⟨hk', hmv', hbc''⟩
        · have hf1 := (List.mem_filter.mp h2).1
          have hne : k' ≠ .frame cw n := by simpa [bne_iff_ne] using (List.mem_filter.mp h2).2
          obtain ⟨hf2, hap⟩ := dropFrameMutsOverlap_mem hf1
          obtain ⟨hm_s, hsurv⟩ := pruneFrameMutsBelow_mem hf2
          refine Or.inr ⟨hm_s, hne, fun base' n' hloc' j hj => ?_⟩
          cases k' with
          | out w' =>
            obtain ⟨_, nm', r', hw', rfl⟩ := hloc'
            have hout' := (E.outAt (List.mem_of_getElem? hw')).2
            refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
            cases hc : c.inOut (afterCall p q i st) (s0.reg r' + j) with
            | false => rfl
            | true => have := (hcout_iff _).mp hc; omega
          | frame cw' fn' =>
            obtain ⟨rfl, _, hcw1', hcw2', rfl⟩ := hloc'
            simp only [MutKey.survivesSp, decide_eq_true_eq] at hsurv
            simp only [MutKey.overlapsFrame, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hap
            refine ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega, ?_⟩
            cases hc : c.inOut (afterCall p q i st) (((s0.reg RSP : Int) + cw').toNat + j) with
            | false => rfl
            | true => have := (hcout_iff _).mp hc; omega
      · intro hbc
        refine ⟨fun j hj => ⟨by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega,
          (hcout_iff (((s0.reg RSP : Int) + cw).toNat + j)).mpr ⟨by omega, by omega⟩⟩, Or.inl hbc⟩
    refine ⟨hmp, h8, hwr, hpre, hread, hwrite, ?_⟩
    intro s2 post hdata2
    obtain ⟨prip, prsp, psaved, pmem, pret, psmall, written, pvec, pretb, _⟩ := post
    have hrip : s2.rip = p.base + i.next := by rw [prip]; exact afterCall_back F.link hret h8
    have hkeep : ∀ r, r < ctx.nreg → c.scratch.contains r = false → s2.reg r = st.reg r := by
      intro r hr hc
      by_cases h4 : r = RSP
      · rw [h4, prsp, s1rsp]; omega
      · have hmemr : r ∈ c.keeps := kept_of_not_scratch (F.regs ▸ hr) h4 hc
        rw [psaved r hmemr, s1reg r (callKeeps h4 (keeps_spec hmemr).2.2)]
    let prior := beforeWrites c (afterCall p q i st) st s2
    have hmem2 : ∀ a, a + c.slot + c.stackAt (afterCall p q i st) < st.reg RSP ∨ st.reg RSP ≤ a → prior.mem a = st.mem a := by
      intro a ha
      simp only [prior, beforeWrites]
      split
      · rfl
      next hn =>
        rw [pmem a (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, s1rsp]; omega) (by simpa using hn)]
        exact s1mem a (by omega)
    have hvec2 : ∀ r ∈ c.keepsVec, s2.vec r = st.vec r := fun r hr =>
      (pvec r hr).trans (congrFun (afterCall_vec p q i st) r)
    have Hafter_p := afterCall_holds (s2 := prior) c (c.slot + c.stackAt (afterCall p q i st)) F.regs H wf hrsp
      (by omega) hg.1 hstack hkeep psmall (fun a ha => hmem2 a (by omega)) (fun x r n m => (E.outAt m).2) hdata2 hvec2
    have Hafter := afterCallFrameMut_holds E Hafter_p hcw1 hcw2 (fun a ha => (hcout_iff a).mp ha)
    have wafter := afterCallFrameMut_wf wf c F.regs sp cw n
    obtain ⟨ρ1, c1⟩ := assumeCallRet_sound E hret' H wf hsp F s1reg s1mem hrsp hg.1 (by omega) h8 Hafter wafter
      (afterRho_agree c.regs s.nvars ρ prior) (by simp only [Sym.afterCall, Sym.killFrameOverlap]; omega)
      (afterRho_new c.regs s.nvars ρ prior (retReg_spec c).1) pret pretb
    have args := callArgs E H hsp F s1reg s1mem hrsp hg.1 (by omega) h8 env henv
    have eb := calleeEnv_bounded wf (fun r m => (F.arg m).1) c.args c.argRegs (fun _ m => m) henv
    have hv := calleeEnv_valid H c.args c.argRegs henv
    have eb1 := eb.mono c1.mono
    have hv1 := hv.agree eb c1.agree
    have hpv : c.preVals ctx.defs (afterCall p q i st) := fun _ _ _ _ _ m => by rw [hva] at m; cases m
    have hwe := (written hpv).1 e (by rw [hens]; exact List.mem_cons_self ..)
    obtain ⟨ra, na, aa, ba, la, hma, hloa, hhia, hvala, _, hlena, _, hbytes_a⟩ := hwe
    rw [ho, List.mem_singleton] at hma
    injection hma with _ hma'; injection hma' with hra hna; subst ra na
    rw [helo] at hloa; rw [hehi] at hhia
    have haa : aa = 0 := by have := Value.unique hloa ⟨1, rfl⟩; injection this
    have hba : ba = (n : Int) := by have := Value.unique hhia ⟨1, rfl⟩; injection this
    have hlen_la : la.length = n := by omega
    have hltla : ∀ b ∈ la, b < 256 := fun b hb => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [← hbytes_a k hk]
      exact (s2.mem _).isLt
    have hvala' : Value ctx.defs (semEnv ctx s0 ρ1 env) e.value (.bytes la) := by
      rw [← semEnv_agree eb c1.agree, args]
      simpa [Contract.envAfter, hres] using hvala
    obtain ⟨ρ2, c2, hbmv, hvmv, hmlmv, hvpost⟩ :=
      evalPlaceMut_sound E true MUT_FUEL hepm c1.holds c1.wf eb1 hv1 (fun _ => ⟨la, hlen_la, hltla, hvala'⟩)
    have hvala2 : Value ctx.defs (semEnv ctx s0 ρ2 env) e.value (.bytes la) := by
      rw [← semEnv_agree eb1 c2.agree]; exact hvala'
    have hsem_eq : semv ctx s0 ρ2 mvPost = .bytes la := Value.unique hvpost hvala2
    let cleanPost := (callCleanFrameOut ctx s c).isSome
    let mvPost' := setMutPutClean cleanPost mvPost
    have hHfinal : Holds ctx s0 ρ2 { s1 with muts := setMut s1.muts (.frame cw n) mvPost' cleanPost } s2 :=
      ⟨c2.holds.entry, c2.holds.data, c2.holds.reg, c2.holds.small, c2.holds.zf, c2.holds.cf,
       c2.holds.frame, c2.holds.frameW, c2.holds.frameB, c2.holds.frameRuns, c2.holds.facts,
       c2.holds.bytes, c2.holds.spec, c2.holds.mem, c2.holds.wrote, c2.holds.words,
       c2.holds.known, c2.holds.range, c2.holds.vecIntact,
       fun k' mv' bc' hm => by
         unfold setMut at hm
         rcases List.mem_cons.mp hm with h1 | h2
         · injection h1 with hk' h2; injection h2 with hmv' hbc'; subst hk' hmv' hbc'
           refine ⟨((s0.reg RSP : Int) + cw).toNat, n, la, ⟨rfl, hnpos, hcw1, hcw2, rfl⟩,
             by rw [setMutPutClean_len]; exact hmlmv,
             setMutPutClean_valid cleanPost hvmv, by rw [setMutPutClean_semv]; exact hsem_eq, hlen_la,
             fun k hk => ?_⟩
           have hbk := hbytes_a k hk
           rw [hro_eq, haa, Int.toNat_zero, Nat.add_zero] at hbk
           exact hbk
         · exact c2.holds.muts k' mv' bc' (List.mem_filter.mp h2).1,
       c2.holds.mutBytes⟩
    have hWfinal : WF ctx { s1 with muts := setMut s1.muts (.frame cw n) mvPost' cleanPost } :=
      ⟨c2.wf.base, c2.wf.reg, c2.wf.zf, c2.wf.cf, c2.wf.frame, c2.wf.frameW, c2.wf.frameB,
       c2.wf.frameRuns, c2.wf.facts, c2.wf.bytes, c2.wf.spec, c2.wf.wrote,
       ⟨c2.wf.words.table, c2.wf.words.atoms, c2.wf.words.vec, c2.wf.words.rotrs, c2.wf.words.wrote, c2.wf.words.spill⟩,
       c2.wf.known, c2.wf.range,
       fun k' mv' bc' hm => by
         unfold setMut at hm
         rcases List.mem_cons.mp hm with h1 | h2
         · injection h1 with hk' h2; injection h2 with hmv' hbc'; subst hk' hmv' hbc'
           exact setMutPutClean_bounded cleanPost hbmv
         · exact c2.wf.muts k' mv' bc' (List.mem_filter.mp h2).1,
       c2.wf.mutBytes, c2.wf.noMutWrote, c2.wf.noMutWroteW, c2.wf.noMutRange⟩
    exact ⟨hrip, ρ2, Agree.trans c1.mono c1.agree c2.agree, Nat.le_trans c1.mono c2.mono, hHfinal, hWfinal⟩

end Ode
