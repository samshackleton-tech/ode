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
def MeetsBelow (world : List Program) (c : Contract) (defs : List Def) (p : Program)
    (bound : Option (Nat × Nat)) : Prop :=
  ∀ s, (∀ r m, bound = some (r, m) → s.reg r < m) →
    c.clear world s → c.pre p s → RunsPlain world (c.perm s) p (c.post defs s) s

theorem Meets.below {world : List Program} {c : Contract} {defs : List Def} {p : Program}
    (M : Meets world c defs p) (bound : Option (Nat × Nat)) : MeetsBelow world c defs p bound :=
  fun s _ hc hp => M s hc hp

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
    ∃ q, findProgram world name = some q ∧ q.fits ∧ Meets world c ctx.defs q

/-- Every function this one calls is among the functions there are, lies in memory, and meets the contract
its call is taken by (for a direct recursive self-call, on all strictly smaller values of `decreases`). -/
def CalleesMeetAt (world : List Program) (ctx : Ctx) (s0 : State) : Prop :=
  ∀ name c, ctx.callees.lookup name = some c →
    ∃ q, findProgram world name = some q ∧ q.fits ∧ MeetsBelow world c ctx.defs q (ctx.recBound name c s0)

/-- Callee entry preconditions checked uniformly by `callPreOk`: stack fit, `atLeast`, `preLines`, `aligns`,
and `disjoint`. -/
structure CallExtra (ctx : Ctx) (s0 st : State) (c : Contract) (d : Nat) (st1 : State) : Prop where
  stack : (st.reg RSP : Int) ≤ s0.reg RSP ∧ -(ctx.contract.stackAt s0 : Int) ≤ (st.reg RSP : Int) - s0.reg RSP - d - (c.stackAt st1 : Int)
  atLeast : ∀ x k, (x, k) ∈ c.atLeast → ∀ r, c.regOf x = some r → k ≤ st1.reg r
  preLines : ∀ k ts, (k, ts) ∈ c.preLines → 0 ≤ preLineVal c st1 k ts
  aligns : ∀ x al, (x, al) ∈ c.aligns → 0 < al → ∀ r, c.regOf x = some r → st1.reg r % al = 0
  disjoint : ∀ x y L, (x, y, L) ∈ c.disjoint → 0 < L →
    ∀ bx lx by_ ly, c.bufSpan st1 x = some (bx, lx) → c.bufSpan st1 y = some (by_, ly) →
      ∀ i < lx, ∀ j < ly, (bx + i) / L ≠ (by_ + j) / L
  regBounds : ∀ x off sz b, (x, off, sz, b) ∈ c.regBounds → ∀ r n, (x, r, n) ∈ c.filled → off + sz ≤ n → load st1.mem (st1.reg r + off) sz < b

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

/-- What `callerMutAt` finds: where the array lies, that the register points there, and what stands there as one value. -/
theorem callerMutAt_spec {ctx : Ctx} {s : Sym} {r n : Nat} {a : Area} {o : Int} {v : SVal} {q : Bool} (h : callerMutAt ctx s r n = some (a, o, v, q)) :
    valueAt ctx s a (Lin.const o) n false s.mem = some (v, q) ∧
    (∀ {ρ : Nat → Int} {s0 : State}, (∀ r', r' < ctx.nreg → ρ r' = s0.reg r') → ev ρ (s.reg r) = a.base ctx s0 + o) ∧
    match (generalizing := false) a with
    | .out w => o = 0 ∧ (Area.out w).readable ctx = true ∧ ∃ nm r0, ctx.contract.outs[w]? = some (nm, r0, n)
    | .frame => 0 < n ∧ frameAt s r = some o ∧ ∃ sp, s.sp = some sp ∧ sp ≤ o ∧ o + (n : Int) ≤ 0 := by
  unfold callerMutAt at h
  split at h
  · next w off hf =>
    split at h
    · next hc =>
      obtain ⟨hc, hn⟩ := Bool.and_eq_true .. ▸ hc
      obtain ⟨hm, ho⟩ := Bool.and_eq_true .. ▸ hc
      obtain ⟨⟨v', q'⟩, hv, e⟩ := Option.map_eq_some_iff.mp h
      injection e with e1 e; injection e with e2 e; injection e with e3 e4; subst e1 e2 e3 e4
      obtain ⟨w1, o1, nm1, b1, n1, hwh, _, hout1, hsub⟩ := findOut_spec hf
      injection hwh with hw1 ho1; subst hw1 ho1
      have hout : ctx.contract.outs[w]? = some (nm1, b1, n1) := by simpa using hout1
      have en : n1 = n := by simpa [hout] using hn
      subst en
      refine ⟨hv, fun {ρ s0} he => ?_, rfl, hm, nm1, b1, hout⟩
      have e0 := ev_isConst (ρ := ρ) (beq_iff_eq.mp ho)
      rw [hsub, ev_sub, ev_var, he b1 (outs_lt (List.mem_of_getElem? hout))] at e0
      simp only [Area.base, hout]; omega
    · cases h
  · split at h
    · next cw sp hfa hsp =>
      split at h
      · next hc =>
        obtain ⟨hc, h3⟩ := Bool.and_eq_true .. ▸ hc
        obtain ⟨h1, h2⟩ := Bool.and_eq_true .. ▸ hc
        obtain ⟨⟨v', q'⟩, hv, e⟩ := Option.map_eq_some_iff.mp h
        injection e with e1 e; injection e with e2 e; injection e with e3 e4; subst e1 e2 e3 e4
        refine ⟨hv, fun {ρ s0} he => ?_, of_decide_eq_true h3, hfa, sp, hsp, of_decide_eq_true h1, of_decide_eq_true h2⟩
        have ecw := ev_isConst (ρ := ρ) hfa
        rw [ev_sub, ev_var, he RSP ctx.rsp_lt] at ecw; simp only [Area.base]; omega
      · cases h
    · cases h

/-- What the state in which a called function starts has in common with the one at the call: its arguments, the runs that this function was given to
read, and every byte of an area that does not lie in the frame below the stack pointer. -/
structure Entered (ctx : Ctx) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) (c : Contract) (s1 : State) : Prop where
  lt : ∀ r ∈ c.argRegs, r < ctx.nreg
  reg : ∀ r ∈ c.argRegs, (s1.reg r : Int) = ev ρ (s.reg r)
  run : ∀ b0 l0, (b0, l0) ∈ ctx.contract.regions → ∀ k, k < l0.val s0 → s1.mem (s0.reg b0 + k) = s0.mem (s0.reg b0 + k)
  mem : ∀ (a : Area) (x : Int), a.inside ctx s0 x → (a = .frame → ∀ sp, s.sp = some sp → sp ≤ x) → s1.mem (a.addr ctx s0 x) = st.mem (a.addr ctx s0 x)
  low : ∀ sp, s.sp = some sp → -(ctx.contract.stackAt s0 : Int) ≤ sp

theorem Entered.carry {ctx : Ctx} {s0 : State} {ρ ρ' : Nat → Int} {s s' : Sym} {st s1 : State} {c : Contract}
    (N : Entered ctx s0 ρ s st c s1) (wf : WF ctx s) (ag : Agree s.nvars ρ ρ') (hreg : s'.reg = s.reg) :
    Entered ctx s0 ρ' s' st c s1 :=
  ⟨N.lt, fun r hr => by rw [hreg, ← ev_agree (wf.reg r (N.lt r hr)) ag]; exact N.reg r hr,
   N.run, fun a x hx hfr => N.mem a x hx fun hf sp hsp => hfr hf sp (by unfold Sym.sp at hsp ⊢; rw [hreg]; exact hsp),
   fun sp hsp => N.low sp (by unfold Sym.sp at hsp ⊢; rw [← hreg]; exact hsp)⟩

theorem RegionLen.constIn_ev {s : Sym} {l : RegionLen} {n : Nat} (h : l.constIn s = some n) (ρ : Nat → Int) :
    ev ρ (l.rowIn s) = n := by
  cases l with
  | const k => simp only [RegionLen.constIn, Option.some.injEq] at h; subst h; exact ev_const ..
  | reg lr =>
    simp only [RegionLen.constIn] at h
    cases hc : Lin.isConst (s.reg lr) with
    | none => simp [hc] at h
    | some k =>
      cases k with
      | ofNat m => simp only [hc, Option.some.injEq] at h; subst h; exact ev_isConst hc
      | negSucc _ => simp [hc] at h

/-- Where a read-only callee argument lies (in a caller run, in the frame, or in a safe caller mutable run). -/
def RegionPlaced (ctx : Ctx) (s0 : State) (s : Sym) (s1 : State) (c : Contract) (r : Nat) (l : RegionLen) : Prop :=
  (∃ b0 l0, (b0, l0) ∈ ctx.contract.regions ∧ s0.reg b0 ≤ s1.reg r ∧ s1.reg r + l.val s1 ≤ s0.reg b0 + l0.val s0) ∨
  (∃ (n : Nat) (cw sp : Int), l.constIn s = some n ∧ l.val s1 = n ∧ s.sp = some sp ∧ sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ 0 < n ∧ frameAt s r = some cw ∧ (s1.reg r : Int) = s0.reg RSP + cw) ∨
  (∃ (n w : Nat) (nm : String) (r0 : Nat), l.constIn s = some n ∧ l.val s1 = n ∧ ctx.contract.outs[w]? = some (nm, r0, n) ∧ (Area.out w).readable ctx = true ∧ outMutReadSafe ctx c s w = true ∧ s1.reg r = s0.reg r0)

theorem RegionPlaced.of_reg {ctx : Ctx} {s0 : State} {s s' : Sym} {s1 : State} {c : Contract} {r : Nat} {l : RegionLen}
    (hreg : s'.reg = s.reg) (h : RegionPlaced ctx s0 s' s1 c r l) : RegionPlaced ctx s0 s s1 c r l := by
  have hsp : s'.sp = s.sp := by unfold Sym.sp; rw [hreg]
  have hfa : ∀ k, frameAt s' k = frameAt s k := fun k => by unfold frameAt; rw [hreg]
  have hci : l.constIn s' = l.constIn s := by cases l <;> simp [RegionLen.constIn, hreg]
  have hsafe : ∀ w, outMutReadSafe ctx c s' w = outMutReadSafe ctx c s w := fun w => by
    unfold outMutReadSafe; simp only [hreg, hfa]
  rcases h with h | ⟨n, cw, sp, h1, h1v, h2, h3, h4, h5, h6, h7⟩ | ⟨n, w, nm, r0, h1, h1v, h2, h3, h4, h5⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨n, cw, sp, hci ▸ h1, h1v, hsp ▸ h2, h3, h4, h5, hfa r ▸ h6, h7⟩)
  · exact Or.inr (Or.inr ⟨n, w, nm, r0, hci ▸ h1, h1v, h2, h3, hsafe w ▸ h4, h5⟩)

private theorem varHi_sound {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ)
    {v : Nat} {u : Int} (h : varHi facts v = some u) : ρ v ≤ u := by
  have go : ∀ (fs : List Row) (acc : Option Int),
      (∀ f ∈ fs, f.holds ρ) → (∀ b, acc = some b → ρ v ≤ b) →
      ∀ u, fs.foldl (fun best f =>
        if Lin.negCoeff (Lin.var v).coeff f.coeff then
          some (match best with | some b => min b f.constant | none => f.constant)
        else best) acc = some u → ρ v ≤ u := by
    intro fs; induction fs with
    | nil => intro acc _ ha u hu; exact ha u hu
    | cons f rest ih =>
      intro acc hfs ha u hu
      apply ih _ (fun g mg => hfs g (List.mem_cons_of_mem _ mg)) _ u hu
      intro b hb; dsimp only at hb; split at hb
      · next hneg =>
        injection hb with hb; subst hb
        have hfh : f.holds ρ := hfs f (List.mem_cons_self ..)
        have hdot := dot_negCoeff (Lin.var v).coeff f.coeff ρ hneg
        have hv : dot (Lin.var v).coeff ρ = ρ v := by
          have h1 := ev_var ρ v; unfold ev at h1
          have h2 : (Lin.var v).constant = 0 := rfl
          omega
        have hle : ρ v ≤ f.constant := by unfold Row.holds at hfh; omega
        cases hacc : acc with
        | none => simpa [hacc] using hle
        | some b0 =>
          have hb0 := ha b0 hacc
          simpa [hacc] using Int.le_min.mpr ⟨hb0, hle⟩
      · exact ha b hb
  exact go facts none hf (fun _ h => by cases h) u h

private theorem coeffUpper_sound {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) :
    ∀ (cs : List Int) (i : Nat) {ub : Int}, coeffUpper facts cs i = some ub →
      dot cs (fun k => ρ (i + k)) ≤ ub
  | [], _, _, h => by simp [coeffUpper] at h; subst h; simp [dot]
  | c :: cs, i, ub, h => by
    unfold coeffUpper at h
    have hshift : dot cs (fun k => ρ (i + (k + 1))) = dot cs (fun k => ρ (i + 1 + k)) := by
      congr 1; funext k; congr 1; omega
    split at h
    · next hc0 =>
      have hc : c = 0 := by simpa using hc0
      have ih := coeffUpper_sound hf cs (i + 1) h
      simp only [dot, hc, Int.zero_mul, Int.zero_add]
      rw [hshift]; exact ih
    · split at h
      · next hcpos =>
        obtain ⟨u, hu, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rest, hrest, h3⟩ := Option.map_eq_some_iff.mp h2
        subst h3
        have hle := varHi_sound hf hu
        have ih := coeffUpper_sound hf cs (i + 1) hrest
        have hmul : c * ρ i ≤ c * u := Int.mul_le_mul_of_nonneg_left hle (by omega)
        simp only [dot, Nat.add_zero]
        rw [hshift]; omega
      · split at h
        · next hpl =>
          have hge : 0 ≤ ρ i := by
            have := plain_sound hpl ρ hf; simp only [ev_var] at this; exact this
          have ih := coeffUpper_sound hf cs (i + 1) h
          have hmul : c * ρ i ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hge
          simp only [dot, Nat.add_zero]
          rw [hshift]; omega
        · cases h

private theorem plainBelow_sound {facts : List Row} {r : Row} {hi : Int}
    (h : plainBelow facts r hi = true) (ρ : Nat → Int) (hf : ∀ f ∈ facts, f.holds ρ) :
    ev ρ r ≤ hi := by
  unfold plainBelow at h
  rcases Bool.or_eq_true .. |>.mp h with hpl | hcu
  · have := plain_sound hpl ρ hf; simp only [ev_sub, ev_const] at this; omega
  · cases hcu' : coeffUpper facts r.coeff 0 with
    | none => simp [hcu'] at hcu
    | some ub =>
      simp [hcu'] at hcu
      have hdot := coeffUpper_sound hf r.coeff 0 hcu'
      have hev : dot r.coeff (fun k => ρ (0 + k)) = dot r.coeff ρ := by congr 1; funext k; simp
      rw [hev] at hdot; unfold ev; omega

private theorem frameChunks_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {cw : Int} {eb : Nat} (heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8) :
    ∀ (k off : Nat) {vs : List SVal}, frameChunks s cw eb k off = some vs →
      ∃ rs : List Row, vs = rs.map .lin ∧ rs.length = k ∧
        (∀ r ∈ rs, bounded s.nvars r ∧ 0 ≤ ev ρ r ∧ (ev ρ r).toNat < 256 ^ eb) ∧
        ∀ i : Nat, (hi : i < k) → ∀ j : Nat, j < eb →
          (st.mem (Area.frame.addr ctx s0 (cw + (off + eb * i + j : Nat)))).val = (ev ρ (rs.getD i (Lin.const 0))).toNat / 256 ^ j % 256
  | 0, _, _, h => by simp only [frameChunks] at h; injection h with h; subst h; exact ⟨[], rfl, rfl, nofun, fun _ hi => by omega⟩
  | k + 1, off, vs, h => by
    unfold frameChunks at h
    cases hw : wholeAt s.facts .frame (Lin.const (cw + (off : Int))) (Lin.const (cw + (off : Int) + (eb : Int))) s.mem with
    | none => simp only [hw] at h; cases h
    | some p =>
      simp only [hw] at h
      split at h
      · next hlo_len =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hlo_len
        obtain ⟨hlo, hlen⟩ := hlo_len
        obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · next hbd_r =>
          obtain ⟨vs', hrest, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rs', rfl, hrlen, hrmem, hbytes⟩ := frameChunks_sound H wf heb k (off + eb) hrest
          have hm : Says.num r ∈ p.says := Piece.num?_mem hr
          have hpos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> decide
          have hnew0 : newest ρ .frame (cw + (off : Int)) s.mem = some p :=
            wholeAt_sound hw H.facts (cw + (off : Int)) (by simp [ev_const]) (by simp [ev_const]; omega)
          have hp_mem : p ∈ s.mem := (newest_mem hnew0).1
          have hpg := H.pieces.good p hp_mem (.num r) hm
          have hpw := (wf.pieces p hp_mem).says (.num r) hm
          have hlt : (ev ρ r).toNat < 256 ^ eb := by
            have hpg1 : 0 ≤ ev ρ r := hpg.1
            have hpg2 : ev ρ r < M64 := hpg.2
            rcases Bool.or_eq_true .. |>.mp hbd_r with h8 | hpl
            · have he : eb = 8 := by simpa using h8
              subst he; unfold M64 at hpg2; omega
            · have hp := plainBelow_sound hpl ρ H.facts
              rcases heb with rfl | rfl | rfl | rfl <;> omega
          refine ⟨r :: rs', rfl, by simp [hrlen], fun x mx => ?_, fun i hi j hj => ?_⟩
          · rcases List.mem_cons.mp mx with rfl | mx
            · exact ⟨hpw, hpg.1, hlt⟩
            · exact hrmem x mx
          · cases i with
            | zero =>
              have hnew : newest ρ .frame (cw + (off + eb * 0 + j : Nat)) s.mem = some p :=
                wholeAt_sound hw H.facts _ (by simp [ev_const]; omega) (by simp [ev_const]; omega)
              have hso := (H.pieces.so .frame _ p hnew).says (.num r) hm
              simp only [Says.so, ev_isConst hlo, (newest_mem hnew).2.1] at hso
              have heq : (cw + (off + eb * 0 + j : Nat) - (cw + (off : Int))).toNat = j := by omega
              rw [heq] at hso; simpa [List.getD] using hso
            | succ i' =>
              have := hbytes i' (by omega) j hj
              simpa [List.getD, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
        · cases h
      · cases h

private theorem frameUniform_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract}
    (N : Entered ctx s0 ρ s st c s1) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Nat} (hr : r ∈ c.argRegs)
    {n : Nat} {cw sp : Int} (hsp : s.sp = some sp) (h1 : sp ≤ cw) (h2 : cw + (n : Int) ≤ 0) (hn : 0 < n) (hfa : frameAt s r = some cw)
    {v : SVal} (hf : frameUniform s cw n = some v) :
    v.bounded s.nvars ∧ v.valid ctx s0 ρ ∧ semv ctx s0 ρ v = .bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val) := by
  obtain ⟨eb, meb, h⟩ := List.exists_of_findSome?_eq_some hf
  have heb : eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8 := by simp at meb; omega
  split at h
  · next hmod =>
    have hdiv : n % eb = 0 := by simpa using hmod
    obtain ⟨vs, hch, hv⟩ := Option.map_eq_some_iff.mp h
    subst hv
    obtain ⟨rs, rfl, hrlen, hrmem, hbytes⟩ := frameChunks_sound H wf heb (n / eb) 0 hch
    have hmul : n / eb * eb = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
    have hm := frameList_sound (ctx := ctx) (s0 := s0) (ρ := ρ) (nv := s.nvars) heb
      (fun x mx => (hrmem x mx).1) (fun x mx => (hrmem x mx).2.1) (fun x mx => (hrmem x mx).2.2)
    rw [hrlen] at hm
    have ecw := ev_isConst (ρ := ρ) hfa
    rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
    have hx := N.reg r hr
    have hsp' : -(ctx.contract.stackAt s0 : Int) ≤ sp := N.low sp hsp
    have hi0 : Area.frame.inside ctx s0 cw := ⟨by omega, by omega⟩
    have hbase : Area.frame.addr ctx s0 cw = s1.reg r := by have := (E.addr hi0).1; simp only [Area.base] at this; omega
    refine ⟨hm.1, hm.2.1, ?_⟩
    rw [hm.2.2, hmul]
    congr 1; refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have hpos : 0 < eb := by rcases heb with rfl | rfl | rfl | rfl <;> decide
    have hdiv_lt : k / eb < n / eb := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)]; exact hk')
    have hmod_lt : k % eb < eb := Nat.mod_lt k hpos
    have hb := hbytes (k / eb) hdiv_lt (k % eb) hmod_lt
    have hk_eq : 0 + eb * (k / eb) + k % eb = k := by rw [Nat.zero_add]; exact Nat.div_add_mod k eb
    rw [hk_eq] at hb
    have hmem : st.mem (Area.frame.addr ctx s0 (cw + (k : Nat))) = s1.mem (s1.reg r + k) := by
      have hm1 := N.mem .frame (cw + (k : Nat)) ⟨by omega, by omega⟩ (fun _ sp' h' => by rw [hsp] at h'; injection h' with h'; omega)
      rw [← hm1, E.addr_add hi0, hbase]
    rw [← hb, hmem]
  · cases h

private theorem frameBytePiece_sound {facts : List Row} {ρ : Nat → Int} (hf : ∀ f ∈ facts, f.holds ρ) {pos : Int} :
    ∀ {mem : List Piece} {o : Int} {w : Nat} {r : Row},
      frameBytePiece facts pos mem = some (some (o, w, r)) →
      ∃ p, newest ρ .frame pos mem = some p ∧ p ∈ mem ∧ ev ρ p.lo = o ∧ ev ρ p.len = w ∧
        Says.num r ∈ p.says ∧ (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ o ≤ pos ∧ pos < o + w
  | [], _, _, _, h => by simp [frameBytePiece] at h
  | p :: older, o, w, r, h => by
    unfold frameBytePiece at h; dsimp only at h
    split at h
    · next hskip =>
      obtain ⟨q, hnew, hmem, rest⟩ := frameBytePiece_sound hf h
      have hnot : ¬ p.has ρ .frame pos := by
        rcases Bool.or_eq_true .. |>.mp hskip with ha | hap
        · intro ⟨hpa, _⟩; exact (bne_iff_ne.mp ha) hpa
        · exact Piece.apart_sound hap hf (by simp [ev_const]) (by simp [ev_const]; omega)
      exact ⟨q, by rw [newest_cons_not hnot]; exact hnew, List.mem_cons_of_mem _ hmem, rest⟩
    · next hkeep =>
      have harea : p.area = .frame := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hkeep
        exact Classical.not_not.mp hkeep.1
      cases hlo : Lin.isConst p.lo with
      | none => simp only [hlo] at h; cases h
      | some o' =>
        cases hlen : Lin.isConst p.len with
        | none => simp only [hlo, hlen] at h; cases h
        | some w' =>
          cases hnum : p.num? with
          | none => simp only [hlo, hlen, hnum] at h; cases h
          | some r' =>
            simp only [hlo, hlen, hnum] at h
            split at h
            · next hc =>
              injection h with h; injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              have hw : w'.toNat = 1 ∨ w'.toNat = 2 ∨ w'.toNat = 4 ∨ w'.toNat = 8 := by omega
              have helo := ev_isConst (ρ := ρ) hlo
              have helen := ev_isConst (ρ := ρ) hlen
              have hhas : p.has ρ .frame pos := ⟨harea, by omega, by rw [Piece.ev_hi, helo, helen]; omega⟩
              exact ⟨p, newest_cons_has hhas, List.mem_cons_self .., helo, by omega, Piece.num?_mem hnum, hw, by omega, by omega⟩
            · cases h

private theorem frameByteAt_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {s s' : Sym} {st : State} {pos : Int} {b : Row} {wrote : Bool}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (h : frameByteAt s pos = some (b, s', wrote)) :
    s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.shape = s.shape ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ bounded s'.nvars b ∧ ev ρ' b = (st.mem (Area.frame.addr ctx s0 pos)).val := by
  unfold frameByteAt at h
  cases hp : frameBytePiece s.facts pos s.mem with
  | none =>
    simp only [hp] at h
    injection h with h; injection h with hb h2; injection h2 with hs _; subst hb hs
    let bval : Nat := (st.mem (Area.frame.addr ctx s0 pos)).val
    let ρ' := extend ρ s.nvars (bval : Int)
    have ag : Agree s.nvars ρ ρ' := extend_agree ρ s.nvars (bval : Int)
    have H' := H.agree wf ag
    have le : s.nvars ≤ s.nvars + 1 := Nat.le_succ _
    have hlt : bval < 256 := (st.mem (Area.frame.addr ctx s0 pos)).isLt
    have hbv : bounded (s.nvars + 1) (Lin.var s.nvars) := bounded_var (Nat.lt_succ_self _)
    have hev : ev ρ' (Lin.var s.nvars) = (bval : Int) := by simp [ev_var, ρ', extend]
    have hH : Holds ctx s0 ρ' { s with nvars := s.nvars + 1, facts := Lin.var s.nvars :: Lin.sub (Lin.const 255) (Lin.var s.nvars) :: s.facts } st :=
      { pieces := H'.pieces, vecIntact := H'.vecIntact,
        entry := H'.entry, reg := H'.reg, small := H'.small, zf := H'.zf, cf := H'.cf, spans := H'.spans,
        spec := H'.spec, mem := H'.mem, words := H'.words, known := H'.known,
        facts := fun f mf => by
          rcases List.mem_cons.mp mf with rfl | mf
          · change 0 ≤ ev ρ' (Lin.var s.nvars); omega
          · rcases List.mem_cons.mp mf with rfl | mf
            · change 0 ≤ ev ρ' (Lin.sub (Lin.const 255) (Lin.var s.nvars)); simp only [ev_sub, ev_const, hev]; omega
            · exact H'.facts f mf }
    have hW : WF ctx { s with nvars := s.nvars + 1, facts := Lin.var s.nvars :: Lin.sub (Lin.const 255) (Lin.var s.nvars) :: s.facts } :=
      { pieces := fun p hp => (wf.pieces p hp).wf_mono le (Nat.le_refl _),
        regs := Nat.le_trans wf.regs le,
        reg := fun r hr => bounded_mono le (wf.reg r hr),
        zf := Flag.bounded_mono le wf.zf,
        cf := Flag.bounded_mono le wf.cf,
        spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩,
        spec := fun f m => SFact.bounded_mono le (wf.spec f m),
        words := wf.words.mono rfl rfl le,
        known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
        facts := fun f mf => by
          rcases List.mem_cons.mp mf with rfl | mf
          · exact hbv
          · rcases List.mem_cons.mp mf with rfl | mf
            · exact bounded_sub (bounded_const _ _) hbv
            · exact bounded_mono le (wf.facts f mf) }
    exact ⟨rfl, rfl, rfl, ρ', ⟨ag, le, hH, hW, Ext.refl _⟩, hbv, hev⟩
  | some opt =>
    cases opt with
    | none => simp only [hp] at h; cases h
    | some owr =>
      obtain ⟨o, w, r⟩ := owr
      simp only [hp] at h
      obtain ⟨p, hnew, hpm, helo, _, hnm, hw, ho1, ho2⟩ := frameBytePiece_sound H.facts hp
      have hso := (H.pieces.so .frame pos p hnew).says (.num r) hnm
      simp only [Says.so, helo, (newest_mem hnew).2.1] at hso
      have hpg := H.pieces.good p hpm (.num r) hnm
      have hpw := (wf.pieces p hpm).says (.num r) hnm
      cases hcr : Lin.isConst r with
      | some c =>
        simp only [hcr] at h
        injection h with h; injection h with hb h2; injection h2 with hs _; subst hb hs
        have hec := ev_isConst (ρ := ρ) hcr
        exact ⟨rfl, rfl, rfl, ρ, Carried.here H wf, bounded_const _ _, by rw [ev_const, ← hec]; exact congrArg Nat.cast hso.symm⟩
      | none =>
        simp only [hcr] at h
        split at h
        · next htop =>
          injection h with h; injection h with hb h2; injection h2 with hs _; subst hb hs
          obtain ⟨ρ', c, heq, bq⟩ := symTopByte_sound (pos - o).toNat H wf hpw hpg.1
          have hpr := symTopByte_preserves s r (pos - o).toNat
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htop
          have hlt_r : (ev ρ r).toNat < 256 ^ w := by
            have hpg1 : 0 ≤ ev ρ r := hpg.1
            have hpg2 : ev ρ r < M64 := hpg.2
            rcases htop.2 with h8 | hpl
            · subst h8; unfold M64 at hpg2; omega
            · have := plainBelow_sound hpl ρ H.facts
              rcases hw with rfl | rfl | rfl | rfl <;> omega
          have hq_lt : (ev ρ r).toNat / 256 ^ (pos - o).toNat < 256 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 256))]
            rw [show 256 * 256 ^ (pos - o).toNat = 256 ^ ((pos - o).toNat + 1) by rw [Nat.pow_succ, Nat.mul_comm], htop.1]
            exact hlt_r
          have hq_mod : (ev ρ r).toNat / 256 ^ (pos - o).toNat % 256 = (ev ρ r).toNat / 256 ^ (pos - o).toNat :=
            Nat.mod_eq_of_lt hq_lt
          let q := (symTopByte s r (pos - o).toNat).1
          let s1 := (symTopByte s r (pos - o).toNat).2
          let hi := Lin.sub (Lin.const 255) q
          let fs1 := if plain s1.facts q then s1.facts else q :: s1.facts
          let fs2 := if plain fs1 hi then fs1 else hi :: fs1
          have hf1 : q.holds ρ' := by change 0 ≤ ev ρ' q; simp only [q, heq]; omega
          have hf2 : hi.holds ρ' := by change 0 ≤ ev ρ' hi; simp only [hi, q, ev_sub, ev_const, heq]; have := hq_lt; omega
          have bf2 : bounded s1.nvars hi := bounded_sub (bounded_const _ _) bq
          have hfs1 : ∀ f ∈ fs1, f.holds ρ' ∧ bounded s1.nvars f := fun f m => by
            dsimp only [fs1] at m; split at m
            · exact ⟨c.holds.facts f m, c.wf.facts f m⟩
            · rcases List.mem_cons.mp m with rfl | m
              · exact ⟨hf1, bq⟩
              · exact ⟨c.holds.facts f m, c.wf.facts f m⟩
          have hfs2 : ∀ f ∈ fs2, f.holds ρ' ∧ bounded s1.nvars f := fun f m => by
            dsimp only [fs2] at m; split at m
            · exact hfs1 f m
            · rcases List.mem_cons.mp m with rfl | m
              · exact ⟨hf2, bf2⟩
              · exact hfs1 f m
          have hH : Holds ctx s0 ρ' { s1 with facts := fs2 } st := { c.holds with facts := fun f m => (hfs2 f m).1 }
          have hW : WF ctx { s1 with facts := fs2 } := { c.wf with words := c.wf.words.mono rfl rfl (Nat.le_refl _), facts := fun f m => (hfs2 f m).2 }
          exact ⟨hpr.1, hpr.2.1, hpr.2.2, ρ', ⟨c.agree, c.mono, hH, hW, c.ext⟩, bq, by rw [heq, ← hq_mod, ← hso]⟩
        · injection h with h; injection h with hb h2; injection h2 with hs _; subst hb hs
          obtain ⟨ρ', c, heq, bq⟩ := symByteLane_sound (pos - o).toNat H wf hpw hpg.1
          have hpr := symByteLane_preserves s r (pos - o).toNat
          exact ⟨hpr.1, hpr.2.1, hpr.2.2, ρ', c, bq, by rw [heq, ← hso]⟩

private theorem frameByteList_sound {ctx : Ctx} {s0 : State} {st : State} {cw : Int} :
    ∀ (k off gap : Nat) (hit : Bool) {ρ : Nat → Int} {s s' : Sym} {bs : List SVal},
      Holds ctx s0 ρ s st → WF ctx s → frameByteList s cw k off gap hit = some (bs, s') →
      s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.shape = s.shape ∧
      ∃ (ρ' : Nat → Int) (rs : List Row), Carried ctx s0 ρ s ρ' s' st ∧ bs = rs.map .lin ∧ rs.length = k ∧
        (∀ r ∈ rs, bounded s'.nvars r ∧ 0 ≤ ev ρ' r ∧ (ev ρ' r).toNat < 256) ∧
        ∀ i : Nat, i < k → (st.mem (Area.frame.addr ctx s0 (cw + (off + i : Nat)))).val = (ev ρ' (rs.getD i (Lin.const 0))).toNat
  | 0, _, _, hit, ρ, s, s', bs, H, wf, h => by
    simp only [frameByteList] at h
    split at h
    · injection h with h; injection h with hb hs; subst hb hs
      exact ⟨rfl, rfl, rfl, ρ, [], Carried.here H wf, rfl, rfl, nofun, fun _ hi => by omega⟩
    · cases h
  | k + 1, off, gap, hit, ρ, s, s', bs, H, wf, h => by
    unfold frameByteList at h
    obtain ⟨⟨b, s1, wrote⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    by_cases hgap : (if wrote then 0 else gap + 1) < 8
    · simp only [hgap, ↓reduceIte] at h
      obtain ⟨⟨rest, s2⟩, hr, heq⟩ := Option.map_eq_some_iff.mp h
      injection heq with h1 h2; subst h1 h2
      obtain ⟨hr1, hm1, hs1, ρ1, c1, b1, ev1⟩ := frameByteAt_sound H wf hb
      obtain ⟨hr2, hm2, hs2, ρ2, rs, c2, rfl, rlen, rmem, rbytes⟩ := frameByteList_sound k (off + 1) _ _ c1.holds c1.wf hr
      have hb2 : bounded s2.nvars b := bounded_mono c2.mono b1
      have ev2 : ev ρ2 b = (st.mem (Area.frame.addr ctx s0 (cw + (off : Int)))).val := by rw [← ev_agree b1 c2.agree]; exact ev1
      have hlt2 : (ev ρ2 b).toNat < 256 := by rw [ev2, Int.toNat_natCast]; exact (st.mem _).isLt
      refine ⟨hr2.trans hr1, hm2.trans hm1, hs2.trans hs1, ρ2, b :: rs, c1.then c2, rfl, by simp [rlen], fun x mx => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.mp mx with rfl | mx
        · exact ⟨hb2, by omega, hlt2⟩
        · exact rmem x mx
      · cases i with
        | zero => simp only [Nat.add_zero, List.getD, List.getElem?_cons_zero, Option.getD_some, ev2, Int.toNat_natCast]
        | succ i' =>
          have := rbytes i' (by omega)
          simpa [List.getD, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    · simp only [hgap, ↓reduceIte] at h; cases h

private theorem frameArg_false_eq {s s' : Sym} {cw : Int} {n : Nat} {v : SVal}
    (h : frameArg s cw n false = some (v, s')) : s' = s := by
  unfold frameArg at h
  cases hu : frameUniform s cw n with
  | some u => simp only [hu] at h; injection h with h; injection h with _ hs; exact hs.symm
  | none => simp only [hu, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem frameArg_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s s' : Sym} {st s1 : State} {c : Contract}
    (N : Entered ctx s0 ρ s st c s1) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Nat} (hr : r ∈ c.argRegs)
    {n : Nat} {cw sp : Int} {alloc : Bool} (hsp : s.sp = some sp) (h1 : sp ≤ cw) (h2 : cw + (n : Int) ≤ 0) (hn : 0 < n) (hfa : frameAt s r = some cw)
    {v : SVal} (hf : frameArg s cw n alloc = some (v, s')) :
    s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.shape = s.shape ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' ∧
      semv ctx s0 ρ' v = .bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val) := by
  unfold frameArg at hf
  cases hu : frameUniform s cw n with
  | some u =>
    simp only [hu] at hf; injection hf with hf; injection hf with h1' h2'; subst h1' h2'
    exact ⟨rfl, rfl, rfl, ρ, Carried.here H wf, frameUniform_sound E N H wf hr hsp h1 h2 hn hfa hu⟩
  | none =>
    simp only [hu] at hf
    split at hf
    · obtain ⟨⟨bs, s2⟩, hbl, heq⟩ := Option.map_eq_some_iff.mp hf
      injection heq with hv hs; subst hv hs
      obtain ⟨hr2, hm2, hs2, ρ', rs, c', rfl, rlen, rmem, rbytes⟩ := frameByteList_sound n 0 0 false H wf hbl
      have hm := frameList_sound (ctx := ctx) (s0 := s0) (ρ := ρ') (nv := s2.nvars) (eb := 1) (Or.inl rfl)
        (fun x mx => (rmem x mx).1) (fun x mx => (rmem x mx).2.1) (fun x mx => by simpa using (rmem x mx).2.2)
      rw [rlen] at hm
      have ecw := ev_isConst (ρ := ρ) hfa
      rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
      have hx := N.reg r hr
      have hsp' : -(ctx.contract.stackAt s0 : Int) ≤ sp := N.low sp hsp
      have hi0 : Area.frame.inside ctx s0 cw := ⟨by omega, by omega⟩
      have hbase : Area.frame.addr ctx s0 cw = s1.reg r := by have := (E.addr hi0).1; simp only [Area.base] at this; omega
      refine ⟨hr2, hm2, hs2, ρ', c', hm.1, hm.2.1, ?_⟩
      rw [hm.2.2, Nat.mul_one]
      congr 1; refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      have hb := rbytes k hk'
      simp only [Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.pow_zero] at hb ⊢
      have hlt : (ev ρ' (rs.getD k (Lin.const 0))).toNat < 256 := by
        have : rs.getD k (Lin.const 0) = rs[k]'(by omega) := by simp [List.getD, List.getElem?_eq_getElem (by omega : k < rs.length)]
        rw [this]; exact (rmem _ (List.getElem_mem (by omega))).2.2
      have hm1 := N.mem .frame (cw + (k : Nat)) ⟨by omega, by omega⟩ (fun _ sp' h' => by rw [hsp] at h'; injection h' with h'; omega)
      rw [Nat.mod_eq_of_lt hlt, ← hb, ← hm1, E.addr_add hi0, hbase]
    · cases hf

/-- The three things that a called function can be given to read: a run of this function's own, or a part of one; a value that stands in the
frame (as a whole or assembled from stores); an array that this function may change and the called one does not. -/
theorem readArg_spec {ctx : Ctx} {c : Contract} {s s' : Sym} {r : Nat} {l : RegionLen} {alloc : Bool} {v : SVal}
    (h : readArg ctx c s r l alloc = some (v, s')) :
    (s' = s ∧ ∃ j b0 l0, ctx.contract.regions[j]? = some (b0, l0) ∧
      ((v = .region j ∧ s.reg r = Lin.var b0 ∧ l.rowIn s = l0.row) ∨
       (v = .slice j (Lin.sub (s.reg r) (Lin.var b0)) (l.rowIn s) ∧ plain s.facts (Lin.sub (s.reg r) (Lin.var b0)) = true ∧
        plain s.facts (l.rowIn s) = true ∧ plain s.facts (Lin.sub l0.row (Lin.add (Lin.sub (s.reg r) (Lin.var b0)) (l.rowIn s))) = true))) ∨
    (∃ (n : Nat) (cw sp : Int), l.constIn s = some n ∧ s.sp = some sp ∧ sp ≤ cw ∧ cw + (n : Int) ≤ 0 ∧ 0 < n ∧ frameAt s r = some cw ∧
      ((s' = s ∧ ∃ q : Bool, valueAt ctx s .frame (Lin.const cw) n true s.mem = some (v, q)) ∨
       frameArg s cw n alloc = some (v, s'))) ∨
    (s' = s ∧ ∃ (n w : Nat) (o : Int) (q : Bool), l.constIn s = some n ∧ callerMutAt ctx s r n = some (.out w, o, v, q) ∧ outMutReadSafe ctx c s w = true) := by
  unfold readArg at h
  split at h
  · next j hf =>
    injection h with h; injection h with h1 h2; subst h1 h2
    obtain ⟨b0, l0, _, hr, e1, e2⟩ := findRun_spec hf
    exact Or.inl ⟨rfl, j, b0, l0, by simpa using hr, Or.inl ⟨rfl, e1, e2⟩⟩
  · cases hs : findRunSlice ctx s r (l.rowIn s) with
    | some t =>
      obtain ⟨j, off, n⟩ := t
      rw [hs] at h
      injection h with h; injection h with h1 h2; subst h1 h2
      obtain ⟨b0, l0, hr, e1, e2, p1, p2, p3⟩ := findRunSlice_spec hs
      subst e1 e2
      exact Or.inl ⟨rfl, j, b0, l0, hr, Or.inr ⟨rfl, p1, p2, p3⟩⟩
    | none =>
      rw [hs] at h
      cases hci : l.constIn s with
      | none => rw [hci] at h; cases h
      | some n =>
      rw [hci] at h
      have pick : ∀ {α : Type} {x y : Option α} {z : α}, (x <|> y) = some z → x = some z ∨ y = some z := fun {α x y z} h => by cases x with | none => exact Or.inr h | some _ => exact Or.inl h
      rcases pick h with h | h
      · split at h
        · next cw sp hfa hsp =>
          split at h
          · next hc =>
            rcases pick h with h | h
            · obtain ⟨⟨v', q⟩, hv, e⟩ := Option.map_eq_some_iff.mp h
              injection e with e1 e2; subst e1 e2
              exact Or.inr (Or.inl ⟨n, cw, sp, rfl, hsp, hc.1, hc.2.1, hc.2.2, hfa, Or.inl ⟨rfl, q, hv⟩⟩)
            · exact Or.inr (Or.inl ⟨n, cw, sp, rfl, hsp, hc.1, hc.2.1, hc.2.2, hfa, Or.inr h⟩)
          · cases h
        · cases h
      · split at h
        · next w o v' q hcm =>
          split at h
          · next hs => injection h with h; injection h with h1 h2; subst h1 h2; exact Or.inr (Or.inr ⟨rfl, n, w, o, q, rfl, hcm, hs⟩)
          · cases h
        · cases h

theorem readArg_false_eq {ctx : Ctx} {c : Contract} {s s' : Sym} {r : Nat} {l : RegionLen} {v : SVal}
    (h : readArg ctx c s r l false = some (v, s')) : s' = s := by
  rcases readArg_spec h with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ⟨rfl, _⟩ | hf⟩ | ⟨rfl, _⟩
  · rfl
  · rfl
  · exact frameArg_false_eq hf
  · rfl

theorem calleeEnv_cons {ctx : Ctx} {c : Contract} {alloc : Bool} {s' : Sym} {α : Type} {f : Option (α × Sym)} {g : α → String × SVal}
    {args : List (String × Kind)} {regs : List Nat} {env : List (String × SVal)}
    (h : (f.bind fun p => (calleeEnv ctx c alloc p.2 args regs).map fun q => (g p.1 :: q.1, q.2)) = some (env, s')) :
    ∃ a s1 env', f = some (a, s1) ∧ calleeEnv ctx c alloc s1 args regs = some (env', s') ∧ env = g a :: env' := by
  obtain ⟨⟨a, s1⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨env', s2⟩, he, h⟩ := Option.map_eq_some_iff.mp h
  injection h with h1 h2; subst h1 h2
  exact ⟨a, s1, env', hf, he, rfl⟩

theorem calleeEnv_false_eq {ctx : Ctx} {c : Contract} :
    ∀ (s : Sym) (args : List (String × Kind)) (regs : List Nat) {env : List (String × SVal)} {s' : Sym},
      calleeEnv ctx c false s args regs = some (env, s') → s' = s
  | s, [], _, _, _, h => by simp only [calleeEnv] at h; injection h with h; injection h with _ h; exact h.symm
  | s, _ :: _, [], _, _, h => by simp only [calleeEnv] at h; injection h with h; injection h with _ h; exact h.symm
  | s, (_, .out _) :: args, _ :: regs, _, _, h => calleeEnv_false_eq s args regs h
  | s, (_, .number) :: args, _ :: regs, _, _, h => by
    obtain ⟨⟨_, _⟩, he, h⟩ := Option.map_eq_some_iff.mp h; injection h with _ h; subst h; exact calleeEnv_false_eq s args regs he
  | s, (_, .inout _) :: args, _ :: regs, _, _, h => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, he, h⟩ := Option.map_eq_some_iff.mp h; injection h with _ h; subst h; exact calleeEnv_false_eq s args regs he
  | s, (_, .bytesConst _) :: args, _ :: regs, _, _, h => by
    obtain ⟨_, s1, _, hr, he, _⟩ := calleeEnv_cons (g := fun v => (_, v)) h
    have hs1 := readArg_false_eq hr; rw [hs1] at he; exact calleeEnv_false_eq s args regs he
  | s, (_, .bytes len) :: args, _ :: regs, _, _, h => by
    simp only [calleeEnv] at h
    split at h
    · obtain ⟨_, s1, _, hr, he, _⟩ := calleeEnv_cons (g := fun v => (_, v)) h
      have hs1 := readArg_false_eq hr; rw [hs1] at he; exact calleeEnv_false_eq s args regs he
    · exact calleeEnv_false_eq s args regs h

/-- A value that stands where a register points is what the called function finds there. -/
theorem Entered.value {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r n : Nat} (hr : r ∈ c.argRegs) {a : Area} {o : Int} {one : Bool} {v : SVal} {q : Bool}
    (h : valueAt ctx s a (Lin.const o) n one s.mem = some (v, q)) (ha : ev ρ (s.reg r) = a.base ctx s0 + o) (low : a = .frame → ∀ sp, s.sp = some sp → sp ≤ o) :
    v.bounded s.nvars ∧ v.valid ctx s0 ρ ∧ semv ctx s0 ρ v = .bytes ((List.range n).map fun k => (s1.mem (s1.reg r + k)).val) := by
  obtain ⟨g1, g2, _, bs, hs, hl, hm⟩ := H.valueAt E wf (bounded_const _ _) h
  refine ⟨g2, g1, hs.trans (congrArg Val.bytes ?_)⟩
  apply List.ext_getElem? 
  intro k
  by_cases hk : k < n
  · obtain ⟨i, e⟩ := hm k hk
    rw [ev_const] at i e
    rw [e, List.getElem?_map, List.getElem?_range hk]
    have hx := N.reg r hr
    have := (E.addr i).1
    rw [← N.mem a _ i fun hf sp hsp => by have := low hf sp hsp; omega, show a.addr ctx s0 (o + k) = s1.reg r + k by omega]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]

/-- What a called function is given to read is, on symbols, what it finds in the state it starts in, and lies in a valid area. -/
theorem Entered.readArg {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s s' : Sym} {st s1 : State} {c : Contract} (N : Entered ctx s0 ρ s st c s1)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {r : Nat} (hr : r ∈ c.argRegs) {l : RegionLen} {len : Nat} {alloc : Bool}
    (hlen : ev ρ (l.rowIn s) = len) (hb : bounded s.nvars (l.rowIn s)) (hlval : l.val s1 = len)
    {v : SVal} (h : readArg ctx c s r l alloc = some (v, s')) :
    s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.shape = s.shape ∧ RegionPlaced ctx s0 s s1 c r l ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ v.bounded s'.nvars ∧ v.valid ctx s0 ρ' ∧
      semv ctx s0 ρ' v = .bytes ((List.range len).map fun k => (s1.mem (s1.reg r + k)).val) := by
  have hx := N.reg r hr
  have hspec := readArg_spec h; clear h
  rcases hspec with ⟨hs', j, b0, l0, hreg, h⟩ | ⟨n, cw, sp, hci, hsp, h1, h2, h3, hfa, hfv⟩ | ⟨hs', n, w, o, q, hci, hcm, hsafe⟩
  · subst s'
    have hm := List.mem_of_getElem? hreg
    have lt := regions_lt hm
    have eb := H.entry b0 lt.1
    have el := RegionLen.ev_row H.entry l0 lt.2
    have same : ∀ (o : Nat), o + len ≤ l0.val s0 → s0.reg b0 + o = s1.reg r →
        (List.range len).map (fun k => (s0.mem (s0.reg b0 + o + k)).val) = (List.range len).map fun k => (s1.mem (s1.reg r + k)).val := fun o ho e =>
      List.map_congr_left fun k hk => by
        have := List.mem_range.mp hk
        rw [← e, Nat.add_assoc, N.run b0 l0 hm _ (by omega)]
    rcases h with ⟨rfl, e1, e2⟩ | ⟨rfl, p1, p2, p3⟩
    · rw [e1, ev_var, eb] at hx
      rw [e2, el] at hlen
      have hlen' : l0.val s0 = len := by omega
      have hpl : RegionPlaced ctx s0 s s1 c r l := Or.inl ⟨b0, l0, hm, by omega, by omega⟩
      refine ⟨rfl, rfl, rfl, hpl, ρ, Carried.here H wf, trivial, trivial, ?_⟩
      have := same 0 (by omega) (by omega)
      simp only [semv, hreg, runBytes, hlen']
      exact congrArg Val.bytes this
    · have p1 := plain_sound p1 ρ H.facts; have p3 := plain_sound p3 ρ H.facts
      simp only [ev_sub, ev_add, ev_var] at p1 p3
      have hpl : RegionPlaced ctx s0 s s1 c r l := Or.inl ⟨b0, l0, hm, by omega, by omega⟩
      refine ⟨rfl, rfl, rfl, hpl, ρ, Carried.here H wf, ⟨bounded_sub (wf.reg r (N.lt r hr)) (bounded_var (Nat.lt_of_lt_of_le lt.1 wf.regs)), hb⟩, trivial, ?_⟩
      have := same (ev ρ (Lin.sub (s.reg r) (Lin.var b0))).toNat (by rw [ev_sub, ev_var]; omega) (by rw [ev_sub, ev_var]; omega)
      simp only [semv, hreg, sliceBytes, hlen, Int.toNat_natCast]
      exact congrArg Val.bytes this
  · have en : n = len := by have := RegionLen.constIn_ev hci ρ; omega
    subst en
    have ecw := ev_isConst (ρ := ρ) hfa
    rw [ev_sub, ev_var, H.entry RSP ctx.rsp_lt] at ecw
    have hpl : RegionPlaced ctx s0 s s1 c r l := Or.inr (Or.inl ⟨n, cw, sp, hci, hlval, hsp, h1, h2, h3, hfa, by omega⟩)
    rcases hfv with ⟨hs', q, hv⟩ | hfa'
    · subst s'
      refine ⟨rfl, rfl, rfl, hpl, ρ, Carried.here H wf, ?_⟩
      exact N.value E H wf hr hv (by simp only [Area.base]; omega) fun _ sp' h' => by rw [hsp] at h'; injection h' with h'; omega
    · obtain ⟨hr', hm', hs', ρ', c', hb', hv', hsem⟩ := frameArg_sound E N H wf hr hsp h1 h2 h3 hfa hfa'
      exact ⟨hr', hm', hs', hpl, ρ', c', hb', hv', hsem⟩
  · subst s'
    have en : n = len := by have := RegionLen.constIn_ev hci ρ; omega
    subst en
    obtain ⟨hv, ha, rfl, hmr, nm, r0, hout⟩ := callerMutAt_spec hcm
    have ha' := ha H.entry
    simp only [Area.base, hout] at ha'
    have hpl : RegionPlaced ctx s0 s s1 c r l := Or.inr (Or.inr ⟨n, w, nm, r0, hci, hlval, hout, hmr, hsafe, by omega⟩)
    exact ⟨rfl, rfl, rfl, hpl, ρ, Carried.here H wf, N.value E H wf hr hv (ha H.entry) nofun⟩

/-- A called function's names on symbols mean its names in the state it starts in, and every read region lies in a valid area. -/
theorem calleeEnv_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {st s1 : State} {c : Contract} {alloc : Bool} :
    ∀ (args : List (String × Kind)) (regs : List Nat) {ρ : Nat → Int} {s s' : Sym} {env : List (String × SVal)},
    Entered ctx s0 ρ s st c s1 → Holds ctx s0 ρ s st → WF ctx s →
    (∀ r ∈ regs, r ∈ c.argRegs) →
    calleeEnv ctx c alloc s args regs = some (env, s') →
    s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.shape = s.shape ∧
    (∀ r l, (r, l) ∈ regionsIn c args regs → RegionPlaced ctx s0 s s1 c r l) ∧
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnvB s'.nvars env ∧ EnvV ctx s0 ρ' env ∧ semEnv ctx s0 ρ' env = envIn c s1 args regs
  | [], _, ρ, s, s', env, _, H, wf, _, h => by
    simp only [calleeEnv] at h; injection h with h; injection h with h1 h2; subst h1 h2
    exact ⟨rfl, rfl, rfl, fun _ _ m => by simp [regionsIn] at m, ρ, Carried.here H wf, nofun, nofun, by simp [semEnv, envIn]⟩
  | _ :: _, [], ρ, s, s', env, _, H, wf, _, h => by
    simp only [calleeEnv] at h; injection h with h; injection h with h1 h2; subst h1 h2
    exact ⟨rfl, rfl, rfl, fun _ _ m => by simp [regionsIn] at m, ρ, Carried.here H wf, nofun, nofun, by simp [semEnv, envIn]⟩
  | (x, k) :: args, r :: regs, ρ, s, s', env, N, H, wf, hr, h => by
    have hr0 := hr r (List.mem_cons_self ..)
    have hrr : ∀ r' ∈ regs, r' ∈ c.argRegs := fun r' m => hr r' (List.mem_cons_of_mem _ m)
    have step : ∀ {s1' : Sym} {ρ1 : Nat → Int} {v : SVal} {bs : Val} {env' : List (String × SVal)},
        s1'.reg = s.reg → s1'.mem = s.mem → s1'.shape = s.shape →
        Carried ctx s0 ρ s ρ1 s1' st →
        v.bounded s1'.nvars → v.valid ctx s0 ρ1 → semv ctx s0 ρ1 v = bs →
        calleeEnv ctx c alloc s1' args regs = some (env', s') →
        s'.reg = s.reg ∧ s'.mem = s.mem ∧ s'.shape = s.shape ∧
        (∀ r' l', (r', l') ∈ regionsIn c args regs → RegionPlaced ctx s0 s s1 c r' l') ∧
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ EnvB s'.nvars ((x, v) :: env') ∧ EnvV ctx s0 ρ' ((x, v) :: env') ∧
          semEnv ctx s0 ρ' ((x, v) :: env') = (x, bs) :: envIn c s1 args regs := fun {s1' ρ1 v bs env'} hr1 hm1 hs1 c1 vb1 vv1 vs1 he => by
      have N1 := N.carry wf c1.agree hr1
      obtain ⟨hr2, hm2, hs2, hreg2, ρ2, c2, eb2, ev2, es2⟩ := calleeEnv_sound E args regs N1 c1.holds c1.wf hrr he
      refine ⟨hr2.trans hr1, hm2.trans hm1, hs2.trans hs1, fun r' l' m' => (hreg2 r' l' m').of_reg hr1, ρ2, c1.then c2,
        fun nv m => (List.mem_cons.mp m).elim (fun e => e ▸ SVal.bounded_mono c2.mono vb1) (eb2 nv),
        fun nv m => (List.mem_cons.mp m).elim (fun e => e ▸ (SVal.valid_agree vb1 c2.agree).mp vv1) (ev2 nv), ?_⟩
      show (x, semv ctx s0 ρ2 v) :: semEnv ctx s0 ρ2 env' = (x, bs) :: envIn c s1 args regs
      rw [← semv_agree vb1 c2.agree, vs1, es2]
    cases k with
    | number =>
      obtain ⟨⟨env', s2⟩, he, h⟩ := Option.map_eq_some_iff.mp h
      injection h with h1 h2; subst h1 h2
      exact step rfl rfl rfl (Carried.here H wf) (wf.reg r (N.lt r hr0)) trivial (by rw [N.reg r hr0]; rfl) he
    | bytesConst n =>
      obtain ⟨v, s1', env', hv, he, rfl⟩ := calleeEnv_cons (g := fun v => (x, v)) h
      obtain ⟨hr1, hm1, hs1, hpl, ρ1, c1, vb1, vv1, vs1⟩ := N.readArg E H wf hr0 (ev_const ..) (bounded_const ..) rfl hv
      obtain ⟨hr2, hm2, hs2, hreg2, rest⟩ := step hr1 hm1 hs1 c1 vb1 vv1 vs1 he
      refine ⟨hr2, hm2, hs2, fun r' l' m' => ?_, rest⟩
      rcases List.mem_cons.mp m' with m' | m'
      · injection m' with m1 m2; subst m1 m2; exact hpl
      · exact hreg2 r' l' m'
    | inout n =>
      obtain ⟨⟨a, o, v, q⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨env', s2⟩, he, h⟩ := Option.map_eq_some_iff.mp h
      injection h with h1 h2; subst h1 h2
      obtain ⟨hv, ha, low⟩ := callerMutAt_spec hm
      have nv := N.value E H wf hr0 hv (ha H.entry) fun hf sp hsp => by
        subst hf; obtain ⟨_, _, sp', hsp', h1, _⟩ := low; rw [hsp] at hsp'; injection hsp' with hsp'; omega
      exact step rfl rfl rfl (Carried.here H wf) nv.1 nv.2.1 nv.2.2 he
    | bytes len =>
      simp only [calleeEnv] at h
      simp only [envIn, regionsIn]
      split at h
      · next l hl =>
        rw [hl]
        obtain ⟨v, s1', env', hv, he, rfl⟩ := calleeEnv_cons (g := fun v => (x, v)) h
        have hl0 : l ∈ c.argRegs := regOfIn_mem len c.args c.argRegs l hl
        obtain ⟨hr1, hm1, hs1, hpl, ρ1, c1, vb1, vv1, vs1⟩ :=
          N.readArg E H wf hr0 (l := .reg l) (len := s1.reg l) (N.reg l hl0).symm (wf.reg l (N.lt l hl0)) rfl hv
        obtain ⟨hr2, hm2, hs2, hreg2, rest⟩ := step hr1 hm1 hs1 c1 vb1 vv1 vs1 he
        refine ⟨hr2, hm2, hs2, fun r' l' m' => ?_, rest⟩
        rcases List.mem_cons.mp m' with m' | m'
        · injection m' with m1 m2; subst m1 m2; exact hpl
        · exact hreg2 r' l' m'
      · next hl => rw [hl]; exact calleeEnv_sound E args regs N H wf hrr h
    | out _ => exact calleeEnv_sound E args regs N H wf hrr h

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
  have le : s.nvars ≤ s.nvars + c.regs := Nat.le_add_right _ _
  have wm : WF ctx { s with mem := (s.forgetBelow sp).mem } := by rw [← Sym.forgetBelow_eq]; exact wf.forgetBelow sp
  refine {
    regs := Nat.le_trans wf.regs le, reg := fun r hr => ?_, zf := trivial, cf := trivial, facts := fun f m => ?_,
    spans := fun v src o w m => ⟨Nat.lt_of_lt_of_le (wf.spans v src o w m).1 le, SVal.bounded_mono le (wf.spans v src o w m).2.1, bounded_mono le (wf.spans v src o w m).2.2⟩,
    spec := fun f m => SFact.bounded_mono le (wf.spec f m),
    words := ⟨wf.words.table, fun j r h => bounded_mono le (wf.words.atoms j r h), fun x ids h => by simp [Sym.afterCall] at h, wf.words.rotrs⟩,
    known := fun k m => Known.wf_mono le (Nat.le_refl _) (wf.known k m),
    pieces := fun p m => Piece.wf.wf_mono le (Nat.le_refl _) (wm.pieces p m) }
  · show bounded (s.nvars + c.regs) (if c.scratch.contains r = true then Lin.var (s.nvars + r) else s.reg r)
    split
    · exact bounded_var (by omega)
    · exact bounded_mono le (wf.reg r hr)
  · simp only [Sym.afterCall, List.mem_append] at m
    rcases m with m | m
    · obtain ⟨l, hl, hf⟩ := List.mem_flatten.mp m
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
      have hr := scratch_lt hr
      simp only [ranged, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl
      · exact bounded_var (show s.nvars + r < s.nvars + c.regs by omega)
      · exact bounded_sub (bounded_const _ _) (bounded_var (show s.nvars + r < s.nvars + c.regs by omega))
    · exact bounded_mono le (wf.facts f m)

/-- A byte of an area that does not lie in the frame below the stack pointer lies outside the `cst` bytes there that a called function may write. -/
theorem Setting.above_call {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {sp : Int} {r cst : Nat} (hsp : (r : Int) = s0.reg RSP + sp)
    (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - cst) (hsp0 : sp ≤ 0) {a : Area} {x : Int} (hi : a.inside ctx s0 x) (hx : a = .frame → sp ≤ x) :
    a.addr ctx s0 x + cst < r ∨ r ≤ a.addr ctx s0 x := by
  have ha := (E.addr hi).1
  have hs := E.stackAt
  cases a with
  | frame => have := hx rfl; simp only [Area.base] at ha; omega
  | out w =>
    obtain ⟨name, b, n, hw, h1, h2⟩ := hi
    have := (E.outAt (List.mem_of_getElem? hw)).2
    simp only [Area.base, hw] at ha; omega

/-- How control goes over to a called function: the state `entry` in which it starts, against the one just before it, `st`. `d` bytes of the
stack are taken for that: the address to come back to, at a call on x86-64; none at a call on AArch64, and none at a tail call, which is made with
the stack pointer where it was when this function started. -/
structure Enter (ctx : Ctx) (q : Program) (s0 st : State) (c : Contract) (d : Nat) (entry : State) : Prop where
  machine : c.arm64 = ctx.contract.arm64
  rip : entry.rip = q.base
  rsp : entry.reg RSP = st.reg RSP - d
  takes : d = c.slot ∨ d = 0 ∧ st.reg RSP = s0.reg RSP
  aligned : entry.reg RSP % (if c.arm64 then 16 else 8) = 0
  small : ∀ r, entry.reg r < M64
  vec : entry.vec = st.vec
  arg : ∀ r ∈ c.argRegs, r < ctx.nreg ∧ entry.reg r = st.reg r
  reg : ∀ r, CallKeeps r → entry.reg r = st.reg r
  mem : d ≤ st.reg RSP → ∀ x, x < st.reg RSP - d ∨ st.reg RSP ≤ x → entry.mem x = st.mem x

theorem Enter.call {ctx : Ctx} {p q : Program} {s0 st : State} {i : Instr} {c : Contract} (F : Fits ctx st i c) (small : ∀ r, st.reg r < M64) :
    Enter ctx q s0 st c c.slot (afterCall p q i st) where
  machine := F.machine
  rip := afterCall_rip p q i st
  rsp := afterCall_rsp F.link
  takes := Or.inl rfl
  aligned := afterCall_aligned F p q
  small := afterCall_small F.link small
  vec := afterCall_vec p q i st
  arg _ hr := ⟨(F.arg hr).1, afterCall_reg F.link (F.arg hr).2⟩
  reg _ hr := afterCall_reg F.link hr
  mem h8 _ hx := afterCall_mem F.link h8 hx

theorem Enter.regs {ctx : Ctx} {q : Program} {s0 st : State} {c : Contract} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) : c.regs = ctx.nreg := by
  unfold Ctx.nreg Contract.regs; rw [W.machine]

theorem Enter.slot {ctx : Ctx} {q : Program} {s0 st : State} {c : Contract} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) : c.slot = ctx.contract.slot := by
  unfold Contract.slot; rw [W.machine]

theorem each_bounds_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    {q : Program} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (H : Holds ctx s0 ρ s st) :
    ∀ (bs : List (String × Nat)) {items rest : Items},
    each (fun (xb : String × Nat) =>
      match c.regOf xb.1 with
      | some rb =>
        if decide (W32 ≤ xb.2) && isWord32Row s (s.reg rb) then pure ()
        else entail s.facts (Lin.sub (Lin.const ((xb.2 : Int) - 1)) (s.reg rb))
      | none => pure ()) bs items = .ok ((), rest) →
    ∀ x b, (x, b) ∈ bs → ∀ r, c.regOf x = some r → entry.reg r < b
  | [], _, _, _, _, _, m, _, _ => nomatch m
  | (x0, b0) :: more, items, rest, h, x, b, m, r, hr => by
    simp only [each] at h
    obtain ⟨_, r1, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      have rarg : r ∈ c.argRegs := regOfIn_mem x0 c.args c.argRegs r hr
      obtain ⟨r16, rne⟩ := W.arg r rarg
      have hreg := H.reg r r16
      rw [hr] at e1
      dsimp only at e1
      split at e1
      · next hw =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        have := (isWord32Row_sound H hw.2).2
        have := hw.1
        rw [rne]; unfold W32i at *; unfold W32 at *; omega
      · have hok := entail_sound e1 ρ H.facts
        simp only [holds_iff, ev_sub, ev_const] at hok
        rw [rne]; omega
    | tail _ mt => exact each_bounds_sound W H more e2 x b mt r hr

theorem each_atLeast_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    {q : Program} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (H : Holds ctx s0 ρ s st) :
    ∀ (al : List (String × Nat)) {items rest : Items},
    each (fun (xk : String × Nat) =>
      match c.regOf xk.1 with
      | some rb => entail s.facts (Lin.sub (s.reg rb) (Lin.const xk.2))
      | none => pure ()) al items = .ok ((), rest) →
    ∀ x k, (x, k) ∈ al → ∀ r, c.regOf x = some r → k ≤ entry.reg r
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
      obtain ⟨r16, rne⟩ := W.arg r rarg
      have hreg := H.reg r r16
      rw [rne]; omega
    | tail _ mt => exact each_atLeast_sound W H more e2 x k mt r hr

theorem each_preLines_sound {ctx : Ctx} {s0 st : State} {ρ : Nat → Int} {s : Sym} {c : Contract}
    {q : Program} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (H : Holds ctx s0 ρ s st) :
    ∀ (pl : List (Int × List (String × Int))) {items rest : Items},
    each (fun (kt : Int × List (String × Int)) =>
      entail s.facts (preLineRow c s.reg kt.1 kt.2)) pl items = .ok ((), rest) →
    ∀ k ts, (k, ts) ∈ pl → 0 ≤ preLineVal c entry k ts
  | [], _, _, _, _, _, m => nomatch m
  | (k0, ts0) :: more, items, rest, h, k, ts, m => by
    simp only [each] at h
    obtain ⟨_, r1, e1, e2⟩ := V.bind_ok h
    cases m with
    | head =>
      have hok := entail_sound e1 ρ H.facts
      simp only [ev_preLineRow] at hok
      unfold preLineVal
      have hcongr := foldl_preLine_congr c (fun r => ev ρ (s.reg r)) (fun r => (entry.reg r : Int))
        (fun x r hr => by
          have rarg : r ∈ c.argRegs := regOfIn_mem x c.args c.argRegs r hr
          obtain ⟨r16, rne⟩ := W.arg r rarg
          rw [rne, H.reg r r16]) ts0 0
      exact (congrArg (0 ≤ k0 + ·) hcongr).mp hok
    | tail _ mt => exact each_preLines_sound W H more e2 k ts mt

theorem Enter.stackAt {ctx : Ctx} {q : Program} {s0 st : State} {c : Contract} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) :
    c.stackAt entry = c.stackAt st := by
  unfold Contract.stackAt
  cases hsb : c.stackBits with
  | none => rfl
  | some sb =>
    cases hr : c.regOf sb.arg with
    | none => simp only [hr]
    | some r => simp only [hr, (W.arg r (regOfIn_mem sb.arg c.args c.argRegs r hr)).2]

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
  | (_, .bytesConst _) :: args, _ :: regs, x, r, n, h | (_, .out _) :: args, _ :: regs, x, r, n, h => by
    simp only [inoutsIn] at h; exact List.mem_cons_of_mem _ (inoutsIn_argRegs args regs x r n h)

theorem Contract.filled_argRegs {c : Contract} {x : String} {r n : Nat} (h : (x, r, n) ∈ c.filled) : r ∈ c.argRegs :=
  (List.mem_append.mp h).elim (bytesConstsIn_argRegs c.args c.argRegs x r n) (inoutsIn_argRegs c.args c.argRegs x r n)

/-- What `arrayPlace` finds: the register points there, and the bytes lie in the area. -/
theorem arrayPlace_spec {ctx : Ctx} {s : Sym} {sp : Int} {r n : Nat} {a : Area} {lo : Int} (h : arrayPlace ctx s sp r n = some (a, lo)) :
    (∀ {ρ : Nat → Int} {s0 : State}, (∀ r', r' < ctx.nreg → ρ r' = s0.reg r') → ev ρ (s.reg r) = a.base ctx s0 + lo) ∧
    match (generalizing := false) a with
    | .out w => ∃ nm r0 size, ctx.contract.outs[w]? = some (nm, r0, size) ∧ 0 ≤ lo ∧ lo + (n : Int) ≤ size ∧ ∃ off, findOut (s.reg r) ctx.contract.outs 0 = some (.out w off)
    | .frame => frameAt s r = some lo ∧ sp ≤ lo ∧ lo + (n : Int) ≤ 0 := by
  unfold arrayPlace at h
  split at h
  · next w off hf =>
    split at h
    · next o nm r0 size hi hw =>
      split at h
      · next hc =>
        injection h with h; injection h with h1 h2; subst h1 h2
        obtain ⟨_, _, _, b, _, ee, _, ho, heq⟩ := findOut_spec hf
        injection ee with e1 e2; subst e1 e2
        simp only [Nat.sub_zero, hw, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl, rfl⟩ := ho
        refine ⟨fun {ρ s0} he => ?_, _, _, _, hw, hc.1, hc.2, off, hf⟩
        have e0 := ev_isConst (ρ := ρ) hi
        rw [heq, ev_sub, ev_var, he _ (outs_lt (List.mem_of_getElem? hw))] at e0
        simp only [Area.base, hw]; omega
      · cases h
    · cases h
  · obtain ⟨o, hfa, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc =>
      injection h with h; injection h with h1 h2; subst h1 h2
      refine ⟨fun {ρ s0} he => ?_, hfa, hc.1, hc.2⟩
      have ecw := ev_isConst (ρ := ρ) hfa
      rw [ev_sub, ev_var, he RSP ctx.rsp_lt] at ecw; simp only [Area.base]; omega
    · cases h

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

theorem callRegBoundsOk_sound {ctx : Ctx} {p q : Program} {s0 st entry : State} {d : Nat} {ρ : Nat → Int} {s : Sym} {sp : Int}
    {c : Contract} (E : Setting ctx p s0) (W : Enter ctx q s0 st c d entry) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hsp0 : sp ≤ 0)
    (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - d)
    {items rest : Items} (h : callRegBoundsOk ctx s sp c items = .ok ((), rest)) :
    ∀ x o sz bd, (x, o, sz, bd) ∈ c.regBounds → ∀ r n, (x, r, n) ∈ c.filled → o + sz ≤ n →
      load entry.mem (entry.reg r + o) sz < bd := by
  intro x o sz bd hrb r n hbc hon
  obtain ⟨_, _, h1⟩ := each_mem h (x, o, sz, bd) hrb
  have hany_t : (c.filled.any fun p => p.1 == x) = true :=
    List.any_eq_true.mpr ⟨(x, r, n), hbc, by simp⟩
  simp only [hany_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨_, _, h2⟩ := each_mem h1 (x, r, n) hbc
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hon, decide_true, Bool.not_true] at h2
  have hrarg : r ∈ c.argRegs := Contract.filled_argRegs hbc
  obtain ⟨r16, hreg1⟩ := W.arg r hrarg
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
        E.regBound hrb0 (List.mem_append_left _ hbc0) (by omega)
      have hmem_eq : load entry.mem (entry.reg r + o) sz' =
          load s0.mem (s0.reg r0 + (c1.toNat + o)) sz' := by
        rw [hreg1, hst_r, Nat.add_assoc]
        refine load_congr _ _ _ _ fun a ha1 ha2 => ?_
        have hslot : a < st.reg RSP - d ∨ st.reg RSP ≤ a := by
          simp only [RegionLen.val] at hapart; omega
        rw [W.mem (by omega) _ hslot]
        refine H.mem a ?_ ?_
        · simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, RegionLen.val] at hapart ⊢; omega
        · exact E.region_notOut hrm0 (by omega) (by simp only [RegionLen.val]; omega)
      rw [hmem_eq]; omega
    next => exact (refuse_ok h2).elim
  | none =>
    simp only [hbp] at h2
    cases hpl : arrayPlace ctx s sp r n with
    | none => simp only [hpl] at h2; exact (refuse_ok h2).elim
    | some at_ =>
      obtain ⟨a, lo⟩ := at_
      simp only [hpl] at h2
      split at h2
      next pos =>
        obtain ⟨hat, htgt⟩ := arrayPlace_spec hpl
        have h0 := hat H.entry
        have inside : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k) := fun k hk => by
          cases a with
          | out w => obtain ⟨nm, r0, size, hw, l0, l1, _⟩ := htgt; exact ⟨nm, r0, size, hw, by omega, by omega⟩
          | frame => obtain ⟨_, h1, h2⟩ := htgt; exact ⟨by omega, by omega⟩
        have there : ∀ k : Nat, k < n → entry.reg r + k = a.addr ctx s0 (lo + k) := fun k hk => by have := (E.addr (inside k hk)).1; omega
        rw [there o (by omega)]
        have same : load entry.mem (a.addr ctx s0 (lo + o)) sz = load st.mem (a.addr ctx s0 (lo + o)) sz := load_congr _ _ _ _ fun y h1 h2 => by
          obtain ⟨k, hk, rfl⟩ : ∃ k : Nat, k < n ∧ y = a.addr ctx s0 (lo + k) := ⟨y - entry.reg r, by have := there o (by omega); omega, by
            have := there o (by omega); rw [← there (y - entry.reg r) (by omega)]; omega⟩
          refine W.mem (by omega) _ ?_
          have := E.above_call hsp hlow hsp0 (inside k hk) fun ha => by subst ha; have := htgt.2.1; omega
          omega
        rw [same]
        exact belowAt_sound E h2 H wf pos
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
      | bytesConst cnt | out cnt | inout cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hs hb
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨hreg r (hsub r (List.mem_cons_self ..)), by rw [ev_const]⟩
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
      | bytesConst cnt | out cnt | inout cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨st1.reg r, cnt, rfl, hreg r (hsub r (List.mem_cons_self ..)), by rw [ev_const]⟩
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
    (he : ∀ r ∈ c.argRegs, (s0.reg r : Int) = ev ρ (Lin.var r)) :
    ∀ (args : List (String × Kind)) (regs : List Nat),
      (∀ r ∈ regs, r ∈ c.argRegs) →
      (∀ r l, (r, l) ∈ regionsIn c args regs → (r, l) ∈ c.regions) →
      (∀ x r n, (x, r, n) ∈ outsIn args regs → (x, r, n) ∈ c.outs) →
      spanRowIn c Lin.var name args regs = some (bR, lR) →
      (bu : Int) = ev ρ bR → (lu : Int) = ev ρ lR →
      bu + lu ≤ s0.reg RSP - c.stackAt s0 ∨ s0.reg RSP + c.slot ≤ bu
  | [], _, _, _, _, h, _, _ => by simp [spanRowIn] at h
  | _, [], _, _, _, h, _, _ => by simp [spanRowIn] at h
  | (n, k) :: args, r :: regs, hrm, hrM, hoM, h, hbu, hlu => by
    simp only [spanRowIn] at h
    split at h
    next _ =>
      cases k with
      | number => simp at h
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
      | out cnt | inout cnt =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have e1 := he r (hrm r (by simp))
        have hdisj := hout n r cnt (hoM n r cnt (by simp [outsIn]))
        simp only [ev_const] at hlu
        omega
    next =>
      apply spanRowIn_apart_frame hreg hout he args regs
      · intro r' m; exact hrm r' (List.mem_cons_of_mem _ m)
      · intro r' l' m; apply hrM
        cases k with
        | bytes len => simp only [regionsIn]; cases hl : c.regOf len <;> simp [m]
        | _ => simp [regionsIn, m]
      · intro x' r' n' m; apply hoM; cases k <;> simp [outsIn, m]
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
      hreg0 ctx.contract.args ctx.contract.argRegs
      (fun _ m => m) (fun _ _ m => m) (fun _ _ _ m => m)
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

theorem callAlignsOk_sound {ctx : Ctx} {p : Program} {s0 st st1 : State} {ρ : Nat → Int} {s : Sym} {c : Contract} {items rest : Items}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (s.reg r))
    (h : callAlignsOk ctx s c items = .ok ((), rest)) : ∀ x al, (x, al) ∈ c.aligns → 0 < al → ∀ r, c.regOf x = some r → st1.reg r % al = 0 := by
  intro x al m hpos r hr
  unfold callAlignsOk at h
  vsplit at h
  · exact (refuse_ok h).elim
  next hf =>
  have hal : isAligned ctx.contract (s.reg r) al = true := by simpa [hr, Nat.ne_of_gt hpos] using List.find?_eq_none.mp hf _ m
  have ⟨_, hmod⟩ := isAligned_sound E H hal
  rw [← hreg r (regOfIn_mem x c.args c.argRegs r hr)] at hmod
  exact_mod_cast hmod

theorem callDisjointOk_sound {ctx : Ctx} {p : Program} {s0 st st1 : State} {ρ : Nat → Int} {s : Sym} {c : Contract} {items rest : Items}
    (E : Setting ctx p s0) (H : Holds ctx s0 ρ s st) (hspBound : ∀ sp, s.sp = some sp → -(ctx.contract.stackAt s0 : Int) ≤ sp)
    (hreg : ∀ r ∈ c.argRegs, (st1.reg r : Int) = ev ρ (s.reg r)) (h : callDisjointOk ctx s c items = .ok ((), rest)) :
    ∀ x y L, (x, y, L) ∈ c.disjoint → 0 < L → ∀ bx lx by_ ly, c.bufSpan st1 x = some (bx, lx) → c.bufSpan st1 y = some (by_, ly) →
      ∀ i < lx, ∀ j < ly, (bx + i) / L ≠ (by_ + j) / L := by
  intro x y L m hL bx lx by_ ly hbx hby
  unfold callDisjointOk at h
  vsplit at h
  · exact (refuse_ok h).elim
  next hf =>
  have hok : argsApart ctx s c x y L = true := by simpa [Nat.ne_of_gt hL] using List.find?_eq_none.mp hf _ m
  unfold argsApart at hok
  split at hok
  next hsx hsy =>
    obtain ⟨ex1, ex2⟩ := spanRowIn_sound hreg (fun _ m => m) hsx hbx
    obtain ⟨ey1, ey2⟩ := spanRowIn_sound hreg (fun _ m => m) hsy hby
    exact disjointPairOk_sound E H hspBound hL ex1 ex2 ey1 ey2 hok
  next =>
    obtain ⟨rx, hrx⟩ := bufSpanIn_regOf hbx
    obtain ⟨ry, hry⟩ := bufSpanIn_regOf hby
    rw [show c.regOf x = some rx from hrx, show c.regOf y = some ry from hry] at hok; cases hok

/-- What the rules ask before a call or a tail call, whichever way the called function is entered. -/
theorem Enter.extra {ctx : Ctx} {p q : Program} {s0 st entry : State} {c : Contract} {d : Nat} (W : Enter ctx q s0 st c d entry) (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym}
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {sp : Int} (hsp : s.sp = some sp) {i0 r0 i1 r1 i2 r2 i3 r3 : Items} (h0 : stackFitsMAt ctx s sp d c i0 = .ok ((), r0))
    (h1 : callRegBoundsOk ctx s sp c i1 = .ok ((), r1)) (h2 : callScalarPreOk ctx s c i2 = .ok ((), r2)) (h3 : callDisjointOk ctx s c i3 = .ok ((), r3)) : CallExtra ctx s0 st c d entry := by
  unfold callScalarPreOk at h2
  obtain ⟨_, _, e1, h2⟩ := V.bind_ok h2
  obtain ⟨_, _, e2, e3⟩ := V.bind_ok h2
  have hg := stackFitsMAt_sound W.machine H h0
  rw [← W.stackAt] at hg
  have esp := ev_isConst (ρ := ρ) hsp
  simp only [ev_sub, ev_var] at esp
  have g1 := H.reg RSP ctx.rsp_lt
  have g2 := H.entry RSP ctx.rsp_lt
  have hreg : ∀ r ∈ c.argRegs, (entry.reg r : Int) = ev ρ (s.reg r) := fun r hr => by rw [(W.arg r hr).2]; exact H.reg r (W.arg r hr).1
  exact ⟨by omega, each_atLeast_sound W H c.atLeast e1, each_preLines_sound W H c.preLines e2, callAlignsOk_sound E H hreg e3,
    callDisjointOk_sound E H (fun sp' h' => by rw [hsp] at h'; cases h'; omega) hreg h3, callRegBoundsOk_sound E W H wf (by omega) hg.1 (by omega) h1⟩

theorem callPreOk_sound {ctx : Ctx} {p q : Program} {s0 st : State} {ρ : Nat → Int} {s : Sym} {name : String} {c : Contract}
    {i : Instr} (E : Setting ctx p s0) (F : Fits ctx st i c) (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {items rest items_dj rest_dj : Items}
    (h : callPreOk ctx s name c items = .ok ((), rest))
    (hdj : callDisjointOk ctx s c items_dj = .ok ((), rest_dj)) :
    CallExtra ctx s0 st c c.slot (afterCall p q i st) ∧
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
    obtain ⟨_, rrb, erb, h⟩ := V.bind_ok h
    obtain ⟨_, rsc, esc, h⟩ := V.bind_ok h
    refine ⟨(Enter.call F H.small).extra E H wf hsp e0 erb esc hdj, ?_⟩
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

theorem afterCall_holds {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st s2 : State} {sp : Int} (c : Contract) (cst : Nat)
    (hm : c.regs = ctx.nreg) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hsp : (st.reg RSP : Int) = s0.reg RSP + sp) (hlow : -(ctx.contract.stackAt s0 : Int) ≤ sp - cst) (hsp0 : sp ≤ 0)
    (hkeep : ∀ r, r < ctx.nreg → c.scratch.contains r = false → s2.reg r = st.reg r)
    (hsmall : ∀ r, s2.reg r < M64)
    (hmem : ∀ a, a + cst < st.reg RSP ∨ st.reg RSP ≤ a → s2.mem a = st.mem a)
    (hvec : ∀ r ∈ c.keepsVec, s2.vec r = st.vec r) :
    Holds ctx s0 (afterRho c.regs s.nvars ρ s2) (s.afterCall c sp) s2 := by
  have H' := H.agree wf (afterRho_agree c.regs s.nvars ρ s2)
  refine { H' with
    reg := fun r hr => ?_, small := hsmall, zf := trivial, cf := trivial, facts := fun f m => ?_, mem := fun a ha ho => ?_,
    words := ⟨fun x ids h => by simp [Sym.afterCall] at h⟩,
    pieces := H'.pieces.forgetBelow E fun a x hi hx => hmem _ (E.above_call hsp hlow hsp0 hi hx),
    vecIntact := fun r hr => ?_ }
  · show (s2.reg r : Int) = ev _ (if c.scratch.contains r = true then Lin.var (s.nvars + r) else s.reg r)
    cases hc : c.scratch.contains r with
    | true => rw [if_pos rfl, ev_var, afterRho_new _ _ _ _ (hm ▸ hr)]
    | false =>
      rw [if_neg (by decide), hkeep r hr hc]
      exact H'.reg r hr
  · simp only [Sym.afterCall, List.mem_append] at m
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
  · have hs := E.stackAt
    have hfr : a + cst < st.reg RSP ∨ st.reg RSP ≤ a := by
      simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
      omega
    rw [hmem a hfr]
    exact H.mem a ha ho
  · obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    rw [hvec r (List.contains_iff_mem.mp hr2)]
    exact H'.vecIntact r hr1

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
  | (_, .out _) :: args, _ :: regs => envIn_nonneg c s args regs
  | (_, .bytesConst _) :: args, r :: regs | (_, .inout _) :: args, r :: regs => by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact Val.nonneg_bytes _
    · exact envIn_nonneg c s args regs kv hkv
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

theorem Sym.returned_terms (s : Sym) (c : Contract) (rv v : Row) : (s.returned c rv v).terms = s.terms := by unfold Sym.returned; split <;> rfl

/-- Where the number returned is `v`, the state after the call says so. -/
theorem Sym.returned_sound {ctx : Ctx} {s0 st : State} {s : Sym} {c : Contract} {rv v : Row} {ρ : Nat → Int} (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (range : c.retRange.contains (st.reg c.retReg)) (er : ev ρ rv = st.reg c.retReg) (ev_ : ev ρ v = st.reg c.retReg) (br : bounded s.nvars rv) (bv : bounded s.nvars v) :
    Holds ctx s0 ρ (s.returned c rv v) st ∧ WF ctx (s.returned c rv v) ∧ (s.returned c rv v).nvars = s.nvars := by
  unfold Sym.returned
  split
  · have H' : Holds ctx s0 ρ (s.put c.retReg v) st :=
      ⟨H.entry, fun r hr => by
        simp only [Sym.put]
        split
        · next e => rw [e]; exact ev_.symm
        · exact H.reg r hr, H.small, H.zf, H.cf, H.facts, H.spans, H.spec, H.mem, H.words, H.known, H.pieces, H.vecIntact⟩
    exact ⟨H'.more _ ((c.retRange.rows_spec ev_).mpr range), (wf.put c.retReg v bv).more _ (c.retRange.rows_bounded bv), rfl⟩
  · exact ⟨H.more _ (all_two (by rw [holds_iff, ev_sub]; omega) (by rw [holds_iff, ev_sub]; omega)), wf.more _ (all_two (bounded_sub bv br) (bounded_sub br bv)), rfl⟩

/-- Ordinary and tail calls have different entry states. Once the arguments
agree with that entry, they transport the very same result and equation. -/
theorem assumeCallRet_sound {ctx : Ctx} {p : Program} {s0 st s2 entry : State} (E : Setting ctx p s0)
    {s s1 s' : Sym} {c : Contract} {env? : Option (List (String × SVal))} {items rest : Items} {ρ ρ1 : Nat → Int} {answer : Nat}
    (h : assumeCallRet ctx c env? s s1 items = .ok (s', rest))
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (N : Entered ctx s0 ρ s st c entry)
    (henv_ok : ∀ env, env? = some env → EnvB s.nvars env ∧ EnvV ctx s0 ρ env ∧ semEnv ctx s0 ρ env = c.env entry)
    (H1 : Holds ctx s0 ρ1 s1 s2) (wf1 : WF ctx s1)
    (ag : Agree s.nvars ρ ρ1) (hnv : s.nvars + c.regs ≤ s1.nvars) (ext : Ext s.terms s1.terms)
    (hretv : ρ1 (s.nvars + c.retReg) = (answer : Int)) (there : s2.reg c.retReg = answer)
    (pret : ∀ e, c.returns = some e → Value ctx.defs (c.env entry) e (.int answer))
    (pretb : c.retRange.contains answer) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ Agree s1.nvars ρ1 ρ' := by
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
    exact ⟨ρ1, ⟨ag, hle_nv, Hafter1, wafter1, ext⟩, Agree.refl _ _⟩
  | some e =>
    simp only [hret'] at h
    have run : ∀ env,
        EnvB s.nvars env → EnvV ctx s0 ρ env → semEnv ctx s0 ρ env = c.env entry →
        (do let (res, s2) ← sevalAssume ctx env { s1 with facts := c.retRange.rows (Lin.var (s.nvars + c.retReg)) ++ s1.facts } e
            match res with
            | .val (.lin v) => pure (s2.returned c (Lin.var (s.nvars + c.retReg)) v)
            | .tail call _ => do
              let (v, s2) ← heldNew ctx c.retRange.hi (some (Lin.var (s.nvars + c.retReg))) s2 call
              let eqs := if v == Lin.var (s.nvars + c.retReg) then [] else [Lin.sub v (Lin.var (s.nvars + c.retReg)), Lin.sub (Lin.var (s.nvars + c.retReg)) v]
              pure { s2 with spec := .value call (Lin.var (s.nvars + c.retReg)) :: .definedNat call c.retRange.hi :: s2.spec, facts := eqs ++ s2.facts }
            | _ => refuse "a function returns a number") items = .ok (s', rest) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ Agree s1.nvars ρ1 ρ' := by
      intro env envb envv0 args h
      obtain ⟨⟨res, s3⟩, r1, e1, h⟩ := V.bind_ok h
      have envv : EnvV ctx s0 ρ1 env := envv0.agree envb ag
      have henv1 : semEnv ctx s0 ρ1 env = c.env entry := by rw [← semEnv_agree envb ag]; exact args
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
        obtain ⟨⟨v, s4⟩, r4, e4, h⟩ := V.bind_ok h
        dsimp only at h
        have := V.pure_ok h
        injection this with h1 _
        subst h1
        have cv : CallValue ctx s0 ρ3 call (.int answer) := (sem.1 _).mp val
        obtain ⟨ρ4, c4, b4, ev4⟩ := heldNew_got E c3.holds c3.wf bd rv cv pretb.2
          (fun r hr => by injection hr with hr; subst hr; exact ⟨bvar, hnew⟩) e4
        dsimp only at c4 b4 ev4
        have bd4 : call.bounded s4.nvars := SCall.bounded_mono c4.mono bd
        have cv4 : CallValue ctx s0 ρ4 call (.int answer) := (CallValue_agree bd c4.agree _).mp cv
        have rv4 : call.valid ctx s0 ρ4 := (SCall.valid_agree bd c4.agree).mp rv
        have hdn : SFact.holds ctx s0 ρ4 (.definedNat call c.retRange.hi) := ⟨rv4, answer, pretb.2, cv4⟩
        have hr4 : ev ρ4 (Lin.var (s.nvars + c.retReg)) = answer := by rw [← ev_agree bvar c4.agree, hnew]
        have bvar4 : bounded s4.nvars (Lin.var (s.nvars + c.retReg)) := bounded_mono c4.mono bvar
        have hv4 : SFact.holds ctx s0 ρ4 (.value call (Lin.var (s.nvars + c.retReg))) := ⟨rv4, by rw [hr4]; exact cv4⟩
        refine ⟨ρ4, ⟨Agree.trans (Nat.le_trans hle_nv c3.mono) ag3 c4.agree, Nat.le_trans (Nat.le_trans hle_nv c3.mono) c4.mono, ?_, ?_, (ext.trans c3.ext).trans c4.ext⟩,
          Agree.trans c3.mono c3.agree c4.agree⟩
        · split
          · exact (c4.holds.withSpec _ hdn).withSpec _ hv4
          · exact ((c4.holds.more _ (all_two (by rw [holds_iff, ev_sub]; omega) (by rw [holds_iff, ev_sub]; omega))).withSpec _ hdn).withSpec _ hv4
        · split
          · exact (c4.wf.withSpec (.definedNat call c.retRange.hi) bd4).withSpec _ ⟨bd4, bvar4⟩
          · exact ((c4.wf.more _ (all_two (bounded_sub b4 bvar4) (bounded_sub bvar4 b4))).withSpec (.definedNat call c.retRange.hi) bd4).withSpec _ ⟨bd4, bvar4⟩
      | val v =>
        cases v with
        | lin v =>
          simp only at h
          have := V.pure_ok h
          injection this with h1 _
          subst h1
          have same := Value.unique sem val
          simp only [semv] at same
          injection same with same
          obtain ⟨H', wf', en⟩ := Sym.returned_sound c3.holds c3.wf (by rw [there]; exact pretb) (by rw [there]; exact hnew) (by rw [there]; exact same) bvar bd
          exact ⟨ρ3, ⟨ag3, by rw [en]; exact Nat.le_trans hle_nv c3.mono, H', wf', by rw [Sym.returned_terms]; exact ext.trans c3.ext⟩, c3.agree⟩
        | _ => exact (refuse_ok h).elim
    cases hq : env? with
    | some env =>
      simp only [hq] at h
      obtain ⟨eb, ev, es⟩ := henv_ok env hq
      exact run env eb ev es h
    | none =>
      simp only [hq] at h
      cases henv : calleeEnv ctx c false s c.args c.argRegs with
      | none => simp only [henv, Option.map_none] at h; exact (refuse_ok h).elim
      | some env_s'0 =>
        obtain ⟨env0, s'0⟩ := env_s'0
        simp only [henv, Option.map_some] at h
        have hs'0 := calleeEnv_false_eq s c.args c.argRegs henv; subst s'0
        obtain ⟨_, _, _, _, ρ0, c0, eb0, ev0, es0⟩ := calleeEnv_sound E c.args c.argRegs N H wf (fun _ m => m) henv
        exact run env0 eb0 (ev0.agree eb0 c0.agree.symm) (by rw [semEnv_agree eb0 c0.agree]; exact es0) h

/-- Separate register effects from the output effect in the proof. The
    intermediate state has the old bytes on the callee's output only. -/
def beforeWrites (c : Contract) (entry st final : State) : State :=
  { final with mem := fun a => if c.inOut entry a then st.mem a else final.mem a }

/-- A piece is written that says, from the place `lo` of an area on, what is so of the bytes that stand there. (`before` is the memory as it was before them.) -/
private theorem wrote_piece {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s : Sym} {a : Area} {lo : Int} {n : Nat} {says : List Says}
    {bounds : List (Int × Nat × Nat)} {quiet : Bool} {ρ : Nat → Int} {st : State} {before : Nat → Byte}
    (H : Holds ctx s0 ρ s { st with mem := before }) (wf : WF ctx s) (hin : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k))
    (other : ∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → st.mem y = before y)
    (below : ∀ o m b, (o, m, b) ∈ bounds → load st.mem (a.addr ctx s0 o) m < b)
    (hy : ∀ y ∈ says, y.wf s.nvars s.terms.length ∧ y.good ctx s0 ρ lo (lo + n) ∧
      ∀ k : Nat, k < n → y.so ctx s0 ρ s.terms lo (lo + k) (st.mem (a.addr ctx s0 (lo + k)))) :
    Holds ctx s0 ρ (s.write ⟨a, Lin.const lo, Lin.const (n : Int), says, bounds, quiet⟩) st ∧
    WF ctx (s.write ⟨a, Lin.const lo, Lin.const (n : Int), says, bounds, quiet⟩) ∧
    ∀ m m' : Nat → Bool, (∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → m' y = m y) →
      (quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false) →
      MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ (s.write ⟨a, Lin.const lo, Lin.const (n : Int), says, bounds, quiet⟩).mem m' := by
  have hin' : ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ (Lin.const lo) + k) := fun k hk => by rw [ev_const]; exact hin k hk
  have at_ : ∀ k : Nat, a.addr ctx s0 (ev ρ (Lin.const lo) + k) = a.addr ctx s0 (lo + k) := fun k => by rw [ev_const]
  refine ⟨Holds.write E H (mem := st.mem) (ev_const ..) hin' (fun y h => other y fun k hk => by rw [← at_]; exact h k hk) (fun y my => ?_) (fun k hk y my => ?_) fun o m b hb _ => below o m b hb,
    wf.write ⟨bounded_const .., bounded_const .., fun y my => (hy y my).1⟩, fun m m' ho hq Mm => ?_⟩
  · rw [Piece.ev_hi]; dsimp only; rw [ev_const, ev_const]; exact (hy y my).2.1
  · dsimp only; rw [ev_const]; exact (hy y my).2.2 k hk
  · exact MemMarksOk.write E H (ev_const ..) hin' (fun y h => ho y fun k hk => by rw [← at_]; exact h k hk) (fun q k hk => by rw [at_]; exact hq q k hk) Mm

/-- The list that a definition makes, by its text, thing by thing: said of bytes that are what the definition gives, it is so. -/
theorem listsBy_sound {ctx : Ctx} {s0 : State} {ρ : Nat → Int} {g : String} {vs : List SVal} {n N : Nat} {lo : Int} {T : List Node} (hb : ∀ v ∈ vs, v.bounded N) (hv : ∀ v ∈ vs, v.valid ctx s0 ρ)
    {d : Def} (hd : findDef ctx.defs g = some d) {mem : Nat → Byte} {A : Nat}
    (val : Value ctx.defs (d.params.zip (vs.map (semv ctx s0 ρ))) d.body (.list ((List.range n).map fun k => Val.int (mem (A + k))))) :
    ∀ y ∈ listsBy ctx g vs n lo, y.wf N T.length ∧ y.good ctx s0 ρ lo (lo + n) ∧ ∀ k : Nat, k < n → y.so ctx s0 ρ T lo (lo + k) (mem (A + k)) := by
  -- a list whose things are the numbers that stand there, one after another
  have made : ∀ {x : String} {b : SExpr} {hi eb : Nat} {by_ : Option (String × List SVal)}, eb = 1 ∨ eb = 2 ∨ eb = 4 ∨ eb = 8 → hi * eb = n →
      (∀ f args, by_ = some (f, args) → madeBy ctx f args = some ⟨d.params.zip vs, x, b, hi, eb⟩ ∧ ∀ v ∈ args, v.bounded N) →
      (∀ j : Nat, j < hi → Value ctx.defs ((x, .int (j : Int)) :: d.params.zip (vs.map (semv ctx s0 ρ))) b (.int (load mem (A + j * eb) eb))) →
      (Says.made ⟨d.params.zip vs, x, b, hi, eb⟩ by_ (Lin.const lo)).wf N T.length ∧ (Says.made ⟨d.params.zip vs, x, b, hi, eb⟩ by_ (Lin.const lo)).good ctx s0 ρ lo (lo + n) ∧
        ∀ k : Nat, k < n → (Says.made ⟨d.params.zip vs, x, b, hi, eb⟩ by_ (Lin.const lo)).so ctx s0 ρ T lo (lo + k) (mem (A + k)) := fun {x b hi eb by_} heb hn hby parts => by
    have ok : Each.Ok ctx s0 ρ N ⟨d.params.zip vs, x, b, hi, eb⟩ by_ := ⟨heb, EnvB.zip d.params vs hb, EnvV.zip d.params vs hv, hby⟩
    have elem : ∀ j : Nat, j < hi → Each.elem ctx s0 ρ ⟨d.params.zip vs, x, b, hi, eb⟩ j (load mem (A + j * eb) eb) := fun j hj => by
      unfold Each.elem; dsimp only; rw [semEnv_zip]; exact parts j hj
    refine ⟨ok.wf lo T.length, ok.good fun j hj _ => ⟨_, load_lt_pow256 _ _ _, elem j hj⟩, fun k hk => Each.Ok.so fun j r v hj hr hx el => ?_⟩
    dsimp only at hj hr hx
    have := Value.unique el (elem j hj); injection this with this
    have ek : k = eb * j + r := by omega
    rw [Int.ofNat.inj this, load_byteAt_gen eb _ r mem hr, ek, Nat.mul_comm eb j, Nat.add_assoc]
  intro y hy
  unfold listsBy at hy
  cases hm : (madeBy ctx g vs).filter fun l => l.n * l.eb == n with
  | some l =>
    simp only [hm] at hy
    rw [List.mem_singleton] at hy; subst hy
    obtain ⟨hmade, hn⟩ := Option.filter_eq_some_iff.mp hm
    obtain ⟨_, d', x, b, hi, eb, hd', _, ht, rfl⟩ := madeBy_spec hmade
    rw [hd] at hd'; injection hd' with hd'; subst hd'
    have hn : hi * eb = n := by simpa using hn
    rw [← hn] at val
    exact made (thingByThing_eb ht) hn (fun f args e => by injection e with e; injection e with e1 e2; subst e1 e2; exact ⟨hmade, hb⟩) ((thingByThing_parts ht val).2 mem A rfl)
  | none =>
    simp only [hm] at hy
    cases hc : (madeByCall ctx g vs).filter fun l => l.n * l.eb == n with
    | none => simp only [hc] at hy; cases hy
    | some l =>
      simp only [hc] at hy
      rw [List.mem_singleton] at hy; subst hy
      obtain ⟨hmade, hn⟩ := Option.filter_eq_some_iff.mp hc
      unfold madeByCall at hmade
      split at hmade
      · cases hmade
      · simp only [hd] at hmade
        split at hmade
        · cases hmade
        · obtain ⟨⟨x, b, hi, eb⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp hmade
          have hn : hi * eb = n := by simpa using hn
          rw [← hn] at val
          exact made (thingByThingList_eb ht) hn nofun (thingByThingList_parts ht val mem A rfl)

/-- What a called function's contract says of the bytes that it has written is so of them. (`before` is the memory as it was before the call.) -/
theorem promised_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {env : List (String × SVal)} {s s' : Sym} {e : SExpr} {a : Area} {lo : Int} {n : Nat}
    {bounds : List (Int × Nat × Nat)} {quiet : Bool} {items rest : Items} {ρ : Nat → Int} {st : State} {before : Nat → Byte}
    (h : promised ctx env s e a lo n bounds quiet items = .ok (s', rest)) (H : Holds ctx s0 ρ s { st with mem := before }) (wf : WF ctx s) (hb : EnvB s.nvars env) (hv : EnvV ctx s0 ρ env)
    (hin : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k)) (add : ∀ k : Nat, a.addr ctx s0 (lo + k) = a.addr ctx s0 lo + k)
    (val : Value ctx.defs (semEnv ctx s0 ρ env) e (.bytes ((List.range n).map fun k => (st.mem (a.addr ctx s0 lo + k)).val)))
    (other : ∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → st.mem y = before y)
    (below : ∀ o m b, (o, m, b) ∈ bounds → load st.mem (a.addr ctx s0 o) m < b) :
    ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ m m' : Nat → Bool, (∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → m' y = m y) →
      (quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false) →
      (∀ ρ' : Nat → Int, Agree s.nvars ρ ρ' → ∀ t : Sym, t.shape = s.shape → MemMarksOk ctx s0 ρ' t.mem m) → MemMarksOk ctx s0 ρ' s'.mem m' := by
  generalize hla : (List.range n).map (fun k => (st.mem (a.addr ctx s0 lo + k)).val) = la at val
  have len : la.length = n := by rw [← hla, List.length_map, List.length_range]
  have nth : ∀ k : Nat, k < n → la[k]? = some (st.mem (a.addr ctx s0 (lo + k))).val := fun k hk => by rw [← hla, List.getElem?_map, List.getElem?_range hk, add]; rfl
  -- a value that is these bytes
  have value : ∀ {v : SVal} {ρ1 : Nat → Int} {N : Nat} {T : List Node}, v.bounded N → v.valid ctx s0 ρ1 → semv ctx s0 ρ1 v = .bytes la →
      (Says.value v (Lin.const lo)).wf N T.length ∧ (Says.value v (Lin.const lo)).good ctx s0 ρ1 lo (lo + n) ∧
      ∀ k : Nat, k < n → (Says.value v (Lin.const lo)).so ctx s0 ρ1 T lo (lo + k) (st.mem (a.addr ctx s0 (lo + k))) :=
    fun {v ρ1 N T} b va sv => ⟨⟨b, bounded_const ..⟩, va, fun k hk bs hs i hi c hc => by
      have := Val.bytes_inj (hs.symm.trans sv); subst this
      rw [ev_const] at hi
      have ei : i = k := by omega
      subst ei
      have := nth i hk; rw [hc] at this; injection this with this; exact this.symm⟩
  -- a piece that says what is so
  have written : ∀ {ρ1 : Nat → Int} {s1 : Sym} {l : List Says} {items : Items}, (pure (s1.write ⟨a, Lin.const lo, Lin.const (n : Int), l, bounds, quiet⟩) : V Sym) items = .ok (s', rest) →
      Carried ctx s0 ρ s ρ1 s1 { st with mem := before } → s1.shape = s.shape →
      (∀ y ∈ l, y.wf s1.nvars s1.terms.length ∧ y.good ctx s0 ρ1 lo (lo + n) ∧ ∀ k : Nat, k < n → y.so ctx s0 ρ1 s1.terms lo (lo + k) (st.mem (a.addr ctx s0 (lo + k)))) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ m m' : Nat → Bool, (∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → m' y = m y) →
        (quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false) →
        (∀ ρ' : Nat → Int, Agree s.nvars ρ ρ' → ∀ t : Sym, t.shape = s.shape → MemMarksOk ctx s0 ρ' t.mem m) → MemMarksOk ctx s0 ρ' s'.mem m' := fun {ρ1 s1 l items} h c1 shape hy => by
    have := V.pure_ok h; injection this with h2 _; subst h2
    obtain ⟨final, wf2, marks⟩ := wrote_piece E (bounds := bounds) (quiet := quiet) c1.holds c1.wf hin other below hy
    exact ⟨ρ1, ⟨c1.agree, c1.mono, final, wf2, c1.ext⟩, fun m m' ho hq Mm => marks m m' ho hq (Mm ρ1 c1.agree s1 shape)⟩
  -- the list that the expression gives
  have list : ∀ {env : List (String × SVal)} {s1 : Sym} {e : SExpr} {items : Items} {ρ1 : Nat → Int},
      (do let (l, by_, s) ← eachOf ctx NO_LIST LIST 1 env s1 e
          pure (s.write ⟨a, Lin.const lo, Lin.const (n : Int), [l.says ctx by_ (Lin.const lo)], bounds, quiet⟩) : V Sym) items = .ok (s', rest) →
      Carried ctx s0 ρ s ρ1 s1 { st with mem := before } → s1.shape = s.shape → EnvB s1.nvars env → EnvV ctx s0 ρ1 env → Value ctx.defs (semEnv ctx s0 ρ1 env) e (.bytes la) →
      ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ m m' : Nat → Bool, (∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → m' y = m y) →
        (quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false) →
        (∀ ρ' : Nat → Int, Agree s.nvars ρ ρ' → ∀ t : Sym, t.shape = s.shape → MemMarksOk ctx s0 ρ' t.mem m) → MemMarksOk ctx s0 ρ' s'.mem m' :=
      fun {env s1 e items ρ1} h c1 shape hb hv val => by
    obtain ⟨⟨l, by_, s2⟩, _, h1, h⟩ := V.bind_ok h
    obtain ⟨ρ2, c2, is, ok⟩ := eachOf_sound E LIST h1 (.inl rfl) c1.holds c1.wf hb hv
    rw [semEnv_agree hb c2.agree, ← hla, Val.bytes, List.map_map] at val
    obtain ⟨hn, things⟩ := is.parts_of st.mem (a.addr ctx s0 lo) n val (ofIntsLE_one_of ..)
    dsimp only at hn things
    refine written h (c1.then c2) ((eachOf_shape LIST h1).trans shape) fun y my => ?_
    rw [List.mem_singleton.mp my]
    refine ⟨ok.says_wf _ _, ok.says_good fun j hj _ => ⟨_, load_lt_pow256 _ _ _, things j hj⟩, fun k hk => ok.says_so fun j r v hj hr hx el => ?_⟩
    have ek : k = l.eb * j + r := by omega
    have := Value.unique el (things j hj); injection this with this
    rw [Int.ofNat.inj this, load_byteAt_gen l.eb _ r st.mem hr, add, ek, Nat.mul_comm l.eb j, Nat.add_assoc]
  unfold promised at h
  dsimp only at h
  split at h
  · exact list h (Carried.here H wf) rfl hb hv val
  · obtain ⟨⟨r, s1⟩, _, h1, h⟩ := V.bind_ok h
    have small : ∀ b ∈ la, b < 256 := fun b hb => by rw [← hla] at hb; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact (st.mem _).isLt
    obtain ⟨ρ1, c1, is⟩ := evalMut_sound E (.place true) MUT_FUEL h1 H wf hb hv (fun _ => ⟨la, len, small, val⟩)
    have shape := evalMut_shape (.place true) MUT_FUEL h1
    have val1 := val
    rw [semEnv_agree hb c1.agree] at val1
    cases r with
    | inr l =>
      -- a list in the end
      obtain ⟨names, x⟩ := l
      obtain ⟨namesb, namesv, same⟩ := is
      exact list h c1 shape namesb namesv ((same _).mp val1)
    | inl v =>
    obtain ⟨bv, vv, hlv, post⟩ := is
    have sv : semv ctx s0 ρ1 v = .bytes la := Value.unique post val1
    have one : ∀ {items : Items}, (pure (s1.write ⟨a, Lin.const lo, Lin.const (n : Int), [.value v (Lin.const lo)], bounds, quiet⟩) : V Sym) items = .ok (s', rest) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ m m' : Nat → Bool, (∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → m' y = m y) →
          (quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false) →
          (∀ ρ' : Nat → Int, Agree s.nvars ρ ρ' → ∀ t : Sym, t.shape = s.shape → MemMarksOk ctx s0 ρ' t.mem m) → MemMarksOk ctx s0 ρ' s'.mem m' := fun h =>
      written h c1 shape fun y my => by rw [List.mem_singleton.mp my]; exact value bv vv sv
    -- an array with one element put in: a piece of its own
    have laid : ∀ {items : Items}, (pure (s1.lay a (Lin.const lo) n quiet v) : V Sym) items = .ok (s', rest) →
        ∃ ρ', Carried ctx s0 ρ s ρ' s' st ∧ ∀ m m' : Nat → Bool, (∀ y, (∀ k : Nat, k < n → y ≠ a.addr ctx s0 (lo + k)) → m' y = m y) →
          (quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false) →
          (∀ ρ' : Nat → Int, Agree s.nvars ρ ρ' → ∀ t : Sym, t.shape = s.shape → MemMarksOk ctx s0 ρ' t.mem m) → MemMarksOk ctx s0 ρ' s'.mem m' := fun h => by
      have := V.pure_ok h; injection this with h2 _; subst h2
      have hin' : ∀ k : Nat, k < n → a.inside ctx s0 (ev ρ1 (Lin.const lo) + k) := fun k hk => by rw [ev_const]; exact hin k hk
      have at_ : ∀ k : Nat, a.addr ctx s0 (ev ρ1 (Lin.const lo) + k) = a.addr ctx s0 (lo + k) := fun k => by rw [ev_const]
      have final : Holds ctx s0 ρ1 (s1.lay a (Lin.const lo) n quiet v) st := Holds.lay (mem := st.mem) E c1.holds hin' v vv hlv sv (fun k hk => by rw [at_]; exact nth k hk)
        (fun y hy => other y fun k hk => by rw [← at_]; exact hy k hk)
      obtain ⟨wl, hn⟩ := WF.lay (n := n) (quiet := quiet) (a := a) c1.wf (bounded_const _ lo) v bv
      exact ⟨ρ1, ⟨c1.agree, hn ▸ c1.mono, final, wl, by rw [Sym.lay_terms]; exact c1.ext⟩, fun m m' ho hq Mm => MemMarksOk.lay E c1.holds.pieces hin' (fun y hy => ho y fun k hk => by rw [← at_]; exact hy k hk)
        (fun q k hk => by rw [at_]; exact hq q k hk) (Mm ρ1 c1.agree s1 shape) vv hlv⟩
    cases v with
    | mutCall len' f vs =>
      -- the use of a definition: that, and the list that its text makes
      have vv' := vv
      simp only [SVal.valid] at vv'
      cases hd : findDef ctx.defs f with
      | none => simp only [hd] at vv'; exact vv'.2.elim
      | some d =>
        simp only [hd] at vv'
        obtain ⟨va, plen, bs, hbl, hbs, body⟩ := vv'
        have same : bs = la := by
          have : semv ctx s0 ρ1 (.mutCall len' f vs) = .bytes bs := by simp only [semv, mutCallBytes_eq hd body]
          exact Val.bytes_inj (this.symm.trans sv)
        subst same
        rw [semvList_eq, ← hla, Val.bytes, List.map_map] at body
        refine written h c1 shape fun y my => ?_
        rcases List.mem_append.mp my with my | my
        · simp only [add]
          exact listsBy_sound (SVal.boundedList_iff.mp bv) (SVal.validList_iff.mp va) hd body y my
        · rw [List.mem_singleton.mp my]; exact value bv vv sv
    | put base o w => exact laid h
    | _ => exact one h

/-- The same of each of the parts of an array that is written already. -/
theorem promisedParts_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {c : Contract} {env : List (String × SVal)} {a : Area} {lo : Int} {n : Nat} {quiet : Bool} {st : State}
    (hin : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k)) (add : ∀ k : Nat, a.addr ctx s0 (lo + k) = a.addr ctx s0 lo + k)
    (below : ∀ o m b, (o, m, b) ∈ c.boundsAt lo → load st.mem (a.addr ctx s0 o) m < b) :
    ∀ (ps : List (Nat × Nat × Ensure)) {t t' : Sym} {items rest : Items} {ρ : Nat → Int},
    promisedParts ctx c env t a lo quiet ps items = .ok (t', rest) → Holds ctx s0 ρ t st → WF ctx t → EnvB t.nvars env → EnvV ctx s0 ρ env →
    (∀ o m e, (o, m, e) ∈ ps → o + m ≤ n ∧ Value ctx.defs (semEnv ctx s0 ρ env) e.value (.bytes ((List.range m).map fun k => (st.mem (a.addr ctx s0 lo + o + k)).val))) →
    ∃ ρ', Carried ctx s0 ρ t ρ' t' st ∧ ∀ mk : Nat → Bool, (quiet = true → ∀ k : Nat, k < n → mk (a.addr ctx s0 (lo + k)) = false) →
      MemMarksOk ctx s0 ρ t.mem mk → MemMarksOk ctx s0 ρ' t'.mem mk
  | [], t, t', items, rest, ρ, h, H, wf, _, _, _ => by
    unfold promisedParts at h; rw [fold] at h
    have := V.pure_ok h; injection this with h2 _; subst h2
    exact ⟨ρ, Carried.here H wf, fun _ _ Mm => Mm⟩
  | (o, m, e) :: more, t, t', items, rest, ρ, h, H, wf, hb, hv, hp => by
    unfold promisedParts at h; rw [fold] at h
    obtain ⟨t1, _, h1, h⟩ := V.bind_ok h
    dsimp only at h1
    obtain ⟨fit, val⟩ := hp o m e (List.mem_cons_self ..)
    have shift : ∀ k : Nat, lo + (o : Int) + (k : Int) = lo + ((o + k : Nat) : Int) := fun k => by omega
    obtain ⟨ρ1, c1, marks⟩ := promised_sound E h1 (st := st) (before := st.mem) H wf hb hv (fun k hk => by rw [shift]; exact hin (o + k) (by omega)) (fun k => by rw [shift, add, add, Nat.add_assoc])
      (by rw [add o]; exact val) (fun _ _ => rfl) (fun o' m' b hm => below o' m' b (List.mem_filter.mp hm).1)
    obtain ⟨ρ2, c2, rest_⟩ := promisedParts_sound E hin add below more h c1.holds c1.wf (hb.mono c1.mono) (hv.agree hb c1.agree)
      (fun o' m' e' mm => by obtain ⟨f, v⟩ := hp o' m' e' (List.mem_cons_of_mem _ mm); exact ⟨f, by rw [← semEnv_agree hb c1.agree]; exact v⟩)
    exact ⟨ρ2, c1.then c2, fun mk hq Mm => rest_ mk hq (marks mk mk (fun _ _ => rfl) (fun q k hk => by rw [shift]; exact hq q (o + k) (by omega)) fun ρ' ag t2 ht => Mm.carry ht wf ag)⟩

/-- What a call does to the marks (`m` those before it, `m'` those after): of the bytes that the called function may not write no mark is new, and
where what its contract says of the run it writes may show (`quiet`) those that it writes for this function have none. -/
def CallMarkEffect (ctx : Ctx) (s0 : State) (c : Contract) (quiet : Bool) (entry : State) (ρ : Nat → Int) (s : Sym) (ρ' : Nat → Int) (s' : Sym) : Prop :=
  ∀ m m' : Nat → Bool, (∀ x, c.inFrame entry x = false → c.inOut entry x = false → m x = false → m' x = false) →
    (quiet = true → ∀ x, c.inFrame entry x = false → c.inOut entry x = true → m' x = false) →
    MemMarksOk ctx s0 ρ s.mem m → MemMarksOk ctx s0 ρ' s'.mem m'

theorem Sym.returned_shape (s : Sym) (c : Contract) (rv v : Row) : (s.returned c rv v).shape = s.shape := by unfold Sym.returned; split <;> rfl

theorem assumeCallRet_shape {ctx : Ctx} {c : Contract} {env? : Option (List (String × SVal))} {s0 s1 s2 : Sym} {items rest : Items}
    (h : assumeCallRet ctx c env? s0 s1 items = .ok (s2, rest)) : s2.shape = s1.shape := by
  unfold assumeCallRet at h
  cases hr : c.returns with
  | none => simp only [hr] at h; cases V.pure_ok h; rfl
  | some e =>
    simp only [hr] at h
    have body : ∀ env,
        (do let (res, s') ← sevalAssume ctx env { s1 with facts := c.retRange.rows (Lin.var (s0.nvars + c.retReg)) ++ s1.facts } e
            match res with
            | .val (.lin v) => pure (s'.returned c (Lin.var (s0.nvars + c.retReg)) v)
            | .tail call _ => do
              let (v, s4) ← heldNew ctx c.retRange.hi (some (Lin.var (s0.nvars + c.retReg))) s' call
              let eqs := if v == Lin.var (s0.nvars + c.retReg) then [] else [Lin.sub v (Lin.var (s0.nvars + c.retReg)), Lin.sub (Lin.var (s0.nvars + c.retReg)) v]
              pure { s4 with spec := .value call (Lin.var (s0.nvars + c.retReg)) :: .definedNat call c.retRange.hi :: s4.spec, facts := eqs ++ s4.facts }
            | _ => refuse "a function returns a number") items = .ok (s2, rest) →
        s2.shape = s1.shape := by
      intro env h
      obtain ⟨⟨res, s'⟩, _, he, h⟩ := V.bind_ok h
      have hm := sevalAssume_shape he
      cases res with
      | val v =>
        cases v with
        | lin _ => cases V.pure_ok h; exact (Sym.returned_shape ..).trans hm
        | _ => exact (refuse_ok h).elim
      | tail _ _ =>
        obtain ⟨⟨_, s4⟩, _, h4, h⟩ := V.bind_ok h
        dsimp only at h
        cases V.pure_ok h; exact (heldNew_shape h4).trans hm
      | list _ => exact (refuse_ok h).elim
      | bit _ => exact (refuse_ok h).elim
    cases hq : env? with
    | some env => simp only [hq] at h; exact body env h
    | none =>
      simp only [hq] at h
      cases henv : calleeEnv ctx c false s0 c.args c.argRegs with
      | none => simp only [henv, Option.map_none] at h; exact (refuse_ok h).elim
      | some p => simp only [henv, Option.map_some] at h; exact body p.1 h

/-! ## What is so of every call, whatever the rule that takes it -/

/-- An array that may be written and read too is one that the contract gives to read and to write. -/
theorem readable_inout {ctx : Ctx} {w : Nat} {x : String} {b n : Nat} (hw : ctx.contract.outs[w]? = some (x, b, n)) (h : (Area.out w).readable ctx = true) : (x, b, n) ∈ ctx.contract.inouts := by
  simp only [Area.readable, hw, Option.any_some] at h
  exact List.contains_iff_mem.mp h

/-- Where the stack pointer stands at a call, and what the called function finds in the state it starts in. -/
structure AtCall (ctx : Ctx) (q : Program) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) (c : Contract) (d : Nat) (entry : State) (sp : Int) : Prop where
  enter : Enter ctx q s0 st c d entry
  extra : CallExtra ctx s0 st c d entry
  here : (st.reg RSP : Int) = s0.reg RSP + sp
  le : sp ≤ 0
  low : -(ctx.contract.stackAt s0 : Int) ≤ sp - ((d + c.stackAt entry : Nat) : Int)
  slot : d ≤ st.reg RSP
  entered : Entered ctx s0 ρ s st c entry

theorem atCall {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {sp : Int} (H : Holds ctx s0 ρ s st)
    (hsp : s.sp = some sp) {q : Program} {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) : AtCall ctx q s0 ρ s st c d entry sp := by
  have esp := ev_isConst (ρ := ρ) hsp
  simp only [ev_sub, ev_var] at esp
  have h1 := H.reg RSP ctx.rsp_lt
  have h2 := H.entry RSP ctx.rsp_lt
  have hstack := E.stackAt
  have := X.stack
  have here : (st.reg RSP : Int) = s0.reg RSP + sp := by omega
  have le : sp ≤ 0 := by omega
  have low : -(ctx.contract.stackAt s0 : Int) ≤ sp - ((d + c.stackAt entry : Nat) : Int) := by omega
  have slot : d ≤ st.reg RSP := by omega
  have mem : ∀ x, x < st.reg RSP - d ∨ st.reg RSP ≤ x → entry.mem x = st.mem x := W.mem slot
  refine ⟨W, X, here, le, low, slot, fun r m => (W.arg r m).1, fun r m => by rw [(W.arg r m).2]; exact H.reg r (W.arg r m).1,
    fun b0 l0 hm k hk => ?_, fun a x hi hx => mem _ ?_, fun sp' hsp' => by rw [hsp] at hsp'; injection hsp' with hsp'; omega⟩
  · obtain ⟨fit, apart⟩ := E.regionAt hm
    rw [mem _ (by omega)]
    exact H.mem _ (by simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega) (E.region_notOut hm (Nat.le_add_right _ _) (by omega))
  · have := E.above_call here (cst := d) (by omega) le hi fun ha => hx ha sp hsp
    omega

theorem AtCall.inFrame {ctx : Ctx} {q : Program} {s0 : State} {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (x : Nat) (h : x + (d + c.stackAt entry) < st.reg RSP ∨ st.reg RSP ≤ x) : c.inFrame entry x = false := by
  have := A.slot
  simp only [Contract.inFrame, Bool.and_eq_false_iff, decide_eq_false_iff_not, A.enter.rsp]; omega

/-- The address to come back to is written into this function's frame. -/
theorem AtCall.writeSlot {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int}
    (A : AtCall ctx q s0 ρ s st c d entry sp) : allowed (ctx.contract.perm s0).write (st.reg RSP - d) d = true := by
  have := A.here; have := A.le; have := A.low; have := A.slot; have := E.stackAt
  apply allowed_of
  intro x hx1 hx2
  simp only [Contract.perm, Contract.inFrame, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; omega

/-- `n` bytes at the address `A` that this function may hand on: they lie in its frame, from the stack pointer (`r`) up, or in runs that it was given; `may` says of each of them what is to be done with it. -/
def Handed (ctx : Ctx) (s0 : State) (may : Nat → Bool) (r A n : Nat) : Prop :=
  (r ≤ A ∧ A + n ≤ s0.reg RSP ∧ 0 < n) ∨
  (A + n ≤ M64 ∧ (A + n ≤ s0.reg RSP - ctx.contract.stackAt s0 ∨ s0.reg RSP + ctx.contract.slot ≤ A) ∧ ∀ y, A ≤ y → y < A + n → may y = true)

theorem Handed.region {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {b : Nat} {l : RegionLen} (h : (b, l) ∈ ctx.contract.regions) {r A n : Nat}
    (h1 : s0.reg b ≤ A) (h2 : A + n ≤ s0.reg b + l.val s0) : Handed ctx s0 (ctx.contract.perm s0).read r A n := by
  obtain ⟨g1, g2⟩ := E.regionAt h
  refine Or.inr ⟨by omega, by omega, fun y y1 y2 => ?_⟩
  simp only [Contract.perm, Bool.or_eq_true]
  left; right
  exact List.any_eq_true.mpr ⟨(b, l), h, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

theorem Handed.inout {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {w : Nat} {x : String} {b m : Nat} (h : ctx.contract.outs[w]? = some (x, b, m)) (hio : (x, b, m) ∈ ctx.contract.inouts)
    {r A n : Nat} (h1 : s0.reg b ≤ A) (h2 : A + n ≤ s0.reg b + m) : Handed ctx s0 (ctx.contract.perm s0).read r A n := by
  obtain ⟨g1, g2⟩ := E.outAt (List.mem_of_getElem? h)
  refine Or.inr ⟨by omega, by omega, fun y y1 y2 => ?_⟩
  simp only [Contract.perm, Contract.inInout, Bool.or_eq_true]
  right
  exact List.any_eq_true.mpr ⟨(x, b, m), hio, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

theorem Handed.out {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {x : String} {b m : Nat} (h : (x, b, m) ∈ ctx.contract.outs) {r A n : Nat} (h1 : s0.reg b ≤ A)
    (h2 : A + n ≤ s0.reg b + m) : Handed ctx s0 (ctx.contract.perm s0).write r A n := by
  obtain ⟨g1, g2⟩ := E.outAt h
  refine Or.inr ⟨by omega, by omega, fun y y1 y2 => ?_⟩
  simp only [Contract.perm, Contract.inOut, Bool.or_eq_true]
  right
  exact List.any_eq_true.mpr ⟨(x, b, m), h, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩

theorem RegionPlaced.handed {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s : Sym} {s1 : State} {c : Contract}
    {rsp : Nat} (hsp : ∀ sp, s.sp = some sp → (rsp : Int) = s0.reg RSP + sp)
    {r : Nat} {l : RegionLen} (h : RegionPlaced ctx s0 s s1 c r l) : Handed ctx s0 (ctx.contract.perm s0).read rsp (s1.reg r) (l.val s1) := by
  rcases h with ⟨b0, l0, hm, h1, h2⟩ | ⟨n, cw, sp, _, hlv, h0, h1, h2, hn, _, h3⟩ | ⟨n, w, nm, r0, _, hlv, hw, hmr, _, h1⟩
  · exact Handed.region E hm h1 h2
  · have := hsp sp h0; exact Or.inl ⟨by omega, by rw [hlv]; omega, by rw [hlv]; exact hn⟩
  · exact Handed.inout E hw (readable_inout hw hmr) (by omega) (by rw [hlv]; omega)

/-- What the called function's contract asks of the state it starts in, and that this function may touch what it may touch: shown from where the runs lie that it is given. -/
theorem AtCall.pre {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (hq : q.fits) {items rest : Items} (hbounds : callBoundsOk s c items = .ok ((), rest))
    (regions : ∀ r l, (r, l) ∈ c.regions → Handed ctx s0 (ctx.contract.perm s0).read (st.reg RSP) (entry.reg r) (l.val entry))
    (inouts : ∀ x r n, (x, r, n) ∈ c.inouts → Handed ctx s0 (ctx.contract.perm s0).read (st.reg RSP) (entry.reg r) n)
    (outs : ∀ x r n, (x, r, n) ∈ c.outs → Handed ctx s0 (ctx.contract.perm s0).write (st.reg RSP) (entry.reg r) n)
    (outs1 : c.outs.Pairwise fun (_, r, n) (_, r', n') =>
      entry.reg r + n ≤ entry.reg r' ∨ entry.reg r' + n' ≤ entry.reg r)
    (apart : ∀ x r n, (x, r, n) ∈ c.outs → ∀ r' l, (r', l) ∈ c.regions →
      entry.reg r + n ≤ entry.reg r' ∨ entry.reg r' + l.val entry ≤ entry.reg r) :
    c.pre q entry ∧ (∀ a, (c.perm entry).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm entry).write a = true → (ctx.contract.perm s0).write a = true) := by
  have a1 := A.here; have a2 := A.le; have a3 := A.low; have a4 := A.slot; have a5 := A.enter.rsp; have a6 := A.enter.takes
  have hs := E.stackAt; have hsl := A.enter.slot; have small := H.small RSP; have big := E.above; have small0 := E.small RSP
  have fit : ∀ {may : Nat → Bool} {B n : Nat}, Handed ctx s0 may (st.reg RSP) B n → B + n ≤ M64 ∧
      (B + n ≤ entry.reg RSP - c.stackAt entry ∨ entry.reg RSP + c.slot ≤ B) := fun h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [a5] <;> exact ⟨by omega, by omega⟩
  have may : ∀ {f : Nat → Bool} {B n y : Nat}, (∀ y, ctx.contract.inFrame s0 y = true → f y = true) → Handed ctx s0 f (st.reg RSP) B n → B ≤ y → y < B + n → f y = true := fun hf h y1 y2 => by
    rcases h with ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · exact hf _ (by simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega)
    · exact h3 _ y1 y2
  have rd : ∀ y, ctx.contract.inFrame s0 y = true → (ctx.contract.perm s0).read y = true := fun y h => by simp only [Contract.perm, h, Bool.true_or]
  have wr : ∀ y, ctx.contract.inFrame s0 y = true → (ctx.contract.perm s0).write y = true := fun y h => by simp only [Contract.perm, h, Bool.true_or]
  refine ⟨⟨A.enter.rip, A.enter.small, by rw [a5]; omega, by rw [a5]; omega, hq, fun r l m => fit (regions r l m),
    fun x r n m => ⟨(fit (outs x r n m)).1, (fit (outs x r n m)).2, apart x r n m⟩, outs1,
    each_bounds_sound A.enter H c.bounds hbounds, A.extra.atLeast, A.enter.aligned, A.extra.preLines, A.extra.aligns, A.extra.disjoint, A.extra.regBounds⟩, fun a ha => ?_, fun a ha => ?_⟩
  · simp only [Contract.perm, Contract.inFrame, Contract.inInout, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, a5] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact rd a (by simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega)
    · by_cases g : a < s0.reg RSP
      · exact rd a (by simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega)
      · simp only [Contract.perm, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; left; right; omega
    · obtain ⟨⟨r, l⟩, m, h⟩ := List.any_eq_true.mp ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact may rd (regions r l m) h.1 h.2
    · obtain ⟨⟨x, r, n⟩, m, h⟩ := List.any_eq_true.mp ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact may rd (inouts x r n m) h.1 h.2
  · simp only [Contract.perm, Contract.inFrame, Contract.inOut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, a5] at ha
    rcases ha with ha | ha
    · exact wr a (by simp only [Contract.inFrame, Bool.and_eq_true, decide_eq_true_eq]; omega)
    · obtain ⟨⟨x, r, n⟩, m, h⟩ := List.any_eq_true.mp ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact may wr (outs x r n m) h.1 h.2

/-- What a contract says of a state in which its function returns, with the stack pointer at `top`. `Contract.post` says this of the place just
above the address to come back to; a tail call is looked at with the stack pointer where this function has it. -/
def Contract.leaves (c : Contract) (defs : List Def) (s s' : State) (top : Nat) : Prop :=
  s'.rip = c.backTo s ∧ s'.reg RSP = top ∧
  (∀ r ∈ c.keeps, s'.reg r = s.reg r) ∧
  (∀ a, c.inFrame s a = false → c.inOut s a = false → s'.mem a = s.mem a) ∧
  (∀ e, c.returns = some e → Value defs (c.env s) e (.int (s'.reg c.retReg))) ∧
  (∀ r, s'.reg r < M64) ∧
  (∀ e ∈ c.ensures, e.holds c defs s s') ∧
  (∀ r ∈ c.keepsVec, s'.vec r = s.vec r) ∧
  c.retRange.contains (s'.reg c.retReg) ∧
  (∀ x off sz b, (x, off, sz, b) ∈ c.outBounds →
    ∀ r n, (x, r, n) ∈ c.outs → off + sz ≤ n → load s'.mem (s.reg r + off) sz < b) ∧
  (∀ e ∈ c.postFacts, Asserts defs (c.postEnv s s') e)

/-- A bound that a called function's contract states of its array, placed where the array lies, is so of what the called function leaves there. -/
theorem Contract.leaves.boundsAt {c : Contract} {defs : List Def} {s s' : State} {top : Nat} (h : c.leaves defs s s' top) {run : String} {r n : Nat} (ho : c.outs = [(run, r, n)])
    {lo o : Int} {m b : Nat} (hb : (o, m, b) ∈ c.boundsAt lo) : ∃ k : Nat, o = lo + k ∧ load s'.mem (s.reg r + k) m < b := by
  unfold Contract.boundsAt at hb
  rw [ho] at hb
  dsimp only at hb
  obtain ⟨⟨x, k, size, bd⟩, hb', e⟩ := List.mem_filterMap.mp hb
  dsimp only at e
  split at e
  · next hk =>
    injection e with e; injection e with e1 e; injection e with e2 e3; subst e1 e2 e3
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    obtain ⟨rfl, fit⟩ := hk
    exact ⟨k, rfl, h.2.2.2.2.2.2.2.2.2.1 x k size bd hb' r n (by rw [ho]; exact List.mem_cons_self ..) fit⟩
  · cases e

theorem Contract.leaves_of_post {c : Contract} {defs : List Def} {s s' : State} (h : c.post defs s s') {top : Nat} (ht : s.reg RSP + c.slot = top) : c.leaves defs s s' top := ht ▸ h

theorem Contract.leaves_at {c : Contract} {defs : List Def} {s s' : State} (h : c.post defs s s') {top : Nat} (ht : top < M64) : c.leaves defs s (setReg s' RSP top) top := by
  obtain ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have ret : (setReg s' RSP top).reg c.retReg = s'.reg c.retReg := ite_eq_right (retReg_spec c).2.1
  have env : c.envAfter s (setReg s' RSP top) = c.envAfter s s' := by unfold Contract.envAfter; rw [ret]
  have envP : c.postEnv s (setReg s' RSP top) = c.postEnv s s' := by unfold Contract.postEnv; rw [ret]
  refine ⟨h1, ?_, fun r hr => ?_, h4, fun e he => by rw [ret]; exact h5 e he, fun r => ?_, fun e he => ?_, h8, by rw [ret]; exact h9, h10, by rw [envP]; exact h11⟩
  · show (if RSP = RSP then top % M64 else s'.reg RSP) = top
    rw [ite_eq_left rfl, Nat.mod_eq_of_lt ht]
  · rw [← h3 r hr]; exact ite_eq_right (keeps_spec hr).2.1
  · show (if r = RSP then top % M64 else s'.reg r) < M64
    split
    · exact Nat.mod_lt _ (by decide)
    · exact h6 r
  · unfold Ensure.holds; rw [env]; exact h7 e he

/-- What is so when the called function has returned, but for what it wrote for this one: `beforeWrites` has the old bytes there. -/
theorem AtCall.after {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ : Nat → Int} {s : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) {s2 : State} (post : c.leaves ctx.defs entry s2 (st.reg RSP)) :
    Holds ctx s0 (afterRho c.regs s.nvars ρ s2) (s.afterCall c sp) (beforeWrites c entry st s2) := by
  obtain ⟨_, prsp, psaved, pmem, _, psmall, _, pvec, _⟩ := post
  have a4 := A.slot
  refine afterCall_holds (s2 := beforeWrites c entry st s2) E c (d + c.stackAt entry) A.enter.regs H wf A.here A.low A.le (fun r hr hc => ?_) psmall (fun a ha => ?_)
      fun r hr => (pvec r hr).trans (congrFun A.enter.vec r)
  · show s2.reg r = st.reg r
    by_cases h4 : r = RSP
    · rw [h4, prsp]
    · have hmemr : r ∈ c.keeps := kept_of_not_scratch (A.enter.regs ▸ hr) h4 hc
      rw [psaved r hmemr, A.enter.reg r (callKeeps h4 (keeps_spec hmemr).2.2)]
  · simp only [beforeWrites]
    split
    · rfl
    next hn => rw [pmem a (A.inFrame a ha) (by simpa using hn)]; exact A.enter.mem A.slot a (by omega)

/-- The marks when the called function has returned, but for those of what it wrote for this one. `t`: what the rule makes of the state before it writes that down. -/
theorem AtCall.marks {ctx : Ctx} {p q : Program} {s0 : State} (E : Setting ctx p s0) {ρ ρ' : Nat → Int} {s t : Sym} {st : State} {c : Contract} {d : Nat} {entry : State} {sp : Int} (A : AtCall ctx q s0 ρ s st c d entry sp)
    (H : Holds ctx s0 ρ s st) (wf : WF ctx s) (ag : Agree s.nvars ρ ρ') (ht : t.shape = (s.afterCall c sp).shape) {m m' : Nat → Bool}
    (hm : ∀ x, c.inFrame entry x = false → c.inOut entry x = false → m x = false → m' x = false) (Mm : MemMarksOk ctx s0 ρ s.mem m) :
    MemMarksOk ctx s0 ρ' t.mem fun x => if c.inOut entry x then m x else m' x := by
  refine MemMarksOk.carry ht (afterCall_wf wf c A.enter.regs sp) (Agree.refl _ _) (MemMarksOk.forgetBelow E (H.agree wf ag).pieces (fun a x hi hx h => ?_) (Mm.agree (fun p hp => ⟨(wf.pieces p hp).lo, (wf.pieces p hp).len⟩) ag))
  cases ho : c.inOut entry (a.addr ctx s0 x) with
  | true => exact h
  | false => exact hm _ (A.inFrame _ (E.above_call A.here A.low A.le hi hx)) ho h

/-- What each rule for a call shows of the machine at the call: the address to come back to can be written; the state in which the called function
starts is one that its contract's caller has seen to; what the called function may touch, this function may touch; and of every state in which the
contract lets it return, what the verifier holds after the call (`s'`) is so. -/
abbrev CallTaken (ctx : Ctx) (q : Program) (s0 : State) (ρ : Nat → Int) (s : Sym) (st : State) (c : Contract) (quiet : Bool) (d : Nat) (entry : State) (s' : Sym) : Prop :=
  d ≤ st.reg RSP ∧ allowed (ctx.contract.perm s0).write (st.reg RSP - d) d = true ∧
    c.pre q entry ∧
    (∀ a, (c.perm entry).read a = true → (ctx.contract.perm s0).read a = true) ∧
    (∀ a, (c.perm entry).write a = true → (ctx.contract.perm s0).write a = true) ∧
    ∀ s2, c.leaves ctx.defs entry s2 (st.reg RSP) → ∃ ρ', Carried ctx s0 ρ s ρ' s' s2 ∧ CallMarkEffect ctx s0 c quiet entry ρ s ρ' s'

/-- A step before the call that changes nothing of the machine, nor of what the marks depend on. -/
theorem CallTaken.before {ctx : Ctx} {q : Program} {s0 : State} {ρ ρ1 : Nat → Int} {s s1 s' : Sym} {st : State} {c : Contract} {quiet : Bool} {d : Nat} {entry : State}
    (h : CallTaken ctx q s0 ρ1 s1 st c quiet d entry s') (C : Carried ctx s0 ρ s ρ1 s1 st) (wf : WF ctx s) (hs : s1.shape = s.shape) : CallTaken ctx q s0 ρ s st c quiet d entry s' := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  refine ⟨g1, g2, g3, g4, g5, fun s2 post => ?_⟩
  obtain ⟨ρ', C', marks⟩ := g6 s2 post
  exact ⟨ρ', C.then C', fun m m' hm hq Mm => marks m m' hm hq (MemMarksOk.carry hs wf C.agree Mm)⟩

/-- **A call that writes nothing.** If the verifier has gone through such a call, then of the machine at the call: the
address to come back to can be written; the state the called function starts in is one its contract's
caller has seen to; what the called function may touch, this function may touch; and of every state the
contract lets it return in, what the verifier holds after the call is so, at the next instruction. -/
theorem symCallPlain_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract} {quiet : Bool}
    {items rest : Items} {ρ : Nat → Int} {st : State}
    (h : symCallPlain ctx s c items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    (hio : c.inouts = []) (ho : c.outs = [])
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c quiet d entry s' := by
  cases hsp : s.sp with
  | none => simp only [symCallPlain, hsp] at h; exact (refuse_ok h).elim
  | some sp =>
    simp only [symCallPlain, hsp] at h
    cases henv : calleeEnv ctx c true s c.args c.argRegs with
    | none => simp only [henv] at h; exact (refuse_ok h).elim
    | some env_s1 =>
      obtain ⟨env, s1⟩ := env_s1
      simp only [henv] at h
      obtain ⟨_, _, hbounds, hret'⟩ := V.bind_ok h
      have A0 := atCall E H hsp W X
      obtain ⟨hreg1, hmem1, hsh1, hregs1, ρ1, c1, eb1, ev1, es1⟩ := calleeEnv_sound E c.args c.argRegs A0.entered H wf (fun _ m => m) henv
      have hsp1 : s1.sp = some sp := by unfold Sym.sp; rw [hreg1]; exact hsp
      have A := atCall E c1.holds hsp1 W X
      have here : ∀ sp', s.sp = some sp' → (st.reg RSP : Int) = s0.reg RSP + sp' := fun sp' h' => by rw [hsp] at h'; injection h' with h'; exact h' ▸ A0.here
      obtain ⟨pre, read, write⟩ := A.pre E c1.holds hq hbounds (fun r l m => (hregs1 r l m).handed E here) (fun x r n m => by rw [hio] at m; cases m)
        (fun x r n m => by rw [ho] at m; cases m) (by rw [ho]; exact List.Pairwise.nil) (fun x r n m => by rw [ho] at m; cases m)
      refine ⟨A.slot, A.writeSlot E, pre, read, write, fun s2 post => ?_⟩
      have Hafter := A.after E c1.holds c1.wf post
      have none_ : ∀ x, c.inOut entry x = false := fun x => by simp [Contract.inOut, ho]
      have eq : beforeWrites c entry st s2 = s2 := by simp [beforeWrites, none_]
      obtain ⟨_, _, _, _, pret, _, _, _, pretb, _⟩ := post
      obtain ⟨τ, carry, _⟩ := assumeCallRet_sound E hret' c1.holds c1.wf A.entered
        (fun _ he => by injection he with he; subst he; exact ⟨eb1, ev1, es1⟩)
        Hafter (afterCall_wf c1.wf c W.regs sp)
        (afterRho_agree c.regs s1.nvars ρ1 s2) (by simp only [Sym.afterCall]; omega) (Ext.refl _)
        (afterRho_new c.regs s1.nvars ρ1 s2 (retReg_spec c).1) rfl pret pretb
      rw [eq] at carry
      refine ⟨τ, ⟨Agree.trans c1.mono c1.agree carry.agree, Nat.le_trans c1.mono carry.mono, carry.holds, carry.wf, c1.ext.trans carry.ext⟩, fun m m' hm _ Mm => ?_⟩
      have hmarks := A.marks E c1.holds c1.wf carry.agree (assumeCallRet_shape hret') hm (Mm.carry hsh1 wf c1.agree)
      simpa only [none_, Bool.false_eq_true, if_false] using hmarks

/-- What `listMapOption` gives comes of the things of the list. -/
theorem listMapOption_mem {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, listMapOption f as = some bs → ∀ b ∈ bs, ∃ a ∈ as, f a = some b
  | [], _, h, b, m => by simp only [listMapOption, Option.some.injEq] at h; subst h; cases m
  | a :: as, bs, h, b, m => by
    simp only [listMapOption] at h
    cases h1 : f a with
    | none => simp [h1] at h
    | some b1 =>
      cases h2 : listMapOption f as with
      | none => simp [h1, h2] at h
      | some bs1 =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨a, List.mem_cons_self .., h1⟩
        · obtain ⟨a', m', e⟩ := listMapOption_mem h2 b m; exact ⟨a', List.mem_cons_of_mem _ m', e⟩

/-- An expression that is a number of the text has that number as its value. -/
theorem value_num {defs : List Def} {env : List (String × Val)} {k a : Int} (h : Value defs env (.num k) (.int a)) : a = k := by
  obtain ⟨fuel, hf⟩ := h
  cases fuel with
  | zero => simp [evalSpec] at hf
  | succ f =>
    simp only [evalSpec] at hf
    split at hf
    · injection hf with hf; injection hf with hf; exact hf.symm
    · cases hf

/-- The `m` bytes from byte `o` on, of an array of `n` bytes, are what `e` promises. -/
structure PartOf (c : Contract) (run : String) (n o m : Nat) (e : Ensure) : Prop where
  mem : e ∈ c.ensures
  run : e.run = run
  lo : e.lo = .num (o : Int)
  hi : e.hi = .num ((o + m : Nat) : Int)
  pos : 0 < m
  fit : o + m ≤ n

theorem Ensure.part_spec {e : Ensure} {o m : Nat} (h : e.part = some (o, m)) : e.lo = .num (o : Int) ∧ e.hi = .num ((o + m : Nat) : Int) ∧ 0 < m := by
  unfold Ensure.part at h
  split at h
  · next a b h1 h2 =>
    split at h
    · injection h with h; injection h with e1 e2; subst e1 e2
      exact ⟨h1, by rw [h2, show a + (b - a) = b by omega]; rfl, by omega⟩
    · cases h
  · cases h

theorem Contract.writes_spec {c : Contract} {r n : Nat} {parts : List (Nat × Nat × Ensure)} (h : c.writes = some (r, n, parts)) :
    ∃ run, c.outs = [(run, r, n)] ∧ c.result = none ∧ 0 < n ∧ ∀ o m e, (o, m, e) ∈ parts → PartOf c run n o m e := by
  unfold Contract.writes at h
  split at h
  · next run r' n' ho =>
    dsimp only at h
    split at h
    · next hc =>
      obtain ⟨ps, hp, e⟩ := Option.map_eq_some_iff.mp h
      injection e with e1 e; injection e with e2 e3; subst e1 e2 e3
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
      refine ⟨run, ho, hc.1, hc.2, fun o m e hm => ?_⟩
      obtain ⟨e', me, he⟩ := listMapOption_mem hp _ hm
      obtain ⟨⟨o', m'⟩, hpt, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · next hc2 =>
        injection he with he; injection he with e1 he; injection he with e2 e3; subst e1 e2 e3
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
        obtain ⟨l, h, p⟩ := Ensure.part_spec hpt
        exact ⟨me, hc2.1, l, h, p, hc2.2⟩
      · cases he
    · cases h
  · cases h

/-- What the contract promises of a part is what memory holds there when the function has returned. -/
theorem PartOf.value {c : Contract} {run : String} {r n o m : Nat} {e : Ensure} (P : PartOf c run n o m e) (ho : c.outs = [(run, r, n)]) (hr : c.result = none) {defs : List Def} {s s' : State}
    (h : ∀ e ∈ c.ensures, e.holds c defs s s') : Value defs (c.env s) e.value (.bytes ((List.range m).map fun k => (s'.mem (s.reg r + o + k)).val)) := by
  obtain ⟨ra, na, aa, ba, la, hma, hloa, hhia, hvala, _, hlena, _, hb⟩ := h e P.mem
  rw [ho, List.mem_singleton] at hma; injection hma with _ hma; injection hma with e1 e2; subst e1 e2
  rw [P.lo] at hloa; rw [P.hi] at hhia
  have ha := value_num hloa; have hb' := value_num hhia
  subst ha hb'
  have : la = (List.range m).map fun k => (s'.mem (s.reg ra + o + k)).val := by
    apply List.ext_getElem (by rw [List.length_map, List.length_range]; omega)
    intro k h1 _
    have := hb k h1
    rw [Int.toNat_natCast] at this
    rw [List.getElem_map, List.getElem_range, this]
  rw [← this]
  simpa only [Contract.envAfter, hr] using hvala

theorem ofAll_spec {n : Nat} {parts : List (Nat × Nat × Ensure)} {e : Ensure} (h : ofAll n parts = some e) : parts = [(0, n, e)] := by
  unfold ofAll at h
  split at h
  · split at h
    · next hm => injection h with h; subst hm h; rfl
    · cases h
  · cases h

theorem inoutsIn_sublist : ∀ (args : List (String × Kind)) (regs : List Nat), (inoutsIn args regs).Sublist (outsIn args regs)
  | [], _ => by simp only [inoutsIn, outsIn]; exact List.Sublist.slnil
  | _ :: _, [] => by simp only [inoutsIn, outsIn]; exact List.Sublist.slnil
  | (_, k) :: args, _ :: regs => by
    have ih := inoutsIn_sublist args regs
    cases k with
    | inout _ => simp only [inoutsIn, outsIn]; exact ih.cons_cons _
    | out _ => simp only [inoutsIn, outsIn]; exact ih.cons _
    | _ => simp only [inoutsIn, outsIn]; exact ih

/-- A function that writes one array reads it too, or not. -/
theorem Contract.inouts_of {c : Contract} {x : String × Nat × Nat} (h : c.outs = [x]) : c.inouts = [] ∨ c.inouts = [x] := by
  have sub : c.inouts.Sublist [x] := h ▸ inoutsIn_sublist c.args c.argRegs
  generalize c.inouts = l at sub
  cases sub with
  | cons _ h => exact Or.inl (List.sublist_nil.mp h)
  | cons_cons _ h => exact Or.inr (by rw [List.sublist_nil.mp h])

theorem frameReadDisjoint_sound {c : Contract} {s : Sym} {cw : Int} {n : Nat}
    (h : frameReadDisjoint c s cw n = true) {ri ni : Nat} {li : RegionLen} {cf : Int}
    (hm : (ri, li) ∈ c.regions) (hci : li.constIn s = some ni) (hfa : frameAt s ri = some cf) :
    cf + (ni : Int) ≤ cw ∨ cw + (n : Int) ≤ cf := by
  unfold frameReadDisjoint at h
  have hall := List.all_eq_true.mp h (ri, li) hm
  simp only [hci, hfa, Bool.or_eq_true, decide_eq_true_eq] at hall
  exact hall

/-- What a call's array is, and where: `n` bytes of an area from the place `lo` on, which this function may write, and may read if the called one does. -/
structure Given (ctx : Ctx) (c : Contract) (s : Sym) (sp : Int) (r n : Nat) (parts : List (Nat × Nat × Ensure)) (a : Area) (lo : Int) : Prop where
  writes : c.writes = some (r, n, parts)
  top : s.sp = some sp
  place : arrayPlace ctx s sp r n = some (a, lo)
  reads : c.inouts ≠ [] → a.readable ctx = true
  apart : a = .frame → frameReadDisjoint c s lo n = true

/-- **A call of a function that writes one array, and may read it**, where what it is given is known as values. -/
theorem symCallArray_sound {ctx : Ctx} {p : Program} {s0 : State} (E : Setting ctx p s0) {s s' : Sym} {c : Contract} {quiet : Bool} {sp : Int}
    {r n : Nat} {parts : List (Nat × Nat × Ensure)} {a : Area} {lo : Int} {items rest : Items} {ρ : Nat → Int} {st : State}
    (G : Given ctx c s sp r n parts a lo) (h : symCallArray ctx s c n parts a lo quiet items = .ok (s', rest)) (H : Holds ctx s0 ρ s st) (wf : WF ctx s)
    {q : Program} (hq : q.fits) {d : Nat} {entry : State} (W : Enter ctx q s0 st c d entry) (X : CallExtra ctx s0 st c d entry) :
    CallTaken ctx q s0 ρ s st c quiet d entry s' := by
  obtain ⟨hwr, hsp, hpl, hrd, hdis⟩ := G
  obtain ⟨run, ho, hres, hnpos, hparts⟩ := Contract.writes_spec hwr
  obtain ⟨hat, htgt⟩ := arrayPlace_spec hpl
  have hro : r ∈ c.argRegs := outsIn_mem c.args c.argRegs run r n (show (run, r, n) ∈ c.outs by rw [ho]; exact List.mem_cons_self ..)
  have hio := Contract.inouts_of ho
  unfold symCallArray at h
  cases henv : calleeEnv ctx c true s c.args c.argRegs with
  | none => simp only [hsp, henv] at h; exact (refuse_ok h).elim
  | some env_s1 =>
    obtain ⟨env, s1⟩ := env_s1
    simp only [hsp, henv] at h
    obtain ⟨_, _, hbounds, h⟩ := V.bind_ok h
    obtain ⟨t, _, hret', hprom⟩ := V.bind_ok h
    have A0 := atCall E H hsp W X
    obtain ⟨hreg1, hmem1, hsh1, hregs1, ρ0, c0, eb0, ev0, es0⟩ := calleeEnv_sound E c.args c.argRegs A0.entered H wf (fun _ m => m) henv
    have hsp1 : s1.sp = some sp := by unfold Sym.sp; rw [hreg1]; exact hsp
    have A := atCall E c0.holds hsp1 W X
    have a1 := A.here; have a2 := A.le; have a3 := A.low; have hs := E.stackAt
    have here : ∀ sp', s.sp = some sp' → (st.reg RSP : Int) = s0.reg RSP + sp' := fun sp' h' => by rw [hsp] at h'; injection h' with h'; exact h' ▸ A0.here
    -- where the array lies
    have hin : ∀ k : Nat, k < n → a.inside ctx s0 (lo + k) := fun k hk => by
      cases a with
      | out w => obtain ⟨nm, r0, size, hw, l0, l1, _⟩ := htgt; exact ⟨nm, r0, size, hw, by omega, by omega⟩
      | frame => obtain ⟨_, h1, h2⟩ := htgt; exact ⟨by omega, by omega⟩
    have i0 : a.inside ctx s0 lo := by have := hin 0 hnpos; rwa [Int.ofNat_zero, Int.add_zero] at this
    have hro_eq : entry.reg r = a.addr ctx s0 lo := by
      have h1 := A0.entered.reg r hro
      have h2 := hat H.entry
      have h3 := (E.addr i0).1
      omega
    have add : ∀ k : Nat, a.addr ctx s0 (lo + k) = a.addr ctx s0 lo + k := fun k => E.addr_add i0
    have hcout : ∀ x, c.inOut entry x = true ↔ a.addr ctx s0 lo ≤ x ∧ x < a.addr ctx s0 lo + n := fun x => by simp [Contract.inOut, ho, hro_eq]
    have outside : ∀ {x}, (∀ k : Nat, k < n → x ≠ a.addr ctx s0 (lo + k)) → c.inOut entry x = false := fun {x} hx => by
      cases hc : c.inOut entry x with
      | false => rfl
      | true =>
        obtain ⟨h1, h2⟩ := (hcout x).mp hc
        exact absurd (by rw [add]; omega) (hx (x - a.addr ctx s0 lo) (by omega))
    have base : (a.addr ctx s0 lo : Int) = a.base ctx s0 + lo := (E.addr i0).1
    have handed : Handed ctx s0 (ctx.contract.perm s0).write (st.reg RSP) (a.addr ctx s0 lo) n ∧
        (c.inouts ≠ [] → Handed ctx s0 (ctx.contract.perm s0).read (st.reg RSP) (a.addr ctx s0 lo) n) := by
      cases a with
      | out w =>
        obtain ⟨nm, r0, size, hw, l0, l1, _⟩ := htgt
        simp only [Area.base, hw] at base
        exact ⟨Handed.out E (List.mem_of_getElem? hw) (by omega) (by omega), fun hne => Handed.inout E hw (readable_inout hw (hrd hne)) (by omega) (by omega)⟩
      | frame =>
        obtain ⟨_, h1, h2⟩ := htgt
        simp only [Area.base] at base
        exact ⟨Or.inl ⟨by omega, by omega, hnpos⟩, fun _ => Or.inl ⟨by omega, by omega, hnpos⟩⟩
    have single : ∀ {x r' m}, (x, r', m) ∈ c.outs → r' = r ∧ m = n := fun {x r' m} hm => by
      rw [ho, List.mem_singleton] at hm; injection hm with _ hm; injection hm with h1 h2; exact ⟨h1, h2⟩
    obtain ⟨pre, read, write⟩ := A.pre E c0.holds hq hbounds (fun r l m => (hregs1 r l m).handed E here)
      (fun x r' m hm => by
        rcases hio with hio | hio
        · rw [hio] at hm; cases hm
        · have ne : c.inouts ≠ [] := by rw [hio]; exact List.cons_ne_nil _ _
          rw [hio, List.mem_singleton] at hm; injection hm with _ hm; injection hm with h1 h2; subst h1 h2; rw [hro_eq]; exact handed.2 ne)
      (fun x r' m hm => by obtain ⟨rfl, rfl⟩ := single hm; rw [hro_eq]; exact handed.1)
      (by rw [ho]; exact List.pairwise_singleton _ _)
      (fun x r1 m hm r' l m' => by
        obtain ⟨rfl, rfl⟩ := single hm
        rw [hro_eq]
        rcases hregs1 r' l m' with ⟨b0, l0, hreg, low, high⟩ | ⟨cnt, cw, sp', hci, hlv, h0, h1, h2, _, hfa, h4⟩ | ⟨cnt, w', nm', r0', _, hlv, hw', _, hsafe, h1⟩
        · cases a with
          | out w =>
            obtain ⟨nm, r0, size, hw, l0, l1, _⟩ := htgt
            simp only [Area.base, hw] at base
            have := E.outRegion (List.mem_of_getElem? hw) hreg; omega
          | frame =>
            obtain ⟨_, h1, h2⟩ := htgt
            simp only [Area.base] at base
            have := (E.regionAt hreg).2; omega
        · rw [hlv]
          rw [hsp] at h0; injection h0 with h0
          cases a with
          | out w =>
            obtain ⟨nm, r0, size, hw, l0, l1, _⟩ := htgt
            simp only [Area.base, hw] at base
            have := (E.outAt (List.mem_of_getElem? hw)).2; omega
          | frame =>
            simp only [Area.base] at base
            have := frameReadDisjoint_sound (hdis rfl) m' hci hfa
            omega
        · rw [hlv, h1]
          cases a with
          | out w =>
            obtain ⟨nm, r0, size, hw, l0, l1, off, hf⟩ := htgt
            simp only [Area.base, hw] at base
            have hall := List.all_eq_true.mp hsafe (run, r1, m) (by rw [ho]; exact List.mem_cons_self ..)
            have ne : w ≠ w' := by simpa only [hf, bne_iff_ne, ne_eq] using hall
            have := E.outOut hw hw' ne; omega
          | frame =>
            obtain ⟨_, h1, h2⟩ := htgt
            simp only [Area.base] at base
            have := (E.outAt (List.mem_of_getElem? hw')).2; omega)
    refine ⟨A.slot, A.writeSlot E, pre, read, write, fun s2 post => ?_⟩
    have Hafter := A.after E c0.holds c0.wf post
    have below : ∀ o m b, (o, m, b) ∈ c.boundsAt lo → load s2.mem (a.addr ctx s0 o) m < b := fun o m b hb => by
      obtain ⟨k, rfl, lt⟩ := post.boundsAt ho hb; rw [add, ← hro_eq]; exact lt
    obtain ⟨_, _, _, _, pret, _, written, _, pretb, _⟩ := post
    obtain ⟨ρ1, c1, _⟩ := assumeCallRet_sound E hret' c0.holds c0.wf A.entered
      (fun _ he => by injection he with he; subst he; exact ⟨eb0, ev0, es0⟩)
      Hafter (afterCall_wf c0.wf c W.regs sp)
      (afterRho_agree c.regs s1.nvars ρ0 s2) (by simp only [Sym.afterCall]; omega) (Ext.refl _)
      (afterRho_new c.regs s1.nvars ρ0 s2 (retReg_spec c).1) rfl pret pretb
    have eb1 := eb0.mono c1.mono
    have hv1 := ev0.agree eb0 c1.agree
    -- what is promised of each part
    have says : ∀ o m e, (o, m, e) ∈ parts → o + m ≤ n ∧ Value ctx.defs (semEnv ctx s0 ρ1 env) e.value (.bytes ((List.range m).map fun k => (s2.mem (a.addr ctx s0 lo + o + k)).val)) := fun o m e me => by
      have P := hparts o m e me
      exact ⟨P.fit, by rw [← semEnv_agree eb0 c1.agree, es0, ← hro_eq]; exact P.value ho hres written⟩
    -- the marks of the array, where what it writes may show
    have low : ∀ {m m' : Nat → Bool}, (quiet = true → ∀ x, c.inFrame entry x = false → c.inOut entry x = true → m' x = false) → quiet = true → ∀ k : Nat, k < n → m' (a.addr ctx s0 (lo + k)) = false :=
      fun hc hq k hk => hc hq _ (A.inFrame _ (E.above_call A.here A.low A.le (hin k hk) fun ha => by subst ha; have := htgt.2.1; omega)) ((hcout _).mpr (by rw [add]; omega))
    have before : ∀ {m m' : Nat → Bool}, (∀ x, c.inFrame entry x = false → c.inOut entry x = false → m x = false → m' x = false) → MemMarksOk ctx s0 ρ s.mem m → ∀ ρ' : Nat → Int, Agree t.nvars ρ1 ρ' →
        ∀ t' : Sym, t'.shape = t.shape → MemMarksOk ctx s0 ρ' t'.mem fun x => if c.inOut entry x then m x else m' x :=
      fun hm Mm ρ' ag t' ht => A.marks E c0.holds c0.wf (Agree.trans c1.mono c1.agree ag) (ht.trans (assumeCallRet_shape hret')) hm (Mm.carry hsh1 wf c0.agree)
    cases hall : ofAll n parts with
    | some e =>
      simp only [hall] at hprom
      have := (says 0 n e (by rw [ofAll_spec hall]; exact List.mem_singleton_self _)).2
      obtain ⟨ρ2, c2, marks⟩ := promised_sound E hprom c1.holds c1.wf eb1 hv1 hin add this (fun y hy => by simp [outside hy]) below
      exact ⟨ρ2, (c0.then c1).then c2, fun m m' hm hc Mm => marks _ m' (fun y hy => by simp [outside hy]) (low (m := m) hc) (before hm Mm)⟩
    | none =>
      simp only [hall] at hprom
      obtain ⟨final, wf2, marks0⟩ := wrote_piece E (st := s2) (says := []) (bounds := c.boundsAt lo) (quiet := false) c1.holds c1.wf hin (fun y hy => by simp [beforeWrites, outside hy]) below nofun
      obtain ⟨ρ2, c2, marks⟩ := promisedParts_sound E hin add below parts hprom final wf2 eb1 hv1 says
      have ch : Carried ctx s0 ρ0 s1 ρ1 (t.hide c a lo n) s2 := ⟨c1.agree, c1.mono, final, wf2, c1.ext⟩
      refine ⟨ρ2, (c0.then ch).then c2, fun m m' hm hc Mm => ?_⟩
      exact marks m' (low (m := m) hc) (marks0 _ m' (fun y hy => by simp [outside hy]) nofun (before hm Mm ρ1 (Agree.refl _ _) t rfl))

end Ode
