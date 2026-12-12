import SoundTop

/-! A caller may import one operation of a package without importing
its helpers. Each side has its own definitions. The world of programs
and read-only pieces are common. All conclusions concern decoded jobs. -/
namespace Selected
open Ode

/-- The supplier proves the postcondition the client needs. Every pair
of entries the client compares must also be compared by the supplier. -/
structure Reading (c : Contract) (supplier client : List Def) : Prop where
  post : ∀ s t, c.post supplier s t → c.post client s t
  compare : ∀ a b, c.traceAgree client a b → c.traceAgree supplier a b

variable {c : Contract} {src dst : List Def}

theorem same (c : Contract) (defs : List Def) : Reading c defs defs :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Reading.trans {middle : List Def} (left : Reading c src middle)
    (right : Reading c middle dst) : Reading c src dst :=
  ⟨fun s t proof => right.post s t (left.post s t proof),
   fun a b pair => left.compare a b (right.compare a b pair)⟩

private def Guards (c : Contract) : Prop :=
  c.stackBitsOk = true ∧ ∀ rh, c.resultHidden = some rh → rh ⊆ c.hidden

private theorem checked {ctx : Ctx} {proof : List Item} (ok : verdict ctx proof = none) :
    Guards ctx.contract := by
  unfold verdict at ok
  cases pass : verdictOne ctx proof with
  | some why => rw [pass] at ok; contradiction
  | none =>
    refine ⟨(verdictOne_ok pass).1, ?_⟩
    intro rh chosen
    cases all : rh.all ctx.contract.hidden.contains with
    | false => simp [pass, chosen, all] at ok
    | true => exact fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp all _ h)

private theorem guards {pieces : List Piece} {defs : List Def}
    {done : List (String × Contract)} {fs : List Fn} (ok : verdictFrom pieces defs done fs = none) :
    ∀ f ∈ fs, Guards f.contract := by
  induction fs generalizing done with
  | nil => simp
  | cons f fs ih =>
    simp only [verdictFrom] at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      next pass =>
        intro g mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact checked pass
        · exact ih ok g later

/-- Narrowing the list for the result pass asks that at least the same
entry registers agree. The values of all arguments stay the same. -/
private theorem more_regs (rh : List String) (sub : rh ⊆ c.hidden) :
    c.cleanAtEntry ⊆ (c.forResult rh).cleanAtEntry := by
  have go : ∀ args regs, cleanIn c args regs ⊆ cleanIn (c.forResult rh) args regs := by
    intro args
    induction args with
    | nil => intro _; exact List.Subset.refl _
    | cons arg args ih =>
      obtain ⟨x, k⟩ := arg
      intro regs
      cases regs with
      | nil => exact List.Subset.refl _
      | cons r rs =>
        intro z atReg
        simp only [cleanIn, List.mem_append] at atReg ⊢
        rcases atReg with first | later
        · left
          cases k <;> try exact first
          change z ∈ (if rh.contains x && !c.isRegionLen x then [] else [r])
          simp at first ⊢
          exact ⟨fun hx => first.1 (sub hx), first.2⟩
        · right; exact ih rs later
  intro r h
  simp only [Contract.cleanAtEntry, forResult_argRegs, List.mem_cons] at h ⊢
  exact h.imp_right (fun m => go c.args c.argRegs m)

private theorem same_env (c : Contract) (rh : List String) (s : State) :
    (c.forResult rh).env s = c.env s := by
  have go : ∀ args regs, envIn (c.forResult rh) s args regs = envIn c s args regs := by
    intro args
    induction args with
    | nil => intro _; rfl
    | cons arg args ih =>
      obtain ⟨x, k⟩ := arg
      intro regs
      cases regs with
      | nil => cases k <;> rfl
      | cons r rs => cases k <;> simp only [envIn, forResult_regOf, ih]
  exact go c.args c.argRegs

/-- The second pass needs no extra hypothesis about the private
mathematics. It compares fewer pairs, with the very same expressions. -/
theorem Reading.result (view : Reading c src dst) {rh : List String} (sub : rh ⊆ c.hidden)
    {a b : State} (ta : (c.forResult rh).traceAgree dst a b) :
    (c.forResult rh).traceAgree src a b := by
  obtain ⟨pc, data, log, sp, back, regs, regions, fixed, expr⟩ := ta
  refine ⟨pc, data, log, sp, back, regs, regions, fixed, ?_⟩
  rw [same_env, same_env] at expr ⊢
  rw [forResult_regions] at regions
  have ordinary : c.traceAgree dst a b := by
    refine ⟨pc, data, log, sp, back, fun r m => regs r (more_regs rh sub m), ?_, ?_, expr⟩
    · intro r l m shownAt
      apply regions r l m
      unfold Contract.hiddenAt at shownAt ⊢
      rw [List.any_eq_false] at shownAt ⊢
      intro x hx
      rw [forResult_regOf]
      exact shownAt x (sub hx)
    · exact fun x r n m out => fixed x r n m (fun h => out (sub h))
  exact (view.compare a b ordinary).2.2.2.2.2.2.2.2

variable {world : List Program} {pieces : List Piece} {p : Program}

private theorem compare_runs (transfer : ∀ a b, c.traceAgree dst a b → c.traceAgree src a b)
    (safe : TraceOk world pieces c src p) : TraceOk world pieces c dst p :=
  fun a b la ca pa lb cb pb ta => safe a b la ca pa lb cb pb (transfer a b ta)

/-- Exactly the premise of the open soundness theorem at one name.
The supplier's list of functions and definitions does not occur here. -/
def Entry (world : List Program) (pieces : List Piece) (defs : List Def)
    (name : String) (c : Contract) : Prop :=
  ∃ q, findProgram world name = some q ∧ q.fits ∧ c.stackBitsOk = true ∧
    Meets world pieces c defs q ∧ TraceOk world pieces c defs q ∧
    ∀ rh, c.resultHidden = some rh → c.result.isSome = true ∧
      TraceOk world pieces (c.forResult rh) defs q

/-- Supply an entry in another party's vocabulary. The supplying
package can itself depend on other operations already established. -/
theorem provide {fs : List Fn} {done : List (String × Contract)}
    (premises : ∀ n d, done.lookup n = some d → Entry world pieces src n d)
    (link : Linked world fs) (ok : verdictFrom pieces src done fs = none)
    {f : Fn} (atF : f ∈ fs) (view : Reading f.contract src dst) :
    Entry world pieces dst f.name f.contract := by
  obtain ⟨q, found, _, fit⟩ := link f atF
  obtain ⟨r, hit, runs, trace, extra⟩ :=
    verdictFrom_trace_sound world pieces src fs done premises link ok f atF
  rw [found] at hit
  cases hit
  obtain ⟨stack, sub⟩ := guards ok f atF
  refine ⟨q, found, fit, stack, ?_, compare_runs view.compare trace, ?_⟩
  · intro s loaded clear legal
    exact runsPlain_mono (view.post s) (runs s loaded clear legal)
  · intro rh policy
    obtain ⟨named, tr⟩ := extra rh policy
    exact ⟨named, compare_runs (fun _ _ => view.result (sub rh policy)) tr⟩

/-- Close the client in any world with a complete supplier. The imports
can omit helpers and need not be in the supplier's verification order. -/
theorem close {suppliers clients : List Fn} {imports : List (String × Contract)}
    (client : verdictFrom pieces dst imports clients = none)
    (supplier : verdictAll pieces src suppliers = none)
    (selected : ∀ name c, imports.lookup name = some c →
      ∃ f ∈ suppliers, f.name = name ∧ f.contract = c ∧ Reading c src dst)
    (providers : Linked world suppliers) (callers : Linked world clients) :
    ∀ f ∈ clients, Entry world pieces dst f.name f.contract := by
  have supplied : ∀ name c, imports.lookup name = some c → Entry world pieces dst name c := by
    intro name c lookup
    obtain ⟨f, m, rfl, rfl, view⟩ := selected name c lookup
    exact provide (done := []) (fun n d h => by simp [List.lookup] at h) providers supplier m view
  intro f m
  exact provide supplied callers client m (same f.contract dst)

end Selected

#print axioms Selected.Reading.trans
#print axioms Selected.Reading.result
#print axioms Selected.provide
#print axioms Selected.close

/-! Two interpretations of the same decoded record. In one dictionary
f(x) = x. In the other f(x) = 0. These are not the same full contract. -/
namespace Selected.Examples
open Ode

def echo : List Def := [⟨"f", ["x"], .name "x"⟩]
def zero : List Def := [⟨"f", ["x"], .num 0⟩]
def app : SExpr := .call "f" (.cons (.name "x") .nil)

def answer : Contract :=
  { args := [("x", .number)], returns := some app, hidden := ["x"], stack := 0, arm64 := true }

def visible : Contract := { answer with returns := none, traceExprs := [app] }

def start (n : Nat) : State :=
  { rip := 4096, zf := false, cf := false,
    reg := fun r => if r = 0 then n else if r = RSP then 2048 else if r = LINK then 3072 else 0,
    mem := fun _ => 0, data := fun _ => 0, vec := fun _ _ => 0 }

def finish : State := { start 1 with rip := 3072 }

/-- Returning one on input one meets just one reading of the record. -/
theorem answers : answer.post echo (start 1) finish ∧ ¬answer.post zero (start 1) finish := by
  constructor
  · refine ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
    · intro e h
      cases h
      exact ⟨2, rfl⟩
    · intro r
      simp only [finish, start, M64]
      repeat' first | split | decide
    all_goals simp [answer]
  · intro h
    have v := h.2.2.2.2.1 app rfl
    have z : Value zero (answer.env (start 1)) app (.int 0) := ⟨2, rfl⟩
    have eq : Val.int 1 = .int 0 := v.unique z
    simp at eq

private theorem together (a b : State) (v : Val) :
    Value zero (visible.env a) app v ↔ Value zero (visible.env b) app v := by
  have constant (s : State) : Value zero (visible.env s) app (.int 0) := ⟨2, rfl⟩
  constructor
  · intro h; rw [h.unique (constant a)]; exact constant b
  · intro h; rw [h.unique (constant b)]; exact constant a

/-- If a trace may depend only on f(x), the two readings ask for
comparisons of different sets of input pairs. -/
theorem different : visible.traceAgree zero (start 0) (start 1) ∧
    ¬visible.traceAgree echo (start 0) (start 1) := by
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro r m
      have only : visible.cleanAtEntry = [RSP] := rfl
      rw [only, List.mem_singleton] at m
      subst r; rfl
    · have empty : visible.regions = [] := rfl
      simp [empty]
    · have empty : visible.fixeds = [] := rfl
      simp [empty]
    · intro e h
      cases List.mem_singleton.mp h
      exact together _ _
  · intro h
    have disagree := h.2.2.2.2.2.2.2.2 app (List.mem_singleton_self _) (.int 0)
    have v := disagree.mp ⟨2, rfl⟩
    have one : Value echo (visible.env (start 1)) app (.int 1) := ⟨2, rfl⟩
    have eq := v.unique one
    simp at eq

/-- The permitted transfer is genuinely directional. -/
theorem direction : Reading visible zero echo ∧ ¬Reading visible echo zero ∧
    ¬Reading answer echo zero := by
  refine ⟨⟨?_, ?_⟩, fun h => different.2 (h.compare _ _ different.1),
    fun h => answers.2 (h.post _ _ answers.1)⟩
  · simp [Contract.post, visible, answer]
  · intro a b h
    obtain ⟨pc, data, log, sp, back, regs, regions, fixed, _⟩ := h
    refine ⟨pc, data, log, sp, back, regs, regions, fixed, ?_⟩
    intro e mem
    cases List.mem_singleton.mp mem
    exact together _ _

/-- Here the ordinary comparison already requires x to be equal. A
purported second pass drops that requirement. The verifier forbids it. -/
def reversed : Contract :=
  { visible with hidden := [], result := some "r", resultHidden := some ["x"] }

theorem subset_matters : Reading reversed echo zero ∧
    (reversed.forResult ["x"]).traceAgree zero (start 0) (start 1) ∧
    ¬(reversed.forResult ["x"]).traceAgree echo (start 0) (start 1) ∧
    ∀ (ctx : Ctx) proof, ctx.contract = reversed → verdict ctx proof ≠ none := by
  refine ⟨⟨?_, ?_⟩, different.1, different.2, ?_⟩
  · simp [Contract.post, reversed, visible, answer]
  · intro a b h
    obtain ⟨pc, data, log, sp, back, regs, regions, fixed, _⟩ := h
    refine ⟨pc, data, log, sp, back, regs, regions, fixed, ?_⟩
    have equal := regs 0 (by decide)
    have env : reversed.env a = reversed.env b := by
      change [("x", Val.int (a.reg 0))] = [("x", Val.int (b.reg 0))]
      rw [equal]
    simp [env]
  · intro ctx proof shape ok
    have h := checked ok
    rw [shape] at h
    have sub : ["x"] ⊆ ([] : List String) := h.2 _ rfl
    exact List.not_mem_nil (sub (List.mem_singleton_self _))

end Selected.Examples

#print axioms Selected.Examples.answers
#print axioms Selected.Examples.different
#print axioms Selected.Examples.direction
#print axioms Selected.Examples.subset_matters
