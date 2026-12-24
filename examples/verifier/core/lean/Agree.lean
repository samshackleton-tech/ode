import Traces
/-!
# Whether both read the same

`meets` and `traces` ask that each instruction of the program is what its operation stands for (`Code`), and that the contract says what the table says. `codeOk` and `says` decide this for a program and a contract at hand.
-/

namespace OdeVerify

open Ode (Expr Stmt Bind Instr Program Piece Contract Def SExpr State Val Value Meets TraceOk regOf)

mutual
  def sameE : Expr → Expr → Bool
    | .number a, .number b => a == b
    | .name a, .name b => a == b
    | .call f as, .call g bs => f == g && sameL as bs
    | _, _ => false
  def sameL : List Expr → List Expr → Bool
    | [], [] => true
    | a :: as, b :: bs => sameE a b && sameL as bs
    | _, _ => false
end

mutual
  theorem sameE_eq : ∀ {a b : Expr}, sameE a b = true → a = b
    | .number _, .number _, h => by simp [sameE] at h; rw [h]
    | .name _, .name _, h => by simp [sameE] at h; rw [h]
    | .call _ _, .call _ _, h => by simp [sameE] at h; rw [h.1, sameL_eq h.2]
    | .number _, .name _, h | .number _, .lane _ _, h | .number _, .call _ _, h | .name _, .number _, h | .name _, .lane _ _, h | .name _, .call _ _, h => by simp [sameE] at h
    | .lane _ _, .number _, h | .lane _ _, .name _, h | .lane _ _, .lane _ _, h | .lane _ _, .call _ _, h => by simp [sameE] at h
    | .call _ _, .number _, h | .call _ _, .name _, h | .call _ _, .lane _ _, h => by simp [sameE] at h
  theorem sameL_eq : ∀ {a b : List Expr}, sameL a b = true → a = b
    | [], [], _ => rfl
    | _ :: _, _ :: _, h => by simp [sameL] at h; rw [sameE_eq h.1, sameL_eq h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [sameL] at h
end

def sameS : Stmt → Stmt → Bool
  | .set a b, .set c d => sameE a c && sameE b d
  | .jump a c, .jump b d => sameE a b && c == d
  | .call a, .call b => sameE a b
  | .callLink a l, .callLink b k => sameE a b && l == k
  | .retLink l, .retLink k => l == k
  | .ret, .ret => true
  | .nothing, .nothing => true
  | _, _ => false

theorem sameS_eq {a b : Stmt} (h : sameS a b = true) : a = b := by
  unfold sameS at h
  split at h
  · simp at h; rw [sameE_eq h.1, sameE_eq h.2]
  · simp at h; rw [sameE_eq h.1, h.2]
  · rw [sameE_eq h]
  · simp at h; rw [sameE_eq h.1, h.2]
  · simp at h; rw [h]
  · rfl
  · rfl
  · cases h

def sameEffect : List Stmt → List Stmt → Bool
  | [], [] => true
  | a :: as, b :: bs => sameS a b && sameEffect as bs
  | _, _ => false

theorem sameEffect_eq : ∀ {a b : List Stmt}, sameEffect a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [sameEffect] at h; rw [sameS_eq h.1, sameEffect_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [sameEffect] at h

def regOk (arm : Bool) (b : Bind) (l : String) (r : Nat) : Bool := (l == "D" || l == "S" || l == "P") && decide (r < 16) && decide (num arm r ≠ 4) && regOf b l == some (num arm r)
def numOk (b : Bind) (l : String) (z : Nat) : Bool := (l == "I" || l == "N") && (b.lookup l).bind Ode.readInt == some (z : Int) && decide (z < W64)

theorem regOk_is {arm : Bool} {b : Bind} {l : String} {r : Nat} (h : regOk arm b l r = true) : Reg arm b l r := by
  simp [regOk] at h; obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨by rcases h1 with (h | h) | h <;> simp [h], h2, h3, h4⟩
theorem numOk_is {b : Bind} {l : String} {z : Nat} (h : numOk b l z = true) : Num b l z := by
  unfold numOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩

/-- What may become of the flags. -/
def endings : List (List Stmt) := [[], [.set (n "zf") (n "unknown"), .set (n "cf") (n "unknown")]]
theorem endings_are {t : List Stmt} (h : t ∈ endings) : Flags t := by simpa [endings, Flags] using h

def letters : List String := ["D", "S", "P"]
def ways2 : List (Nat × String) := [(1, "zf"), (2, "nzf"), (3, "cf"), (4, "nhi"), (5, "hi"), (6, "ncf")]
def ways1 : List (Nat × String × Bool) := [(1, "zf", true), (2, "zf", false), (3, "cf", true), (4, "hi", false), (5, "hi", true), (6, "cf", false)]
def two : List (Nat × String) := [(6, "xor64"), (7, "and64"), (8, "or64"), (27, "add64"), (28, "sub64")]
def one : List (Nat × String) := [(25, "add64"), (26, "sub64")]

/-- Is this the effect of an instruction that the operation `op x y z` stands for? -/
def isIt (arm : Bool) (at' : Nat → Nat) (callee : String) (b : Bind) (op x y z : Nat) (e : List Stmt) : Bool :=
  let is := sameEffect e
  let D := regOk arm b "D" x
  (op == 1 && D && numOk b "I" z && is [.set (n "D") (n "I")]) ||
  (op == 3 && D && regOk arm b "S" y && is [.set (n "D") (n "S")]) ||
  (two.any fun (o, f) => op == o && D && letters.any fun k => regOk arm b k y && letters.any fun l => regOk arm b l z && endings.any fun t => is (.set (n "D") (.call f [n k, n l]) :: t)) ||
  (one.any fun (o, f) => op == o && D && numOk b "I" z && letters.any fun k => regOk arm b k y && endings.any fun t => is (.set (n "D") (.call f [n k, n "I"]) :: t)) ||
  (op == 6 && D && y == z && decide (y < 16) && endings.any fun t => is (.set (n "D") (.number 0) :: t)) ||
  (op == 9 && D && regOk arm b "S" y && ways2.any fun (c, f) => z % 256 == c && letters.any fun l => regOk arm b l (z / 256) && is [.set (n "D") (.call "select" [n f, n "S", n l])]) ||
  (op == 10 && letters.any fun k => regOk arm b k x && letters.any fun l => regOk arm b l y && is [.set (n "zf") (.call "equal" [n k, n l]), .set (n "cf") (.call "below" [n k, n l])]) ||
  (op == 24 && numOk b "I" z && letters.any fun k => regOk arm b k x && is [.set (n "zf") (.call "equal" [n k, n "I"]), .set (n "cf") (.call "below" [n k, n "I"])]) ||
  (op == 12 && !arm && regOk arm b "P" x && is [.set (n "rsp") (.call "sub64" [n "rsp", .number 8]), .set (.call "mem64" [n "rsp", .number 0]) (n "P")]) ||
  (op == 13 && !arm && regOk arm b "P" x && is [.set (n "P") (.call "mem64" [n "rsp", .number 0]), .set (n "rsp") (.call "add64" [n "rsp", .number 8])]) ||
  (op == 14 && arm && regOk arm b "S" x && numOk b "N" (8 * y) && is [.set (.call "mem64" [.call "on16" [n "sp"], n "N"]) (n "S")]) ||
  (op == 15 && arm && D && numOk b "N" (8 * y) && is [.set (n "D") (.call "mem64" [.call "on16" [n "sp"], n "N"])]) ||
  (op == 16 && numOk b "I" (8 * x) && (!arm || x % 2 == 0) && ["D", "sp"].any fun l => regOf b l == some 4 && endings.any fun t => is (.set (n l) (.call "sub64" [n l, n "I"]) :: t)) ||
  (op == 17 && numOk b "I" (8 * x) && (!arm || x % 2 == 0) && ["D", "sp"].any fun l => regOf b l == some 4 && endings.any fun t => is (.set (n l) (.call "add64" [n l, n "I"]) :: t)) ||
  (op == 29 && is [.nothing]) ||
  (op == 22 && numOk b "I" (at' x) && is [.jump (n "I") none]) ||
  (op == 20 && numOk b "I" (at' y) && ways1.any fun (c, f, w) => x == c && is [.jump (n "I") (some (f, w))]) ||
  (op == 18 && !arm && is [.ret]) ||
  (op == 18 && arm && is [.retLink "x30"]) ||
  (op == 23 && !arm && b.lookup "I" == some callee && is [.call (n "I")]) ||
  (op == 23 && arm && b.lookup "I" == some callee && is [.callLink (n "I") "x30"])

theorem isIt_is {arm : Bool} {at' : Nat → Nat} {callee : String} {b : Bind} {op x y z : Nat} {e : List Stmt} (h : isIt arm at' callee b op x y z e = true) : Is arm at' callee b op x y z e := by
  unfold isIt at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    rw [sameEffect_eq h3]; exact .movI (regOk_is h1) (numOk_is h2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    rw [sameEffect_eq h3]; exact .mov (regOk_is h1) (regOk_is h2)
  · obtain ⟨⟨o, f⟩, m1, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    obtain ⟨k, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h2, h⟩ := h
    obtain ⟨l, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h3, h⟩ := h
    obtain ⟨t, m2, h⟩ := List.any_eq_true.mp h
    rw [sameEffect_eq h]; exact .bin (by simpa [two] using m1) (regOk_is h1) (regOk_is h2) (regOk_is h3) (endings_are m2)
  · obtain ⟨⟨o, f⟩, m1, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    obtain ⟨k, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h3, h⟩ := h
    obtain ⟨t, m2, h⟩ := List.any_eq_true.mp h
    rw [sameEffect_eq h]; exact .binI (by simpa [one] using m1) (regOk_is h1) (regOk_is h3) (numOk_is h2) (endings_are m2)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, rfl⟩, h2⟩, h⟩ := h
    obtain ⟨t, m2, h⟩ := List.any_eq_true.mp h
    rw [sameEffect_eq h]; exact .zero (regOk_is h1) h2 (endings_are m2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    obtain ⟨⟨c, f⟩, m1, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h3, h⟩ := h
    obtain ⟨l, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    rw [sameEffect_eq h.2]; exact .select (by rw [h3]; simpa [ways2] using m1) (regOk_is h1) (regOk_is h2) (regOk_is h.1)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨k, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    obtain ⟨l, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    rw [sameEffect_eq h.2]; exact .cmp (regOk_is h1) (regOk_is h.1)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    obtain ⟨k, -, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at h
    rw [sameEffect_eq h.2]; exact .cmpI (regOk_is h.1) (numOk_is h1)
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .push h1 (regOk_is h2)
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .pop h1 (regOk_is h2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .store h1 (regOk_is h2) (numOk_is h3)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .load h1 (regOk_is h2) (numOk_is h3)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    obtain ⟨l, m1, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h3, h⟩ := h
    obtain ⟨t, m2, h⟩ := List.any_eq_true.mp h
    rw [sameEffect_eq h]; exact .down (by simpa using m1) h3 (numOk_is h1) (fun ha => by simpa [ha] using h2) (endings_are m2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    obtain ⟨l, m1, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h3, h⟩ := h
    obtain ⟨t, m2, h⟩ := List.any_eq_true.mp h
    rw [sameEffect_eq h]; exact .up (by simpa using m1) h3 (numOk_is h1) (fun ha => by simpa [ha] using h2) (endings_are m2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [sameEffect_eq h]; exact .nop
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .jump (numOk_is h1)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    obtain ⟨⟨c, f, w⟩, m1, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [sameEffect_eq h.2]; exact .branch (by rw [h.1]; simpa [ways1] using m1) (numOk_is h1)
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .ret h1
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h1⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .retLink h1
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .call h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h⟩ := h
    rw [sameEffect_eq h]; exact .callLink h1 h2

/-- Is `code` what the operations of E stand for? Its instruction k begins at byte `at' k`. -/
def codeOk (E : Fn) (arm : Bool) (code : List (Nat × Instr)) (at' : Nat → Nat) (callee : String) : Bool :=
  E.mach == machine arm && at' 0 == 0 && (List.range E.n).all fun k => match code.lookup (at' k) with
    | none => false
    | some i => i.next == at' (k + 1) && isIt arm at' callee i.bind (E.op k) (E.x k) (E.y k) (E.z k) i.effect && (E.op k != 20 || E.z k == k + 1)

theorem codeOk_is {E : Fn} {arm : Bool} {at' : Nat → Nat} {callee : String} {p : Program} (h : codeOk E arm p.code at' callee = true) : Code E arm p at' callee := by
  unfold codeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have each : ∀ k, k < E.n → ∃ i, p.code.lookup (at' k) = some i ∧ i.next = at' (k + 1) ∧ isIt arm at' callee i.bind (E.op k) (E.x k) (E.y k) (E.z k) i.effect = true ∧ (E.op k = 20 → E.z k = k + 1) := fun k hk => by
    have h := h3 k hk
    split at h
    · cases h
    next i hi =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
      exact ⟨i, hi, h.1.1, h.1.2, fun c => h.2.resolve_left fun d => d c⟩
  refine ⟨h1, h2, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨i, hi, hn, hh, -⟩ := each k hk
    exact ⟨i, by unfold Program.fetch; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact hi, hn, isIt_is hh⟩
  · obtain ⟨i, -, -, -, hz⟩ := each k hk; exact hz

/-! ## The contract -/

/-- An expression that names no parameter. -/
def noNames : SExpr → Bool
  | .num _ => true
  | .nil => true
  | .bin _ a b => noNames a && noNames b
  | .cons a b => noNames a && noNames b
  | .call _ a => noNames a
  | _ => false

theorem same_anywhere (defs : List Def) : ∀ {e : SExpr}, noNames e = true → ∀ (fuel : Nat) (env env' : List (String × Val)),
    Ode.evalSpec defs fuel env e = Ode.evalSpec defs fuel env' e ∧ Ode.evalList (Ode.evalSpec defs fuel env) e = Ode.evalList (Ode.evalSpec defs fuel env') e
  | .num _, _, fuel, _, _ => by cases fuel <;> exact ⟨rfl, rfl⟩
  | .nil, _, fuel, _, _ => by cases fuel <;> exact ⟨rfl, rfl⟩
  | .bin _ a b, h, fuel, env, env' => by
    simp only [noNames, Bool.and_eq_true] at h
    cases fuel with
    | zero => exact ⟨rfl, rfl⟩
    | succ fuel => exact ⟨by simp only [Ode.evalSpec, (same_anywhere defs h.1 fuel env env').1, (same_anywhere defs h.2 fuel env env').1], rfl⟩
  | .cons a b, h, fuel, env, env' => by
    simp only [noNames, Bool.and_eq_true] at h
    refine ⟨by cases fuel <;> rfl, ?_⟩
    simp only [Ode.evalList, (same_anywhere defs h.1 fuel env env').1, (same_anywhere defs h.2 fuel env env').2]
  | .call _ a, h, fuel, env, env' => by
    simp only [noNames] at h
    cases fuel with
    | zero => exact ⟨rfl, rfl⟩
    | succ fuel => exact ⟨by simp only [Ode.evalSpec, (same_anywhere defs h fuel env env').2], rfl⟩

/-- A contract that says what the table t says: `c` and its definitions, as they were read from its text. -/
def sameContract (arm : Bool) (t : List Nat) (c : Contract) : Bool :=
  let ks := List.range (words.at t 6)
  c.args.all (fun a => match a.2 with | .number => true | _ => false) && c.args.map (·.1) == ks.map called &&
  (c.returns matches some _) && c.retRange == (asContract arm t .nil).retRange && c.outBounds.isEmpty && c.postFacts.isEmpty && c.stack == stack1 t - 1 && c.stackBits.isNone && c.decreases == none && c.preLines.isEmpty &&
  c.result == none && c.ensures.isEmpty && c.ensuresW.isEmpty && c.needs.isEmpty && c.bounds == (asContract arm t .nil).bounds && c.regBounds.isEmpty && c.atLeast == (asContract arm t .nil).atLeast &&
  c.aligns.isEmpty && c.disjoint.isEmpty && c.hidden == (asContract arm t .nil).hidden && c.traceExprs.isEmpty && c.resultHidden == none && c.arm64 == arm && c.customArgs == none && c.customRet == none &&
  c.customKeeps == none && c.customKeepsVec == none

theorem numbers_are : ∀ {args : List (String × Ode.Kind)}, args.all (fun a => match a.2 with | .number => true | _ => false) = true → args = (args.map (·.1)).map fun x => (x, .number)
  | [], _ => rfl
  | (x, k) :: args, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have k0 : k = .number := by cases k <;> first | rfl | cases h1
    subst k0; exact congrArg _ (numbers_are h2)

theorem sameContract_is {arm : Bool} {t : List Nat} {c : Contract} (h : sameContract arm t c = true) : ∃ e, c = asContract arm t e := by
  obtain ⟨args, returns, retRange, outBounds, postFacts, stack, stackBits, decreases, preLines, result, ensures, ensuresW, needs, bounds, regBounds, atLeast, aligns, disjoint, hidden, traceExprs, resultHidden, arm64,
    customArgs, customRet, customKeeps, customKeepsVec⟩ := c
  unfold sameContract at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩ := h
  cases returns with
  | none => cases h3
  | some e =>
    have ha : args = (List.range (words.at t 6)).map fun k => (called k, .number) := by rw [numbers_are h1, h2, List.map_map]; rfl
    refine ⟨e, ?_⟩
    subst ha h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
    rfl

/-- The table t is that of a contract, whose result's expression has the value that the table says; `none`: no such value was found with so much fuel. -/
def tableOk (t : List Nat) (defs : List Def) (e : SExpr) (fuel : Nat) : Bool :=
  decide (words.at t 6 ≤ 4) && (List.range 4).all (fun k => decide (k < words.at t 6) || words.at t (12 + 4 * k) == 0 && words.at t (12 + 4 * k + 1) == 0) && decide (0 < stack1 t) && decide (stack1 t < 1099511627776) &&
  (words.at t 9 == 0 || (if words.at t 3 = 0 then decide (words.at t 10 ≤ words.at t 4 % 1099511627776) && decide (words.at t 4 % 1099511627776 ≤ words.at t 11)
    else words.at t (12 + 4 * (words.at t 4 % 4) + 1) != 0 && decide (words.at t 10 ≤ words.at t (12 + 4 * (words.at t 4 % 4) + 2) % 1099511627776) && decide (words.at t (12 + 4 * (words.at t 4 % 4) + 3) % 1099511627776 ≤ words.at t 11))) &&
  (if words.at t 3 = 0 then noNames e && (match Ode.evalSpec defs fuel [] e with | some (.int v) => v == ((words.at t 4 % 1099511627776 : Nat) : Int) | _ => false)
   else decide (words.at t 4 % 4 < words.at t 6) && e == .name (called (words.at t 4 % 4)))

/-- The value of a parameter's name. -/
theorem env_called {arm : Bool} {t : List Nat} {e : SExpr} (T : Plain t) {k : Nat} (h : k < words.at t 6) (s : State) :
    ((asContract arm t e).env s).lookup (called k) = some (.int (s.reg (num arm (param (machine arm) k)))) := by
  have few := T.few
  rw [param_num (by omega)]
  have a : words.at t 6 = 1 ∨ words.at t 6 = 2 ∨ words.at t 6 = 3 ∨ words.at t 6 = 4 := by omega
  have b : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  show (Ode.envIn _ s ((List.range (words.at t 6)).map fun k => (called k, .number)) (if arm then Ode.argRegsArm else Ode.argRegsX86)).lookup (called k) = _
  generalize asContract arm t e = c
  cases arm <;> rcases a with a | a | a | a <;> rw [a] at h ⊢ <;> rcases b with rfl | rfl | rfl | rfl <;> first | omega | rfl

theorem tableOk_is {arm : Bool} {t : List Nat} {defs : List Def} {e : SExpr} {fuel : Nat} (h : tableOk t defs e fuel = true) : Plain t ∧ stack1 t < 1099511627776 ∧ Promises arm t e defs := by
  unfold tableOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h9⟩, h5⟩ := h
  have T : Plain t := by
    refine ⟨h1, fun k hk hk4 => (h2 k hk4).resolve_left (by omega), fun h0 => ?_, fun h h0 => ?_, fun h h0 => ?_, h3⟩
    · rw [ite_eq_right h0] at h5; simp only [Bool.and_eq_true, decide_eq_true_eq] at h5; exact h5.1
    · have h9 := h9.resolve_left h; rw [ite_eq_left h0] at h9; simpa using h9
    · have h9 := h9.resolve_left h; rw [ite_eq_right h0] at h9; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h9; exact ⟨h9.1.1, h9.1.2, h9.2⟩
  refine ⟨T, h4, fun s => ?_⟩
  unfold worth
  split
  next h0 =>
    rw [ite_eq_left h0, Bool.and_eq_true] at h5
    obtain ⟨h5, h6⟩ := h5
    split at h6
    next v hv =>
      have : v = ((words.at t 4 % 1099511627776 : Nat) : Int) := by simpa using h6
      subst this
      exact ⟨fuel, by rw [(same_anywhere defs h5 fuel _ []).1]; exact hv⟩
    · cases h6
  next h0 =>
    rw [ite_eq_right h0] at h5; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h5
    rw [h5.2]; exact ⟨1, env_called T h5.1 s⟩

/-! ## What follows -/

/-- The contract c, with its definitions, says what the table t says. -/
def says (arm : Bool) (t : List Nat) (c : Contract) (defs : List Def) (fuel : Nat) : Bool := sameContract arm t c && tableOk t defs (c.returns.getD .nil) fuel

theorem says_is {arm : Bool} {t : List Nat} {c : Contract} {defs : List Def} {fuel : Nat} (h : says arm t c defs fuel = true) :
    ∃ e, c = asContract arm t e ∧ Plain t ∧ stack1 t < 1099511627776 ∧ Promises arm t e defs := by
  unfold says at h; rw [Bool.and_eq_true] at h
  obtain ⟨e, rfl⟩ := sameContract_is h.1
  obtain ⟨a, b, d⟩ := tableOk_is (arm := arm) h.2
  exact ⟨e, rfl, a, b, d⟩

/-- The function that E calls, in a program: it meets the contract that E was verified with, and so do its traces. -/
def CalleeMeets (E : Fn) (arm : Bool) (world : List Program) (pieces : List Piece) (callee : String) : Prop :=
  ∃ q c defs fuel, Ode.findProgram world callee = some q ∧ q.fits ∧ says arm E.cal c defs fuel = true ∧ Meets world pieces c defs q ∧ TraceOk world pieces c defs q

/-- **Where the code keeps its contract, `odeverify`'s contract is met by the program, and its trace shows no more than it may.** -/
theorem keeps_means {E : Fn} {arm : Bool} {p : Program} {at' : Nat → Nat} {callee : String} {c : Contract} {defs : List Def} {fuel : Nat} (k : Keeps E) (hc : codeOk E arm p.code at' callee = true)
    (hs : says arm E.own c defs fuel = true) {world : List Program} {pieces : List Piece} (C : (∃ pc, pc < E.n ∧ E.op pc = 23) → CalleeMeets E arm world pieces callee) :
    Meets world pieces c defs p ∧ TraceOk world pieces c defs p := by
  obtain ⟨e, rfl, T, -, V⟩ := says_is hs
  have K := codeOk_is hc
  have full : (∃ pc, pc < E.n ∧ E.op pc = 23) → ∃ q defs' e', Callee E arm world pieces defs' callee q e' ∧ TraceOk world pieces (asContract arm E.cal e') defs' q := fun h => by
    obtain ⟨q, c', defs', fuel', f1, f2, f3, f4, f5⟩ := C h
    obtain ⟨e', rfl, T', small, V'⟩ := says_is f3
    exact ⟨q, defs', e', ⟨f1, f2, T', V', f4, small⟩, f5⟩
  refine ⟨meets k K T V fun h => ?_, ?_⟩
  · obtain ⟨q, defs', e', h1, -⟩ := full h; exact ⟨q, defs', e', h1⟩
  · by_cases h : ∃ pc, pc < E.n ∧ E.op pc = 23
    · obtain ⟨q, defs', e', h1, h2⟩ := full h
      exact traces (q := q) (e' := e') (defs' := defs') k K T fun _ => ⟨h1, h2⟩
    · exact traces (q := p) (e' := .nil) (defs' := []) k K T fun h' => absurd h' h

end OdeVerify
