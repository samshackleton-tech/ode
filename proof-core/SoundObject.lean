import SoundFn
/-!
# What `accord-verify-lean` says when it accepts an object

The theorem starts from the bytes of two files: the contract that was chosen, and the object.
-/
namespace Ode

namespace SoundObject

open FnRead SoundFn

abbrev Code := List (Nat × Instr)

/-! ## The instructions of a function are what its bytes say -/

/-- A way of a row of the table writes the instruction `i` in the `n` bytes at `at_`. -/
def Writes (table : MachineTable) (arm : Bool) (calls : Decode.Calls) (code : ByteArray) (at_ : Nat) (i : Instr) (n : Nat) : Prop :=
  ∃ r ∈ table.rows.toList, ∃ w ∈ r.ways, ∃ inst, Decode.reading table arm calls code at_ r w inst n = some (i, n)

/-- These instructions, one after another, are the bytes of the function from `at_` on. -/
inductive CodeOf (table : MachineTable) (arm : Bool) (calls : Decode.Calls) (code : ByteArray) : Nat → Code → Prop
  | done : CodeOf table arm calls code code.size []
  | next {at_ n : Nat} {i : Instr} {more : Code} : Writes table arm calls code at_ i n → CodeOf table arm calls code (at_ + n) more →
      CodeOf table arm calls code at_ ((at_, i) :: more)

theorem reading_next {table : MachineTable} {arm : Bool} {calls : Decode.Calls} {code : ByteArray} {at_ n m : Nat} {r : TRow} {w : Enc.Way} {inst : Enc.Inst} {i : Instr}
    (h : Decode.reading table arm calls code at_ r w inst n = some (i, m)) : i.next = at_ + n ∧ at_ + n ≤ code.size := by
  unfold Decode.reading at h
  split at h
  next => simp at h
  next w row there =>
    have size : ¬(n == 0 || decide (code.size < at_ + n)) = true := fun e => by simp [Decode.written, e] at there
    repeat' split at h
    all_goals simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [← h.1], by simp at size; omega⟩

/-- No instruction ends behind the last byte. -/
theorem CodeOf.next_le {table : MachineTable} {arm : Bool} {calls : Decode.Calls} {code : ByteArray} {at_ : Nat} {l : Code} (h : CodeOf table arm calls code at_ l) :
    ∀ x ∈ l, x.2.next ≤ code.size := by
  induction h with
  | done => intro _ m; simp at m
  | @next at_ n i _ writes _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨_, _, _, _, _, reads⟩ := writes
      obtain ⟨e, size⟩ := reading_next reads
      show i.next ≤ code.size
      rw [e]; exact size
    · exact ih x m

theorem reading_length {table : MachineTable} {arm : Bool} {calls : Decode.Calls} {code : ByteArray} {at_ n m : Nat} {r : TRow} {w : Enc.Way} {inst : Enc.Inst} {i : Instr}
    (h : Decode.reading table arm calls code at_ r w inst n = some (i, m)) : m = n := by
  unfold Decode.reading at h
  repeat' split at h
  all_goals simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem instrs_ok {table : MachineTable} {arm : Bool} {calls : Decode.Calls} {code : ByteArray} :
    ∀ {fuel at_ : Nat} {l : Code}, Decode.instrs table arm calls code fuel at_ = .ok l → CodeOf table arm calls code at_ l
  | 0, _, _, h => by simp [Decode.instrs] at h
  | fuel + 1, at_, l, h => by
    unfold Decode.instrs at h
    split at h
    next e => cases h; rw [show at_ = code.size by simpa using e]; exact .done
    next =>
      split at h
      next => simp at h
      next i n found =>
        cases rest : Decode.instrs table arm calls code fuel (at_ + n) with
        | error e => simp [rest, Except.map] at h
        | ok more =>
          simp only [rest, Except.map, Except.ok.injEq] at h
          subst h
          unfold Decode.instrAt Decode.firstOf at found
          obtain ⟨r, hr, found⟩ := List.exists_of_findSome?_eq_some found
          obtain ⟨w, hw, found⟩ := List.exists_of_findSome?_eq_some found
          cases g : Decode.guess w (if arm then none else Decode.head code at_) code at_ with
          | none => simp [g] at found
          | some gn =>
            obtain ⟨inst, m⟩ := gn
            simp only [g, Option.bind_eq_bind, Option.bind_some] at found
            have := reading_length found
            subst this
            exact .next ⟨r, hr, w, hw, inst, found⟩ (instrs_ok rest)

/-- Two lists of one length, pair by pair. -/
def Pairs {α β : Type} (P : α → β → Prop) (l : List α) (ys : List β) : Prop := ys.length = l.length ∧ ∀ p ∈ l.zip ys, P p.1 p.2

theorem mapM_ok {α β : Type} {g : α → Except String β} : ∀ {l : List α} {ys : List β}, l.mapM g = .ok ys → Pairs (fun x y => g x = .ok y) l ys
  | [], ys, h => by simp [pure, Except.pure] at h; subst h; exact ⟨rfl, fun _ m => by simp at m⟩
  | x :: l, ys, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx : g x with
    | error e => simp [hx] at h
    | ok y =>
      cases hl : l.mapM g with
      | error e => simp [hx, hl] at h
      | ok more =>
        simp only [hx, hl, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨same, each⟩ := mapM_ok hl
        refine ⟨by simp [same], fun p m => ?_⟩
        rw [List.zip_cons_cons] at m
        rcases List.mem_cons.mp m with rfl | m
        · exact hx
        · exact each p m

theorem text_starts (o : Object) : o.text.2.length = o.fns.length := by
  have step : ∀ (l : List (String × ByteArray)) (t : ByteArray) (starts : List Nat),
      (l.foldl (fun (t, starts) (_, code) =>
        let t := t ++ if o.arm then Object.repeated (Object.gap 16 t.size / 4) (Object.number 4 3573751839) else Object.repeated (Object.gap 16 t.size) (Object.number 1 144)
        (t ++ code, starts ++ [t.size])) (t, starts)).2.length = starts.length + l.length := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons f more ih => intro t starts; rw [List.foldl_cons, ih]; simp; omega
  exact (step o.fns .empty []).trans (Nat.zero_add _)

/-- Every function ends before the code does. -/
theorem text_fits (o : Object) : ∀ f ∈ o.fns.zip o.text.2, f.2 + f.1.2.size ≤ o.text.1.size := by
  have step : ∀ (l before : List (String × ByteArray)) (t : ByteArray) (starts : List Nat), before.length = starts.length →
      (∀ f ∈ before.zip starts, f.2 + f.1.2.size ≤ t.size) →
      let r := l.foldl (fun (t, starts) (_, code) =>
        let t := t ++ if o.arm then Object.repeated (Object.gap 16 t.size / 4) (Object.number 4 3573751839) else Object.repeated (Object.gap 16 t.size) (Object.number 1 144)
        (t ++ code, starts ++ [t.size])) (t, starts)
      ∀ f ∈ (before ++ l).zip r.2, f.2 + f.1.2.size ≤ r.1.size := by
    intro l
    induction l with
    | nil => intro before t starts _ h; simpa using h
    | cons f more ih =>
      intro before t starts same h
      rw [List.foldl_cons, show before ++ f :: more = (before ++ [f]) ++ more by simp]
      refine ih _ _ _ (by simp [same]) fun g m => ?_
      rw [List.zip_append same] at m
      rcases List.mem_append.mp m with m | m
      · have := h g m
        simp only [ByteArray.size_append]; omega
      · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at m
        subst m
        simp only [ByteArray.size_append]; omega
  exact step o.fns [] .empty [] rfl (fun f m => by simp at m)

/-- The instructions of the functions of a file: for each function those that its bytes are. -/
def CodesOf (table : MachineTable) (o : Object) (codes : List Code) : Prop :=
  codes.length = o.fns.length ∧
    ∀ f ∈ (o.fns.zip o.text.2).zip codes, CodeOf table o.arm (o.calledAt f.1.2) f.1.1.2 0 f.2

theorem instructions_ok {table : MachineTable} {o : Object} {codes : List Code} (h : FnReader.instructions table o = .ok codes) : CodesOf table o codes := by
  unfold FnReader.instructions at h
  simp only [bind, Except.bind] at h
  split at h
  next => simp at h
  next codes' hc =>
    split at h
    next => simp [throw, throwThe, MonadExceptOf.throw] at h
    next =>
      cases h
      obtain ⟨same, each⟩ := mapM_ok hc
      refine ⟨by rw [same, List.length_zip, text_starts]; omega, fun p m => ?_⟩
      have e := each p m
      dsimp only at e
      cases d : Decode.instrs table o.arm (o.calledAt p.1.2) p.1.1.2 (p.1.1.2.size + 1) 0 with
      | error e' => simp [d, Except.mapError] at e
      | ok l => simp only [d, Except.mapError, Except.ok.injEq] at e; rw [← e]; exact instrs_ok d

/-! ## Which functions the verdict is about -/

/-- The functions of the object of `name`, by the names that they have beside other objects. -/
def named (name : String) (own : List (String × Code)) : List (String × Code) :=
  own.map fun (f, code) => (FnReader.privateOf name (own.map Prod.fst) f, code.map fun (k, i) => (k, FnReader.calling (FnReader.privateOf name (own.map Prod.fst)) i))

theorem put_same {name : String} {c : Contract} {fns : List Fn} (h : fns.getLast?.map Fn.name = some name) :
    (FnReader.put name c fns).map (fun f => (f.name, f.code)) = fns.map fun f => (f.name, f.code) := by
  unfold FnReader.put
  have ne : fns ≠ [] := fun e => by simp [e] at h
  have l := List.getLast?_eq_some_getLast ne
  have e := List.dropLast_concat_getLast ne
  rw [l] at h ⊢
  simp only [Option.map_some, Option.some.injEq] at h
  conv => rhs; rw [← e]
  simp [h]

theorem named_of_put {name : String} {fns : List Fn} {own : List (String × Code)} (h : fns.map (fun f => (f.name, f.code)) = own) :
    (FnReader.within (FnReader.privateOf name (own.map Prod.fst)) fns).map (fun f => (f.name, f.code)) = named name own := by
  subst h
  unfold named FnReader.within
  simp only [List.map_map]; rfl

theorem conclude_code {table : MachineTable} {name : String} {defs : List Def} {c : Contract} {texts : List ByteArray} {job : Job} {a : FnReader.Accepted}
    (h : FnReader.conclude table name defs c texts job = .ok a) (last : job.fns.getLast?.map Fn.name = some name) :
    a.fns.map (fun f => (f.name, f.code)) = named name (job.fns.map fun f => (f.name, f.code)) ∧
      a.assumed = (job.assumed.map Prod.fst).zip texts ∧ (a.fns.map Fn.name).Nodup := by
  unfold FnReader.conclude at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  next => simp at h
  next =>
    split at h
    next => simp at h
    next distinct =>
      split at h
      next =>
        cases h
        refine ⟨?_, rfl, by simpa using distinct⟩
        have names : (job.fns.map fun f => (f.name, f.code)).map Prod.fst = job.fns.map Fn.name := by rw [List.map_map]; rfl
        rw [← names]
        exact named_of_put (put_same last)
      next => simp at h

theorem bytes_eq {a b : ByteArray} (h : ¬(a != b) = true) : a = b := by
  have h : (a == b) = true := by simpa [bne] using h
  cases a; cases b
  exact congrArg _ (eq_of_beq h)

theorem read_ok {table : MachineTable} {file : ByteArray} {o : Object} (h : Object.read table file = .ok o) : o.file = file := by
  unfold Object.read at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (cases h; exact bytes_eq ‹_›)

theorem small {table : MachineTable} {file : ByteArray} {o : Object} (h : Object.read table file = .ok o) : o.text.1.size < 134217728 := by
  unfold Object.read at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (cases h; omega)

theorem read_glance {table : MachineTable} {file : ByteArray} {o : Object} (h : Object.read table file = .ok o) : Object.glance file = (o.arm, o.contract) := by
  unfold Object.read Object.find at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (cases h; rename_i found _ _ _; split at found <;> cases found; rfl)

theorem delivered_ok {table : MachineTable} {id : String} {file : ByteArray} {o : Object} (h : FnReader.delivered table id file = .ok o) :
    o.file = file ∧ (table.rows.any fun r => r.name == "svc0") = o.arm ∧ Blake3.contractId o.contract = id ∧ o.text.1.size < 134217728 ∧
      Object.glance file = (o.arm, o.contract) := by
  unfold FnReader.delivered at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | skip
  rename_i machine other
  cases h
  have r := ‹Object.read table file = .ok _›
  exact ⟨read_ok r, by simpa using machine, by simpa using other, small r, read_glance r⟩

theorem inner_ok {table : MachineTable} {o : Object} {lines : List String} {job : Job} (h : FnReader.inner table o lines = .ok job) :
    job.fns.map Fn.name = o.fns.map Prod.fst ∧ job.assumed.map Prod.fst = o.needs := by
  unfold FnReader.inner at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | skip
  rename_i names needs
  cases h
  exact ⟨by simpa using names, by simpa using needs⟩

theorem said_ok {table : MachineTable} {o : Object} {texts given : List ByteArray} {job : Job} {proof : List String}
    (h : FnReader.said table o texts = .ok (job, given, proof)) :
    ∃ codes : List Code, CodesOf table o codes ∧ job.fns.map (fun f => (f.name, f.code.reverse)) = (o.fns.map Prod.fst).zip codes ∧
      job.assumed.map Prod.fst = o.needs ∧ texts.length = o.needs.length ∧ ∀ x ∈ o.needs.zip given, x ∈ FnReader.byName texts := by
  unfold FnReader.said at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | skip
  have names := inner_ok ‹FnReader.inner table _ _ = .ok _›
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨_, instructions_ok ‹_›, ?_, names.2, by simpa using ‹¬(texts.length != o.needs.length) = true›, fun x m => ?_⟩
  · rw [← names.1, List.zip_map_left, List.map_map]
    exact List.map_congr_left fun ⟨f, code⟩ _ => by simp
  · have there := (mapM_ok ‹List.mapM _ o.needs = Except.ok _›).2 x m
    dsimp only at there
    split at there
    next found => cases there; exact SoundExec.lookup_mem found
    next => cases there

/-- **What an accepted proof shows of the functions of an object**, whatever contract has been read and whatever name the function has that is exported:
it keeps that contract, in every program in which each of these functions is where it is named (its private ones have names that no object with
another exported function has), and each function that it requires is where the hash of its contract names it, and keeps the contract in that text. -/
theorem settled_sound {table : MachineTable} {o : Object} {name : String} {text : ByteArray} {texts given : List ByteArray} {defs : List Def} {c : Contract} {job : Job} {proof : List String}
    {b : FnReader.Accepted} (arm : (table.rows.any fun r => r.name == "svc0") = o.arm) (read : readFunction o.arm text = .ok (defs, c))
    (taken : FnReader.said table o texts = .ok (job, given, proof)) (settled : FnReader.settle table name defs c given job proof = .ok b) :
    ∃ codes f, CodesOf table o codes ∧ b.fns.map (fun f => (f.name, f.code)) = named name ((o.fns.map Prod.fst).zip codes) ∧ f ∈ b.fns ∧ f.name = name ∧
      ∀ world : List Program, Linked world b.fns → Kept world o.arm (FnReader.byName texts) →
        ∃ p, findProgram world f.name = some p ∧ p.fits ∧ p.code = f.code ∧ Meets world c defs p ∧ TraceOk world c defs p ∧
          ∀ others, c.resultHidden = some others → TraceOk world (c.forResult others) defs p := by
  obtain ⟨codes, code, own, needs, _, texts_⟩ := said_ok taken
  obtain ⟨job', concluded, last', own', assumed⟩ := settle_ok settled
  obtain ⟨extra, l, known, f, ass, kn, inside, rfl_, contract, verdict⟩ := conclude_ok concluded
  obtain ⟨which, relied, _⟩ := conclude_code concluded last'
  have relied : b.assumed = o.needs.zip given := by rw [relied, assumed, needs]
  have clo := closed_of_read read
  refine ⟨codes, f, code, by rw [which, own', own], inside, rfl_, fun world place kept => ?_⟩
  have kept : Kept world (table.rows.any fun r => r.name == "svc0") b.assumed := by
    rw [arm]
    intro name text m
    exact kept name text (texts_ _ (by rw [← relied]; exact m))
  obtain ⟨p, at_, same, fits⟩ := place f inside
  obtain ⟨q, at', meets, trace, result⟩ :=
    verdictFrom_trace_sound world (defs ++ extra) b.fns known (fun name c l => known_of_kept kn (ass ▸ kept) name c (lookup_mem l)) place verdict f inside
  cases at_.symm.trans at'
  subst contract
  refine ⟨p, at_, fits, same, ?_, traceOk_extra extra clo trace, fun others h => traceOk_extra extra (c := f.contract.forResult others) clo (result others h).2⟩
  intro s clear pre
  exact RunsPlain.weaken (meets s clear pre) fun _ h => post_extra clo _ _ h

/-- **What `shown` and `requires` mean for an object.** Suppose `verifyObject` accepts the bytes of a file and the hash of the
contract that was chosen. Then the file is an object that has a contract with this hash, and the bytes of its functions are these instructions by the
table. Take any program in which each of its functions is where it is named (its private ones have names that no object with another
contract has), and each function that it requires is where the hash of its contract names it, and keeps the contract in that text. There
the function that the object exports keeps its contract, in what it does and in what its trace and its result
may depend on. Each contract is taken with its own definitions. -/
theorem verifyObject_sound {table : MachineTable} {id : String} {file : ByteArray} {texts : List ByteArray} {a : FnReader.Accepted}
    (accepted : FnReader.verifyObject table id file texts = .ok a) :
    ∃ o defs c codes f, o.file = file ∧ (table.rows.any fun r => r.name == "svc0") = o.arm ∧ Blake3.contractId o.contract = id ∧ a.contract = o.contract ∧
      Object.glance file = (o.arm, o.contract) ∧ readFunction o.arm o.contract = .ok (defs, c) ∧ CodesOf table o codes ∧
      a.fns.map (fun f => (f.name, f.code)) = named (Blake3.contractName o.contract) ((o.fns.map Prod.fst).zip codes) ∧
      f ∈ a.fns ∧ f.name = Blake3.contractName o.contract ∧
      ∀ world : List Program, Linked world a.fns → Kept world o.arm (FnReader.byName texts) →
        ∃ p, findProgram world f.name = some p ∧ p.fits ∧ p.code = f.code ∧ Meets world c defs p ∧ TraceOk world c defs p ∧
          ∀ others, c.resultHidden = some others → TraceOk world (c.forResult others) defs p := by
  unfold FnReader.verifyObject at accepted
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
  repeat' split at accepted
  all_goals first
    | (simp at accepted; done)
    | skip
  rename_i _ o made _ dc read _ parts taken _ b settled
  cases accepted
  obtain ⟨defs, c⟩ := dc
  obtain ⟨job, given, proof⟩ := parts
  obtain ⟨file, arm, made, _, look⟩ := delivered_ok made
  obtain ⟨codes, f, code, which, inside, named_, all⟩ := settled_sound arm read taken settled
  exact ⟨o, defs, c, codes, f, file, arm, made, rfl, look, read, code, which, inside, named_, all⟩

/-- Objects that were delivered and verified one by one, the last one first: each requires only contracts that those before it
were shown to keep. `fns`: their functions. -/
inductive Delivered (table : MachineTable) : (contracts : List ByteArray) → (fns : List Fn) → Prop
  | nothing : Delivered table [] []
  | also {contracts fns id file texts a} (before : Delivered table contracts fns)
      (accepted : FnReader.verifyObject table id file texts = .ok a) (required : ∀ t ∈ texts, t ∈ contracts) :
      Delivered table (a.contract :: contracts) (a.fns ++ fns)

/-- **Deliveries add up.** In every program in which the functions of all these objects are where they are named, each contract
is kept by the function that its hash names, on no condition. No two of the objects were verified together. -/
theorem add_up {table : MachineTable} {contracts : List ByteArray} {fns : List Fn} (h : Delivered table contracts fns)
    {world : List Program} (place : Linked world fns) :
    Kept world (table.rows.any fun r => r.name == "svc0") (FnReader.byName contracts) := by
  induction h with
  | nothing => intro _ _ m; simp [FnReader.byName] at m
  | @also contracts fns id file texts a _ accepted required ih =>
    have before := ih fun f m => place f (List.mem_append_right _ m)
    intro name text m defs c read
    rcases List.mem_cons.mp m with e | m
    · cases e
      obtain ⟨o, defs', c', codes, f, _, arm, _, same, _, read', _, _, inside, named_, all⟩ := verifyObject_sound accepted
      rw [arm] at read before
      rw [same] at read
      cases read.symm.trans read'
      have mine : Linked world a.fns := fun f m => place f (List.mem_append_left _ m)
      have theirs : Kept world o.arm (FnReader.byName texts) := by
        intro n t m
        obtain ⟨text, inside, e⟩ := List.mem_map.mp m
        exact before n t (List.mem_map.mpr ⟨text, required _ inside, e⟩)
      obtain ⟨p, at_, fits, _, meets, trace, result⟩ := all world mine theirs
      rw [named_] at at_
      exact ⟨p, same ▸ at_, fits, meets, trace, result⟩
    · exact before name text m defs c read

end SoundObject

end Ode
