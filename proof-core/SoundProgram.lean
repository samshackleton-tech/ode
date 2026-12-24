import SoundObject
import ExecReader
/-!
# What `odeverify` says when it accepts a program

The theorems start from the bytes of two files: the contract that was chosen, and the program. A program that the system can
start has its functions at addresses that the file says. So nothing is left to assume but that the system loads the file as its
head says, and that the processor does what the table says.
-/
namespace Ode

namespace SoundProgram

open ExecVerify SoundFn SoundObject

theorem conclude_ok {table : MachineTable} {defs : List Def} {spec : ExecSpec} {texts : List ByteArray} {job : Job}
    {start : Code} {proof : ExecProof} {a : ExecReader.Accepted}
    (h : ExecReader.conclude table defs spec texts job start proof = .ok a) :
    ∃ extra known, closedDefs defs spec.outExpr = true ∧ a.assumed = (job.assumed.map Prod.fst).zip texts ∧ a.pieces = job.pieces ∧
      Assumed.contracts table (defs ++ extra) job.assumed texts = .ok known ∧ verdictFrom a.pieces (defs ++ extra) known a.fns = none ∧
      verifyExec (defs ++ extra) table.features spec (known ++ a.fns.map fun f => (f.name, f.contract)) ⟨"_start", 0, a.start⟩ proof = .ok () ∧
      (a.fns.map Fn.name ++ ["_start"]).Nodup ∧
      a.fns.map (fun f => (f.name, f.code)) ++ [("_start", a.start)] = named "_start" (job.fns.map (fun f => (f.name, f.code)) ++ [("_start", start)]) := by
  unfold ExecReader.conclude at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  next => simp at h
  next closed =>
    split at h
    next => simp at h
    next known hk =>
      split at h
      next => simp at h
      next distinct =>
        split at h
        next => simp at h
        next v =>
          split at h
          next => simp at h
          next e =>
            cases Except.ok.inj h
            refine ⟨_, known, by simpa using closed, rfl, rfl, hk, v, e, by simpa using distinct, ?_⟩
            have names : (job.fns.map (fun f => (f.name, f.code)) ++ [("_start", start)]).map Prod.fst = job.fns.map Fn.name ++ ["_start"] := by
              rw [List.map_append, List.map_map]; rfl
            unfold named
            rw [names]
            simp only [FnReader.within, List.map_append, List.map_map, List.map_cons, List.map_nil]
            congr 1

theorem with_last {fns : List Fn} {start : Fn} (h : fns.getLast? = some start) : fns = fns.dropLast ++ [start] := by
  have ne : fns ≠ [] := fun e => by simp [e] at h
  rw [List.getLast?_eq_some_getLast ne] at h
  cases h
  exact (List.dropLast_concat_getLast ne).symm

theorem settle_ok {table : MachineTable} {defs : List Def} {spec : ExecSpec} {texts : List ByteArray} {job : Job}
    {proof : List String} {a : ExecReader.Accepted} (h : ExecReader.settle table defs spec texts job proof = .ok a) :
    ∃ job' start proof', ExecReader.conclude table defs spec texts job' start proof' = .ok a ∧ job'.pieces = job.pieces ∧ job'.assumed = job.assumed ∧
      job'.fns.map (fun f => (f.name, f.code)) ++ [("_start", start)] = job.fns.map fun f => (f.name, f.code.reverse) := by
  unfold ExecReader.settle at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | skip
  all_goals
    rename_i same _ _ _
    have last := ‹job.fns.getLast? = some _›
    have named_ := ‹¬(Fn.name _ != "_start") = true›
    refine ⟨_, _, _, h, rfl, rfl, ?_⟩
    rw [owned (own := job.fns.dropLast.map fun f => (f.name, f.code.reverse)) (by simpa using same)]
    conv => rhs; rw [with_last last]
    rw [List.map_append]
    simp at named_
    simp [named_]

/-- **What `shown` and `requires` mean for a program.** Suppose `verifyFile` accepts the bytes of a file and the contract that was
chosen. Then the file has a program made for this contract, and the bytes of its functions are these instructions by the table.
Take any world in which its functions are where they are named, and each function that it requires is where the hash of its
contract names it, and keeps the contract in that text. There `_start` keeps the contract that was chosen: from every state in
which Linux starts it, for every input. -/
theorem verifyFile_sound {table : MachineTable} {id : String} {file : ByteArray} {texts : List ByteArray} {a : ExecReader.Accepted}
    (accepted : ExecReader.verifyFile table id file texts = .ok a) :
    ∃ o defs spec codes, o.file = file ∧ (table.rows.any fun r => r.name == "svc0") = o.arm ∧ Blake3.contractId o.contract = id ∧
      Object.glance file = (o.arm, o.contract) ∧
      ExecRead.parseExecOcl o.arm o.contract = .ok (defs, spec) ∧ CodesOf table o codes ∧ o.text.1.size < 134217728 ∧ (o.needs = [] ↔ texts = []) ∧
      (a.fns.map Fn.name ++ ["_start"]).Nodup ∧
      a.fns.map (fun f => (f.name, f.code)) ++ [("_start", a.start)] = named "_start" ((o.fns.map Prod.fst).zip codes) ∧
      ∀ world : List Program, Linked world a.fns → Kept world [] o.arm (FnReader.byName texts) →
        ∀ p : Program, p.code = a.start → MeetsExec world [] spec defs p := by
  unfold ExecReader.verifyFile at accepted
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at accepted
  repeat' split at accepted
  all_goals first
    | (simp at accepted; done)
    | skip
  rename_i _ o made _ ds read _ parts taken
  obtain ⟨defs, spec⟩ := ds
  obtain ⟨job, given, proof⟩ := parts
  obtain ⟨file, arm, made, size, look⟩ := delivered_ok made
  obtain ⟨codes, code, own, none_, needs, count, texts_⟩ := said_ok taken
  obtain ⟨job', start, proof', concluded, pieces, assumed, own'⟩ := settle_ok accepted
  obtain ⟨extra, known, closed, relied, pieces', kn, verdict, starts, distinct, which⟩ := conclude_ok concluded
  have none_ : a.pieces = [] := pieces'.trans (pieces.trans none_)
  have relied' : a.assumed = o.needs.zip given := by rw [relied, assumed, needs]
  have read : ExecRead.parseExecOcl o.arm o.contract = .ok (defs, spec) := by
    cases r : ExecRead.parseExecOcl o.arm o.contract with
    | error e => simp [r, Except.mapError] at read
    | ok ds => simpa [r, Except.mapError] using read
  refine ⟨o, defs, spec, codes, file, arm, made, look, read, code, size, ?_, distinct, by rw [which, own', own], fun world place kept p code => ?_⟩
  · rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, count]
  have kept : Kept world a.pieces (table.rows.any fun r => r.name == "svc0") a.assumed := by
    rw [none_, arm]
    intro name text m
    exact kept name text (texts_ _ (by rw [← relied']; exact m))
  have known' := known_of_kept kn (relied ▸ kept)
  have start' : verifyExec (defs ++ extra) table.features spec (known ++ a.fns.map fun f => (f.name, f.contract)) p proof' = .ok () := by
    unfold verifyExec at starts ⊢; rw [code]; exact starts
  have same : (o.contract == o.contract) = true := by cases o.contract with | mk d => exact beq_self_eq_true d
  rw [← none_]
  refine SoundExec.verifyExecBytes_sound_closed (expectedOcl := o.contract) (embeddedOcl := o.contract) read same closed (fun name c m => ?_) start'
  rcases List.mem_append.mp m with m | m
  · obtain ⟨q, find, fits, _, meets, _⟩ := known' name c m
    exact ⟨q, find, fits, meets⟩
  · obtain ⟨f, inside, e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨q, at_, meets⟩ := verdictFrom_sound world a.pieces (defs ++ extra) a.fns known
      (fun name c l => let ⟨q, find, fits, _, meets, _⟩ := known' name c (lookup_mem l); ⟨q, find, fits, meets⟩) place verdict f inside
    obtain ⟨q', at', _, fits⟩ := place f inside
    cases at_.symm.trans at'
    exact ⟨q, at_, fits, meets⟩

/-- **A program and the deliveries that it calls add up.** Each function was delivered and verified by itself, and so was the
program. If it requires only contracts that they were shown to keep, it meets its own, on no condition, in every world that has
them all. -/
theorem program_adds_up {table : MachineTable} {contracts : List ByteArray} {fns : List Fn} (h : Delivered table contracts fns)
    {id : String} {file : ByteArray} {texts : List ByteArray} {a : ExecReader.Accepted}
    (accepted : ExecReader.verifyFile table id file texts = .ok a) (required : ∀ t ∈ texts, t ∈ contracts) :
    ∃ (o : Object) (defs : List Def) (spec : ExecSpec), o.file = file ∧ Blake3.contractId o.contract = id ∧ ExecRead.parseExecOcl o.arm o.contract = .ok (defs, spec) ∧
      ∀ world : List Program, Linked world (a.fns ++ fns) → ∀ p : Program, p.code = a.start → MeetsExec world [] spec defs p := by
  obtain ⟨o, defs, spec, codes, same, arm, made, _, read, _, _, _, _, _, all⟩ := verifyFile_sound accepted
  refine ⟨o, defs, spec, same, made, read, fun world place p code => ?_⟩
  have kept := add_up h fun f m => place f (List.mem_append_right _ m)
  rw [arm] at kept
  refine all world (fun f m => place f (List.mem_append_left _ m)) (fun name text m => ?_) p code
  obtain ⟨t, inside, e⟩ := List.mem_map.mp m
  exact kept name text (List.mem_map.mpr ⟨t, required _ inside, e⟩)

/-! ## A program that the system can start -/

/-- The functions of a program where the system puts them, with the instructions that their bytes are. -/
def loaded (o : Object) (codes : List Code) : List Program :=
  ((named "_start" ((o.fns.map Prod.fst).zip codes)).zip o.text.2).map fun ((name, code), start) => ⟨name, o.base + start, code⟩

theorem zip_swap {α β γ : Type} : ∀ {l : List α} {m : List β} {n : List γ} {x : α} {y : β} {z : γ}, ((x, y), z) ∈ (l.zip m).zip n → ((x, z), y) ∈ (l.zip n).zip m
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | a :: l, b :: m, c :: n, x, y, z, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact .inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact .inr (zip_swap h)

theorem find_named {world : List Program} (distinct : (world.map Program.name).Nodup) {p : Program} (h : p ∈ world) : findProgram world p.name = some p := by
  induction world with
  | nil => simp at h
  | cons q more ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp h with rfl | h
    · simp [findProgram]
    · have other : q.name ≠ p.name := fun e => distinct.1 (e ▸ List.mem_map_of_mem h)
      simpa [findProgram, List.find?_cons, other] using ih distinct.2 h

theorem named_eq (name : String) (o : Object) (codes : List Code) :
    ∃ g : (String × ByteArray) × Code → String × Code, named name ((o.fns.map Prod.fst).zip codes) = (o.fns.zip codes).map g ∧
      ∀ x, (∀ i ∈ x.2, i.2.next ≤ x.1.2.size) → ∀ i ∈ (g x).2, i.2.next ≤ x.1.2.size := by
  let own := FnReader.privateOf name (((o.fns.map Prod.fst).zip codes).map Prod.fst)
  refine ⟨fun x => (own x.1.1, x.2.map fun (k, i) => (k, FnReader.calling own i)), ?_, ?_⟩
  · unfold named
    conv => lhs; arg 2; rw [List.zip_map_left]
    rw [List.map_map]; rfl
  · intro x h i m
    obtain ⟨j, inside, rfl⟩ := List.mem_map.mp m
    have same : (FnReader.calling own j.2).next = j.2.next := by unfold FnReader.calling; split <;> rfl
    show (FnReader.calling own j.2).next ≤ _
    rw [same]; exact h j inside

theorem named_length (name : String) (own : List (String × Code)) : (named name own).length = own.length := by simp [named]

theorem loaded_names {o : Object} {codes : List Code} (same : codes.length = o.fns.length) :
    (loaded o codes).map Program.name = (named "_start" ((o.fns.map Prod.fst).zip codes)).map Prod.fst := by
  have e : ∀ {l : List (String × Code)} {n : List Nat} (f : Nat → Nat), l.length = n.length →
      ((l.zip n).map fun ((name, code), start) => (⟨name, f start, code⟩ : Program)).map Program.name = l.map Prod.fst := fun {l n} f h => by
    rw [List.map_map, ← List.map_fst_zip (l₁ := l) (l₂ := n) (by omega), List.map_map, List.map_fst_zip (l₁ := l) (l₂ := n) (by omega)]; rfl
  exact e (o.base + ·) (by rw [named_length, List.length_zip, List.length_map, text_starts]; omega)

theorem loaded_has {o : Object} {codes : List Code} (same : codes.length = o.fns.length) {x : String × Code}
    (h : x ∈ named "_start" ((o.fns.map Prod.fst).zip codes)) : ∃ p ∈ loaded o codes, p.name = x.1 ∧ p.code = x.2 := by
  have long : (named "_start" ((o.fns.map Prod.fst).zip codes)).length ≤ o.text.2.length := by
    rw [named_length, List.length_zip, List.length_map, text_starts]; omega
  have : x ∈ ((named "_start" ((o.fns.map Prod.fst).zip codes)).zip o.text.2).map Prod.fst := by rw [List.map_fst_zip long]; exact h
  obtain ⟨⟨y, start⟩, inside, rfl⟩ := List.mem_map.mp this
  exact ⟨_, List.mem_map_of_mem inside, rfl, rfl⟩

theorem loaded_fits {table : MachineTable} {o : Object} {codes : List Code} (code : CodesOf table o codes) (size : o.text.1.size < 134217728) :
    ∀ p ∈ loaded o codes, p.fits := by
  intro p m
  obtain ⟨⟨x, start⟩, inside, rfl⟩ := List.mem_map.mp m
  obtain ⟨g, e, small⟩ := named_eq "_start" o codes
  rw [e, List.zip_map_left] at inside
  obtain ⟨⟨⟨f, c⟩, start'⟩, there, e⟩ := List.mem_map.mp inside
  cases e
  have there := zip_swap there
  have ends := text_fits o _ (List.of_mem_zip there).1
  have each := (code.2 _ there).next_le
  intro i m
  have := small (f, c) each i m
  have base : o.base ≤ 4198400 := by unfold Object.base; split <;> omega
  simp only [id] at ends this ⊢
  show o.base + start' + i.2.next < M64
  have : M64 = 18446744073709551616 := rfl
  omega

/-- **What `shown` means for a program.** Suppose `verifyFile` accepts the bytes of a file and the hash of the contract that was
chosen. Then the file has a program and a contract with this hash, and the bytes of its functions are these instructions by the table. If it
requires nothing, the system can start it. Put its functions where the file says. Then `_start` keeps this contract:
from every state in which Linux starts it, for every input. -/
theorem program_sound {table : MachineTable} {id : String} {file : ByteArray} {texts : List ByteArray} {a : ExecReader.Accepted}
    (accepted : ExecReader.verifyFile table id file texts = .ok a) :
    ∃ o defs spec codes, o.file = file ∧ (table.rows.any fun r => r.name == "svc0") = o.arm ∧ Blake3.contractId o.contract = id ∧
      Object.glance file = (o.arm, o.contract) ∧ ExecRead.parseExecOcl o.arm o.contract = .ok (defs, spec) ∧ CodesOf table o codes ∧
      (texts = [] → ∃ p ∈ loaded o codes, p.name = "_start" ∧ MeetsExec (loaded o codes) [] spec defs p) := by
  obtain ⟨o, defs, spec, codes, file, arm, made, look, read, code, size, _, distinct, which, all⟩ := verifyFile_sound accepted
  refine ⟨o, defs, spec, codes, file, arm, made, look, read, code, fun none => ?_⟩
  have distinct : ((loaded o codes).map Program.name).Nodup := by
    rw [loaded_names code.1, ← which, List.map_append, List.map_map]; exact distinct
  have at_ : ∀ {x : String × Code}, x ∈ a.fns.map (fun f => (f.name, f.code)) ++ [("_start", a.start)] →
      ∃ p, findProgram (loaded o codes) x.1 = some p ∧ p ∈ loaded o codes ∧ p.name = x.1 ∧ p.code = x.2 := fun m => by
    obtain ⟨p, inside, name, c⟩ := loaded_has code.1 (which ▸ m)
    exact ⟨p, name ▸ find_named distinct inside, inside, name, c⟩
  obtain ⟨p, _, inside, name, c⟩ := at_ (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨p, inside, name, all _ (fun f m => ?_) ?_ p c⟩
  · obtain ⟨q, find, inside, _, c⟩ := at_ (List.mem_append_left _ (List.mem_map_of_mem m))
    exact ⟨q, find, c, loaded_fits code size q inside⟩
  · rw [none]; intro _ _ m; simp [FnReader.byName] at m

end SoundProgram

end Ode
