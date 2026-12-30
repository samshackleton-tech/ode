import Read
import Slices
/-!
# The file that Ode writes for one function

For given parts `Object.file` of `proof-core/Object.lean` writes one file. Here it is, for one function that calls at most one other, as a list of its bytes; and `fn_object` accepts exactly this list.
-/

namespace OdeVerify

attribute [-simp] List.getD_eq_getElem?_getD
open Ode (Object)
open Ode.Object (number join repeated gap names symbol Section)

theorem nums_append (a b : ByteArray) : nums (a ++ b) = nums a ++ nums b := by unfold nums; rw [ByteArray.data_append, Array.toList_append, List.map_append]
theorem bytesOf_lt : ∀ (s n : Nat), ∀ b ∈ Ode.Enc.bytesOf s n, b < 256
  | 0, _, _, h => by cases h
  | s + 1, n, b, h => by
    rw [Ode.Enc.bytesOf] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact bytesOf_lt s _ b h
theorem nums_number (s n : Nat) : nums (number s n) = Ode.Enc.bytesOf s n := by
  unfold nums number
  rw [List.toList_toArray, List.map_map]
  conv => rhs; rw [← List.map_id (Ode.Enc.bytesOf s n)]
  exact List.map_congr_left fun b hb => by simp [Nat.mod_eq_of_lt (bytesOf_lt s n b hb)]
theorem nums_join (l : List ByteArray) : nums (join l) = l.flatMap nums := by
  have go : ∀ (l : List ByteArray) (a : ByteArray), nums (l.foldl (· ++ ·) a) = nums a ++ l.flatMap nums := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons b l ih => intro a; rw [List.foldl_cons, ih, nums_append, List.flatMap_cons, List.append_assoc]
  unfold join; rw [go]; rfl
theorem nums_repeated (n : Nat) : nums (repeated n (number 1 0)) = List.replicate n 0 := by
  unfold repeated; rw [nums_join]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih, nums_number]; rfl
theorem nums_extract (b : ByteArray) (i j : Nat) : nums (b.extract i j) = ((nums b).drop i).take (j - i) := by
  unfold nums; rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]

/-- A section's header, with where its name is and where its bytes are. -/
def headerOf (s : Section) (name at_ : Nat) : List Nat :=
  Ode.Enc.bytesOf 4 name ++ Ode.Enc.bytesOf 4 s.kind ++ Ode.Enc.bytesOf 8 s.flags ++ Ode.Enc.bytesOf 8 s.addr ++ Ode.Enc.bytesOf 8 at_ ++ Ode.Enc.bytesOf 8 (nums s.bytes).length ++ Ode.Enc.bytesOf 4 s.link ++ Ode.Enc.bytesOf 4 s.info ++
    Ode.Enc.bytesOf 8 s.align ++ Ode.Enc.bytesOf 8 s.entry

/-- What `Object.file` does with a section. -/
def layStep : ByteArray × List ByteArray → Section × Nat → ByteArray × List ByteArray := fun (body, headers) (s, name) =>
  let body := body ++ repeated (gap s.align body.size) (number 1 0)
  (body ++ s.bytes, headers ++ [join [number 4 name, number 4 s.kind, number 8 s.flags, number 8 s.addr, number 8 body.size, number 8 s.bytes.size, number 4 s.link, number 4 s.info, number 8 s.align, number 8 s.entry]])

/-- The sections laid out so far: these n bytes, and these headers. -/
def Laid (x : ByteArray × List ByteArray) (body headers : List Nat) (n : Nat) : Prop := nums x.1 = body ∧ x.2.flatMap nums = headers ∧ body.length = n

theorem Laid.step {x : ByteArray × List ByteArray} {body headers : List Nat} {n : Nat} (L : Laid x body headers n) (s : Section) (name : Nat) {g k : Nat} (hg : gap s.align n = g) {b : List Nat} (hb : nums s.bytes = b) (hk : b.length = k) :
    Laid (layStep x (s, name)) (body ++ List.replicate g 0 ++ b) (headers ++ headerOf s name (n + g)) (n + g + k) := by
  subst hb
  obtain ⟨b, h⟩ := x
  obtain ⟨h1, h2, hn⟩ := L
  dsimp only at h1 h2
  have size : b.size = n := by rw [← nums_length, h1, hn]
  unfold layStep Laid
  dsimp only
  rw [size, hg]
  have size' : (b ++ repeated g (number 1 0)).size = n + g := by rw [ByteArray.size_append, size, ← nums_length, nums_repeated, List.length_replicate]
  rw [size']
  refine ⟨by rw [nums_append, nums_append, nums_repeated, h1], ?_, by rw [List.length_append, List.length_append, List.length_replicate, hn, hk]⟩
  rw [List.flatMap_append, h2, List.flatMap_cons, List.flatMap_nil, List.append_nil, nums_join]
  unfold headerOf
  simp only [List.flatMap_cons, List.flatMap_nil, nums_number, List.append_nil, List.append_assoc, nums_length]

theorem length_bytesOf : ∀ s n : Nat, (Ode.Enc.bytesOf s n).length = s
  | 0, _ => rfl
  | s + 1, n => by rw [Ode.Enc.bytesOf, List.length_cons, length_bytesOf]

/-- The sections of a file that is to be linked, laid out one after another. -/
def laid (o : Object) : ByteArray × List ByteArray := (o.sections.zip (names (o.sections.map Section.name)).2).foldl layStep (repeated 64 (number 1 0), [repeated 64 (number 1 0)])
def headOf (arm : Bool) (size count : Nat) : ByteArray :=
  join [number 8 282584257676671, number 8 0, number 2 1, number 2 (if arm then 183 else 62), number 4 1, number 8 0, number 8 0, number 8 size, number 4 0, number 2 64, number 2 0, number 2 0, number 2 64, number 2 (count + 1), number 2 (count - 2)]

theorem file_eq {o : Object} (hp : o.program = false) : o.file = headOf o.arm ((laid o).1 ++ repeated (gap 8 (laid o).1.size) (number 1 0)).size o.sections.length ++
    ((laid o).1 ++ repeated (gap 8 (laid o).1.size) (number 1 0)).extract (headOf o.arm ((laid o).1 ++ repeated (gap 8 (laid o).1.size) (number 1 0)).size o.sections.length).size
      ((laid o).1 ++ repeated (gap 8 (laid o).1.size) (number 1 0)).size ++ join (laid o).2 := by
  unfold Object.file
  simp only [hp, Bool.false_eq_true, ite_false, List.append_nil]
  rfl

/-- The file, once its sections are laid out. -/
theorem file_is {o : Object} (hp : o.program = false) {body headers : List Nat} {n g : Nat} (L : Laid (laid o) (List.replicate 64 0 ++ body) headers n) (hg : gap 8 n = g) :
    nums o.file = nums (headOf o.arm (n + g) o.sections.length) ++ body ++ List.replicate g 0 ++ headers := by
  obtain ⟨L1, L2, hn⟩ := L
  rw [List.length_append, List.length_replicate] at hn
  rw [file_eq hp]
  generalize laid o = x at *
  have size : x.1.size = n := by rw [← nums_length, L1, List.length_append, List.length_replicate, hn]
  have size' : (x.1 ++ repeated (gap 8 x.1.size) (number 1 0)).size = n + g := by rw [ByteArray.size_append, size, hg, ← nums_length, nums_repeated, List.length_replicate]
  have sh : (headOf o.arm (n + g) o.sections.length).size = 64 := by
    unfold headOf; rw [← nums_length, nums_join]; simp only [List.flatMap_cons, List.flatMap_nil, nums_number, List.length_append, length_bytesOf, List.length_nil]
  rw [size', nums_append, nums_append, nums_join, L2, sh, nums_extract, nums_append, nums_repeated, size, hg, L1]
  have cut : ((List.replicate 64 0 ++ body ++ List.replicate g 0).drop 64).take (n + g - 64) = body ++ List.replicate g 0 := by
    rw [List.append_assoc, List.drop_left' (by simp), List.take_of_length_le (by rw [List.length_append, List.length_replicate]; omega)]
  rw [cut]; simp only [List.append_assoc]

/-! ## The file of one function -/

/-- The object of one function, which calls the function `other` if there is one. -/
def oneFile (arm : Bool) (own : String) (code : ByteArray) (other : Option String) (calls : List (Nat × Nat)) (contract proof : ByteArray) : Object :=
  { arm, fns := [(own, code)], needs := other.toList, calls, contract, proof }

section
variable {arm : Bool} {own : String} {code contract proof : ByteArray} {other : Option String} {calls : List (Nat × Nat)}

theorem one_program (h : own ≠ "_start") : (oneFile arm own code other calls contract proof).program = false := by
  unfold oneFile Object.program
  cases other <;> simp [h]
theorem one_text : (oneFile arm own code other calls contract proof).text = (code, [0]) := by
  unfold oneFile Object.text
  rw [List.foldl_cons, List.foldl_nil]
  cases arm <;> simp [gap, repeated, join]

def secText (code : ByteArray) : Section := { name := ".text", flags := 6, align := 16, bytes := code }
def secNote : Section := { name := ".note.GNU-stack" }
def secRela (bytes : ByteArray) : Section := { name := ".rela.text", kind := 4, flags := 64, link := 4, info := 1, align := 8, entry := 24, bytes }
def secSymtab (link : Nat) (bytes : ByteArray) : Section := { name := ".symtab", kind := 2, link, info := 1, align := 8, entry := 24, bytes }

theorem one_sections_none (h : own ≠ "_start") : (oneFile arm own code none [] contract proof).sections =
    [secText code, secNote, secSymtab 4 (oneFile arm own code none [] contract proof).symbols, { name := ".strtab", kind := 3, bytes := (names [own]).1 },
      { name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 }, { name := ".accord", bytes := contract }, { name := ".accord.proof", bytes := proof }] := by
  unfold Object.sections
  rw [one_program h, one_text]
  rfl
theorem one_sections_some {to : String} (h : own ≠ "_start") (hc : calls ≠ []) : (oneFile arm own code (some to) calls contract proof).sections =
    [secText code, secNote, secRela (oneFile arm own code (some to) calls contract proof).relocations, secSymtab 5 (oneFile arm own code (some to) calls contract proof).symbols, { name := ".strtab", kind := 3, bytes := (names [own, to]).1 },
      { name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 }, { name := ".accord", bytes := contract }, { name := ".accord.proof", bytes := proof }] := by
  have he : (oneFile arm own code (some to) calls contract proof).calls.isEmpty = false := by cases calls with | nil => exact absurd rfl hc | cons _ _ => rfl
  unfold Object.sections
  rw [one_program h, one_text, he]
  rfl

/-- Eight bytes. -/
def u (n : Nat) : List Nat := Ode.Enc.bytesOf 8 n

/-- A section's header, in numbers of eight bytes. -/
def secL (name_type flags at_ size link_info align entry : Nat) : List Nat := u name_type ++ u flags ++ u 0 ++ u at_ ++ u size ++ u link_info ++ u align ++ u entry
def symL (kind size : Nat) : List Nat := u kind ++ u 0 ++ u size

theorem one_base (h : own ≠ "_start") : Object.base (oneFile arm own code other calls contract proof) = 0 := by unfold Object.base; rw [one_program h]; rfl
theorem nums_symbol (name kind section_ value size : Nat) : nums (symbol name kind section_ value size) =
    Ode.Enc.bytesOf 4 name ++ Ode.Enc.bytesOf 1 kind ++ Ode.Enc.bytesOf 1 0 ++ Ode.Enc.bytesOf 2 section_ ++ u value ++ u size := by
  unfold symbol; rw [nums_join]; simp only [List.flatMap_cons, List.flatMap_nil, nums_number, List.append_nil, List.append_assoc]; rfl

theorem symbols_none (h : own ≠ "_start") : nums (oneFile arm own code none calls contract proof).symbols = symL 0 0 ++ symL 281552286121985 code.size := by
  have b := one_base (arm := arm) (code := code) (other := none) (calls := calls) (contract := contract) (proof := proof) h
  unfold Object.symbols
  rw [one_text, b]
  show nums (join [symbol 0 0 0 0 0, symbol 1 18 1 0 code.size]) = _
  rw [nums_join]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nums_symbol]; rfl
theorem symbols_some {to : String} (h : own ≠ "_start") (h59 : own.toUTF8.size = 59) : nums (oneFile arm own code (some to) calls contract proof).symbols = symL 0 0 ++ symL 281552286121985 code.size ++ symL 68719476797 0 := by
  have b := one_base (arm := arm) (code := code) (other := some to) (calls := calls) (contract := contract) (proof := proof) h
  unfold Object.symbols
  rw [one_text, b]
  show nums (join [symbol 0 0 0 0 0, symbol 1 18 1 0 code.size, symbol (number 1 0 ++ own.toUTF8 ++ number 1 0).size 16 0 0 0]) = _
  have : (number 1 0 ++ own.toUTF8 ++ number 1 0).size = 61 := by rw [ByteArray.size_append, ByteArray.size_append, h59]; rfl
  rw [this, nums_join]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nums_symbol, List.append_assoc]; rfl

/-- The relocations: calls of the other function, at these places. -/
theorem relocations_are {to : String} (h : arm = true → ∀ x ∈ calls, (Ode.Enc.le code x.1 4).getD 0 / 67108864 = 37) (h1 : ∀ x ∈ calls, x.2 = 1) : nums (oneFile arm own code (some to) calls contract proof).relocations =
    calls.flatMap fun x => u x.1 ++ u (if arm then 8589934875 else 8589934596) ++ u (if arm then 0 else 18446744073709551612) := by
  unfold Object.relocations
  rw [one_text]
  show nums (join (calls.map fun (place, k) => join [number 8 place, number 8 ((k + 1) * 4294967296 + if !arm then 4 else if (Ode.Enc.le code place 4).getD 0 / 67108864 == 37 then 283 else 282), number 8 (if arm then 0 else 18446744073709551612)])) = _
  rw [nums_join, List.flatMap_map]
  have each : ∀ x ∈ calls, nums (join [number 8 x.1, number 8 ((x.2 + 1) * 4294967296 + if !arm then 4 else if (Ode.Enc.le code x.1 4).getD 0 / 67108864 == 37 then 283 else 282), number 8 (if arm then 0 else 18446744073709551612)]) =
      u x.1 ++ u (if arm then 8589934875 else 8589934596) ++ u (if arm then 0 else 18446744073709551612) := fun x hx => by
    rw [nums_join, h1 x hx]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nums_number, List.append_assoc]
    cases arm
    · rfl
    · rw [h rfl x hx]; rfl
  have go : ∀ (l : List (Nat × Nat)) (f g : Nat × Nat → List Nat), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := fun l f g h => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
  exact go calls _ _ each

/-- Which bytes the names of the symbols are. -/
theorem names_one : nums (names [own]).1 = 0 :: nums own.toUTF8 ++ [0] := by
  show nums (number 1 0 ++ own.toUTF8 ++ number 1 0) = _
  rw [nums_append, nums_append, nums_number]; rfl
theorem names_two {to : String} : nums (names [own, to]).1 = 0 :: nums own.toUTF8 ++ [0] ++ nums to.toUTF8 ++ [0] := by
  show nums (number 1 0 ++ own.toUTF8 ++ number 1 0 ++ to.toUTF8 ++ number 1 0) = _
  rw [nums_append, nums_append, nums_append, nums_append, nums_number]; rfl

/-- The names of the sections. -/
def sectionNames (c : Nat) : List Nat := nums (names (if c = 0 then [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"] else [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"])).1

theorem names_none : (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).2 = [1, 7, 23, 31, 39, 49, 57] := by decide +kernel
theorem names_some : (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).2 = [1, 7, 23, 34, 42, 50, 60, 68] := by decide +kernel
theorem length_names : (sectionNames 0).length = 71 ∧ (sectionNames 1).length = 82 := by decide +kernel

theorem header_is {s : Section} {name at_ nt li : Nat} (h1 : Ode.Enc.bytesOf 4 name ++ Ode.Enc.bytesOf 4 s.kind = u nt) (h2 : Ode.Enc.bytesOf 4 s.link ++ Ode.Enc.bytesOf 4 s.info = u li) (h3 : s.addr = 0) :
    headerOf s name at_ = secL nt s.flags at_ (nums s.bytes).length li s.align s.entry := by
  unfold headerOf secL
  rw [h1, h3, List.append_assoc (as := _ ++ Ode.Enc.bytesOf 8 (nums s.bytes).length), h2]; rfl

theorem gap_one (n : Nat) : gap 1 n = 0 := by unfold gap; rw [Nat.mod_one]

def upTo8 (n : Nat) : List Nat := List.replicate (gap 8 n) 0

/-- What stands between the file's header and those of its sections: from code to proof. `c`: is another function called? -/
def bodyL (c : Nat) (code rel own other contract proof : List Nat) : List Nat :=
  code ++ upTo8 (64 + code.length) ++ rel ++ (symL 0 0 ++ symL 281552286121985 code.length ++ if c = 0 then [] else symL 68719476797 0) ++ (0 :: own ++ [0] ++ if c = 0 then [] else other ++ [0]) ++ sectionNames c ++ contract ++ proof
/-- The headers of the sections; the symbols start at s. -/
def headersL (c t r s a p : Nat) : List Nat :=
  secL 0 0 0 0 0 0 0 ++ secL 4294967297 6 64 t 0 16 0 ++ secL 4294967303 0 (64 + t) 0 0 1 0 ++ (if c = 0 then [] else secL 17179869207 64 (s - r) r 4294967300 8 24) ++ secL (8589934615 + 11 * c) 0 s (48 + 24 * c) (4294967300 + c) 8 24 ++
    secL (12884901919 + 11 * c) 0 (s + 48 + 24 * c) (61 + 60 * c) 0 1 0 ++ secL (12884901927 + 11 * c) 0 (s + 109 + 84 * c) (71 + 11 * c) 0 1 0 ++ secL (4294967345 + 11 * c) 0 (s + 180 + 95 * c) a 0 1 0 ++
    secL (4294967353 + 11 * c) 0 (s + 180 + 95 * c + a) p 0 1 0
/-- The file's header; the headers of the sections start at sh. -/
def headL (arm : Bool) (c sh : Nat) : List Nat := u 282584257676671 ++ u 0 ++ u (4294967297 + 65536 * if arm then 183 else 62) ++ u 0 ++ u 0 ++ u sh ++ u 274877906944 ++ u (1407409247485952 + 281479271677952 * c)

theorem head_bytes (arm : Bool) (sh : Nat) : nums (headOf arm sh 7) = headL arm 0 sh ∧ nums (headOf arm sh 8) = headL arm 1 sh := by
  unfold headOf
  constructor <;> (rw [nums_join]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, nums_number]; cases arm <;> rfl)

/-- All the bytes of the file, where no other function is called. -/
theorem file_none (h : own ≠ "_start") (h59 : own.toUTF8.size = 59) {s sh : Nat} (hs : s = 64 + code.size + gap 8 (64 + code.size)) (hsh : sh = s + 180 + contract.size + proof.size + gap 8 (s + 180 + contract.size + proof.size)) :
    nums (oneFile arm own code none [] contract proof).file = headL arm 0 sh ++ bodyL 0 (nums code) [] (nums own.toUTF8) [] (nums contract) (nums proof) ++ upTo8 (s + 180 + contract.size + proof.size) ++ headersL 0 code.size 0 s contract.size proof.size := by
  generalize hg : gap 8 (64 + code.size) = g at hs
  generalize hg' : gap 8 (s + 180 + contract.size + proof.size) = g' at hsh
  have ln := length_names.1
  have ly : (symL 0 0 ++ symL 281552286121985 code.size).length = 48 := by simp only [List.length_append, symL, u, length_bytesOf]
  have lt : (0 :: nums own.toUTF8 ++ [0]).length = 61 := by simp only [List.length_append, List.length_cons, List.length_nil, nums_length, h59]
  have y := symbols_none (arm := arm) (code := code) (calls := []) (contract := contract) (proof := proof) h
  have x := one_sections_none (arm := arm) (code := code) (contract := contract) (proof := proof) h
  have L0 : Laid (repeated 64 (number 1 0), [repeated 64 (number 1 0)]) (List.replicate 64 0) (List.replicate 64 0) 64 := ⟨nums_repeated 64, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact nums_repeated 64, List.length_replicate⟩
  have L1 := L0.step (secText code) 1 (g := 0) (by show gap 16 64 = 0; decide) rfl (nums_length code)
  have L2 := L1.step secNote 7 (gap_one _) rfl rfl
  have L3 := L2.step (secSymtab 4 (oneFile arm own code none [] contract proof).symbols) 23 (g := g) hg y ly
  have L4 := L3.step { name := ".strtab", kind := 3, bytes := (names [own]).1 } 31 (gap_one _) names_one lt
  have L5 := L4.step { name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 } 39 (gap_one _) (b := sectionNames 0) rfl ln
  have L6 := L5.step { name := ".accord", bytes := contract } 49 (gap_one _) rfl (nums_length contract)
  have L7 := L6.step { name := ".accord.proof", bytes := proof } 57 (gap_one _) rfl (nums_length proof)
  have he : laid (oneFile arm own code none [] contract proof) = layStep (layStep (layStep (layStep (layStep (layStep (layStep (repeated 64 (number 1 0), [repeated 64 (number 1 0)]) (secText code, 1)) (secNote, 7))
      (secSymtab 4 (oneFile arm own code none [] contract proof).symbols, 23)) ({ name := ".strtab", kind := 3, bytes := (names [own]).1 }, 31))
      ({ name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 }, 39)) ({ name := ".accord", bytes := contract }, 49)) ({ name := ".accord.proof", bytes := proof }, 57) := by
    unfold laid; rw [x]
    show (List.zip _ (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).2).foldl _ _ = _
    rw [names_none]; rfl
  rw [← he] at L7
  obtain ⟨b, hd, n⟩ := L7
  have e1 := fun a => header_is (s := secText code) (name := 1) (at_ := a) (nt := 4294967297) (li := 0) rfl rfl rfl
  have e2 := fun a => header_is (s := secNote) (name := 7) (at_ := a) (nt := 4294967303) (li := 0) rfl rfl rfl
  have e3 := fun a => header_is (s := secSymtab 4 (oneFile arm own code none [] contract proof).symbols) (name := 23) (at_ := a) (nt := 8589934615) (li := 4294967300) rfl (by show Ode.Enc.bytesOf 4 4 ++ Ode.Enc.bytesOf 4 1 = u 4294967300; decide) rfl
  have e4 := fun a => header_is (s := { name := ".strtab", kind := 3, bytes := (names [own]).1 }) (name := 31) (at_ := a) (nt := 12884901919) (li := 0) rfl rfl rfl
  have e5 := fun a => header_is (s := { name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 }) (name := 39) (at_ := a) (nt := 12884901927) (li := 0) rfl rfl rfl
  have e6 := fun a => header_is (s := { name := ".accord", bytes := contract }) (name := 49) (at_ := a) (nt := 4294967345) (li := 0) rfl rfl rfl
  have e7 := fun a => header_is (s := { name := ".accord.proof", bytes := proof }) (name := 57) (at_ := a) (nt := 4294967353) (li := 0) rfl rfl rfl
  have z : (List.replicate 64 0 : List Nat) = secL 0 0 0 0 0 0 0 := rfl
  have n0 : nums secNote.bytes = [] := rfl
  rw [n0, List.length_nil] at n hd
  rw [n0] at b
  have pos : 64 + 0 + code.size + 0 + 0 + g = s := by omega
  rw [pos] at n hd
  have count : (oneFile arm own code none [] contract proof).sections.length = 7 := by rw [x]; rfl
  have B : nums (laid (oneFile arm own code none [] contract proof)).1 = List.replicate 64 0 ++ bodyL 0 (nums code) [] (nums own.toUTF8) [] (nums contract) (nums proof) := by
    rw [b]; unfold bodyL upTo8; rw [nums_length, hg]; simp only [List.replicate_zero, List.append_nil, List.append_assoc, ite_true]; rfl
  have H : (laid (oneFile arm own code none [] contract proof)).2.flatMap nums = headersL 0 code.size 0 s contract.size proof.size := by
    rw [hd, e1, e2, e3, e4, e5, e6, e7, z]
    have l1 : (nums (secText code).bytes).length = code.size := nums_length code
    have l3 : (nums (secSymtab 4 (oneFile arm own code none [] contract proof).symbols).bytes).length = 48 := by rw [show (secSymtab 4 (oneFile arm own code none [] contract proof).symbols).bytes = (oneFile arm own code none [] contract proof).symbols from rfl, y, ly]
    simp only [l1, l3, n0, names_one, lt, nums_length contract, nums_length proof, show (nums (names [".text", ".note.GNU-stack", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1).length = 71 from ln, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, List.length_nil]
    unfold headersL
    simp only [ite_true, List.append_nil, Nat.mul_zero, Nat.add_zero, Nat.add_assoc, List.append_assoc]
    rfl
  have N : (List.replicate 64 0 ++ bodyL 0 (nums code) [] (nums own.toUTF8) [] (nums contract) (nums proof)).length = s + 180 + contract.size + proof.size := by
    rw [← B, b, n]; omega
  have F := file_is (o := oneFile arm own code none [] contract proof) (one_program h) ⟨B, H, N⟩ hg'
  rw [F, count, show (oneFile arm own code none [] contract proof).arm = arm from rfl, (head_bytes arm _).1, hsh]
  unfold upTo8; rw [hg']

/-- All the bytes of the file, where another function is called. -/
theorem file_some {to : String} (h : own ≠ "_start") (h59 : own.toUTF8.size = 59) (h59' : to.toUTF8.size = 59) (hc : calls ≠ []) {rel : List Nat} (hr : nums (oneFile arm own code (some to) calls contract proof).relocations = rel) (r8 : rel.length % 8 = 0) {s sh : Nat}
    (hs : s = 64 + code.size + gap 8 (64 + code.size) + rel.length) (hsh : sh = s + 275 + contract.size + proof.size + gap 8 (s + 275 + contract.size + proof.size)) :
    nums (oneFile arm own code (some to) calls contract proof).file =
      headL arm 1 sh ++ bodyL 1 (nums code) rel (nums own.toUTF8) (nums to.toUTF8) (nums contract) (nums proof) ++ upTo8 (s + 275 + contract.size + proof.size) ++ headersL 1 code.size rel.length s contract.size proof.size := by
  generalize hg : gap 8 (64 + code.size) = g at hs
  generalize hg' : gap 8 (s + 275 + contract.size + proof.size) = g' at hsh
  have ln := length_names.2
  have ly : (symL 0 0 ++ symL 281552286121985 code.size ++ symL 68719476797 0).length = 72 := by simp only [List.length_append, symL, u, length_bytesOf]
  have lt : (0 :: nums own.toUTF8 ++ [0] ++ nums to.toUTF8 ++ [0]).length = 121 := by simp only [List.length_append, List.length_cons, List.length_nil, nums_length, h59, h59']
  have y := symbols_some (arm := arm) (code := code) (calls := calls) (contract := contract) (proof := proof) (to := to) h h59
  have x := one_sections_some (arm := arm) (code := code) (contract := contract) (proof := proof) (to := to) h hc
  have count : (oneFile arm own code (some to) calls contract proof).sections.length = 8 := by rw [x]; rfl
  have L0 : Laid (repeated 64 (number 1 0), [repeated 64 (number 1 0)]) (List.replicate 64 0) (List.replicate 64 0) 64 := ⟨nums_repeated 64, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact nums_repeated 64, List.length_replicate⟩
  have L1 := L0.step (secText code) 1 (g := 0) (by show gap 16 64 = 0; decide) rfl (nums_length code)
  have L2 := L1.step secNote 7 (gap_one _) rfl rfl
  have L3 := L2.step (secRela (oneFile arm own code (some to) calls contract proof).relocations) 23 (g := g) hg hr rfl
  have even : gap 8 (64 + 0 + code.size + 0 + (nums secNote.bytes).length + g + rel.length) = 0 := by
    rw [show (nums secNote.bytes).length = 0 from rfl]; unfold gap at hg ⊢; omega
  have L4 := L3.step (secSymtab 5 (oneFile arm own code (some to) calls contract proof).symbols) 34 (g := 0) even y ly
  have L5 := L4.step { name := ".strtab", kind := 3, bytes := (names [own, to]).1 } 42 (gap_one _) names_two lt
  have L6 := L5.step { name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 } 50 (gap_one _) (b := sectionNames 1) rfl ln
  have L7 := L6.step { name := ".accord", bytes := contract } 60 (gap_one _) rfl (nums_length contract)
  have L8 := L7.step { name := ".accord.proof", bytes := proof } 68 (gap_one _) rfl (nums_length proof)
  have he' : laid (oneFile arm own code (some to) calls contract proof) = layStep (layStep (layStep (layStep (layStep (layStep (layStep (layStep (repeated 64 (number 1 0), [repeated 64 (number 1 0)]) (secText code, 1)) (secNote, 7))
      (secRela (oneFile arm own code (some to) calls contract proof).relocations, 23)) (secSymtab 5 (oneFile arm own code (some to) calls contract proof).symbols, 34)) ({ name := ".strtab", kind := 3, bytes := (names [own, to]).1 }, 42))
      ({ name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 }, 50)) ({ name := ".accord", bytes := contract }, 60)) ({ name := ".accord.proof", bytes := proof }, 68) := by
    unfold laid; rw [x]
    show (List.zip _ (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).2).foldl _ _ = _
    rw [names_some]; rfl
  rw [← he'] at L8
  obtain ⟨b, hd, n⟩ := L8
  have e1 := fun a => header_is (s := secText code) (name := 1) (at_ := a) (nt := 4294967297) (li := 0) rfl rfl rfl
  have e2 := fun a => header_is (s := secNote) (name := 7) (at_ := a) (nt := 4294967303) (li := 0) rfl rfl rfl
  have e3 := fun a => header_is (s := secRela (oneFile arm own code (some to) calls contract proof).relocations) (name := 23) (at_ := a) (nt := 17179869207) (li := 4294967300) rfl (by show Ode.Enc.bytesOf 4 4 ++ Ode.Enc.bytesOf 4 1 = u 4294967300; decide) rfl
  have e4 := fun a => header_is (s := secSymtab 5 (oneFile arm own code (some to) calls contract proof).symbols) (name := 34) (at_ := a) (nt := 8589934626) (li := 4294967301) rfl (by show Ode.Enc.bytesOf 4 5 ++ Ode.Enc.bytesOf 4 1 = u 4294967301; decide) rfl
  have e5 := fun a => header_is (s := { name := ".strtab", kind := 3, bytes := (names [own, to]).1 }) (name := 42) (at_ := a) (nt := 12884901930) (li := 0) rfl rfl rfl
  have e6 := fun a => header_is (s := { name := ".shstrtab", kind := 3, bytes := (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1 }) (name := 50) (at_ := a) (nt := 12884901938) (li := 0) rfl rfl rfl
  have e7 := fun a => header_is (s := { name := ".accord", bytes := contract }) (name := 60) (at_ := a) (nt := 4294967356) (li := 0) rfl rfl rfl
  have e8 := fun a => header_is (s := { name := ".accord.proof", bytes := proof }) (name := 68) (at_ := a) (nt := 4294967364) (li := 0) rfl rfl rfl
  have z : (List.replicate 64 0 : List Nat) = secL 0 0 0 0 0 0 0 := rfl
  have n0 : nums secNote.bytes = [] := rfl
  rw [n0, List.length_nil] at n hd
  rw [n0] at b
  have pos : 64 + 0 + code.size + 0 + 0 + g = s - rel.length := by omega
  have pos' : s - rel.length + rel.length = s := by omega
  rw [pos, pos'] at n hd
  have B : nums (laid (oneFile arm own code (some to) calls contract proof)).1 = List.replicate 64 0 ++ bodyL 1 (nums code) rel (nums own.toUTF8) (nums to.toUTF8) (nums contract) (nums proof) := by
    rw [b]; unfold bodyL upTo8; rw [nums_length, hg]; simp only [List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, List.cons_append, Nat.one_ne_zero, ite_false]; rfl
  have H : (laid (oneFile arm own code (some to) calls contract proof)).2.flatMap nums = headersL 1 code.size rel.length s contract.size proof.size := by
    rw [hd, e1, e2, e3, e4, e5, e6, e7, e8, z]
    have l1 : (nums (secText code).bytes).length = code.size := nums_length code
    have l3 : (nums (secRela (oneFile arm own code (some to) calls contract proof).relocations).bytes).length = rel.length := by rw [show (secRela (oneFile arm own code (some to) calls contract proof).relocations).bytes = (oneFile arm own code (some to) calls contract proof).relocations from rfl, hr]
    have l4 : (nums (secSymtab 5 (oneFile arm own code (some to) calls contract proof).symbols).bytes).length = 72 := by rw [show (secSymtab 5 (oneFile arm own code (some to) calls contract proof).symbols).bytes = (oneFile arm own code (some to) calls contract proof).symbols from rfl, y, ly]
    simp only [l1, l3, l4, n0, names_two, lt, nums_length contract, nums_length proof, show (nums (names [".text", ".note.GNU-stack", ".rela.text", ".symtab", ".strtab", ".shstrtab", ".accord", ".accord.proof"]).1).length = 82 from ln, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, List.length_nil]
    unfold headersL
    simp only [Nat.one_ne_zero, ite_false, Nat.mul_one, Nat.reduceAdd, Nat.add_assoc, List.append_assoc]
    rfl
  have N : (List.replicate 64 0 ++ bodyL 1 (nums code) rel (nums own.toUTF8) (nums to.toUTF8) (nums contract) (nums proof)).length = s + 275 + contract.size + proof.size := by
    rw [← B, b, n]; omega
  have F := file_is (o := oneFile arm own code (some to) calls contract proof) (one_program h) ⟨B, H, N⟩ hg'
  rw [F, count, show (oneFile arm own code (some to) calls contract proof).arm = arm from rfl, (head_bytes arm _).2, hsh]
  unfold upTo8; rw [hg']

end

/-! ## What `fn_object` finds in a file -/

/-- At byte i of b stand the bytes l. -/
def Has (b : List Nat) (i : Nat) (l : List Nat) : Prop := (b.drop i).take l.length = l

section
variable {b : List Nat} {i : Nat} {x y : List Nat}

theorem Has.append (h1 : Has b i x) (h2 : Has b (i + x.length) y) : Has b i (x ++ y) := by
  unfold Has at *; rw [List.length_append, List.take_add, h1, List.drop_drop, h2]
theorem Has.right (h : Has b i (x ++ y)) : Has b (i + x.length) y := by
  unfold Has at *
  have := congrArg (List.drop x.length) h
  rw [List.length_append, List.drop_take, List.drop_drop, List.drop_left' rfl, Nat.add_sub_cancel_left] at this; exact this
theorem Has.left (h : Has b i (x ++ y)) : Has b i x := by
  unfold Has at *
  have := congrArg (List.take x.length) h
  rw [List.length_append, List.take_take, List.take_left' rfl, Nat.min_eq_left (by omega)] at this; exact this
theorem Has.nil : Has b i [] := rfl
theorem Has.whole (h : Has b 0 x) (n : x.length = b.length) : b = x := by unfold Has at h; rw [List.drop_zero, List.take_of_length_le (by omega)] at h; exact h
theorem has_one {v : Nat} (h : b.getD i 0 = v) (lt : i < b.length) : Has b i [v] := by
  unfold Has; rw [List.drop_eq_getElem_cons lt, List.length_singleton, List.take_succ_cons, List.take_zero, ← h, get_at lt]
theorem has_slice {j : Nat} (h1 : i ≤ j) (h2 : j ≤ b.length) : Has b i (b.extract i j) := by
  unfold Has; rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

/-- Eight bytes that are the number v. -/
theorem has_u {v : Nat} (bytes : ∀ j, b.getD j 0 < 256) (h : elf.rd_u64 b i = v) (le : i + 8 ≤ b.length) : Has b i (u v) := by
  have e : u v = [b.getD i 0] ++ [b.getD (i + 1) 0] ++ [b.getD (i + 2) 0] ++ [b.getD (i + 3) 0] ++ [b.getD (i + 4) 0] ++ [b.getD (i + 5) 0] ++ [b.getD (i + 6) 0] ++ [b.getD (i + 7) 0] := by
    simp only [elf.rd_u64, InLean.readLE_8, InLean.readLE_4, InLean.readLE_2] at h
    have h0 := bytes i; have h1 := bytes (i + 1); have h2 := bytes (i + 2); have h3 := bytes (i + 3); have h4 := bytes (i + 4); have h5 := bytes (i + 5); have h6 := bytes (i + 6); have h7 := bytes (i + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h
    unfold u; simp only [Ode.Enc.bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    generalize b.getD i 0 = b0 at *; generalize b.getD (i + 1) 0 = b1 at *; generalize b.getD (i + 2) 0 = b2 at *; generalize b.getD (i + 3) 0 = b3 at *
    generalize b.getD (i + 4) 0 = b4 at *; generalize b.getD (i + 5) 0 = b5 at *; generalize b.getD (i + 6) 0 = b6 at *; generalize b.getD (i + 7) 0 = b7 at *
    clear bytes le; subst h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  rw [e]
  refine ((((((has_one rfl (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_ |>.append ?_
  all_goals exact has_one rfl (by simp only [List.length_append, List.length_singleton]; omega)
theorem has_zeros {n : Nat} (h : ∀ j, i ≤ j → j < i + n → b.getD j 0 = 0) (le : i + n ≤ b.length) : Has b i (List.replicate n 0) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    exact (has_one (h i (Nat.le_refl _) (by omega)) (by omega)).append (y := List.replicate n 0) (ih (fun j a b => h j (by simp at a; omega) (by simp at b; omega)) (by simp; omega))

theorem zeros_are : ∀ (n o to : Nat), to - o = n → fn_object.zeros b o to ≠ 0 → ∀ j, o ≤ j → j < to → b.getD j 0 = 0
  | 0, o, to, h, _, j, h1, h2 => by omega
  | n + 1, o, to, h, z, j, h1, h2 => by
    rw [fn_object.zeros, ite_eq_right (by omega)] at z
    split at z
    · exact absurd rfl z
    next c =>
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [← e]; exact Decidable.not_not.mp c
      · exact zeros_are n (o + 1) to (by omega) z j e h2

/-- A section's header. -/
theorem has_sec (bytes : ∀ j, b.getD j 0 < 256) {nt fl of sz li al en : Nat} (h : fn_object.sec_ok b i nt fl of sz li al en ≠ 0) (le : i + 64 ≤ b.length) : Has b i (secL nt fl of sz li al en) := by
  unfold fn_object.sec_ok at h
  repeat' (split at h; exact absurd rfl h)
  rename_i h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Decidable.not_not, ne_eq] at h1 h2 h3 h4 h5 h6 h7 h8
  unfold secL
  refine ((((((((has_u bytes h1 (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_)
  all_goals simp only [List.length_append, u, length_bytesOf, Nat.reduceAdd]
  all_goals first | exact has_u bytes h2 (by omega) | exact has_u bytes h3 (by omega) | exact has_u bytes h4 (by omega) | exact has_u bytes h5 (by omega) | exact has_u bytes h6 (by omega) | exact has_u bytes h7 (by omega) | exact has_u bytes h8 (by omega)

theorem has_symbol (bytes : ∀ j, b.getD j 0 < 256) {kind size : Nat} (h : fn_object.symbol_ok b i kind size ≠ 0) (le : i + 24 ≤ b.length) : Has b i (symL kind size) := by
  unfold fn_object.symbol_ok at h
  repeat' (split at h; exact absurd rfl h)
  rename_i h1 h2 h3
  simp only [Decidable.not_not, ne_eq] at h1 h2 h3
  unfold symL
  refine ((has_u bytes h1 (by omega)).append ?_).append ?_
  all_goals simp only [List.length_append, u, length_bytesOf, Nat.reduceAdd]
  · exact has_u bytes h2 (by omega)
  · exact has_u bytes h3 (by omega)

theorem has_head (bytes : ∀ j, b.getD j 0 < 256) {arm : Bool} {c sh : Nat} (h : fn_object.header_ok b (if arm then 183 else 62) c sh ≠ 0) (le : 64 ≤ b.length) : Has b 0 (headL arm c sh) := by
  unfold headL
  generalize (if arm = true then 183 else 62) = mach at h ⊢
  unfold fn_object.header_ok at h
  repeat' (split at h; exact absurd rfl h)
  rename_i h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Decidable.not_not, ne_eq] at h1 h2 h3 h4 h5 h6 h7 h8
  refine ((((((((has_u bytes h1 (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_)
  all_goals simp only [List.length_append, u, length_bytesOf, Nat.reduceAdd]
  · exact has_u bytes h2 (by omega)
  · exact has_u bytes h3 (by omega)
  · exact has_u bytes h4 (by omega)
  · exact has_u bytes h5 (by omega)
  · exact has_u bytes h6 (by omega)
  · exact has_u bytes h7 (by omega)
  · exact has_u bytes h8 (by omega)

theorem length_secL (nt fl of sz li al en : Nat) : (secL nt fl of sz li al en).length = 64 := by simp only [secL, List.length_append, u, length_bytesOf]
theorem length_symL (kind size : Nat) : (symL kind size).length = 24 := by simp only [symL, List.length_append, u, length_bytesOf]

theorem up8_is (n : Nat) : fn_object.up8 n = n + gap 8 n := by unfold fn_object.up8 gap; omega

/-- The headers of the sections. -/
theorem has_headers (bytes : ∀ j, b.getD j 0 < 256) {c t r a p sh : Nat} (hc : c = 0 ∨ c = 1) (h1 : fn_object.first_secs_ok b c t r sh ≠ 0) (h2 : fn_object.last_secs_ok b c (fn_object.sym_at t r) a p (sh + 192 + 64 * c) ≠ 0) (le : sh + 512 + 64 * c ≤ b.length) :
    Has b sh (headersL c t r (fn_object.sym_at t r) a p) := by
  unfold fn_object.first_secs_ok at h1
  split at h1; exact absurd rfl h1
  next a1 =>
  split at h1; exact absurd rfl h1
  next a2 =>
  split at h1; exact absurd rfl h1
  next a3 =>
  unfold fn_object.last_secs_ok at h2
  split at h2; exact absurd rfl h2
  next b1 =>
  split at h2; exact absurd rfl h2
  next b2 =>
  split at h2; exact absurd rfl h2
  next b3 =>
  split at h2; exact absurd rfl h2
  next b4 =>
  unfold headersL
  rcases hc with rfl | rfl
  · refine ((((((((has_sec bytes a1 (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_
    all_goals simp only [List.length_append, length_secL, ite_true, List.length_nil, Nat.reduceAdd, Nat.add_zero]
    · exact has_sec bytes a2 (by omega)
    · exact has_sec bytes a3 (by omega)
    · exact .nil
    · exact has_sec bytes b1 (by omega)
    · exact has_sec bytes b2 (by omega)
    · exact has_sec bytes b3 (by omega)
    · exact has_sec bytes b4 (by omega)
    · exact has_sec bytes h2 (by omega)
  · rw [ite_eq_right (by decide), up8_is] at h1
    have ro : fn_object.sym_at t r - r = 64 + t + gap 8 (64 + t) := by unfold fn_object.sym_at; rw [up8_is]; omega
    rw [ro]
    refine ((((((((has_sec bytes a1 (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_
    all_goals simp only [List.length_append, length_secL, Nat.one_ne_zero, ite_false, Nat.reduceAdd, Nat.reduceMul]
    · exact has_sec bytes a2 (by omega)
    · exact has_sec bytes a3 (by omega)
    · exact has_sec bytes h1 (by omega)
    · exact has_sec bytes b1 (by omega)
    · exact has_sec bytes b2 (by omega)
    · exact has_sec bytes b3 (by omega)
    · exact has_sec bytes b4 (by omega)
    · exact has_sec bytes h2 (by omega)

theorem Has.drop (h : Has b i x) (k : Nat) (le : k ≤ x.length) : Has b (i + k) (x.drop k) := by
  have := h; rw [← List.take_append_drop k x] at this
  have := this.right; rwa [List.length_take, Nat.min_eq_left le] at this

/-- The names of the sections. -/
theorem has_section_names (bytes : ∀ j, b.getD j 0 < 256) {c : Nat} (hc : c = 0 ∨ c = 1) (h : fn_object.section_names_ok b c i ≠ 0) (le : i + 71 + 11 * c ≤ b.length) : Has b i (sectionNames c) := by
  have next : ∀ {p : Prop} [Decidable p] {x : Nat}, (if p then 0 else x) ≠ 0 → ¬p ∧ x ≠ 0 := by intro p _ x h; by_cases c : p; rw [ite_eq_left c] at h; exact absurd rfl h; rw [ite_eq_right c] at h; exact ⟨c, h⟩
  unfold fn_object.section_names_ok at h
  obtain ⟨a1, h⟩ := next h
  obtain ⟨a2, h⟩ := next h
  obtain ⟨a3, h⟩ := next h
  obtain ⟨a4, h⟩ := next h
  obtain ⟨a5, h⟩ := next h
  obtain ⟨a6, h⟩ := next h
  obtain ⟨a7, h⟩ := next h
  obtain ⟨a8, h⟩ := next h
  obtain ⟨a9, h⟩ := next h
  obtain ⟨a10, h⟩ := next h
  obtain ⟨a11, -⟩ := next h
  replace a1 := Decidable.not_not.mp a1
  replace a2 := Decidable.not_not.mp a2
  replace a3 := Decidable.not_not.mp a3
  replace a6 := Decidable.not_not.mp a6
  replace a7 := Decidable.not_not.mp a7
  replace a8 := Decidable.not_not.mp a8
  replace a9 := Decidable.not_not.mp a9
  replace a10 := Decidable.not_not.mp a10
  replace a11 := Decidable.not_not.mp a11
  rcases hc with rfl | rfl
  · rw [show sectionNames 0 = u 3314777386191695360 ++ u 6146928806003502958 ++ (u 30227092724723029).drop 1 ++ u 27691700398420782 ++ u 27691700481979182 ++ u 7022363563455443758 ++ u 8245918721221984354 ++ u 8245918721221984356 ++ u 28832972076494436 by decide +kernel]
    refine ((((((((has_u bytes a1 (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_
    all_goals simp only [List.length_append, List.length_drop, u, length_bytesOf, Nat.reduceAdd, Nat.reduceSub]
    · exact has_u bytes a2 (by omega)
    · exact (has_u bytes a3 (by omega)).drop 1 (by simp [u, length_bytesOf])
    · exact has_u bytes a6 (by omega)
    · exact has_u bytes a7 (by omega)
    · exact has_u bytes a8 (by omega)
    · exact has_u bytes a9 (by omega)
    · exact has_u bytes a10 (by omega)
    · exact has_u bytes a11 (by omega)
  · replace a4 : elf.rd_u64 b (i + 23) = 7310519091094450734 := Decidable.byContradiction fun e => a4 ⟨rfl, e⟩
    replace a5 : elf.rd_u64 b (i + 26) = 32783474434662764 := Decidable.byContradiction fun e => a5 ⟨rfl, e⟩
    rw [show sectionNames 1 = u 3314777386191695360 ++ u 6146928806003502958 ++ (u 30227092724723029).drop 1 ++ u 7310519091094450734 ++ (u 32783474434662764).drop 5 ++ u 27691700398420782 ++ u 27691700481979182 ++ u 7022363563455443758 ++ u 8245918721221984354 ++ u 8245918721221984356 ++
      u 28832972076494436 by decide +kernel]
    refine ((((((((((has_u bytes a1 (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_
    all_goals simp only [List.length_append, List.length_drop, u, length_bytesOf, Nat.reduceAdd, Nat.reduceSub]
    · exact has_u bytes a2 (by omega)
    · exact (has_u bytes a3 (by omega)).drop 1 (by simp [u, length_bytesOf])
    · exact has_u bytes a4 (by omega)
    · exact (has_u bytes a5 (by omega)).drop 5 (by simp [u, length_bytesOf])
    · exact has_u bytes a6 (by omega)
    · exact has_u bytes a7 (by omega)
    · exact has_u bytes a8 (by omega)
    · exact has_u bytes a9 (by omega)
    · exact has_u bytes a10 (by omega)
    · exact has_u bytes a11 (by omega)

/-! ### The names of the functions -/

/-- The bytes of the name `accord_` with these characters after it. -/
def nameL (id : List Nat) : List Nat := [97, 99, 99, 111, 114, 100, 95] ++ id

theorem same_id : ∀ (n k : Nat), 52 - k = n → ∀ {o : Nat} {id : List Nat}, elf.eq_cid_at b o id k ≠ 0 → ∀ j, k ≤ j → j < 52 → b.getD (o + j) 0 = id.getD j 0
  | 0, k, h, _, _, _, j, h1, h2 => by omega
  | n + 1, k, h, o, id, e, j, h1, h2 => by
    rw [elf.eq_cid_at, ite_eq_right (by omega)] at e
    split at e
    next c =>
      rcases Nat.eq_or_lt_of_le h1 with g | g
      · rw [← g]; exact c
      · exact same_id n (k + 1) (by omega) e j g h2
    · exact absurd rfl e

theorem has_list (h : ∀ j (lt : j < x.length), b.getD (i + j) 0 = x[j]) (le : i + x.length ≤ b.length) : Has b i x := by
  unfold Has
  apply List.ext_getElem (by rw [List.length_take, List.length_drop]; omega)
  intro j h1 h2
  have := h j h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
  rw [List.getElem_take, List.getElem_drop]; exact this

/-- `accord_` and the 52 characters, closed by a zero. -/
theorem has_name {id : List Nat} (n : id.length = 52) (h : fn_object.name_ok b i id ≠ 0) (le : i + 60 ≤ b.length) : Has b i (nameL id ++ [0]) := by
  unfold fn_object.name_ok at h
  split at h; exact absurd rfl h
  next z =>
  unfold elf.is_ode_cid_name at h
  split at h
  next c =>
    obtain ⟨-, c0, c1, c2, c3, c4, c5, c6⟩ := c
    have same := same_id 52 0 rfl h
    unfold nameL
    refine Has.append (Has.append (has_list (fun j lt => ?_) (by simp; omega)) (has_list (fun j lt => ?_) (by simp [n]; omega))) (by rw [List.length_append, n]; exact has_one (Decidable.not_not.mp z) (by simp; omega))
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by simp at lt; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · show b.getD (i + 7 + j) 0 = _
      rw [same j (Nat.zero_le _) (by omega)]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; rfl
  · exact absurd rfl h

/-- `accord_` and 52 characters, whichever they are. -/
theorem has_some_name (bytes : ∀ j, b.getD j 0 < 256) (h : fn_object.some_name_ok b i ≠ 0) (le : i + 60 ≤ b.length) : Has b i (nameL (b.extract (i + 7) (i + 59)) ++ [0]) := by
  unfold fn_object.some_name_ok at h
  split at h; exact absurd rfl h
  next a1 =>
  split at h; exact absurd rfl h
  next a2 =>
  split at h; exact absurd rfl h
  next a3 =>
  replace a1 := Decidable.not_not.mp a1; replace a2 := Decidable.not_not.mp a2; replace a3 := Decidable.not_not.mp a3
  simp only [elf.rd_u32, InLean.readLE_4, InLean.readLE_2] at a1 a2
  simp only [Nat.add_assoc, Nat.reduceAdd] at a1 a2
  have b0 := bytes i; have b1 := bytes (i + 1); have b2 := bytes (i + 2); have b3 := bytes (i + 3); have b4 := bytes (i + 4); have b5 := bytes (i + 5); have b6 := bytes (i + 6)
  have l : (b.extract (i + 7) (i + 59)).length = 52 := by rw [List.length_take, List.length_drop]; omega
  unfold nameL
  refine Has.append (Has.append (has_list (fun j lt => ?_) (by simp; omega)) (by simp only [List.length_cons, List.length_nil]; exact has_slice (by omega) (by omega))) (by rw [List.length_append, l]; exact has_one a3 (by simp; omega))
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by simp at lt; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]; omega)

/-! ### All of it -/

theorem Has.at {j : Nat} (h : Has b i x) (e : i = j) : Has b j x := e ▸ h

/-- The symbols, and their names. -/
theorem has_symbols (bytes : ∀ j, b.getD j 0 < 256) {want : List Nat} {c t s : Nat} (n : want.length = 52) (hc : c = 0 ∨ c = 1) (h : fn_object.symbols_ok b want c t s ≠ 0) (le : s + 109 + 84 * c ≤ b.length) :
    Has b s (symL 0 0 ++ symL 281552286121985 t ++ if c = 0 then [] else symL 68719476797 0) ∧
    Has b (s + 48 + 24 * c) (0 :: nameL want ++ [0] ++ if c = 0 then [] else nameL (b.extract (s + 140) (s + 192)) ++ [0]) := by
  have ln : (nameL want ++ [0]).length = 60 := by simp [nameL, n]
  unfold fn_object.symbols_ok at h
  split at h; exact absurd rfl h
  next a1 =>
  split at h; exact absurd rfl h
  next a2 =>
  have two := (has_symbol bytes a1 (by omega)).append ((has_symbol bytes a2 (by omega)).at (by rw [length_symL]))
  rcases hc with rfl | rfl
  · rw [ite_eq_left rfl] at h
    split at h; exact absurd rfl h
    next z =>
    simp only [ite_true, List.append_nil, Nat.mul_zero, Nat.add_zero]
    refine ⟨two, ?_⟩
    rw [List.cons_append]
    exact (has_one (Decidable.not_not.mp z) (by omega)).append (y := nameL want ++ [0]) (has_name n h (by omega))
  · rw [ite_eq_right (by decide)] at h
    split at h; exact absurd rfl h
    next a3 =>
    split at h; exact absurd rfl h
    next z =>
    split at h; exact absurd rfl h
    next a4 =>
    simp only [Nat.one_ne_zero, ite_false, Nat.mul_one]
    refine ⟨two.append ((has_symbol bytes a3 (by omega)).at (by rw [List.length_append, length_symL, length_symL])), ?_⟩
    rw [List.cons_append, List.cons_append]
    refine (has_one (Decidable.not_not.mp z) (by omega)).append (y := nameL want ++ [0] ++ _) ((has_name n a4 (by omega)).append ?_)
    rw [ln]
    have := has_some_name bytes h (by omega)
    exact this.at (by simp)

/-- **`fn_object` accepts exactly the file that Ode writes for these parts.** -/
theorem object_is (bytes : ∀ j, b.getD j 0 < 256) {arm : Bool} {want : List Nat} {c t r a p sh : Nat} (n : want.length = 52) (hc : c = 0 ∨ c = 1) (h : fn_object.object_ok b want (if arm then 183 else 62) c t r a p sh ≠ 0)
    (size : b.length = sh + 512 + 64 * c) (hsh : fn_object.up8 (fn_object.acc_at t r c + a + p) = sh) (r0 : c = 0 → r = 0) :
    b = headL arm c sh ++ bodyL c (b.extract 64 (64 + t)) (b.extract (fn_object.up8 (64 + t)) (fn_object.up8 (64 + t) + r)) (nameL want) (nameL (b.extract (fn_object.called_at t r) (fn_object.called_at t r + 52)))
      (b.extract (fn_object.acc_at t r c) (fn_object.acc_at t r c + a)) (b.extract (fn_object.acc_at t r c + a) (fn_object.acc_at t r c + a + p)) ++ upTo8 (fn_object.acc_at t r c + a + p) ++ headersL c t r (fn_object.sym_at t r) a p := by
  generalize hm : (if arm = true then 183 else 62) = mach at h
  unfold fn_object.object_ok at h
  split at h; exact absurd rfl h
  next a1 =>
  split at h; exact absurd rfl h
  next a2 =>
  split at h; exact absurd rfl h
  next a3 =>
  split at h; exact absurd rfl h
  next a4 =>
  split at h; exact absurd rfl h
  next a5 =>
  split at h; exact absurd rfl h
  next a6 =>
  rw [← hm] at a1
  -- where everything is
  have up := up8_is (64 + t)
  have up' := up8_is (fn_object.acc_at t r c + a + p)
  obtain ⟨s, hs⟩ : ∃ s, s = fn_object.sym_at t r := ⟨_, rfl⟩
  have sr : fn_object.up8 (64 + t) + r = s := hs.symm
  have ac : fn_object.acc_at t r c = s + 180 + 95 * c := by rw [hs]; rfl
  have ca : fn_object.called_at t r = s + 140 := by rw [hs]; rfl
  rw [← hs] at a3 a4 a5 ⊢
  rw [ac] at h hsh up' ⊢
  rw [ca]
  generalize fn_object.up8 (64 + t) = ro at *
  obtain ⟨g1, g2⟩ := has_symbols bytes n hc a4 (by omega)
  have l1 := length_slice (l := b) (i := 64) (j := 64 + t) (by omega) (by omega)
  have l2 := length_slice (l := b) (i := ro) (j := ro + r) (by omega) (by omega)
  have l3 := length_slice (l := b) (i := s + 140) (j := s + 140 + 52) (by omega) (by omega)
  have l4 := length_slice (l := b) (i := s + 180 + 95 * c) (j := s + 180 + 95 * c + a) (by omega) (by omega)
  have l5 := length_slice (l := b) (i := s + 180 + 95 * c + a) (j := s + 180 + 95 * c + a + p) (by omega) (by omega)
  have lsym : (symL 0 0 ++ symL 281552286121985 t ++ if c = 0 then [] else symL 68719476797 0).length = 48 + 24 * c := by rcases hc with rfl | rfl <;> simp [length_symL]
  have k3 : (b.extract (s + 140) (s + 140 + 52)).length = 52 := by rw [l3]; omega
  have lstr : (0 :: nameL want ++ [0] ++ if c = 0 then [] else nameL (b.extract (s + 140) (s + 140 + 52)) ++ [0]).length = 61 + 60 * c := by rcases hc with rfl | rfl <;> simp only [nameL, List.length_append, List.length_cons, List.length_nil, n, k3, ↓reduceIte, Nat.succ_ne_zero]
  have lnm : (sectionNames c).length = 71 + 11 * c := by rcases hc with rfl | rfl; exact length_names.1; exact length_names.2
  have B : Has b 64 (bodyL c (b.extract 64 (64 + t)) (b.extract ro (ro + r)) (nameL want) (nameL (b.extract (s + 140) (s + 140 + 52))) (b.extract (s + 180 + 95 * c) (s + 180 + 95 * c + a)) (b.extract (s + 180 + 95 * c + a) (s + 180 + 95 * c + a + p))) := by
    unfold bodyL upTo8
    rw [l1, show 64 + t - 64 = t by omega]
    refine (((((((has_slice (by omega) (by omega)).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append ?_
    · rw [l1]; exact has_zeros (fun j h1 h2 => zeros_are _ _ _ rfl a6 j (by omega) (by omega)) (by omega)
    · exact (has_slice (by omega) (by omega)).at (by simp only [List.length_append, List.length_replicate, l1]; omega)
    · exact g1.at (by simp only [List.length_append, List.length_replicate, l1, l2]; omega)
    · exact g2.at (by rw [List.length_append, lsym]; simp only [List.length_append, List.length_replicate, l1, l2]; omega)
    · exact (has_section_names bytes hc a5 (by omega)).at (by rw [List.length_append, lstr, List.length_append, lsym]; simp only [List.length_append, List.length_replicate, l1, l2]; omega)
    · exact (has_slice (by omega) (by omega)).at (by rw [List.length_append, lnm, List.length_append, lstr, List.length_append, lsym]; simp only [List.length_append, List.length_replicate, l1, l2]; omega)
    · exact (has_slice (by omega) (by omega)).at (by rw [List.length_append, l4, List.length_append, lnm, List.length_append, lstr, List.length_append, lsym]; simp only [List.length_append, List.length_replicate, l1, l2]; omega)
  have lb : (bodyL c (b.extract 64 (64 + t)) (b.extract ro (ro + r)) (nameL want) (nameL (b.extract (s + 140) (s + 140 + 52))) (b.extract (s + 180 + 95 * c) (s + 180 + 95 * c + a)) (b.extract (s + 180 + 95 * c + a) (s + 180 + 95 * c + a + p))).length = s + 180 + 95 * c + a + p - 64 := by
    unfold bodyL upTo8
    rw [l1, show 64 + t - 64 = t by omega, List.length_append, l5, List.length_append, l4, List.length_append, lnm, List.length_append, lstr, List.length_append, lsym]; simp only [List.length_append, List.length_replicate, l1, l2]; omega
  have lh : (headL arm c sh).length = 64 := by simp only [headL, List.length_append, u, length_bytesOf]
  have lhs : (headersL c t r s a p).length = 512 + 64 * c := by rcases hc with rfl | rfl <;> simp [headersL, length_secL]
  have H := has_headers bytes hc a2 (by rw [← hs]; exact a3) (by omega)
  rw [← hs] at H
  refine Has.whole ((((has_head bytes a1 (by omega)).append (B.at (by rw [lh]))).append ?_).append (H.at ?_)) ?_
  · exact has_zeros (fun j h1 h2 => zeros_are _ _ _ rfl h j (by rw [List.length_append, lh, lb] at h1; omega) (by rw [List.length_append, lh, lb] at h2; omega)) (by rw [List.length_append, lh, lb]; omega)
  · rw [List.length_append, List.length_append, lh, lb]; unfold upTo8; rw [List.length_replicate]; omega
  · rw [List.length_append, List.length_append, List.length_append, lh, lb, lhs]; unfold upTo8; rw [List.length_replicate]; omega

end

end OdeVerify
