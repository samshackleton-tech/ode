# Ode 2.0: A Wirthian, Typeful, Object-Capability Language

**Status:** Locked Design Specification (post Dual-Wirth Review, ready for one-leap implementation)
**Scope:** Clean TOOWTDI replacement of Ode 1.0 (`Ode-Spec` + `Ode-Total`, built in one leap) + 4 minimal, general verifier regularizations (`Core.lean`, `Sound*.lean`, `verify2-rs`, `ode_audit.py`) + strictly additive Layer 2 (`Ode-Sys`) reserved without changing Layers 0–1 for a future Ode-verified Fil-C (`InvisiCaps`).

---

## 1. Goals & Empirical Grounding

Ode's priorities in strict order:
1. **Bob's justified confidence and minimal reliance set:** Bob verifies the actual native ELF instructions in `.o` against a readable, nameless, content-addressed contract (`.ocl`, 52-char BLAKE3-256 digest `ode_<52>`) via Lean `odeverify` and/or standalone Rust `ode-verify2`. **Bob relies on the compiler, prover, and static typing pass for nothing**; Bob's reliance set consists solely of the verifier, the canonical `.ocl -> .statement` translator (`ode_audit.py` / `ode_canon.py`), and the independently pinned expected contract ID.
2. **Speed competitive with hand-written assembly** on x86-64 and AArch64 (`2 >> 1`), with zero heap, zero GC, zero hidden spills, and deterministic 1-to-1 lowering.
3. **Coder productivity, beauty, and long-term consistency** (for humans and coding agents fluent in C, C++, Rust, Python, TypeScript, Haskell, and Eiffel) — optimizing for the rest of time rather than minimizing migration churn.

Ode targets multi-order-of-magnitude reductions in **(1) correctness and security risk** and **(2) coder time**.

### Empirical Evidence from 1,004 Crucible Programs (C13–C18 Audit)

Replaying all 1,220 `.ode` files (`1,004` unique `(task, target, sha256)` programs across `x25519`, `zstd_frame_decode`, and `zstd_huffman_literals`) against Commit 288 pinpointed six root causes:

1. **x86-64 call-live register collapse (`58` x86-64 register-exhaustion errors; `55/58 = 94.8%` call-live):**
   An isolated empirical replay of all 58 x86-64 failures measured the exact contribution of each lever (control baseline: `0/58` compile, `58/58` fail register allocation):
   - Removing `rbx..r15` from `X86_PRIVATE_ARGS` (`lang/hl_ast.py:1639`) *alone*: **`0/58` compile** (`51/58` still fail register allocation; `7/58` hit `max 6 args` because helpers pass `8–10` loose scalars).
   - **Post-ABI `preserves_all` verified manifests across callees:** **`20/58` (`34.5%` — `16/33` `zstd_frame_decode` and `4/8` `x25519`) immediately flip to `compile_ok` with zero source edits!**
   - **Remaining `38/58`:** `17` `zstd_huffman_literals` calls pass `6–8` separate scalars (overwriting all 6 caller-saved arg registers *before* `call` even executes -> solved by **`&Struct` pointer capabilities**!), and `21` hold `9–20` simultaneously live values on a 12-GPR x86-64 CPU (`X2/Z2/X3/Z3` in `x25519`; `v0..v3, bp, fcs_sz, last, dsz, btype` in `zstd_frame_decode` -> solved by **first-class `frame` / `frame(x86_64)` typed stack structs**!).
2. **Byte-only `buf` (`25` `nw <= 0` failures -> `0/12` Huffman across 6 Crucibles):** raw byte `buf` forces manual `% 256` / `/ 256` splitting (`zhl_so_lo`/`hi`), breaking `held` matching and causing `85` blind deep-unfold diagnostics.
3. **Single-`u64` returns & no structs (`7` `call_write_contract` failures + `376.6s` `result_word` blowup):** helpers cannot fill an output buffer AND return a scalar, nor pass/return structured data, forcing `mode`-selector hacks (`8x` `ladder`, `4x` `parse_header`).
4. **Disconnected type-free `def` vs. typed `fn` (`10` `def`-as-call, `15` `[e for i in 0..N]` in `ensures`, `52` loop `writes` errors, `21` missing postconditions, `9` `=` vs `:=`):** separate dialects (`def`/`sequence`/`layout`/`word`/`counter` vs. `fn`/`buf`/`u64`/`number`/`+%`), implicit memory modes, and repeated trailing `trace depends on ...` clauses.
5. **Straight-line `join` wiping output `wrote`/`range` (`rank_table`, `Core.lean:7556`).**
6. **Future systems target (Fil-C / InvisiCaps stress test):** confirming that an Ode-verified Fil-C (`InvisiCaps` + `GIMSO` + `FUGC`) slots cleanly onto Ode 2.0 as a nested outer sublanguage without changing a single core rule.

---

## 2. Stratified Nested Sublanguages & Seven Integrated Principles

Inspired directly by Daira-Emma Hopwood's **Noether**, Ode 2.0 is structured as **three strictly nested, coherent sublanguages** in order of decreasing symmetry (`Ode-Spec ⊂ Ode-Total ⊂ Ode-Sys`):

| Layer | Name | Symmetries & Guarantees | Scope |
| --- | --- | --- | --- |
| **Layer 0** | **`Ode-Spec`** (`spec fn`) | Pure, total (`decreases`), deterministic, Church-Rosser, referentially transparent, zero state, zero failures. | **Built now** (Core Ode 2.0) |
| **Layer 1** | **`Ode-Total`** (Core `fn`) | Deterministic 1-to-1 bare-metal execution, frame-local & capability-bounded state, strictly terminating (`decreases`), **zero traps**, strict trace-equality (`trace T <: T` + `reveal`), proving **all 11 Lean total-correctness theorems verbatim**. Coherent inside Layer 2. | **Built now** (Core Ode 2.0) |
| **Layer 2** | **`Ode-Sys`** (Systems Runtime Tier) | Adds explicit fail-stop `may trap` / `!` (with explicit return-vs-trap outcome & trace agreement in `.ocl`), `Arena`/`Ptr<A>` checked capability carving, `&Atomic<u64\|u128>`, `Device` capabilities, and `fn_cap(Sig)`. | **Reserved additive superset** (zero Layer 0/1 changes; future Fil-C) |

Every `Ode-Total` function is directly callable inside `Ode-Sys` without monadic plumbing and without losing totality, determinism, or trace symmetry.

### Seven Integrated Principles

1. **Wirthian Simplicity:** Minimal orthogonal concepts, TOOWTDI, deterministic 1-to-1 lowering, zero hidden spills, zero heap/GC in Layers 0–1.
2. **Cardelli's Typeful Programming:** Static types everywhere (`spec fn`, machine integers, refinements, structs, arrays, slices, capabilities, storage, trace policy).
3. **Mark Miller's Object-Capability Paradigm (*Robust Composition*):** No ambient authority (*only connectivity begets connectivity* — zero mutable globals, zero int-to-ptr forging, zero global module names); designation = authorization & POLA attenuation = Lenses (`&out dst[0..256]`, `&mut st.x2`); sharp Data vs. Capability separation; loader isolation via content-addressed `use alias = "<52-char BLAKE3>"`; statically verified Confinement Arenas & one-way Data Diode (`trace T <: T` + `reveal expr`); defensive consistency at `extern "C"` gates vs. cooperative verification inside.
4. **Modern Refinement & Strong-Update Ownership Typing (Freeman/Pfenning, Xi/Pfenning, Liquid Types, Flux, RefinedC):** Compact boundary ranges (`u64<lo..hi>`), general `{ x: T | P }`, indexed structs (`Fe[B]`), dependent slices (`&[T]`), `&out` and `&mut` with `old(x)` and strong updates (`&mut T ~> U`), and local bidirectional narrowing (never relied on by Bob).
5. **Faré's *Lambda: The Ultimate Object* (Staged Compile-Time Prototype OO):** Internal modular extensibility (`mix` + `fix` via `super`/`self`), strictly decoupling open compile-time **Specifications** (`proto`, `mixin`) from closed flat **Targets** (`module`, `struct`). Resolves 100% at compile time (**0 vtables, 0 indirect jumps, 0 `Core.lean` lines**).
6. **Post-ABI Realizations (*Contracts, Not ABIs!*):** Only the nameless contract `B_c` (`.ocl` digest) is fixed; any compiled `B_i` is a cheap, replaceable realization carrying a machine-verified `calling` manifest.
7. **Definite Staging (Noether + MetaML):** Compile-time stages (`comptime`, `inline fn`, `unroll`, `proto`/`mixin`/`fix`) are strictly terminating and erase completely into `Ode-Total`.

### What Ode 2.0 Deletes (Meter 1 Shrinkage)

| Ode 1.0 special form | Replaced in Ode 2.0 by |
| --- | --- |
| Type-free `def` + `sequence` | Typed **`spec fn`** (same types, structs, slices, `+%`/`-%`/`*%`, `if { } else { }` as code) |
| `layout Name N { ... }` | **`struct`** (one deterministic layout concept for specs and code) |
| `number`, `word`, `counter` | Exact **`u8`..`u64`** / **`nat`** with explicit wrapping **`+%`, `-%`, `*%`** in both specs and code |
| `a: n bytes, n: number` & `N u32` | Dependent slice **`a: &[T]`** (`(ptr, len)`) and fixed array **`&[T; N]`** |
| `buf tmp[64] align 64` | **`var tmp: [u8; 64] align(64)`** (or `[RankEntry; 14]`, `[u16; 14]`, `[u32; 16]`) |
| Header `writes out` & implicit `in-out` | **`&out [T; N]`** (write-only init) vs. **`&mut [T; N]`** (read-write) |
| `returns E below N` | Refinement return **`-> u64<0..N>`** (or `u8`/`u16`/`u32`/`bool`) + `ensures` |
| Loop `writes out[.. i] = f(...)` | Standard slice invariant **`invariant out[0..i] == [...]`** |
| Trailing `trace depends on a, b, n` | Contract-boundary **`trace T`** qualifier on params + **`reveal expr`** diodes |
| `let x := e` & `ensures a = b` split | **`=`** binds immutable defs (`const`, `type`, `let`); **`:=`** mutates (`var`, assign); **`==`** tests equality everywhere |

---

## 3. Integrated Type, Refinement, and Capability System (Layers 0–1)

Types partition cleanly into **Data** (pure immutable values, freely copyable) and **Capabilities** (authority-bearing nouns governed by exclusivity, ownership, and attenuation).

### 3.1 Pure Data Types (Shared Identically by `spec fn` and `fn`)

| Type | Mathematical Domain & Arithmetic | Machine Carrier |
| --- | --- | --- |
| `bool` | `{false, true}` (`{0, 1}`); `&&`, `\|\|`, `!`, `==`, `!=`, `<`, `<=`, `>`, `>=` | 1 GPR (`0`/`1`) |
| `nat` *(spec only)* | Exact $\mathbb{N} = \{0, 1, 2, \dots\}$; `+`, `-` ($a \ge b$), `*`, `/`, `%` ($b > 0$) | Spec only |
| `u8`, `u16`, `u32`, `u64` | Exact $[0, 2^w)$ by default (Noether: exact `+`, `-`, `*` prove no overflow!). Explicit modular ops **`+%`, `-%`, `*%`**, bitwise **`&`, `\|`, `^`**, shifts **`<<`, `>>`**, and **`rotl`/`rotr`** are legal identically in **`spec fn` and `fn`** (zero `word`/`counter` split, zero `mod*` conversion churn!). | 1 GPR; `1/2/4/8` B in memory |
| `u64<lo..hi>`, `{ x: T \| P }` | **Two orthogonal refinement forms (TOOWTDI):** half-open/closed interval sugar (`u64<0..256>`, `u8<1..=11>`) and general predicate refinement (`{ x: u64 \| x % 2 == 0 }`) at contract/struct boundaries; multi-variable relational constraints stay in `requires`/`ensures`. | Same as `T` (zero runtime tag) |
| `u32x4`, `u32x16` | 4 or 16 lanes of 32-bit words (`+%`, `^`, `&`, `\|`, shifts, shuffles, crypto ops) | `xmm`/`v` (128-bit) or `zmm` (512-bit) |
| `[T; N]` | Fixed contiguous array (`a[i]`, `i: trace u64<0..N>`); comprehension `[e for i in 0..N]` in specs/ensures/invariants | `N * sizeof(T)` B; heterogeneous local `[Struct; N]` lowers to Structure-of-Arrays (SoA) uniform runs! |
| `[T]` *(dynamic-length)* | Dependent slice carrying `.len: trace u64`, sub-slice `&s[lo..hi]` | Fat capability `(ptr, len)` in 2 GPRs (matches C ABI `(T*, size_t)`) |
| `struct S[I: nat, ...] { ... }` | Indexed product object with optional Eiffel `invariant`s & static dot-methods (`x.m(y)` -> `S.m(x, y)`) | Flat little-endian layout in memory/`frame`; passed/mutated cleanly via `&S`/`&out S`/`&mut S` |

Explicit width conversions (`u8(x)`, `u16(x)`, `u32(x)`, `u64(x)`) preserve Noether's zero-implicit-coercion symmetry.

### 3.2 Capability Types (Ownership, Strong Updates, Trace Lattice, Resources)

1. **Memory & Ownership Capabilities:**
   - **`&T` / `&[T]` / `&[T; N]`**: Shared read-only capability; may alias other `&` references; cannot be mutated.
   - **`&out T` / `&out [T; N]`**: Exclusive write-only capability (disjoint from all other regions). Entry state: not yet written; **every element must be proved written on every return path** (with `invariant out[0..i] == expected[0..i]` tracking loop prefix completion).
   - **`&mut T` / `&mut [T; N]`**: Exclusive read-write capability (disjoint from all other regions); `old(x)` denotes entry contents in `ensures`.
   - **Strong Updates (`&mut T ~> U`, Flux/RefinedC):** Mutates an exclusively owned location in place while transitioning its refinement state from `T` on entry to `U` on exit (`fn fe_carry(x: &mut Fe[1 << 54] ~> Fe[1 << 51]) ensures spec.fe_val(x) == spec.fe_val(old(x))`), lowering directly to entry `requires` + exit `ensures` in `.ocl`!
   - **Attenuation = Lenses:** Sub-slicing (`&src[lo..hi]`) and field borrowing (`&mut st.x2`, `&out ranks[w]`) focus authority on a sub-object while framing sibling fields automatically.
   - **Alignment & Granules:** `align(A) &[T; N]` (`A ∈ {2,4,8,16,32,64}`); `requires disjoint(a, b, 64)` for cache-line separation.
2. **Contract-Boundary Trace Lattice (`trace T <: T` — One-Way Data Diode):**
   - Plain `T` is **kept out of the trace** by default (constant-time / oblivious; usable in arithmetic and branchless `select(cond, t, f)`).
   - **`trace T`** at contract boundaries (parameters, return, struct fields) authorizes values to enter the trace (`if`/`while`/`for` conditions and array indices; slice `.len` is `trace u64`).
   - Reverse flow from oblivious data into the trace is forbidden except via an explicit, audited contract clause **`reveal expr`** (`reveal same_ct(want, tag)`), lowering directly to `Core.lean`'s `traceExprs` + `symRevealReg`!
   - Keeping `trace` at contract boundaries (not a separate per-local second taint lattice) avoids duplicating Bob's `regq/fq/frq` analysis while giving instant static diagnostics on boundary violations.
3. **Hardware & Module Capabilities:** `stack(E)` and `needs(avx2, ...)` remain explicit, hashed contract clauses in `.ocl`; closed content-addressed `use alias = "<52-char BLAKE3>"` enforces loader isolation.
4. **Local Bidirectional Narrowing (Zero Reliance by Bob):** Inside `if x < 256`, the front-end typing pass narrows `x` to `u64<0..256>` in `then` and `u64<256..>` in `else` for 1 ms coder feedback and proof hints; **every contract obligation lowers into `.ocl` and is independently verified on ELF instructions by Bob**.

---

## 4. Post-ABI Realizations & Empirical x86-64 Register Breakthrough

Rigid ABIs existed because tailoring a callee `B_i` carried high security risk and coder cost, and binaries could not certify preserved registers. Once Ode smashes both costs:

- **Contract `B_c` is fixed:** Canonical `.ocl` (`ode_<52>`) hashes types, capabilities, `requires`, `ensures`, `reveal`, `stack`, and `needs` — **zero registers and zero calling convention**.
- **Realization `B_i` carries a verified `calling` manifest:** Every compiled `.o` + `.proof` satisfying `B_c` advertises exact `calling { args, ret, preserves }` verified directly against `B_c` by Bob's verifier.
- **Honest substitution boundary:** Replacing `B_i -> B_i''` under the same `.ocl` digest `B_c` requires zero caller re-verification when `B_i''`'s verified manifest satisfies every caller edge's `args`/`ret`/`preserves` obligations (and `stack`/`needs` match `B_c`); if `B_i''` changes register preservation, only the affected call edges re-verify (still zero contract churn!).
- **`extern "C"` is strictly a foreign boundary adapter** — System V AMD64 / AAPCS64 rules never infect Ode-to-Ode calls.

### Four Combined No-Magic Levers (Grounded in the 58-File Empirical Replay)

1. **Post-ABI `preserves_all` / exact verified manifests (`20/58` immediate flips!) + never marshaling >6 args in `rbx..r15`:** Removes `rbx..r15` from `X86_PRIVATE_ARGS` (matching `ARM_PRIVATE_ARGS`, which already uses only caller-saved `x0..x11`). Tiny/library helpers preserve non-return GPRs (`preserves_all` or exact leaf clobber set), doubling x86-64 call-live GPR capacity from 6 to 10–13.
2. **Typed `&Struct` / `&out Struct` capabilities (fixes the `17/58` multi-arg marshaling wipes):** Even with `preserves_all`, marshaling 6–8 separate scalar arguments (`fse_weights`, `field_mul`) overwrites all 6 caller-saved arg registers *before* `call`. Passing `&Fe` or `&TreeMeta` reduces 8–10 args to **2–3 registers**, preserving `rcx, r8, r9, rbx..r15` across calls!
3. **First-class `frame` / `frame(x86_64)` typed stack structs (fixes the `21/58` 9–20 live-variable residuals):** One declaration **`frame(x86_64) var st: DecodeState`** parks 10 cold fields in a typed stack struct (`[rsp+off]`, **0 GPRs on x86-64**; GPRs on arm64's 22-register file; stripped from `.ocl` like `stack(x86_64)` so contract IDs stay cross-target identical!). On x86-64, field reads/writes lower 1-to-1 via explicit stack-slot loads/stores (with optional native `[rsp+off]` CISC ALU/cmp rows added only when benchmarked!).
4. **Verified `inline fn` for tiny helpers + explicit lexical scopes (`{ ... }`, `drop x`) + no silent multi-call hoisting:** Tiny 5-instruction helpers (`xxh64_round`, `mul64_mod`) expand inline with zero call boundary, and nested multi-call args (`f(pay(a), pay(b))`) require explicit sequential `let` bindings.

---

## 5. Staged Prototype OO (`proto` / `mixin` / `fix`) & Static Lambdas (`inline fn`)

Following Faré's *Lambda: The Ultimate Object* (Ch. 5, 8.4, 9.4) and Noether's definite staging:

- **Decoupled open Specification vs. closed Target:**
  - `proto Name { ... }` defines an open compile-time specification whose members (`const`, `type`, `spec fn`, `inline fn`, `fn`) may call `self.<member>` (open recursion).
  - `mixin Name on Base { ... }` defines a modular extension (`super -> self -> extended`) that adds or `override`s members and may invoke `super.<member>`. Every `override fn` must prove a valid contract subtype (**contravariant `requires` and `needs`**, covariant `ensures`: an AVX-512 override is valid only when the target `module` / `proto` declares `needs(avx512f)` or dispatches on a checked CPU capability!).
  - `module Target = fix(M1 mix M2 mix Base)` closes the fixpoint **purely at compile time** into a flat, immutable, content-addressed Target module (canonical `.ocl` digest).
- **Zero runtime cost, zero verifier lines:** All `proto`/`mixin`/`fix` composition and all contracted `inline fn` higher-order lambdas (`<T, const N: nat>`, `arm: inline fn(comptime c: nat) -> R ensures ...`) expand deterministically before lowering and verification (never using `return` inside a runtime loop in `inline fn`; `unroll` expansion resolves statically!).

---

## 6. Clean, Unambiguous Core EBNF Grammar (Layers 0–1, TOOWTDI)

Punctuation (Option 1A — one glyph per semantic role for all time):
- **`=`** binds immutable definitions (`const`, `type`, `spec fn`, `use`, `let x = e`).
- **`:=`** initializes or updates mutable state (`var x: T := e`, `x := e`, `out[i] := v`).
- **`==`** (and `!=`) tests equality everywhere — in `fn`, `spec fn`, `requires`, `ensures`, and `invariant`.

```ebnf
File          = { UseDecl | TopItem } ;
UseDecl       = "use" Ident "=" StringLit ;
TopItem       = ConstDecl | TypeDecl | StructDecl | SpecFnDecl
              | InlineFnDecl | FnDecl | ProtoDecl | MixinDecl | ModuleDecl ;

ConstDecl     = "const" Ident ":" Type "=" Expr ;
TypeDecl      = "type" Ident [ IdxParams ] "=" Type ;
StructDecl    = "struct" Ident [ IdxParams ] "{" { FieldDecl | InvariantClause | MemberFn } "}" ;
FieldDecl     = Ident ":" Type "," ;
IdxParams     = "[" Ident ":" Type { "," Ident ":" Type } "]" ;

Type          = [ "trace" ] [ "align" "(" IntLit ")" ] BaseType ;
BaseType      = "bool" | "nat" | IntTy [ "<" Range ">" ] | "u32x4" | "u32x16"
              | "[" Type ";" Expr "]" | "[" Type "]"
              | "&" Type | "&out" Type | "&mut" Type [ "~>" Type ]
              | Ident [ "[" Expr { "," Expr } "]" ]
              | "{" Ident ":" BaseType "|" Expr "}" ;
IntTy         = "u8" | "u16" | "u32" | "u64" ;
Range         = [ Expr ] (".." | "..=") [ Expr ] ;

SpecFnDecl    = "spec" "fn" Ident [ IdxParams ] "(" [ Params ] ")" "->" Type
                { "requires" ExprList | "decreases" Expr } BlockExpr ;
InlineFnDecl  = "inline" "fn" Ident [ GenParams ] "(" [ InlineParams ] ")" [ "->" RetSpec ]
                { ContractClause } Block ;
FnDecl        = [ "extern" StringLit ] [ "override" ] "fn" Ident [ IdxParams ]
                "(" [ Params ] ")" [ "->" RetSpec ] { ContractClause } [ CallingClause ] Block ;
RetSpec       = Type | "(" Ident ":" Type ")" ;
ContractClause = "requires" ExprList | "ensures" ExprList | "decreases" Expr
               | "reveal" ExprList | "stack" "(" Expr ")" | "needs" "(" IdentList ")" ;
CallingClause = "calling" "{" { "preserves" "(" IdentList ")" | "preserves_all"
                              | "args" "(" IdentList ")" | "ret" "(" IdentList ")" } "}" ;

ProtoDecl     = "proto" Ident [ "needs" "(" IdentList ")" ] "{" { TopItem } "}" ;
MixinDecl     = "mixin" Ident "on" Ident [ "needs" "(" IdentList ")" ] "{" { TopItem } "}" ;
ModuleDecl    = "module" Ident "=" "fix" "(" Ident { "mix" Ident } ")" ;

Block         = "{" { Stmt } "}" ;
Stmt          = [ Storage ] "let" Ident [ ":" Type ] "=" Expr
              | [ Storage ] "var" Ident ":" Type [ ":=" Expr ]
              | LVal ":=" Expr | Expr
              | "if" Expr Block [ "else" ( IfStmt | Block ) ]
              | "for" Ident "in" Expr ".." Expr [ "step" IntLit ] { LoopClause } Block
              | "while" Expr { LoopClause } "decreases" Expr Block
              | "unroll" Ident "in" Expr ".." Expr Block
              | "join" { "invariant" ExprList }
              | "break" | "continue" | "return" [ Expr ] | "drop" Ident
              | "for" ("x86_64" | "arm64") [ "asm" ] Block | Block ;
Storage       = "frame" [ "(" ("x86_64" | "arm64") ")" ] ;
LoopClause    = "invariant" ExprList | "decreases" Expr ;
```

*(Note: removing the old `BaseType [ "{" Expr "}" ]` eliminates the `-> u64 { ... }` ambiguity completely; `{ x: BaseType | Expr }` starts unambiguously with `{ Ident :`, and multi-variable constraints belong in `requires`.)*

---

## 7. Layer 2 (`Ode-Sys`): Reserved Superset for Upgraded Fil-C (`InvisiCaps`)

Following Noether's stratified-sublanguage principle, **Layer 2 (`Ode-Sys`)** is a strictly additive outer superset reserved for allocators, kernels, and an Ode-verified **Fil-C** (`InvisiCaps` + `GIMSO` + `FUGC`). It requires **zero changes to Layers 0–1 (`Ode-Spec` / `Ode-Total`)** and has its own future Dual-Wirth verifier proposal:

1. **Fail-Stop Outcome Layer (`may trap`, `!`, `trap(code)`):** Explicit contract clause `may trap` splits outcomes into normal return vs. trap (`ud2` / `brk`), with paired-run trace agreement on return-vs-trap (leaving Layer 1's 11 total-correctness Lean theorems completely intact!).
2. **`Arena` & `Ptr<A>` + Checked Capability Carving (Mark Miller Ch. 11.3):** Explicitly disjoint `PayloadArena` and `MetaArena` with overflow-free extent validation (`p.lower != 0 && p.lower <= p.intval && n <= hdr.upper - p.intval`), provenance/liveness proofs, `addr(p)` alignment checks (`addr(dst) % 8 == addr(src) % 8` for in-phase `memmove`), and **static-dynamic capability promotion** carving a zero-cost static `&mut [u8]` slice capability from a dynamic `FlightPtr` so hot loops execute with zero per-iteration checks.
3. **`&Atomic<u64>` / `&Atomic<u128>` + `bitfield` + `u128`/`mul_wide` + `Device` Capabilities:** Shareable atomic capabilities (`cas`, `cas128`), bit-packed `aux` words (`48`-bit ptr + `16`-bit flags + atomic-box tag), monotonic state transitions (`free()` setting `upper := lower`), explicit OS `Device` capabilities (`&mut OsMemDevice`, `&mut ThreadLocal`), and concurrent verification as a Tier 2 concurrency-logic frontier.
4. **Contract-Trademarked Indirect Calls (`fn_cap(Sig)`):** Opt-in dynamic function capabilities (Mark Miller Ch. 11 trademarks + Fil-C `FUNCTION` capabilities) gated by a verified contract/calling table before `call reg` / `blr reg`.

---

## 8. Corrected Concrete Showcase (Layers 0–1)

### 8.1 `all_zero` (Exact Total Measure + Exact C ABI)
```ode
spec fn zeros_from(a: &[u8], i: nat) -> bool
    requires i <= a.len
    decreases a.len - i
{
    if i == a.len { true }
    else if a[i] != 0 { false }
    else { zeros_from(a, i + 1) }
}

// Foreign C boundary adapter: `(const uint8_t*, uint64_t) -> uint64_t` (0/1).
extern "C" fn all_zero(a: &[trace u8]) -> trace bool
    ensures result == zeros_from(a, 0)
    stack(0)
{
    for i in 0..a.len
        invariant zeros_from(a, i) == zeros_from(a, 0)
    {
        if a[i] != 0 { return false }
    }
    return true
}
```

### 8.2 `zstd_huffman_literals` (Typed `[RankEntry; 14]` Lowered to Uniform SoA `[u16; 14]`)
```ode
struct RankEntry { start: trace u16, sym_off: trace u16, }

fn build_symbols(
    out: &out [u8; 256],
    src: &[trace u8],
    tpos: trace u64, nw: trace u8<1..=255>, lw: trace u8<1..12>,
)
    requires src.len <= 512, tpos <= src.len
    ensures out == [spec.sorted_sym(src, tpos, nw, lw, i, 1) for i in 0..256]
{
    var pw: [trace u8; 256]
    var ranks: [RankEntry; 14]     // Lowers deterministically to uniform SoA `[u16; 14]` runs!
    load_weights(&out pw, src, tpos)
    build_ranks(&out ranks, src, tpos, nw, lw)

    for i in 0..256
        invariant out[0..i] == [spec.sorted_sym(src, tpos, nw, lw, j, 1) for j in 0..i]
    {
        var w: trace u64<1..13> := 1
        while w <= 11
            invariant spec.sorted_sym(src, tpos, nw, lw, i, w) == spec.sorted_sym(src, tpos, nw, lw, i, 1)
            decreases 12 - w
        {
            let upper = ranks[w + 1].sym_off   // 1 aligned 16-bit load; directly holds `spec.sym_off`!
            if i < upper { break }
            w := w + 1
        }
        ...
    }
}
```

### 8.3 `x25519` (Indexed `Fe[B]`, `&out`/`&mut ~>` Strong Update, 3-Arg Calls, Oblivious Default)
```ode
struct Fe[B: nat] {
    l0: u64<0..B>, l1: u64<0..B>, l2: u64<0..B>, l3: u64<0..B>, l4: u64<0..B>,
}

// 3 arg regs (`rdi, rsi, rdx`) instead of 10; kept out of the trace by default!
fn fe_mul(out: &out Fe[1 << 51], a: &Fe[1 << 51], b: &Fe[1 << 51])
    ensures spec.fe_mod_p(out) == (spec.fe_mod_p(a) * spec.fe_mod_p(b)) % spec.P
{ ... }

// In-place strong update: tightens bound 2^54 -> 2^51 with 0 copies and 0 extra regs!
fn fe_carry(x: &mut Fe[1 << 54] ~> Fe[1 << 51])
    ensures spec.fe_mod_p(x) == spec.fe_mod_p(old(x))
{ ... }
```

### 8.4 `zstd_frame_decode` (Post-ABI `xxh` + `frame(x86_64)` + `&out` with Scalar Return)
```ode
use xxh = "<52-char BLAKE3 of xxh64>"   // Post-ABI verified manifest preserves caller GPRs!

struct DecodeState {
    bp: trace u64<0..=256>, blen: trace u64<0..=256>,
    fcs: trace u64<0..=256>, has_chk: trace bool,
    v0: u64, v1: u64, v2: u64, v3: u64,
}

// Fills all 256 bytes (`out[0..n]` payload, trailing bytes zero) AND returns `n` in ONE call!
extern "C" fn zstd_frame_decode(
    out: &out [u8; 256], src: &[trace u8],
) -> (n: trace u64<0..=257>)
    requires src.len <= 256
    ensures n == spec.frame_len(src),
            out == [spec.frame_byte_or_zero(src, i) for i in 0..256]
    stack(1536)
{
    frame(x86_64) var st: DecodeState   // 0 GPRs on x86_64; GPRs on arm64; stripped from `.ocl`!
    ...
    st.v0 := xxh.round(st.v0, lane)     // Uses wrapping `+%`, `*%`, `rotl` identically in spec & code!
}
```

### 8.5 `BLAKE3` (`proto` / `mixin` / `fix` with Honest Contravariant `needs`)
```ode
proto Blake3Base {
    spec fn compress_spec(...) -> [u32; 16] { ... }
    fn compress(out: &out [u32; 16], ...) ensures out == self.compress_spec(...) { ... }
    fn hash(out: &out [u8; 32], msg: &[trace u8]) ensures out == self.hash_spec(msg) {
        ... self.compress(&out st, ...) ...   // Open recursion via `self` -> static call after `fix`!
    }
}
// Target ISA authority declared on the mixin/target module (contravariant `needs` satisfied cleanly!):
mixin Blake3Avx512 on Blake3Base needs(avx512f, avx512vl) {
    override fn compress(out: &out [u32; 16], ...) ensures out == self.compress_spec(...) {
        for x86_64 { ... }
    }
}
module Blake3_x86_avx512 = fix(Blake3Avx512 mix Blake3Base)
```

---

## 9. Complete Meter 1 / Meter 2 Accounting & One-Leap Implementation Plan

### 9.1 Baselines (`paper/facts.json`, Commit 289)
- **Meter 1:** `paper/ODE.pdf` = `21` pp; `docs/QUICKSTART.md` = `3,481` words.
- **Meter 2 (full reliance set):** `Core.lean` = `7,779` lines; `Sound*.lean` (`20` files) = `49,673` lines; `verify2-rs` (`10` files) = `14,217` lines; `x86.tab` = `117` rows; `arm64.tab` = `75` rows; relied-on Python `.ocl -> .statement` / canonicalizer (`ode_audit.py` + `ode_canon.py`); `11` Lean total-correctness theorems (`[propext, Classical.choice, Quot.sound]`, zero proof holes, zero heartbeat overrides).

### 9.2 Exact Minimal Core Verifier Changes (4 General Regularizations)

**Zero verifier lines** are needed for: typed `spec fn`, `u64<lo..hi>` / `{ x: T | P }`, `Fe[B]`, `&mut ~> ` strong updates, contract-boundary `trace T`, SoA struct lowering, `proto`/`mixin`/`fix`, contracted `inline fn` lambdas, `frame` / `frame(x86_64)` stack-slot placement, Post-ABI verified manifests (`calling { preserves ... }` already exists in `Core.lean`!), `X86_PRIVATE_ARGS` cleanup, or outer-`def` unfold stack diagnostics in `ProveMain.lean`.

Only **4 small, general regularizations** enter `Core.lean` + `Sound*.lean` + `verify2-rs` + `ode_audit.py` (all 11 Lean theorems preserved **strictly verbatim**):

| # | Verifier Regularization | Est. `Core.lean` delta | Est. `verify2-rs` / ISA delta | Soundness & parity guard |
| --- | --- | --- | --- | --- |
| 1 | **Uniform strided runs `(off, len, elemBytes ∈ {1,2,4,8})`** merging byte runs & `u32` runs | ~`+60` | ~`+70` Rust, `+0` ISA, ~`+40` `.ocl` translator | Key `frq`/`frameRunScoped`/`isDroppedFrameRun` on 3-tuple `(off, len, elemBytes)` in Lean & Rust; remove line `7546` `cells`/`valArrays` refusal; mutation-test swapped-stride refusal. |
| 2 | **`joinFirst` preserving pre-`join` `wrote`/`range`** (`Core.lean:7556`) | ~`+15` | ~`+20` Rust, `+0` ISA | **`arriveJoin` checks `g.wrote ⊆ s.wrote` and range equality on every incoming edge**; mutation-test dropping arrival check + single-edge & diamond merges; delete Quickstart join gotcha! |
| 3 | **Combined `&out` + single scalar return** at calls | ~`+35` | ~`+40` Rust, `+0` ISA | Verify return value + memory effect against same callee entry snapshot; invalidate clobbered regs; check return trace cleanliness. |
| 4 | **Wrapping hardware multiply `*%`** (`imul` / `mul`) | ~`+25` | ~`+30` Rust, **`+2` ISA rows** (`x86.tab` `imul`, `arm64.tab` `mul`) | Exact $\pmod{2^{32}} / \pmod{2^{64}}$ wrap-boundary tests (`2^63+1 * 2`); mutation-test `imul -> add` refusal. |

**Total Core Tier verifier budget:** **`Core.lean` ~`+135` lines (`+1.7%`)**, **`verify2-rs` ~`+160` lines**, **`+2` ISA rows**, all `Sound*.lean` / `ode_audit.py` measured deltas published before merge, **11/11 Lean theorems strictly verbatim**, **`QUICKSTART.md <= 3,481` words**, **`ODE.pdf <= 21` pages**. *(x86 `[rsp+off]` CISC rows remain an optional benchmark-gated addition if `frame(x86_64)` loads/stores ever show measurable overhead.)*

### 9.3 One-Leap Execution Plan (TOOWTDI)

Execute Layers 0–1 (`Ode-Spec` + `Ode-Total`) as **one cohesive leap** (reserving Layer 2 `Ode-Sys` for a future Fil-C proposal):
1. **Verifier Core (4 regularizations + `ProveMain.lean` unfold-stack diagnostics):** Land in `Core.lean` + `Sound*.lean` + `verify2-rs` + `ode_audit.py` with full Lean-vs-Rust parity, 11/11 theorems intact, and isolated causal mutation kills.
2. **Ode 2.0 Front End:** Build clean modular front end (`ode2_parse`, `ode2_proto` [`proto`/`mixin`/`fix` + contracted `inline fn` lambdas], `ode2_type` [typed `spec fn`, refinements, `Fe[B]`, `&`/`&out`/`&mut ~>` + `old`, contract `trace`], `ode2_lower` [SoA lowering, `frame`/`frame(x86_64)`, Post-ABI verified manifests & `preserves_all`, caller-saved-only `X86_PRIVATE_ARGS`, deterministic 1-to-1 lowering]).
3. **Full Port, Docs, & Legacy Deletion:** Port `std/`, all tests and benchmarks (`BLAKE3`, `all_zero`, `x25519`, `zstd_frame_decode`, `zstd_huffman_literals`, `xxh64`, `sha256`, `chacha20`), `docs/QUICKSTART.md` (`<=3,481` words), and `paper/ODE.pdf` (`<=21` pp); verify 100% dual-verifier + native test + benchmark parity; **delete Ode 1.0 legacy syntax** (TOOWTDI).
4. **Crucible 19 Validation:** Pre-register on a frozen harness commit and run against `x25519`, `zstd_frame_decode`, `zstd_huffman_literals` vs. Crucible 18 (`8/36`).

---

## 10. Dual-Wirth Review & Resolution Record

**Audit run:** 2026-12-10, `crucible.py audit --mode proposal` (`$0.9017` total; raw reports in `/tmp/ode2_dual_wirth/`): Delta & Fresh `openai/gpt-6.2-sol` (`$0.1016`, `$0.1229`) and Delta & Fresh `anthropic/claude-sonnet-5.5` (`$0.3261`, `$0.3512`).

**All 7 soundness, reliance, and specification catches from the 4 auditors have been resolved directly in §§1–9 above:**
1. Keying strided runs on `(off, len, elemBytes)` + removing line `7546` refusal + SoA lowering for heterogeneous `[RankEntry; 14]` (§3.1, §8.2, §9.2).
2. `arriveJoin` `g.wrote ⊆ s.wrote` & range equality check required for `joinFirst` soundness (§9.2).
3. Reachable `trap` / `!` stratified cleanly into Layer 2 `Ode-Sys` (Noether nesting), preserving all 11 Lean total-correctness theorems strictly verbatim in Layer 1 (§2, §7).
4. Full Meter 2 reliance accounting (`Core.lean`, `Sound*.lean`, `verify2-rs`, ISA rows, and relied-on Python `ode_audit.py`/`ode_canon.py` translator) (§1, §9.1–9.2).
5. Honest Post-ABI call-edge substitution boundary + contravariant `needs` on `Blake3Avx512` (§4, §5, §8.5).
6. Corrected showcases (`all_zero` `i <= a.len`, `zstd_frame_decode` total 256-byte init, unambiguous grammar deleting `T{expr}` and collapsing bounds to TOOWTDI) (§6, §8).
7. Empirical 58-file x86-64 replay executed BEFORE coding (§1): disproved the assumption that `X86_PRIVATE_ARGS` alone fixes 55/58 (`0/58` alone), proved Post-ABI `preserves_all` flips **`20/58` (`34.5%`)** immediately, and proved **`&Struct`** (`17/58`) + **`frame(x86_64)`** (`21/58`) are empirically required for the remaining `38/58`!
8. **Option resolutions:** Followed 4/4 Wirthbots on Option 2B (`+%`/`-%`/`*%` on `u8..u64` in both `spec fn` and `fn`, zero `mod*` conversion churn); selected Option 1A (`=` immutable bind, `:=` mutate, `==` equality everywhere) for long-term mathematical clarity; retained `proto`/`mixin`/`fix` in Layer 1's compile-time stage (0 verifier lines, fixing contravariant `needs`) per the one-leap design mandate.

---

## 11. Acknowledgments & Intellectual Lineage

Ode 2.0 stands on the shoulders of decades of pioneering programming-language, formal-verification, and capability-security research:

- **Niklaus Wirth** (Pascal, Modula-2, Oberon, Oberon-07, *Project Oberon*): minimalism, orthogonality, hardware transparency, and disciplined language size.
- **Luca Cardelli** (*Typeful Programming*) and **Martín Abadi** (*A Theory of Objects*): pervasive static typing and structural interface foundations.
- **Bertrand Meyer** (Eiffel): Design by Contract (`requires`, `ensures`, `invariant`, `old`).
- **Mark Samuel Miller** (*Robust Composition*, E) and **Jonathan Rees** (*A Security Kernel Based on the Lambda Calculus*): object-capability security, reliance-set vulnerability analysis, least authority (POLA), loader isolation, confinement arenas, data diodes, and defensive consistency.
- **Daira-Emma Hopwood** (Noether): stratified nested sublanguages ordered by decreasing symmetry, coherence across sublanguage boundaries, exact arithmetic by default, definite staging, and type-guided resistance to side channels.
- **François-René Rideau (Faré)** (*Lambda: The Ultimate Object* / POOF) and **William R. Cook**: internal modular extensibility (`mix` + `fix`), strict decoupling of open Specification from closed Target, staged compile-time Prototype OO, functional Optics/Lenses, and the Tower of Implementations.
- **Tim Freeman & Frank Pfenning** (*Refinement Types for ML*, PLDI 1991), **Hongwei Xi & Frank Pfenning** (*Dependent ML* / ATS, POPL 1999), **Patrick Rondon, Ming Kawaguchi, Ranjit Jhala** (*Liquid Types*, PLDI 2008), **Niki Vazou, Patrick Rondon, Ranjit Jhala** (*Abstract Refinement Types*, ESOP 2013; Liquid Haskell), **Nico Lehmann, Adam T. Geller, Niki Vazou, Ranjit Jhala** (**Flux**, PLDI 2023), **Michael Sammler, Rodolphe Lepigre, Robbert Krebbers, Kayvan Memarian, Derek Dreyer, Deepak Garg** (**RefinedC**, PLDI 2021), and **Nikhil Swamy et al.** (**F\*** / HACL\*): indexed refinement types, strong-update ownership refinements, and foundational verified systems programming.
- **Filip Pizlo** (**Fil-C** — InvisiCaps, GIMSO, FUGC): practical pointer capability design, segregated metadata arenas, monotonic revocation, and the stress test shaping Layer 2 (`Ode-Sys`).
- **Graydon Hoare** and the **Rust** community: ergonomic borrowed slice and exclusivity syntax (`&[T]`, `&mut`).

