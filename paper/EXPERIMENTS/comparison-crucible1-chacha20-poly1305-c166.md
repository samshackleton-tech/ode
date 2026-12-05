# Ode Crucible Run 1 Report: `crucible1-chacha20-poly1305-selfload-c166`

**Process:** *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), Steps 1–9.
**Pre-registration:** `paper/EXPERIMENTS/prereg-crucible1-chacha20-poly1305-selfload-c166.md` (Commit `693aaccd`).
**Raw results:** `paper/EXPERIMENTS/results-crucible1-chacha20-poly1305-selfload-c166.json` / `.md`.

---

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience Files)

- **Matrix:** 8 cells (`chacha20_poly1305` × 2 models `{openai/gpt-6.2-sol, qwen/qwen4-max}` × 2 ISAs `{x86_64, arm64}` × 2 experience delivery arms `{exp_prompt, exp_selfload}`, both using identical zero-leakage `experience/v3/` packs).
- **Headline outcome:** `0/8` strict passes (`24` model rounds + `6` non-consuming `LOAD` turns), total API spend **`$2.8588`** (`$10.00` cap), wall-clock **`10.7 min`**, `0` prover timeouts, `0` relay drops, `1` transient mid-stream OpenRouter 500 error (which killed `gpt-6.2-sol__arm64__exp_selfload` on R2 before Step 4's fix).
- **Reference control (pre-flight):** Passed `ode pack` + `ode audit` `shown`, `verify2: shown (52 functions)`, and `NATIVE_PASS 54/54` on **both** `x86_64` and `arm64`.
- **Self-loaded experience files (`exp_selfload` vs. `exp_prompt`):**
  - **4/4 `exp_selfload` cOders used `LOAD <filename>` cleanly on Turn 0** (`1.2–3.1s`, `$0.006–$0.074`), selectively picking ONLY the relevant files and skipping unrelated warmup tasks (`utf8_valid`):
    - `gpt-6.2-sol__x86_64`: L1 `field_notes.md` (`4.8 KB`, `1.2s`), L2 `examples/blake3_compress_4way__x86_64.ode` + `examples/der_valid__x86_64.ode` (`9.6 KB`, `6.4s`, `$0.006`).
    - `gpt-6.2-sol__arm64`: L1 `field_notes.md` (`4.8 KB`, `1.4s`), L2 `examples/blake3_compress_4way__x86_64.ode` (`5.4 KB`, `2.8s`, `$0.006`).
    - `qwen4-max` (`x86_64` & `arm64`): BOTH loaded `field_notes.md` + `examples/blake3_compress_4way__x86_64.ode` (`12.0 KB`, `3.1s`) in a single batched turn, cutting R1 prompt size by **`-2,598` tokens/round** (`33,378` vs. `35,972` on arm64; `37,747` vs. `40,345` on x86-64).
  - **`qwen/qwen4-max` reasoning-budget failure (4/4 cells):** At `effort="medium"`, `qwen4-max` consumed all `32,768` output tokens in hidden reasoning on **8/8 rounds** (0 emitted `.ode` lines in both `exp_prompt` and `exp_selfload`), stopping via `consecutive_truncations_2`.

---

## 2. Ode Toolchain Behavior (Steps 1–8 Summary)

### Step 1 — Pre-Run Fresh-Context Tool Bug Audit (Audit 36, `$0.5590`)
Two independent zero-history auditors (`gpt-6.2-sol`, `claude-sonnet-5.5`) reviewed Commits 158–165 (`e0bba14e..67057bf6`).
- **Verifiers:** Zero Lean 4 soundness bugs and zero Lean-vs-Rust parity mismatches found.
- **Bugs fixed before Step 3 (Commit `980ef7b0`):**
  1. **HIGH (TOCTOU in `lang/ode_lib.py:load_compiled_lib`):** Audited private temp snapshot copies of captured `(obj_bytes, proof_text)` and verified target + `.ode.ocl` digest on that snapshot before caching in `_AUDIT_OK_CACHE`.
  2. **MEDIUM (`lang/ode_lib.py:_detect_spec_alias`):** Restricted direct `alias.spec` forwarding to exact strictly-increasing parameter forwarding; compound/permuted postconditions (`returns f0(y, x) + 1`) now synthesize a faithful wrapper `def`.
  3. **MEDIUM (`lang/ode_lib.py:find_compiled_lib` & `lang/ode_unified.py`):** Enforced store directory precedence before filename preference, protected dot-prefixed field names in `_rewrite_words`, and raised `UnifiedErr` if a library disappears mid-load.
  4. **LOW (`lang/hl_alloc.py`, `proof-core/prove.py`):** Asserted arm64 leaf pool is an exact permutation of `ARM_CALLER_POOL`; saved `list(proof)` defensive copy in `spec_fuel_proof`.

### Step 2 — Pre-Run Fresh-Context Simplicity & Consistency Audit (Audit 37, `$0.4748`)
Two independent zero-history Wirth/simplicity auditors (`claude-sonnet-5.5`, `gpt-6.2-sol`) reviewed `docs/QUICKSTART.md`, `lang/ode_lib.py`, `lang/ode_tool.py`, and `paper/EXPERIMENTS/run_suite.py`.
- **Fixed before Step 3 (Commits `980ef7b0`, `693aaccd`):** Replaced stale `lang/ode_tool.py` CLI docstring (old positional `SPEC.spec`/`SPEC.ocl` synopsis), fixed residual LaTeX `$2^{64}$`/`$2^k$` in `docs/QUICKSTART.md`, updated `run_suite.py` `SYSTEM_PROMPT` & truncation hints to canonical `unroll k in 0..N { ... }`, fixed `extract_ode_source` to match `\bfn\s+{entry_fn}\b`, and disabled hedging (`hedge_after: 0`) in pre-registered suites.

### Step 4 — Experiment Setup, Tools & Process Bugs Found & Fixed
1. **Unretried mid-stream OpenRouter 500 error (killed `gpt-6.2-sol__arm64__exp_selfload` on R2):** `_read_sse_response` raised `RuntimeError`, bypassing `call_openrouter`'s retry handler. Fixed by adding `_TransientStreamError` + `_is_transient_stream_error()` and retrying it with exponential backoff.
2. **`qwen/qwen4-max` reasoning exhaustion at `effort="medium"` (killed 4/4 cells, 8/8 rounds):** Added per-model `effort_by_model` support in `run_suite.py` so suites can set `{"qwen/qwen4-max": "low"}` while keeping `"medium"` for `gpt-6.2-sol`.
3. **Retry deadline & trailing sleep (`call_openrouter`):** Removed `max(5.0, rem)` overshoot past `deadline_monotonic`, eliminated sleeping after the final failed attempt, and made retry backoff cancel-aware.

### Step 5 — Experiment Setup, Tools & Process Speedups Found & Fixed
- Added explicit batching instruction to `self_load_section` (`list ALL files you want to inspect in ONE turn`) to eliminate 2-hop `L1 -> L2` load round-trips (`gpt-6.2-sol` took 2 hops while `qwen4-max` batched in 1 hop).
- Confirmed self-loading reduced `qwen4-max` R1 prompt tokens by `-2,598` tokens/round and completed every `LOAD` turn in `1.2–6.4s` (`$0.006–$0.074`).

### Step 6 — Ode Verifier Bugs Found
- **Zero verifier bugs and zero Lean-vs-Rust parity mismatches** across all 8 cells / 24 rounds.
- All three `v4-c162` bugs stayed 100% resolved: zero occurrences of `spec_fuel_proof` misreporting (Commit 163), zero buffer-param refusals in grouped `stack(...)` (Commit 163), and zero x86-64 local-`buf` 4-byte alignment refusals (Commit 164).

### Step 7 — Ode Compiler / Prover / Adviser Bugs Found & Fixed
- **MAJOR BUG FIXED (`lang/hl_inline.py:648–665`):** Passing explicit `stack var` variables (`r0, r1, r2, b0, b1, b2`) to an `inline fn` (`absorb(...)`) silently copied them into **non-stack** registers `arg_r0..arg_b2`, defeating the coder's explicit `stack var` declarations and triggering `"let arg_r2: u64 (from inline fn) has no free register"` on R1 of BOTH `arm64__exp_prompt` & `x86_64__exp_prompt` and R4 of `arm64__exp_prompt` (3 wasted rounds!).
  - **Fix:** Substitute read-only `stack var` arguments directly (`emap[pname] = a`) for unchecked `inline fn`s (and preserve `on_stack=True` on any synthesized `LetStmt` when `requires`/`returns` requires a binding), verified with causal test `lang/test_c168_crucible1_fixes.py` + isolated fault kill on both ISAs.

### Step 8 — Ode Docs & Error Messages Audit & Fixed
- Updated stale legacy `for r in 0..7 unroll` suggestion in `lang/ode_tool.py:1328` (surfaced verbatim on `gpt-6.2-sol__x86_64__exp_selfload` R2) to canonical `unroll r in 0..7 { ... }`.
- Noted reserved keyword collision (`kind` rejected as a parameter name at `x86_64__exp_selfload` R4: `line 530: name expected, not 'kind'`; model self-recovered on R5 by renaming to `mode_id`).

---

## 3. Ode Language Learnings & Step 9 Residual Failure Root-Cause Analysis

After factoring out every bug fixed in Steps 1–8 (`qwen4-max` reasoning cap, R2 mid-stream 500 kill, `hl_inline.py` stack-var un-spilling), **two deep residual obstacles** remained across all surviving `gpt-6.2-sol` R5 transcripts:

1. **Re-implementing ChaCha20 from scratch instead of importing `std/chacha20.ode` (primary root cause on 3/3 full-run cells!):**
   - `gpt-6.2-sol` seamlessly imported and called `poly = "baqsbmj..."` (`std/poly1305.ode` / `poly1305_mac_reference.ode`) on **4/4 cells** — proving that hash-pinned library composition works naturally for cOders!
   - Yet on **all 4 cells**, it hand-wrote 150–250 lines of ChaCha20 from scratch (`block_rounds`, `make_block`, `stream_pair`, `cc_round`, `cc_block`), burning R2–R5 on ChaCha20 word-vs-byte representation friction (`bytes_of(...)` word-table mismatch on `arm64__exp_prompt` R5 and `x86_64__exp_prompt` R4; 33 open `spec.cc_rounds8` terms hitting 40M solver budget on `x86_64__exp_prompt` R2/R3/R5; 8 branch splits in `block_byte` on `x86_64__exp_selfload` R5).
   - **Why?** `chacha20_poly1305_spec.ode` defines its own local `cc_rounds8` / `cc_ks_byte` inline rather than importing `std/chacha20.ode` by hash (unlike Poly1305, where `chacha20_poly1305_spec.ode` explicitly imports `poly_spec` and the prompt names `use poly = "..."`). Even though `std/chacha20.ode` is in `docs/QUICKSTART.md`'s `std/` table, two different `def` trees with identical bodies are not automatically unified by the prover without opening 20 rounds of `cc_rounds8`!
   - **High-leverage language/ecosystem implication:** Structural/content-addressed spec `def` equivalence (two `def`s with identical canonical AST/BLAKE3 hash unify in O(1) without unfolding!) OR composing specs out of shared `std/` spec modules would immediately make `std/chacha20.ode` plug-and-play for any ChaCha20 consumer with **zero** re-proving of the 20 ChaCha20 rounds.

2. **Word-output (`bytes_of(...)`) vs. scalar-byte (`[f(i) for i in 0..64]`) bridge friction:**
   - In `arm64__exp_prompt` R3/R5 and `x86_64__exp_selfload` R2/R3, `gpt-6.2-sol` repeatedly tried to compute a 64-byte ChaCha20 block into a local `buf ks[64]` via a helper (`make_block(ks, kn, ctr)`), hitting `"a called function is given to write what is not whole words of a run this function may write"` (when `dst` was `64 bytes`) and then `"the specification's words are not followed on the terms the function made"` (when switching `dst` to `16 u32` with scalar/vector mixing).
   - **High-leverage future Ode improvement:** Allowing `callB` (`ensures dst = f(...)`) callees to write into a caller's local stack `buf` (symmetry with `callRunWrite` for `out` buffers!) would eliminate this entire class of ChaCha20 / block-cipher helper dead ends without changing `Core.lean`'s soundness architecture.
