# Ode Crucible Run 2 Report: `crucible2-chacha20-poly1305-selfload-c170`

**Process:** *The Ode Crucible* (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`), Steps 1–9.
**Pre-registration:** `paper/EXPERIMENTS/prereg-crucible2-chacha20-poly1305-selfload-c170.md` (Commit `0ca1b324`).
**Raw results:** `paper/EXPERIMENTS/results-crucible2-chacha20-poly1305-selfload-c170.json` / `.md`.

---

## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience Files)

- **Matrix:** 8 cells (`chacha20_poly1305` × `{openai/gpt-6.2-sol @ medium, qwen/qwen4-max @ low}` × `{x86_64, arm64}` × `{exp_prompt, exp_selfload}`, identical zero-leakage `experience/v3/` packs).
- **Headline outcome:** `0/8` strict passes in `20.0 min`, total API spend **`$3.54`** (`$10.00` cap), `0` prover timeouts, `0` relay drops, `0` mid-stream OpenRouter 500 kills.
- **Step 5 batching validated (`4/4` 1-turn loads):** Every `exp_selfload` cOder batched all requested files into **one** Turn-0 `LOAD` request (`3.4–6.6s`, `$0.003–$0.074`), eliminating Crucible Run 1's 2-hop `L1 -> L2` round-trips.
- **Step 4 `effort_by_model` on `qwen/qwen4-max`:** At `effort="low"`, `qwen4-max__arm64__exp_prompt` escaped truncation on R2/R3/R5 (compiling a 225-line AEAD importing `std/chacha20.ode`!), while the other 3 `qwen4-max` cells still hit `32,768` completion tokens (`output_token_limit`) after ~315–338s per round (OpenRouter's `qwen4-max` reasoning budget stays near `32k` even at `"low"` on complex tasks).

---

## 2. Ode Toolchain Behavior (Steps 1–8 Summary)

### Steps 1 & 2 — Fresh-Context Audits 38 & 39 (`$0.38`, Commit `c474fe68`)
Four independent zero-history calls (`gpt-6.2-sol`, `claude-sonnet-5.5`) audited Commits 166–169 before Step 3 and caught 5 real bugs, all fixed with causal tests + isolated fault kills before launching Run 2:
1. **HIGH (`lang/ode_unified.py`):** Binder-capture guard when rewriting imported symbols to root names (`const K = 7; const m1__K = 7; def g(K) { m1__K }`).
2. **HIGH (`lang/ode_unified.py`):** Monotonic binder-ID counter replacing `len(env)` to prevent shadowing collisions in `let`/`each`/`the`.
3. **HIGH (`lang/ode_lib.py`):** Stricter `_detect_spec_alias` requiring exact semantic parameter order (omitting only buffer-length and `ensures` target parameters) + `ensures` wrapper synthesis.
4. **MEDIUM (`lang/ode_lib.py` & `lang/ode_unified.py`):** Range-safe identifier regex rewriting `0..N` while preserving `.N`.
5. **MEDIUM (`paper/EXPERIMENTS/run_suite.py`):** Guard against combining `--experience-mode both` with incompatible explicit arms; line-start `fn <entry>(` check so prose backticks never suppress valid `LOAD` turns.

### Step 3 — Direct Validation of Alpha-Equivalent Spec `def`/`const` Unification (Commit `2684a39a`)
- **`gpt-6.2-sol__x86_64__exp_prompt` (R1–R5)** and **`qwen4-max__arm64__exp_prompt` (R2–R5)** immediately imported `use cc = "24yyo5fjzzn5ysgcjqi657ngrneqwmksb7strghbztbeharly4qa"` (`std/chacha20.ode`) alongside `poly`, cutting full AEAD code size in half (`200–239` lines vs. `530` lines) with zero ChaCha20 re-implementation!
- **`gpt-6.2-sol__x86_64__exp_selfload`** advanced all the way to line 516 (the final 16-byte tag loop of `chacha20_poly1305_seal`).

### Steps 4–6 — Harness & Verifier Audits
- **Step 4 & 5 (Harness):** `0` SSE crashes, `0` relay drops, `4/4` single-turn batched `LOAD`s. Noted `qwen/qwen4-max` still burns `~32k` reasoning tokens at `effort="low"` on 3/4 cells (`315–338s/round`).
- **Step 6 (Verifiers):** **Zero verifier soundness bugs and zero Lean-vs-Rust parity mismatches** across all 8 cells / 31 rounds.

### Step 7 — Ode Compiler Bug Found & Fixed (Commit 172)
- **HIGH COMPILER BUG (`lang/ode_hl.py` + `lang/ode_unified.py`):** `HLLower._emit_call` only checked `len(call.args) > len(arg_regs)` and had **no exact call-arity check**! When `gpt-6.2-sol__x86_64__exp_prompt` wrote `cc.chacha20_block(block, kn, 0)` (3 arguments instead of `std/chacha20.ode`'s 4 arguments `(out, kn, knn, ctr)`), Ode silently compiled the 3-argument call, passing `0` for `knn` and uninitialized garbage for `ctr`!
- **Fix:** Pass `callee_param_names` for every callable `fn` from `ode_unified.py` into `lower_hl_block` / `HLLower._emit_call`, failing immediately at compile time with `call '<name>' expects N argument(s) (p0, ...), got M`.

### Step 8 — Ode Docs & Error Messages Bug Found & Fixed (Commit 172)
- **HIGH DIAGNOSTIC BUG (`lang/ode_tool.py:1154`):** Because `cc.chacha20_block(block, kn, 0)` passed `0` into `knn`, Lean's `requires knn >= 44` reduced to the negative constant `-44 >= 0`. `ode_tool._diagnostic_hint` treated **every** negative-constant `need entail` at a `call`/`bl` site as `"hint: call/bl stack budget exhausted"`, actively misleading `gpt-6.2-sol` across R2 and R3 into shrinking its stack frame from `512 B` to `480 B` instead of fixing its missing argument!
- **Fix:** Check `local_frame + return_slot + callee_stack > caller_stack` before blaming stack budget; when stack fits, report that a call precondition reduced to a negative constant and point to callee `requires` / argument values.

---

## 3. Step 9 Residual Failure Root-Cause Analysis

Once `gpt-6.2-sol__x86_64__exp_prompt` fixes `cc.chacha20_block(block, kn, knn, 0)` (unblocked by Commit 172's arity error), the very next wall it will hit is the **local stack `buf block[64]` passed as the output buffer to `callB` (`ensures out = chacha20_block_spec(kn, ctr)`)**:
- Today `Core.lean`'s `symCallB` (`callRunWrite`) only accepts a slice of the caller's own `out` parameter buffer, not a caller's local stack `buf` (`block[64]`), even though `symCallF` already supports local stack `buf`s for word-returning callees.
- **Next concrete step (approved):** Extend `callB` symmetry in `Core.lean`, `SoundCall.lean`, and `verify2-rs/src/calls.rs` so a write-only byte-ensuring callee (`ensures out = f(...)`) can write into a 4-byte-aligned local stack `buf` in the caller's frame (just as Commit 159 extended `callB` to write-only `out` parameter buffers).
