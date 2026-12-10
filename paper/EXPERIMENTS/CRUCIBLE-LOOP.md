# The Ode Crucible (11-Step Experiment Iteration Process)

**Name:** *The Ode Crucible* (invoke as *"run an Ode Crucible on X"*).

The Ode Crucible is a repeatable 11-step engineering cycle designed to turn every live cOder experiment into durable gains in Bob's soundness, toolchain simplicity, speed, ergonomics, and language design — without letting tool bugs, doc drift, or harness noise pollute the signal.

**Binding SOP — Close the Learning Loop Before Moving On:** After every Crucible run, **all** actionable learnings discovered in Steps 4–9 — harness/process bugs and speedups, verifier/prover/compiler bugs, diagnostic and documentation improvements, and language-design fixes or written proposals — **must be landed (with causal tests and zero `"open"` items left in `dispositions.json`) before starting other roadmap work or launching the next Crucible.** Never park a Crucible's learnings as a report-only memo.

**Binding SOP — No Workarounds (Fix What You Trip Over):** The goal of every experiment and implementation pass is to improve the tools and learn from reality, not to nurse a test to green. Whenever any implementation pass, test run, or experiment exposes a real bug, prover limit, Lean-vs-Rust verifier parity gap, or failing test, **never silently weaken the test, downgrade a verifier (`both` -> single verifier), inject an environment workaround, or walk past a failing test** (and never cut corners to chase an ETA). Fix the underlying defect in the same pass with causal tests — or, if fixing it crosses a semantic/proposal boundary, explicitly surface it as a blocker/proposal before committing.

**Automation CLI (`paper/EXPERIMENTS/crucible.py`):**
- `crucible.py audit BASE..HEAD --out-dir DIR [--mode all|bugs|wirth|proposal] [--proposal FILE] [--code RELPATH[:LO-HI]] [--dry-run]` — runs Step 1 (2 zero-history bug audits), Step 2 (4 zero-history Two-Way Whole-Language Wirth audits: 2A Delta-Aware + 2B Fresh-Whole-Language cold-room), or the Step 9/10 Proposal Dual-Wirth gate (`--mode proposal`: 2 Delta-Aware + 2 Fresh Cold-Room Niklaus Wirth audits over the proposal and exact cited code slices).
- `crucible.py prereg SUITE.json --out PREREG.md` — generates Step 3 pre-registration with exact BLAKE3 digests.
- `crucible.py triage RUN_DIR --results RESULTS.json [--baseline PREV_RESULTS.json]` — runs deterministic full-coverage dossier extraction (100% failing-round diagnostic clustering, paired baseline cell flips & category shifts, `exp_selfload` zero-load/opposite-ISA audit, Step 5 latency/token/prompt-growth/straggler profile, passing-code anomalies, and required disposition items).
- `crucible.py postmortem RUN_DIR --out-dir DIR [--results RESULTS.json] [--baseline PREV_RESULTS.json] [--max-turns 14] [--dry-run]` — runs Steps 4–9 automated Option B post-mortem: spins up **4 parallel zero-history tool-using read-only sub-agents** (`pm_step45_meta_speedup`, `pm_step7_prover_compiler`, `pm_step8_docs_diagnostics`, `pm_step9_language_design`) with path-jailed read/grep and live `ode_tool.py` repro tools over `repo` and `run_dir`, injecting the paired baseline delta and self-load audit directly into every sub-agent dossier and writing structured reports, traces, and `dispositions.json`.
- `crucible.py postmortem --check-gate DIR` / `crucible.py report RUN_ID --results RESULTS.json [--baseline PREV_RESULTS.json] --postmortem-dir DIR [--run-dir RUN_DIR] [--brief | --check-report REPORT.md]` — enforces the mechanical Step 10 gate (4 sub-agent reports, 0 open dispositions, all 3 layers present, 0 open `<fill>` stubs, major baseline category shifts and `PASS -> FAIL` flips explicitly addressed, and clean publication hygiene) and prints a deterministic ready-to-deliver `--brief` empirical synthesis straight to stdout.
- `crucible.py summary --all-crucibles [--crucible LABEL=RESULTS.json ...] [--suite LABEL=BASE.json[+OVERLAY.json] ...]` — runs Step 11 (fully automated, pure Python) to emit 2D `Models × Tasks` matrices with colored-emoji pass/fail marks and per-(model, task) `$/task`, API wait seconds, and Ode tool seconds (per task attempt, regardless of rounds).
- `crucible.py hygiene FILE... [--commit-msg MSG]` — enforces publication hygiene & `<= 74`-char commit-message lines.

---

## The 11 Steps (Run in Exact Order)

### Step 1 — Fresh-Context Tool Bug Audit & Fix
Run independent, zero-history adversarial auditors (no chat history, no `AGENTS.md`) on recent commits and current production tools (verifiers, compiler, prover, adviser, libraries) specifically hunting for **bugs, soundness holes, Lean-vs-Rust parity mismatches, and edge-case failures**. Fix any real bugs discovered (with causal tests on both ISAs) before touching the experiment.

### Step 2 — Two-Way Fresh-Context Simplicity & Consistency Audit (2A Delta-Aware + 2B Fresh-Whole-Language) & Fix
Run **two independent zero-history Wirth audit arms in parallel** (no chat history, no `AGENTS.md`), wearing the **Niklaus Wirth (WWWD / TOOWTDI) + Simplicity + Plain Technical English** lens, using `crucible.py audit BASE..HEAD --mode wirth --out-dir DIR [--proposal FILE]`:

- **Arm 2A — Delta-Aware Wirth Audit** (`wirth_2a_delta_*`): receives the recent `git diff BASE..HEAD` (plus any proposal file) alongside current `docs/QUICKSTART.md` and `paper/ode.typ`. Catches local design friction, contextual-flag plumbing, doc-vs-code drift, and duplicated mechanics introduced by the recent change.
- **Arm 2B — Fresh-Whole-Language Cold-Room Wirth Audit** (`wirth_2b_cold_*`): receives **only** the current live language specification (`docs/QUICKSTART.md` and `paper/ode.typ`) with **zero diff, zero proposal, and zero mention of recent changes**. Catches accumulated legacy cruft, whole-language orthogonality gaps, and first-impression complexity that delta-aware reviewers miss.

Synthesize 2A and 2B together before coding:
1. Prioritize overlapping findings (flagged independently by both arms) and high-leverage simplicity/generality/consistency wins.
2. Clean up accumulated legacy cruft surfaced by 2B alongside local simplifications from 2A, keeping docs and code strictly synced.

### Step 3 — Pre-Register & Run the Experiment (Including Self-Loaded Experience Files)
1. Pre-register the exact suite JSON, prompt hashes, binary digests, experience pack digests, trial order, and spend ceiling in git **before** any paid model call.
2. Verify `--dry-run` reference controls pass dual verification (`odeverify` + `ode-verify2`) and native execution on both Linux x86-64 and Apple Silicon.
3. Include **self-loaded experience files** (`experience_mode: "self-load"` alongside/compared against `"prompt"` or `"none"`): each cOder sees a compact index of its own zero-leakage experience files (e.g., `field_notes.md` and per-task verified warmup `.ode` files) and decides via an explicit read tool which files to load on demand, rather than absorbing a monolithic prompt dump.
4. Execute the pre-registered run cleanly with zero retries of failed proofs and zero post-hoc case edits.

### Automated Steps 4–9 Sub-Agent Post-Mortem & Step 10 Gate (`crucible.py postmortem`)
Immediately after Step 3 fetches the run directory, run `crucible.py postmortem RUN_DIR --out-dir DIR` (after verifying `--dry-run`). It extracts the 100%-coverage failure-cluster and latency/token dossier, runs 4 parallel zero-history read-only tool-using sub-agents covering Steps 4–5 (harness bugs & meta-speedup), Step 7 (prover/compiler/lowering), Step 8 (diagnostics & docs via WWWD), and Step 9 (passing-code workarounds & residual language design), and writes `dispositions.json` listing every required cluster, native/parity anomaly, and straggler. Every Step 10 report must pass `crucible.py postmortem --check-gate DIR` (and `crucible.py report ... --postmortem-dir DIR`) with zero `"open"` dispositions remaining.

### Step 4 — Experiment Setup, Tools & Process Bug Audit & Fix
Inspect the run's harness, relay, runner scripts, grading checks, tool schemas, and saved artifacts for any bugs in the experiment's own setup, tools, or processes. Fix every discovered harness/process bug with a test.

### Step 5 — Experiment Setup, Tools & Process Speedup Audit & Fix
Measure wall-clock time, concurrency, API latency, stragglers, tool-call overhead, and cache hit rates across the run. Identify and eliminate any unnecessary slowdowns in the experiment's own setup, tools, or processes (without adding wall-clock timeouts that create flakiness).

### Step 6 — Ode Verifier Bug Audit & Fix
Inspect every transcript, refusal, and dual-verification result for any bugs, soundness issues, completeness traps, or Lean 4 (`Core.lean` / `odeverify`) vs. standalone Rust (`verify2-rs` / `ode-verify2`) parity discrepancies. Fix them with complete formal Lean 4 proofs (standard axioms only, all 11 theorems in `proof-core/test_sound.py` preserved verbatim), Rust twin parity, causal tests, and refreshed `paper/facts.json` + `paper/ODE.pdf`.

### Step 7 — Ode Compiler, Prover & Adviser Bug Audit & Fix
Inspect every transcript for bugs in the Ode compiler (`ode_unified`, `ode_hl`, `hl_alloc`, `ode_lib`), prover (`prove.py`, `ProveMain.lean`), or adviser (`ode_tool`). Fix them with causal tests (RED on parent, GREEN on head, isolated fault kills on both ISAs).

### Step 8 — Ode Docs & Error Messages Audit & Fix
Inspect every transcript for confusing diagnostics, missing hints, stale examples, or inconsistencies in `docs/QUICKSTART.md` (`<= 3,500` words), `paper/quickstart.typ`/`quickstart.pdf` (5 pages), `paper/ode.typ`/`ODE.pdf`, and `lang/ode_tool.py`. Fix them and re-verify `paper/test_paper.py`.

### Step 9 — Residual Failure Root-Cause Analysis (RCA) & Proposal Dual-Wirth Gate
After factoring out everything fixed in Steps 1–8, analyze every remaining failure transcript round-by-round:
- What *residual* obstacles still prevented a pass?
- Separate model limitations from concrete Ode language/spec/proof/library improvements that could turn those residual failures into future passes (ranked by impact vs. Meter 1 / Meter 2 cost).
- **Mandatory Proposal Dual-Wirth Gate:** Whenever Step 9 produces a new `paper/PROPOSALS/*.md` (before presenting it for approval or closing Step 10), run a **4-auditor Delta + Fresh Niklaus Wirth proposal review** via:
  `crucible.py audit BASE..HEAD --mode proposal --proposal paper/PROPOSALS/FILE.md --code RELPATH:LO-HI ... --out-dir DIR`
  Both the Delta-Aware arm (which also sees `git diff BASE..HEAD`) and the Fresh Cold-Room arm (zero commit/Crucible history) receive the proposal and exact cited verifier/compiler code slices. Synthesize their consensus, any split, and concrete recommendation inside a **`## Dual-Wirth Review`** section in the proposal itself (`validate_postmortem_gate` enforces this mechanically on every `status="proposal"` disposition).

### Step 10 — Land All Learnings & Deliver the Full 9-Step Report
1. **Land every actionable fix from Steps 4–9 first** (harness bugs & speedups, verifier/prover/compiler fixes, diagnostic & doc improvements, and language-design fixes or dual-Wirth-reviewed proposals under `paper/PROPOSALS/`), verifying each batch with causal tests and dual verification on both ISAs.
2. Fill every entry in `dispositions.json` (`fixed` with exact commit hash, `proposal` with existing `paper/PROPOSALS/...` path containing `## Dual-Wirth Review`, `deferred`, or `model_limit`) and verify **both** mechanical gates pass:
   - `crucible.py postmortem --check-gate DIR` -> `POSTMORTEM_GATE_OK`
   - `crucible.py report RUN_ID --results RESULTS.json [--baseline PREV_RESULTS.json] --postmortem-dir DIR --check-report REPORT.md` -> `REPORT_GATE_OK` (verifies all 3 layers, zero `<fill>` stubs, major paired baseline shifts and cell flips addressed, and clean publication hygiene).
3. Run `crucible.py report RUN_ID --results RESULTS.json [--baseline PREV_RESULTS.json] --run-dir RUN_DIR --postmortem-dir DIR --brief` and deliver the **3-layer empirical synthesis** to the user — leading with **what we learned** (paired baseline shifts, cell flips, self-load audit, toolchain findings, and residual language RCA), not merely a list of commits — along with exact spend, remaining budgets, landed commit hashes, and recommended next target. Do not move on to other roadmap work or the next Crucible until this learning loop is closed.

### Step 11 — Automated 2D Models × Tasks Scoreboard Extraction (Zero-LLM)
Run `pypy3 paper/EXPERIMENTS/crucible.py summary --all-crucibles` (and optionally `--suite ...`) mechanically over the Crucible `results-*.json` files and benchmark suite JSONs and include its exact output tables in the report:
- **2D Matrix (`(Crucible, Task) × Model` and `Task × Model`):** every `(task, model)` cell shows colored-emoji pass/fail marks (`🟩` pass / `🟥` fail) together with that model's exact mean **dollars per task**, **API wait seconds per task**, and **Ode tool seconds per task** (per task attempt, regardless of rounds).
- Per-model totals (`$/task`, `$/pass`, `API s / task`, `Tool s / task`, `Total s / task`) and per-cell breakdown for the latest Crucible run.
