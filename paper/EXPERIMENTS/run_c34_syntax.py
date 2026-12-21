#!/usr/bin/env python3
"""Crucible 34: Three-arm surface syntax contrast (`current` vs `mode` vs `wirth`).

Evaluates 6 models (3 baseline C19-C33 models + 3 Dec 2026 new models) across
3 semantically identical surface syntaxes and 4 verification tasks (72 cells):
  - Arms:   current, mode, wirth
  - Tasks:  arena_hist, tag_codec, ct_limbs, ring_vm
  - Models: openai/gpt-6.2-astra, openai/gpt-6.2-sol, anthropic/claude-haiku-5.5,
            google/gemini-helium, mistralai/mistral-5-flash,
            deepseek/deepseek-v4.1-flash-1214

All LLM API calls route through SSF's `openrouter/openrouter_call.py` so
reasoning models never fail with `finish_reason="length"` / `content=None` or
rejected `temperature` / `reasoning.effort` parameters.
"""
from __future__ import annotations

import argparse
import base64
import concurrent.futures
import hashlib
import itertools
import json
import os
import pathlib
import re
import subprocess
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TASKS_DIR = HERE / "c34_tasks"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import c34_grade
import syntax_variants as sv

DEFAULT_MODELS = [
    "openai/gpt-6.2-astra",
    "openai/gpt-6.2-sol",
    "anthropic/claude-haiku-5.5",
    "google/gemini-helium",
    "mistralai/mistral-5-flash",
    "deepseek/deepseek-v4.1-flash-1214",
]
DEFAULT_ARMS = ["current", "mode", "wirth"]
DEFAULT_TASKS = ["arena_hist", "tag_codec", "ct_limbs", "ring_vm"]
DEFAULT_SEED = "crucible34-ode2-syntax-20261221"

_MINI_EXAMPLE_CURRENT = """use s = "demo_spec.ode"

struct Pair {
  a: u64,
  b: u64,
}

fn zero_buf(buf: &out [trace u8; 32])
  ensures buf == [0 for k in 0..32]
  stack(0)
{
  for i in 0..32
    invariant buf[0..i] == [0 for k in 0..i]
    decreases 32 - i
  {
    buf[i] := 0
  }
}

fn set_slot(buf: &mut [trace u8; 32], idx: trace u64<0..32>, v: trace u8)
  ensures buf == old(buf) with [idx: v]
  stack(0)
{
  buf[idx] := v
}

fn classify(x: trace u64) -> trace u64<0..3>
  ensures result == (if x == 0 { 0 } else if x == 1 || x == 2 { 1 } else { 2 })
  stack(0)
{
  match x {
    0 => { return 0 },
    1 | 2 => { return 1 },
    _ => { return 2 }
  }
}

extern "C" fn demo(dst: &out [trace u8; 4], src: &[trace u8]) -> trace u64<0..3>
  requires src.len <= 16
  ensures result == 0
  stack(256)
{
  frame(x86_64) var p: Pair
  var work: [trace u8; 32] align(16)
  zero_buf(&out work)
  set_slot(&mut work, 0, 7)
  unroll k in 0..4 {
    dst[k] := work[k]
  }
  return 0
}
"""


def guide_for_arm(arm: str) -> str:
    """Build a symmetric, arm-native 1-page Ode language guide."""
    ex_ast = sv.parse_variant(_MINI_EXAMPLE_CURRENT, "current")
    ex_code = sv.render_ast(ex_ast, arm)

    if arm == "current":
        syntax_table = (
            "- Imports: `use s = \"file.ode\"`\n"
            "- Declarations: `fn name(...) -> Ret`, `extern \"C\" fn ...`, `spec fn name(...) -> Ret`, `struct Name { f: T, }`\n"
            "- Blocks: `{ ... }` for functions, `if`/`else`, `for`, `while`, `unroll`, `match`\n"
            "- Parameter modes (in signature and at call sites): read-only `x: &[T]` / `x: &[T; N]` (`&x` or `x`), "
            "write-only `x: &out [T; N]` / `&out S` (`&out x`), read-write `x: &mut [T; N]` / `&mut S` (`&mut x`)\n"
            "- Arrays & slices: fixed `[T; N]`, dynamic slice `[T]` (length is `src.len`, always `trace`)\n"
            "- Integer interval refinements: `u64<lo..hi>` (half-open) or `u64<lo..=hi>` (closed)\n"
            "- Flat constant dispatch (scrutinee must be a plain local/param name): "
            "`match x { 0 => { ... }, 1 | 2 => { ... }, _ => { ... } }`\n"
            "- Explicit stack frame placement: `frame(x86_64) var p: Pair`; aligned local arena: `var work: [trace u8; 32] align(16)`"
        )
    elif arm == "mode":
        syntax_table = (
            "- Imports: `use s = \"file.ode\"`\n"
            "- Declarations: `fn name(...) -> Ret`, `extern \"C\" fn ...`, `spec fn name(...) -> Ret`, `record Name { f: T, }`\n"
            "- Blocks: `{ ... }` for functions, `if`/`else`, `for`, `while`, `unroll`, `case`\n"
            "- Parameter modes (NO `&` sigils!): read-only `in x: []T` / `in x: [N]T` (pass `x` or `in x`), "
            "write-only `out x: [N]T` / `out x: R` (pass `out x`), read-write `mut x: [N]T` / `mut x: R` (pass `mut x`)\n"
            "- Arrays & slices (shape before element type): fixed `[N]T`, dynamic slice `[]T` (length is `src.len`, always `trace`)\n"
            "- Integer interval refinements: `u64 in lo..hi` (half-open) or `u64 in lo..=hi` (closed)\n"
            "- Flat constant dispatch (scrutinee must be a plain local/param name): "
            "`case x { 0 => { ... } 1, 2 => { ... } else => { ... } }`\n"
            "- Explicit stack frame placement: `frame(x86_64) var p: Pair`; aligned local arena: `var work: [32]trace u8 align(16)`"
        )
    else:
        syntax_table = (
            "- Imports: `import s = \"file.ode\"`\n"
            "- Declarations: `proc name(...): Ret ... do ... end`, `extern \"C\" proc ...`, `spec name(...): Ret ... do ... end`, `record Name f: T; end`\n"
            "- Blocks (NO `{ ... }` braces!): `do ... end` for procs/loops, `if c then ... elsif c2 then ... else ... end`, `case x of ... end`\n"
            "- Parameter modes (NO `&` sigils!): read-only `in x: slice T` / `in x: array[N] T` (pass `x` or `in x`), "
            "write-only `out x: array[N] T` / `out x: R` (pass `out x`), read-write `mut x: array[N] T` / `mut x: R` (pass `mut x`)\n"
            "- Arrays & slices: fixed `array[N] T`, dynamic `slice T` (length is `src.len`, always `trace`)\n"
            "- Integer interval refinements: `u64 in lo..hi` (half-open) or `u64 in lo..=hi` (closed)\n"
            "- Flat constant dispatch (scrutinee must be a plain local/param name): "
            "`case x of when 0 => ... when 1, 2 => ... else => ... end`\n"
            "- Explicit stack frame placement: `var p: Pair frame(x86_64)`; aligned local arena: `var work: array[32] trace u8 align(16)`"
        )

    return f"""# Ode Language Quick Reference (`{arm}` syntax)

## Surface Syntax Rules
{syntax_table}

## Shared Core Semantics & Proof Rules
- Punctuation: `=` binds immutable values (`const`, `let`), `:=` initializes/mutates `var` and buffer/record elements, `==` and `!=` test equality everywhere.
- Arithmetic: `+`, `-`, `*` are exact (must prove no overflow). `+%`, `-%`, `*%` wrap modulo `2^w`. Explicit conversions: `u8(x)`, `u64(x)` (never `as u8` — no implicit narrowing).
- Constant-time trace boundary: values are oblivious (kept out of branches and array indices) by default. Only `trace`-qualified parameters/returns/elements (and slice `.len`) may enter `if`/`for`/`while`/dispatch conditions or array indices.
- Contracts: every callable function has `ensures ...` and `stack(N)`. Preconditions use `requires ...` (linear inequalities on scalars/lengths; no `%` in `requires`).
- Loops: every `for i in lo..hi` / `while` needs `invariant ...` and `decreases ...`.
  - A loop can state at most ONE output buffer invariant (`dst[0..i] == [expr for k in 0..i]`, or `buf == f(old(buf), i)` on a mutable parameter).
  - A local stack array/arena (`var work: ...`) CANNOT be named inside a `for`/`while` invariant: initialize it with an `out` helper, run any mutating loop inside a `mut` helper (where it IS a parameter), and read a small fixed prefix straight-line with `unroll k in 0..K`.
- Sparse mutable postconditions: `buf == old(buf) with [idx: val]` (note: `old(...)` is only allowed on the RHS of a whole mutable buffer postcondition).
- Bitwise: `&`, `|`, `^`, `~`, `<<`, `>>`. No `let mut`, no `usize`, no `as`, no `.len()` (use `src.len`), no `assert`.

## Complete Worked Example (`{arm}` syntax)
```ode
{ex_code.rstrip()}
```
"""


def build_task_prompt(task_id: str, arm: str) -> str:
    meta = c34_grade.TASK_META[task_id]
    sp_cur = (TASKS_DIR / meta["spec_file"]).read_text(encoding="utf-8")
    sp_arm = sv.render_ast(sv.parse_variant(sp_cur, "current"), arm)
    sig_arm = c34_grade.render_task_signature(task_id, arm)
    imp_kw = "import" if arm == "wirth" else "use"
    return (
        f"# Task: `{task_id}`\n\n"
        f"{meta['description']}\n\n"
        f"## Imported Specification File (`{meta['spec_file']}`, shown in `{arm}` syntax)\n"
        f"Import it at the top of your file with `{imp_kw} s = \"{meta['spec_file']}\"`.\n\n"
        f"```ode\n{sp_arm.rstrip()}\n```\n\n"
        f"## Required Entry Signature & Contract (must match verbatim)\n"
        f"```ode\n{sig_arm}\n```\n\n"
        f"Reply with a SINGLE complete fenced ```ode code block implementing the full file "
        f"(including `{imp_kw} s = \"{meta['spec_file']}\"`, any helpers you need, and `{meta['entry']}`) "
        f"strictly in `{arm}` syntax. No prose outside the code block."
    )


def extract_code_block(text: str) -> str:
    m = re.findall(r"```(?:ode|accord|text)?\s*\n(.*?)```", text, re.S)
    if m:
        return max(m, key=len).strip() + "\n"
    return text.strip() + "\n"


def grade_remote_or_local(
    task_id: str,
    arm: str,
    source: str,
    grader_cmd: str | None,
    remote_workdir: str,
) -> dict:
    payload = json.dumps({"task_id": task_id, "arm": arm, "source": source, "run_native": True})
    if not grader_cmd:
        return c34_grade.grade_candidate(task_id, arm, source, run_native=True)
    b64 = base64.b64encode(payload.encode("utf-8")).decode("ascii")
    remote = (
        f"cd {remote_workdir} && python3 -c "
        f"'import base64,json,sys; sys.path.insert(0,\"paper/EXPERIMENTS\"); import c34_grade; "
        f"r=json.loads(base64.b64decode(\"{b64}\").decode()); "
        f"print(json.dumps(c34_grade.grade_candidate(r[\"task_id\"],r[\"arm\"],r[\"source\"],run_native=True)))'"
    )
    cmd = [grader_cmd, remote] if os.path.isfile(grader_cmd) and os.access(grader_cmd, os.X_OK) else ["python3", grader_cmd, remote]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip().startswith("{")]
    if proc.returncode != 0 or not lines:
        return {
            "strict_pass": False,
            "stage": "infra",
            "error_class": "infra_error",
            "error_msg": f"grader rc={proc.returncode}: {(proc.stderr or proc.stdout)[-800:]}",
            "contract_b32": None,
            "expected_cid": c34_grade.TASK_META[task_id]["expected_cid"],
            "native_ok": False,
            "verify_s": 0.0,
        }
    return json.loads(lines[-1])


def scheduled_cells(models: list[str], arms: list[str], tasks: list[str], seed: str) -> list[tuple[str, str, str]]:
    cells = list(itertools.product(models, arms, tasks))
    cells.sort(key=lambda c: hashlib.sha256("\n".join((seed, *c)).encode("utf-8")).digest())
    return cells


def run_cell(
    model: str,
    arm: str,
    task_id: str,
    *,
    call_chat_fn,
    catalog,
    max_rounds: int,
    effort: str,
    answer_tokens: int,
    grader_cmd: str | None,
    remote_workdir: str,
    transcripts_dir: pathlib.Path,
) -> dict:
    t0 = time.monotonic()
    sys_prompt = (
        "You are an expert bare-metal systems verification cOder writing proof-carrying Ode programs. "
        "Follow the provided syntax guide strictly. Return ONLY one complete fenced ```ode code block."
    )
    guide = guide_for_arm(arm)
    task_prompt = build_task_prompt(task_id, arm)
    messages = [
        {"role": "system", "content": sys_prompt + "\n\n" + guide},
        {"role": "user", "content": task_prompt},
    ]

    rounds_log = []
    total_cost = 0.0
    strict_pass = False
    passed_round = None
    first_error_class = None

    for rno in range(1, max_rounds + 1):
        try:
            reply = call_chat_fn(
                model,
                messages,
                answer_tokens=answer_tokens,
                reasoning_effort=effort,
                temperature=0.2,
                catalog=catalog,
                title=f"ode-c34-{arm}-{task_id}",
            )
            total_cost += reply.total_cost
            raw_reply = reply.content
            api_s = reply.wall_s
            n_attempts = len(reply.attempts)
            finish_reason = reply.finish_reason
        except Exception as e:
            rounds_log.append({
                "round": rno,
                "stage": "api_error",
                "error_class": "api_error",
                "error_msg": str(e)[:600],
                "api_s": 0.0,
                "verify_s": 0.0,
                "cost": 0.0,
            })
            break

        code = extract_code_block(raw_reply)
        grade = grade_remote_or_local(task_id, arm, code, grader_cmd, remote_workdir)
        rec = {
            "round": rno,
            "strict_pass": grade["strict_pass"],
            "stage": grade["stage"],
            "error_class": grade["error_class"],
            "error_msg": grade["error_msg"][:1200],
            "contract_b32": grade["contract_b32"],
            "native_ok": grade["native_ok"],
            "api_s": api_s,
            "verify_s": grade["verify_s"],
            "cost": round(reply.total_cost, 6),
            "api_attempts": n_attempts,
            "finish_reason": finish_reason,
            "code_chars": len(code),
        }
        rounds_log.append(rec)
        if not grade["strict_pass"] and first_error_class is None:
            first_error_class = grade["error_class"]

        if grade["strict_pass"]:
            strict_pass = True
            passed_round = rno
            break

        messages.append({"role": "assistant", "content": f"```ode\n{code.rstrip()}\n```"})
        fb = (
            f"Round {rno} failed at stage `{grade['stage']}`:\n\n"
            f"```\n{grade['error_msg'][:2800]}\n```\n\n"
            f"Fix the program in `{arm}` syntax and reply with ONLY one complete fenced ```ode block."
        )
        messages.append({"role": "user", "content": fb})

    cell_id = f"{model.replace('/', '__')}__{arm}__{task_id}"
    cell_rec = {
        "cell_id": cell_id,
        "model": model,
        "arm": arm,
        "task": task_id,
        "strict_pass": strict_pass,
        "passed_round": passed_round,
        "rounds_used": len(rounds_log),
        "first_error_class": first_error_class,
        "error_classes": [r["error_class"] for r in rounds_log if r.get("error_class")],
        "total_cost_usd": round(total_cost, 6),
        "wall_s": round(time.monotonic() - t0, 2),
        "rounds": rounds_log,
    }
    transcripts_dir.mkdir(parents=True, exist_ok=True)
    (transcripts_dir / f"{cell_id}.json").write_text(
        json.dumps({"cell": cell_rec, "messages": messages}, indent=2) + "\n",
        encoding="utf-8",
    )
    return cell_rec


def render_summary_md(cells: list[dict], models: list[str], arms: list[str], tasks: list[str]) -> str:
    lines = ["# Crucible 34 — Ode Surface Syntax Contrast (`current` vs `mode` vs `wirth`)", ""]
    tot_pass = sum(1 for c in cells if c["strict_pass"])
    tot_cost = sum(c["total_cost_usd"] for c in cells)
    lines.append(
        f"**Overall:** `{tot_pass}/{len(cells)}` strict passes (cold dual-verifier Lean `odeverify` + "
        f"Rust `ode-verify2` + exact Accord CID + native Linux x86-64 `ctypes`), total API cost `${tot_cost:.2f}`."
    )
    lines.append("")

    lines.append("## 1. Pass Rate & Effort by Syntax Arm")
    lines.append("")
    lines.append("Each row aggregates all models and tasks assigned to that surface syntax arm.")
    lines.append("")
    lines.append("| Arm | Strict Pass | 1st-Try Pass | Mean Rounds (Passed) | Total Failed Turns | False-Familiarity Turns | Arm-Slip Turns | Proof-Error Turns | Total Cost |")
    lines.append("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for arm in arms:
        sub = [c for c in cells if c["arm"] == arm]
        sp = sum(1 for c in sub if c["strict_pass"])
        r1 = sum(1 for c in sub if c["passed_round"] == 1)
        mr = (sum(c["passed_round"] for c in sub if c["strict_pass"]) / sp) if sp else 0.0
        errs = [ec for c in sub for ec in c["error_classes"]]
        ff = sum(1 for e in errs if e in ("false_familiarity_rust", "false_familiarity_assign"))
        slip = sum(1 for e in errs if e == "arm_syntax_slip")
        prf = sum(1 for e in errs if e == "proof_error")
        cost = sum(c["total_cost_usd"] for c in sub)
        lines.append(f"| `{arm}` | {sp}/{len(sub)} ({100*sp/max(1,len(sub)):.1f}%) | {r1}/{len(sub)} | {mr:.2f} | {len(errs)} | {ff} | {slip} | {prf} | ${cost:.2f} |")
    lines.append("")

    lines.append("## 2. Model × Syntax Arm Matrix")
    lines.append("")
    lines.append("Each cell reports `strict_pass / tasks` (and first-try passes in parentheses) for one model in one syntax arm.")
    lines.append("")
    lines.append("| Model | " + " | ".join(f"`{a}`" for a in arms) + " | Total | Cost | Mean Wall/Cell |")
    lines.append("| --- | " + " | ".join("---:" for _ in arms) + " | ---: | ---: | ---: |")
    for m in models:
        row = [f"`{m}`"]
        for a in arms:
            sub = [c for c in cells if c["model"] == m and c["arm"] == a]
            sp = sum(1 for c in sub if c["strict_pass"])
            r1 = sum(1 for c in sub if c["passed_round"] == 1)
            row.append(f"{sp}/{len(sub)} ({r1})")
        all_m = [c for c in cells if c["model"] == m]
        sp_m = sum(1 for c in all_m if c["strict_pass"])
        cost_m = sum(c["total_cost_usd"] for c in all_m)
        wall_m = sum(c["wall_s"] for c in all_m) / max(1, len(all_m))
        row.extend([f"{sp_m}/{len(all_m)}", f"${cost_m:.2f}", f"{wall_m:.1f}s"])
        lines.append("| " + " | ".join(row) + " |")
    lines.append("")

    lines.append("## 3. Task × Syntax Arm Matrix")
    lines.append("")
    lines.append("Each cell reports `strict_pass / models` for one task in one syntax arm.")
    lines.append("")
    lines.append("| Task | " + " | ".join(f"`{a}`" for a in arms) + " | Total |")
    lines.append("| --- | " + " | ".join("---:" for _ in arms) + " | ---: |")
    for t in tasks:
        row = [f"`{t}`"]
        for a in arms:
            sub = [c for c in cells if c["task"] == t and c["arm"] == a]
            sp = sum(1 for c in sub if c["strict_pass"])
            row.append(f"{sp}/{len(sub)}")
        all_t = [c for c in cells if c["task"] == t]
        sp_t = sum(1 for c in all_t if c["strict_pass"])
        row.append(f"{sp_t}/{len(all_t)}")
        lines.append("| " + " | ".join(row) + " |")
    lines.append("")

    lines.append("## 4. Failed-Turn Error Class Breakdown by Arm")
    lines.append("")
    lines.append("Counts of failed turns by automatic error classification across all models and tasks.")
    lines.append("")
    all_ec = sorted({ec for c in cells for ec in c["error_classes"]})
    lines.append("| Error Class | " + " | ".join(f"`{a}`" for a in arms) + " | Total |")
    lines.append("| --- | " + " | ".join("---:" for _ in arms) + " | ---: |")
    for ec in all_ec:
        counts = [sum(1 for c in cells if c["arm"] == a for x in c["error_classes"] if x == ec) for a in arms]
        lines.append(f"| `{ec}` | " + " | ".join(str(x) for x in counts) + f" | {sum(counts)} |")
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run Crucible 34 Ode surface syntax contrast.")
    ap.add_argument("--out-dir", required=True, help="Output directory for checkpoints, transcripts, JSON & MD")
    ap.add_argument("--openrouter-lib", default=None, help="Directory containing openrouter_call.py")
    ap.add_argument("--grader-cmd", default=None, help="Optional remote grader helper (else grades locally)")
    ap.add_argument("--remote-workdir", default=".", help="Working directory used by --grader-cmd")
    ap.add_argument("--models", default=",".join(DEFAULT_MODELS))
    ap.add_argument("--arms", default=",".join(DEFAULT_ARMS))
    ap.add_argument("--tasks", default=",".join(DEFAULT_TASKS))
    ap.add_argument("--seed", default=DEFAULT_SEED)
    ap.add_argument("--max-rounds", type=int, default=5)
    ap.add_argument("--effort", default="medium")
    ap.add_argument("--answer-tokens", type=int, default=8192)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--dry-run", action="store_true", help="Print schedule & guide sizes without calling any model")
    args = ap.parse_args(argv)

    models = [x.strip() for x in args.models.split(",") if x.strip()]
    arms = [x.strip() for x in args.arms.split(",") if x.strip()]
    tasks = [x.strip() for x in args.tasks.split(",") if x.strip()]
    grid = scheduled_cells(models, arms, tasks, args.seed)

    if args.dry_run:
        print(f"DRY RUN: {len(grid)} cells ({len(models)} models x {len(arms)} arms x {len(tasks)} tasks), seed={args.seed}")
        for a in arms:
            g = guide_for_arm(a)
            print(f"  guide[{a:7s}]: {len(g)} chars, {len(g.splitlines())} lines")
        print("  first 6 cells:", grid[:6])
        return 0

    or_dir = args.openrouter_lib or os.environ.get("SSF_OPENROUTER_DIR")
    if or_dir:
        sys.path.insert(0, str(pathlib.Path(or_dir).expanduser()))
    import openrouter_call as oc

    out_dir = pathlib.Path(args.out_dir).expanduser()
    out_dir.mkdir(parents=True, exist_ok=True)
    jsonl_path = out_dir / "results.jsonl"
    transcripts_dir = out_dir / "transcripts"

    done: dict[str, dict] = {}
    if jsonl_path.is_file():
        for ln in jsonl_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                c = json.loads(ln)
                done[c["cell_id"]] = c

    catalog = oc.ModelCatalog()
    for m in models:
        caps = catalog.get(m)
        plan = oc.plan_budget(caps, answer_tokens=args.answer_tokens, reasoning_effort=args.effort)
        print(f"[plan] {m:36s} effort={plan.effort} max_tokens={plan.max_tokens} temp_ok={caps.supports_temperature}", flush=True)

    lock = threading.Lock()
    todo = [
        (m, a, t)
        for (m, a, t) in grid
        if f"{m.replace('/', '__')}__{a}__{t}" not in done
    ]
    print(f"[start] {len(done)} already done, {len(todo)} remaining (workers={args.workers})", flush=True)

    def _work(item):
        m, a, t = item
        rec = run_cell(
            m, a, t,
            call_chat_fn=oc.call_chat,
            catalog=catalog,
            max_rounds=args.max_rounds,
            effort=args.effort,
            answer_tokens=args.answer_tokens,
            grader_cmd=args.grader_cmd,
            remote_workdir=args.remote_workdir,
            transcripts_dir=transcripts_dir,
        )
        with lock:
            done[rec["cell_id"]] = rec
            with jsonl_path.open("a", encoding="utf-8") as f:
                f.write(json.dumps(rec) + "\n")
            verdict = f"PASS(r{rec['passed_round']})" if rec["strict_pass"] else f"FAIL({rec['error_classes'][-1] if rec['error_classes'] else '?'})"
            print(
                f"[{len(done):2d}/{len(grid)}] {m:34s} {a:7s} {t:10s} -> {verdict:26s} "
                f"${rec['total_cost_usd']:.4f} {rec['wall_s']:.1f}s",
                flush=True,
            )
        return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        list(ex.map(_work, todo))

    ordered_cells = [done[f"{m.replace('/', '__')}__{a}__{t}"] for (m, a, t) in grid]
    summary = {
        "name": "crucible34-ode2-syntax",
        "seed": args.seed,
        "models": models,
        "arms": arms,
        "tasks": tasks,
        "max_rounds": args.max_rounds,
        "effort": args.effort,
        "answer_tokens": args.answer_tokens,
        "strict_passes": sum(1 for c in ordered_cells if c["strict_pass"]),
        "total_cells": len(ordered_cells),
        "total_cost_usd": round(sum(c["total_cost_usd"] for c in ordered_cells), 6),
        "cells": ordered_cells,
    }
    (out_dir / "results-crucible34-ode2-syntax.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    md = render_summary_md(ordered_cells, models, arms, tasks)
    (out_dir / "results-crucible34-ode2-syntax.md").write_text(md, encoding="utf-8")
    print("\n" + md, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
