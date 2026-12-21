#!/usr/bin/env python3
"""Crucible 35: Post-Fix Hard + Stage 9B Ode Syntax Contrast (`current` vs `mode`).

Evaluates 5 models across 2 semantically identical surface syntaxes (`current` vs
Round 2 `mode`: implicit `in` + `vartime` / `vartime fn`) and 6 tasks (60 paired
cells total), with ALL FOUR C34B toolchain bottleneck fixes live:
  1. Demangled function names + rich `PackProofError.format_diagnostic()`
  2. Multi-error collection across all reachable functions
  3. Round 2 `mode` (`vartime` + `vartime fn` + implicit `in` + directional `vartime`)
  4. Disjunctive/conditional invariants (`||`, `!=`, `if/else`) & scalar `postfact`s

Scheduling: longest-processing-time-first (LPT) by task tier, with `--workers 12`
and deterministic SHA-256 paired arm ordering inside each `(model, task)` block.
All LLM API calls route through SSF's `openrouter/openrouter_call.py`.
"""
from __future__ import annotations

import argparse
import base64
import concurrent.futures
import hashlib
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
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import c35_grade
import ode2_parse
import syntax_variants as sv

DEFAULT_MODELS = [
    "openai/gpt-6.2-astra",
    "anthropic/claude-fable-5.2",
    "google/gemini-helium",
    "meta/muse-glimmer-1.5",
    "anthropic/claude-haiku-5.5",
]
DEFAULT_ARMS = ["current", "mode"]
# Longest-processing-time-first (LPT) task ordering from C34B wall-clock profiling.
DEFAULT_TASKS = [
    "zstd_huffman_literals",
    "x25519",
    "zstd_frame_decode",
    "sym_join",
    "sval_intern",
    "ustar_file",
]
DEFAULT_SEED = "crucible35-ode2-syntax-fixed-20261221"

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
  calling { preserves_all }
{
  buf[idx] := v
}

fn clamp_u64(x: trace u64, lim: trace u64) -> trace u64
  ensures result <= lim, result <= x
  stack(0)
{
  if x < lim {
    return x
  }
  return lim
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

extern "C" fn demo(dst: &out [u8; 4], src: &[trace u8]) -> trace u64<0..3>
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

_EXTRA_IMPORT_HEADERS = {
    "zstd_frame_decode": (
        'use xxh = "qafdwjxuumkspulazpi74lefy4la2whmf6toi2srp4g6f2ogfl2a"  // zstd_xxh64_spec.ode'
    ),
}


def guide_for_arm(arm: str) -> str:
    ex_ast = sv.parse_variant(_MINI_EXAMPLE_CURRENT, "current")
    ex_code = sv.render_ast(ex_ast, arm)
    if arm == "current":
        table = (
            "- Imports: `use s = \"file.ode\"` or `use s = \"<52-char-digest>\"`\n"
            "- Declarations: `fn name(...) -> Ret`, `extern \"C\" fn ...`, `spec fn name(...) -> Ret`, `struct Name { f: T, }`\n"
            "- Blocks: `{ ... }` for functions, `if`/`else`, `for`, `while`, `unroll`, `match`\n"
            "- Parameter modes (signature & call sites): read-only `x: &[T]` / `x: &[T; N]` (`&x` or `x`), "
            "write-only `x: &out [T; N]` / `&out S` (`&out x`), read-write `x: &mut [T; N]` / `&mut S` (`&mut x`)\n"
            "- Arrays & slices: fixed `[T; N]`, dynamic slice `[T]` (`src.len` is always `trace`)\n"
            "- Integer interval refinements: `u64<lo..hi>` (half-open) or `u64<lo..=hi>` (closed)\n"
            "- Side-channel permission: values are kept out of branches/indices by default; mark scalar/element types `trace T` (e.g. `trace u64`, `[trace u8; N]`)\n"
            "- Flat constant dispatch (plain local/param scrutinee): `match x { 0 => { ... }, 1 | 2 => { ... }, _ => { ... } }`\n"
            "- Stack placement & alignment: `frame(x86_64) var p: Pair`, `frame(x86_64) let v = ...`, `var work: [trace u8; 32] align(16)`"
        )
        trace_line = (
            "- Side-channel boundary: values are kept out of branches and indices by default. "
            "Only `trace`-marked params/returns/elements (and slice `.len`) may enter `if`/`for`/`while`/`match` conditions or indices."
        )
        local_line = (
            "  - A local stack array/arena (`var work: ...`) cannot be named in a loop invariant; "
            "initialize via an `&out` helper and loop inside an `&mut` helper."
        )
    else:
        table = (
            "- Imports: `use s = \"file.ode\"` or `use s = \"<52-char-digest>\"`\n"
            "- Declarations: `[extern \"C\"] [vartime] fn name(...) -> Ret`, `spec fn name(...) -> Ret`, `record Name { f: T, }`\n"
            "- Blocks: `{ ... }` for functions, `if`/`else`, `for`, `while`, `unroll`, `case`\n"
            "- Parameter modes (NO `&` sigils! `out`, `mut`, `in` are reserved keywords — never name a parameter `out`, `mut`, or `in`):\n"
            "  - Read-only (scalar or aggregate): **unmarked** everywhere (`x: []T`, `x: [N]T`, call as `f(x)` — NEVER write `in x`)\n"
            "  - Write-only: `out dst: [N]T` / `out dst: R` (call as `f(out dst)`)\n"
            "  - Read-write: `mut st: [N]T` / `mut st: R [~> U]` (call as `f(mut st)`)\n"
            "- Arrays & slices (shape before element type): fixed `[N]T`, dynamic slice `[]T` (`src.len` is always `vartime`)\n"
            "- Integer interval refinements: `u64 in lo..hi` (half-open) or `u64 in lo..=hi` (closed; parenthesize dotted bounds `u64 in 0..(s.MAX)`)\n"
            "- Side-channel permission (`vartime` / `vartime fn`; never `trace`):\n"
            "  - Pure parser/verifier functions whose params, return, and typed locals are all allowed in the trace can be written `vartime fn f(...)` or `extern \"C\" vartime fn f(...)` (no need to repeat `vartime` on each type inside a `vartime fn`).\n"
            "  - Mixed functions (touching any value kept out of the trace) stay plain `fn` and mark only allowed scalar/element types `vartime u64`, `[N]vartime u8`, `[]vartime u8` (element-only; never `vartime [N]T`).\n"
            "- Flat constant dispatch (plain local/param scrutinee, no arm commas, no `=>` on `else`): `case x { 0 => { ... } 1, 2 => { ... } else { ... } }`\n"
            "- Stack placement & alignment: `frame(x86_64) var p: Pair`, `frame(x86_64) let v = ...`, `var work: [32]vartime u8 align(16)`"
        )
        trace_line = (
            "- Side-channel boundary: values are kept out of branches and indices by default. "
            "Only `vartime`-marked params/returns/elements (or `vartime fn` values, and slice `.len`) may enter `if`/`for`/`while`/`case` conditions or indices."
        )
        local_line = (
            "  - A local stack array/arena (`var work: ...`) cannot be named in a loop invariant; "
            "initialize via an `out` helper and loop inside a `mut` helper."
        )
    return f"""# Ode Language Reference (`{arm}` syntax)

## Surface Syntax Rules
{table}

## Core Bare-Metal Semantics & Proof Rules
- Punctuation: `=` binds immutable values (`const`, `let`), `:=` initializes/mutates `var` and buffer/record elements, `==`/`!=` test equality everywhere.
- Arithmetic: `+`, `-`, `*` are exact (prove no overflow); `+%`, `-%`, `*%` wrap mod `2^w`. Explicit conversions: `u8(x)`, `u64(x)` (never `as u8`). Bitwise: `&`, `|`, `^`, `~`, `<<`, `>>` (shift count must be a compile-time constant in `0..63`).
{trace_line}
- No nested function calls inside compound expressions or stores; bind each call result first with `let t = helper(...)`.
- Register & stack budgets on `x86_64`: only 6 call-preserved GPRs (`rbx, rbp, r12..r15`) survive ordinary calls. Mark tiny leaf helpers `calling {{ preserves_all }}`, narrow `let` lifetimes, or explicitly park cold locals on the stack with `frame(x86_64) let`/`var`. Any `for`/`while` loop body often needs `stack(16)` or more plus callees' `stack(...)` (never underestimate `stack(0)` for loops).
- Contracts, conditional invariants & helper bounds:
  - Every callable function needs `ensures ...` and `stack(N)`. `requires` allows linear inequalities on scalars/lengths (no `%`, `/`, or spec calls). Every `for`/`while` needs `invariant ...` and `decreases ...`.
  - Both loop/join `invariant`s and scalar `ensures` support `&&`, `||`, `!=`, and `if cond {{ P }} else {{ Q }}`, and scalar helper `ensures` may state relational/conditional bounds directly (e.g. `ensures result <= lim` or `ensures if flag == 0 {{ result == 0 }} else {{ result > 0 }}`), propagated across calls.
  - A loop may state at most one output buffer invariant (`dst[0..i] == [e for k in 0..i]` or `buf == f(old(buf), i)`).
  - A read-only loop inside a function taking a mutable buffer parameter must include `invariant buf == old(buf)` so the verifier retains the buffer pointer and contents across the loop head.
{local_line}
- Sparse mutable postconditions: `buf == old(buf) with [idx: val]` (`old(...)` is allowed only on `mut` parameters).
- No `let mut`, no `usize`, no `as`, no `.len()` (use `src.len`), no `assert`, no `const` inside functions.

## Complete Worked Example (`{arm}` syntax)
```ode
{ex_code.rstrip()}
```
"""


def _render_contract_header(info: dict, arm: str) -> str:
    lines = info["contract_header"].splitlines()
    use_lines = []
    hdr_lines = []
    for ln in lines:
        s = ln.strip()
        if s.startswith("use "):
            use_lines.append(ln)
        else:
            hdr_lines.append(ln)
    if info["id"] in _EXTRA_IMPORT_HEADERS:
        use_lines.append(_EXTRA_IMPORT_HEADERS[info["id"]])
    hdr_txt = "\n".join(hdr_lines).strip()
    dummy = "\n".join(u.split("//")[0].strip() for u in use_lines) + "\n\n" + hdr_txt + "\n{\n  return 0\n}\n"
    ast = sv.parse_variant(dummy, "current")
    rend = sv.render_ast(ast, arm)
    out = []
    for ln in rend.splitlines():
        if ln.startswith("use "):
            continue
        if ln.strip() == "{":
            break
        out.append(ln)
    return "\n".join(use_lines) + "\n\n" + "\n".join(out).strip()


def _render_lib_signatures(lib_path: pathlib.Path, arm: str) -> str:
    """Render exported callable signatures of a library module (no bodies)."""
    ast = sv.parse_variant(lib_path.read_text(encoding="utf-8"), "current", src=str(lib_path))
    stubs = []
    for item in ast.items:
        if isinstance(item, ode2_parse.FnDecl):
            stub = ode2_parse.FnDecl(
                name=item.name, idx_params=item.idx_params, params=item.params,
                ret=item.ret, contracts=item.contracts, calling=item.calling,
                body=ode2_parse.Block(stmts=[]), extern_abi=item.extern_abi,
                is_override=item.is_override, line=item.line,
            )
            stubs.append(stub)
    fake = ode2_parse.FileAst(uses=[], items=stubs)
    txt = sv.render_ast(fake, arm)
    lines = [ln for ln in txt.splitlines() if ln.strip() not in ("{", "}")]
    return "\n".join(lines).strip()


def build_task_prompt(task_id: str, arm: str) -> str:
    info = c35_grade.load_task_info(task_id)
    sp_txt = (ROOT / info["spec_file"]).read_text(encoding="utf-8")
    sp_arm = sv.render_ast(sv.parse_variant(sp_txt, "current", src=info["spec_file"]), arm)
    hdr_arm = _render_contract_header(info, arm)

    sections = [
        f"# Task: `{task_id}`",
        "",
        info["task_summary"],
        "",
        f"## Specification File (`{info['spec_basename']}`, shown in `{arm}` syntax)",
        f"```ode\n{sp_arm.rstrip()}\n```",
    ]
    for em in info["prompt_extra_specs"]:
        ep = ROOT / em
        ep_arm = sv.render_ast(sv.parse_variant(ep.read_text(encoding="utf-8"), "current", src=em), arm)
        sections.extend([
            "",
            f"## Extra Specification File (`{ep.name}`, shown in `{arm}` syntax)",
            f"```ode\n{ep_arm.rstrip()}\n```",
        ])
    if task_id == "zstd_huffman_literals":
        lib_sigs = _render_lib_signatures(ROOT / "paper/EXPERIMENTS/tasks/zstd_huff_lib.ode", arm)
        sections.extend([
            "",
            f"## Pre-Verified Library Signatures (`zstd_huff_lib.ode`, imported as `lib`, `{arm}` syntax)",
            f"```ode\n{lib_sigs}\n```",
        ])
    sections.extend([
        "",
        "## Required Imports, Entry Signature & Contract (match verbatim)",
        f"```ode\n{hdr_arm}\n```",
        "",
        f"Reply with a SINGLE complete fenced ```ode code block implementing the full file strictly in `{arm}` syntax. No prose outside the code block.",
    ])
    return "\n".join(sections)


def extract_code_block(text: str) -> str:
    m = re.findall(r"```(?:ode|accord|text)?[^\n]*\n(.*?)```", text, re.S)
    if m:
        return max(m, key=len).strip() + "\n"
    # Handle an unclosed opening fence (e.g. truncated completion) cleanly without leaking backticks.
    m_open = re.search(r"```(?:ode|accord|text)?[^\n]*\n(.*)", text, re.S)
    if m_open:
        return m_open.group(1).replace("```", "").strip() + "\n"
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
        return c35_grade.grade_candidate(task_id, arm, source, run_native=True)
    # Pipe JSON over stdin (never on the SSH command line) to avoid OpenSSH ControlMaster `sendmsg: Message too long`.
    remote = f"cd {remote_workdir} && python3 paper/EXPERIMENTS/c35_grade.py"
    cmd = [grader_cmd, remote] if os.path.isfile(grader_cmd) and os.access(grader_cmd, os.X_OK) else ["python3", grader_cmd, remote]
    proc = subprocess.run(cmd, input=payload, capture_output=True, text=True)
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip().startswith("{")]
    if proc.returncode != 0 or not lines:
        return {
            "strict_pass": False,
            "stage": "infra",
            "error_class": "infra_error",
            "error_msg": f"grader rc={proc.returncode}: {(proc.stderr or proc.stdout)[-800:]}",
            "contract_b32": None,
            "expected_cid": c35_grade.load_task_info(task_id)["expected_contract_id"],
            "native_ok": False,
            "verify_s": 0.0,
        }
    return json.loads(lines[-1])


def scheduled_cells_lpt(models: list[str], arms: list[str], tasks: list[str], seed: str) -> list[tuple[str, str, str]]:
    """Schedule longest-processing-time-first (LPT) by task tier (`tasks` order preserved).

    Within each task tier, models are deterministically shuffled via SHA-256 and each
    `(model, task)` pair runs both `current` and `mode` in SHA-256 randomized order.
    """
    def rank(*fields: str) -> bytes:
        return hashlib.sha256("\n".join((seed, *fields)).encode("utf-8")).digest()

    out: list[tuple[str, str, str]] = []
    for t in tasks:
        ms = sorted(models, key=lambda m: rank("model_in_tier", t, m))
        for m in ms:
            rev = bool(rank("order", m, t)[0] & 1)
            pair = arms[::-1] if (rev and len(arms) == 2) else list(arms)
            for a in pair:
                out.append((m, a, t))
    return out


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
        "Follow the exact surface syntax shown in the language reference and task header. "
        "Reply with ONLY one complete fenced ```ode code block."
    )
    guide = guide_for_arm(arm)
    task_prompt = build_task_prompt(task_id, arm)
    messages = [
        {"role": "system", "content": sys_prompt},
        {"role": "user", "content": guide + "\n\n---\n\n" + task_prompt},
    ]

    rounds_log: list[dict] = []
    total_cost = 0.0
    strict_pass = False
    passed_round = None
    first_error_class = None
    winning_code = None

    for rno in range(1, max_rounds + 1):
        try:
            reply = call_chat_fn(
                model,
                messages,
                answer_tokens=answer_tokens,
                reasoning_effort=effort,
                temperature=0.0,
                catalog=catalog,
            )
            total_cost += reply.total_cost
            raw_reply = reply.content
            api_s = reply.wall_s
            n_attempts = len(reply.attempts)
            finish_reason = reply.finish_reason
        except Exception as e:
            rounds_log.append({
                "round": rno,
                "strict_pass": False,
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
            "error_msg": grade["error_msg"][:1600],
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
            winning_code = code
            break

        messages.append({"role": "assistant", "content": f"```ode\n{code.rstrip()}\n```"})
        fb = (
            f"Round {rno} failed at stage `{grade['stage']}`:\n\n"
            f"```\n{grade['error_msg'][:3800]}\n```\n\n"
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
        json.dumps({"cell": cell_rec, "winning_code": winning_code, "messages": messages}, indent=2) + "\n",
        encoding="utf-8",
    )
    return cell_rec


def render_summary_md(cells: list[dict], models: list[str], arms: list[str], tasks: list[str]) -> str:
    lines = ["# Results: Crucible 35 — Post-Fix Hard + Stage 9B Ode Syntax Contrast (`current` vs `mode`)", ""]
    tot_pass = sum(1 for c in cells if c["strict_pass"])
    tot_cost = sum(c["total_cost_usd"] for c in cells)
    lines.append(
        f"**Overall:** `{tot_pass}/{len(cells)}` strict passes (cold dual-verifier Lean `odeverify` + "
        f"Rust `ode-verify2` + exact pinned Accord CID + native Linux x86-64 C/ctypes oracle), "
        f"total API cost `${tot_cost:.2f}`."
    )
    lines.append("")

    lines.append("## 1. Pass Rate & Effort by Syntax Arm")
    lines.append("")
    lines.append("Each row aggregates all 5 models and 6 tasks assigned to that surface syntax arm.")
    lines.append("")
    lines.append("| Arm | Strict Pass | 1st-Try Pass | Mean Rounds (Passed) | Failed Turns | False-Familiarity | Proof | Reg/Stack | Parse | Cost |")
    lines.append("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for arm in arms:
        sub = [c for c in cells if c["arm"] == arm]
        sp = sum(1 for c in sub if c["strict_pass"])
        r1 = sum(1 for c in sub if c["passed_round"] == 1)
        mr = (sum(c["passed_round"] for c in sub if c["strict_pass"]) / sp) if sp else 0.0
        errs = [ec for c in sub for ec in c["error_classes"]]
        ff = sum(1 for e in errs if e in ("false_familiarity_rust", "false_familiarity_assign"))
        prf = sum(1 for e in errs if e == "proof_error")
        rs = sum(1 for e in errs if e in ("reg_pressure", "stack_budget"))
        prs = sum(1 for e in errs if e in ("parse_other", "false_familiarity_rust", "false_familiarity_assign"))
        cost = sum(c["total_cost_usd"] for c in sub)
        lines.append(f"| `{arm}` | {sp}/{len(sub)} ({100*sp/max(1,len(sub)):.1f}%) | {r1}/{len(sub)} ({100*r1/max(1,len(sub)):.1f}%) | {mr:.2f} | {len(errs)} | {ff} | {prf} | {rs} | {prs} | ${cost:.2f} |")
    lines.append("")

    lines.append("## 2. Model × Syntax Arm Matrix")
    lines.append("")
    lines.append("Each cell reports `strict_pass / tasks` (and first-try passes in parentheses).")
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
    lines.append("Each cell reports `strict_pass / models` (first-try passes in parentheses).")
    lines.append("")
    lines.append("| Task | " + " | ".join(f"`{a}`" for a in arms) + " | Total |")
    lines.append("| --- | " + " | ".join("---:" for _ in arms) + " | ---: |")
    for t in tasks:
        row = [f"`{t}`"]
        for a in arms:
            sub = [c for c in cells if c["task"] == t and c["arm"] == a]
            sp = sum(1 for c in sub if c["strict_pass"])
            r1 = sum(1 for c in sub if c["passed_round"] == 1)
            row.append(f"{sp}/{len(sub)} ({r1})")
        all_t = [c for c in cells if c["task"] == t]
        sp_t = sum(1 for c in all_t if c["strict_pass"])
        row.append(f"{sp_t}/{len(all_t)}")
        lines.append("| " + " | ".join(row) + " |")
    lines.append("")

    lines.append("## 4. Paired `(model, task)` Outcome Table")
    lines.append("")
    lines.append("Each pair compares `current` vs `mode` on the exact same model and task.")
    lines.append("")
    by_key = {(c["model"], c["arm"], c["task"]): c for c in cells}
    both_ok = cur_only = mode_only = both_fail = 0
    for m in models:
        for t in tasks:
            c0 = by_key.get((m, "current", t))
            c1 = by_key.get((m, "mode", t))
            if not (c0 and c1):
                continue
            p0, p1 = c0["strict_pass"], c1["strict_pass"]
            if p0 and p1:
                both_ok += 1
            elif p0 and not p1:
                cur_only += 1
            elif p1 and not p0:
                mode_only += 1
            else:
                both_fail += 1
    lines.append("| Both Pass | `current` Only | `mode` Only | Both Fail |")
    lines.append("| ---: | ---: | ---: | ---: |")
    lines.append(f"| {both_ok} | {cur_only} | {mode_only} | {both_fail} |")
    lines.append("")

    lines.append("## 5. Failed-Turn Error Class Breakdown by Arm")
    lines.append("")
    lines.append("Counts of failed turns by error class across all models and tasks.")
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
    ap = argparse.ArgumentParser(description="Run Crucible 35 post-fix hard + Stage 9B Ode syntax contrast.")
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--openrouter-lib", default=None)
    ap.add_argument("--grader-cmd", default=None)
    ap.add_argument("--remote-workdir", default=".")
    ap.add_argument("--models", default=",".join(DEFAULT_MODELS))
    ap.add_argument("--arms", default=",".join(DEFAULT_ARMS))
    ap.add_argument("--tasks", default=",".join(DEFAULT_TASKS))
    ap.add_argument("--seed", default=DEFAULT_SEED)
    ap.add_argument("--max-rounds", type=int, default=8)
    ap.add_argument("--effort", default="medium")
    ap.add_argument("--answer-tokens", type=int, default=12288)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args(argv)

    models = [x.strip() for x in args.models.split(",") if x.strip()]
    arms = [x.strip() for x in args.arms.split(",") if x.strip()]
    tasks = [x.strip() for x in args.tasks.split(",") if x.strip()]
    grid = scheduled_cells_lpt(models, arms, tasks, args.seed)

    if args.dry_run:
        print(f"DRY RUN: {len(grid)} cells ({len(models)} models x {len(arms)} arms x {len(tasks)} tasks), LPT order, workers={args.workers}, seed={args.seed}")
        for a in arms:
            g = guide_for_arm(a)
            print(f"  guide[{a:7s}]: {len(g)} chars")
        for t in tasks:
            p0 = build_task_prompt(t, "current")
            p1 = build_task_prompt(t, "mode")
            print(f"  task[{t:22s}]: current={len(p0)} chars, mode={len(p1)} chars")
        print("  first 6 LPT cells:", [(m.split("/")[-1], a, t) for m, a, t in grid[:6]])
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
        print(f"[plan] {m:32s} effort={plan.effort} max_tokens={plan.max_tokens} temp_ok={caps.supports_temperature}", flush=True)

    lock = threading.Lock()
    todo = [(m, a, t) for (m, a, t) in grid if f"{m.replace('/', '__')}__{a}__{t}" not in done]
    print(f"[start] {len(done)} already done, {len(todo)} remaining (LPT, workers={args.workers})", flush=True)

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
                f"[{len(done):2d}/{len(grid)}] {m:28s} {a:7s} {t:21s} -> {verdict:24s} "
                f"${rec['total_cost_usd']:.4f} {rec['wall_s']:.1f}s",
                flush=True,
            )
        return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        list(ex.map(_work, todo))

    ordered_cells = [done[f"{m.replace('/', '__')}__{a}__{t}"] for (m, a, t) in grid]
    summary = {
        "name": "crucible35-ode2-syntax-fixed",
        "seed": args.seed,
        "models": models,
        "arms": arms,
        "tasks": tasks,
        "max_rounds": args.max_rounds,
        "effort": args.effort,
        "answer_tokens": args.answer_tokens,
        "workers": args.workers,
        "strict_passes": sum(1 for c in ordered_cells if c["strict_pass"]),
        "total_cells": len(ordered_cells),
        "total_cost_usd": round(sum(c["total_cost_usd"] for c in ordered_cells), 6),
        "cells": ordered_cells,
    }
    (out_dir / "results-crucible35-ode2-syntax-fixed.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    md = render_summary_md(ordered_cells, models, arms, tasks)
    (out_dir / "results-crucible35-ode2-syntax-fixed.md").write_text(md, encoding="utf-8")
    print("\n" + md, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
