#!/usr/bin/env python3
"""Deterministic automation CLI for The Ode Crucible (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`).

Subcommands:
  audit   BASE..HEAD --out DIR      Steps 1-2: 4 parallel zero-history bug & Wirth simplicity audits
  prereg  SUITE_JSON [--out MD]     Step 3: generate pre-registration markdown with exact BLAKE3 digests
  triage  RUN_DIR [--results JSON]  Steps 4-8: deterministic Meta / Verifier / Compiler+Docs triage
  report  RUN_ID --results JSON     Steps 9-10: scaffold 3-layer + 9-step report with counted metrics
  hygiene FILE [FILE ...]           Cross-cutting: public hygiene regex + commit-msg <=74-char check
"""
import argparse
import collections
import concurrent.futures
import glob
import json
import os
import pathlib
import re
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
import run_suite

HYGIENE_RE = re.compile(
    r"trust|checker|\bun[a-z]{3,}(ed|en|t)\b|/Users/|/home/|/root/|/srv/|"
    r"hatmac|cherry|epyc|workhorse|mac4|mac2|sorry|DEBUG|maxHeartbeats|secret|public ",
    re.IGNORECASE,
)

SMELL_PATTERNS = [
    ("inline_stack_unspill", re.compile(r"arg_\w+.*\(from inline fn\).*no free register")),
    ("false_stack_budget_hint", re.compile(r"cannot show:\s*-\d+\s*>=\s*0[\s\S]{0,400}stack budget exhausted")),
    ("legacy_unroll_hint", re.compile(r"for\s+\w+\s+in\s+\d+\.\.\d+\s+unroll\b")),
    ("call_arity_mismatch", re.compile(r"expects \d+ argument\(s\).*got \d+")),
    ("midstream_sse_error", re.compile(r"OpenRouter stream error:")),
    ("spec_depth_limit", re.compile(r"definitions opened one inside another, too many deep")),
    ("call_buf_not_words", re.compile(r"not whole words of a run this function may write")),
]


def cmd_hygiene(paths: list[str], commit_msg: str | None = None) -> int:
    hits = []
    for p in paths:
        with open(p, "r", encoding="utf-8", errors="replace") as f:
            for lno, ln in enumerate(f, 1):
                m = HYGIENE_RE.search(ln)
                if m:
                    hits.append(f"{p}:{lno}: matched `{m.group(0)}`: {ln.strip()[:100]}")
    if commit_msg:
        with open(commit_msg, "r", encoding="utf-8") as f:
            for lno, ln in enumerate(f, 1):
                s = ln.rstrip("\n")
                if len(s) > 74:
                    hits.append(f"{commit_msg}:{lno}: line length {len(s)} > 74: {s}")
                m = HYGIENE_RE.search(s)
                if m:
                    hits.append(f"{commit_msg}:{lno}: matched `{m.group(0)}`: {s}")
    if hits:
        for h in hits:
            print(h)
        return 1
    print("HYGIENE_OK")
    return 0


def build_prereg_markdown(suite_path: pathlib.Path, dry_run_summary: str = "") -> str:
    with suite_path.open("r", encoding="utf-8") as f:
        suite = json.load(f)
    run_id = suite["name"]
    rel_suite = suite_path.resolve().relative_to(ROOT)
    pinned = [
        "docs/QUICKSTART.md",
        "paper/EXPERIMENTS/run_suite.py",
        str(rel_suite),
        "std/chacha20.ode",
        "std/poly1305.ode",
    ]
    for tid in suite.get("tasks", []):
        tp = ROOT / "paper" / "EXPERIMENTS" / "tasks" / f"{tid}.json"
        if tp.exists():
            with tp.open("r", encoding="utf-8") as f:
                t = json.load(f)
            for k in ("spec_file", "native_c"):
                if t.get(k):
                    pinned.append(t[k])
    exp_dir = suite.get("experience_dir", "")
    if exp_dir:
        for p in sorted((ROOT / exp_dir).glob("*.json")):
            pinned.append(str(p.relative_to(ROOT)))
    for b in ("proof-core/.lake/build/bin/odeverify", "proof-core/verify2-rs/target/release/ode-verify2"):
        if (ROOT / b).exists():
            pinned.append(b)
    lines = [
        f"# Pre-Registration: `{run_id}`",
        "",
        f"- **Run ID:** `{run_id}`",
        f"- **Suite JSON:** `{rel_suite}`",
        f"- **Baseline:** `{suite.get('baseline', '(none)')}`",
        f"- **Tasks:** `{', '.join(suite.get('tasks', []))}`",
        f"- **Models:** `{', '.join(suite.get('models', []))}`",
        f"- **Targets:** `{', '.join(suite.get('targets', []))}`",
        f"- **Experience:** dir=`{exp_dir or '(none)'}`, mode=`{suite.get('experience_mode', 'prompt')}`",
        f"- **Parameters:** `max_rounds={suite.get('max_rounds', 5)}`, `max_tokens={suite.get('max_tokens', 32768)}`, "
        f"`effort={suite.get('effort', 'medium')}`, `effort_by_model={json.dumps(suite.get('effort_by_model', {}))}`, "
        f"`hedge_after={suite.get('hedge_after', 0)}`, `workers={suite.get('workers', 8)}`, `max_usd={suite.get('max_usd', 10.0)}`",
    ]
    if dry_run_summary:
        lines += ["", "## Dry-Run Reference Control", dry_run_summary.strip()]
    lines += ["", "## Pinned Artifact Digests (BLAKE3-256 hex)"]
    seen = set()
    for rel in pinned:
        if rel in seen:
            continue
        seen.add(rel)
        fp = ROOT / rel
        if fp.exists():
            lines.append(f"- `{rel}`: `{run_suite.blake3_hex(fp)[:16]}...`")
    return "\n".join(lines) + "\n"


def triage_run(run_dir: pathlib.Path, results_json: pathlib.Path | None = None) -> dict:
    """Deterministically analyze fetched experiment artifacts for Steps 4-8."""
    use_counts = collections.Counter()
    smell_hits = collections.defaultdict(list)
    fail_kinds = collections.Counter()
    parity_mismatches = []
    cells_meta = []

    for jp in sorted(run_dir.glob("*.json")):
        if jp.name.startswith("results-"):
            continue
        with jp.open("r", encoding="utf-8") as f:
            j = json.load(f)
        if not isinstance(j, dict) or "rounds" not in j:
            continue
        cid = j.get("cell_id") or jp.stem
        rounds = j.get("rounds") or []
        loads = j.get("experience_loads") or []
        cells_meta.append({
            "cell": cid,
            "strict_pass": bool(j.get("strict_pass")),
            "cost_usd": round(float(j.get("total_cost_usd") or j.get("cost_usd") or 0.0), 4),
            "rounds": len(rounds),
            "loads": len(loads),
            "api_s": round(float(j.get("total_api_s") or sum(float(r.get("api_s") or 0.0) for r in rounds)), 1),
            "tool_s": round(float(j.get("total_tool_s") or sum(float(r.get("tool_s") or 0.0) for r in rounds)), 1),
        })
        if j.get("strict_pass") and j.get("verify2_pass") is False:
            parity_mismatches.append((cid, "cell", True, False))
        for r in rounds:
            fk = r.get("category") or r.get("failure_kind") or ("pass" if r.get("strict_pass") else "unknown")
            fail_kinds[fk] += 1
            if r.get("odeverify_ok") != r.get("verify2_ok") and r.get("odeverify_ok") is not None and r.get("verify2_ok") is not None:
                parity_mismatches.append((cid, r.get("round"), r.get("odeverify_ok"), r.get("verify2_ok")))

    for op in sorted(run_dir.glob("*.ode")):
        if op.name.endswith(".last.ode"):
            continue
        with op.open("r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for h in re.findall(r'^use\s+\S+\s*=\s*"([a-z2-7]{52})"', txt, re.M):
            use_counts[h] += 1

    for dp in sorted(run_dir.glob("*.diag.txt")):
        with dp.open("r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for sname, pat in SMELL_PATTERNS:
            if pat.search(txt):
                smell_hits[sname].append(dp.name)

    summary = {
        "run_dir": str(run_dir),
        "cells": cells_meta,
        "fail_kinds": dict(fail_kinds.most_common()),
        "use_hashes": dict(use_counts.most_common()),
        "smell_hits": {k: sorted(v) for k, v in sorted(smell_hits.items())},
        "parity_mismatches": parity_mismatches,
    }
    if results_json and results_json.exists():
        with results_json.open("r", encoding="utf-8") as f:
            rj = json.load(f)
        summary["results_total_cost_usd"] = rj.get("total_cost_usd")
        summary["results_strict_passes"] = rj.get("strict_passes")
        summary["results_verify2_passes"] = rj.get("verify2_passes")
        summary["results_native_passes"] = rj.get("native_passes")
    return summary


def format_triage_markdown(summary: dict) -> str:
    lines = [f"# Crucible Triage: `{pathlib.Path(summary['run_dir']).name}`", ""]
    lines.append("## 1. Meta (Cells, Timing, Failure Kinds)")
    for c in summary["cells"]:
        lines.append(
            f"- `{c['cell']}`: pass=`{c['strict_pass']}`, cost=`${c['cost_usd']:.3f}`, "
            f"rounds={c['rounds']}, loads={c['loads']}, api={c['api_s']}s, tool={c['tool_s']}s"
        )
    if summary.get("results_total_cost_usd") is not None:
        lines.append(
            f"- **Suite totals:** strict=`{summary.get('results_strict_passes')}`, "
            f"verify2=`{summary.get('results_verify2_passes')}`, native=`{summary.get('results_native_passes')}`, "
            f"cost=`${summary['results_total_cost_usd']:.4f}`"
        )
    lines.append(f"- **Failure kinds:** `{json.dumps(summary['fail_kinds'])}`")
    lines.append(f"- **Hash-pinned `use` imports across rounds:** `{json.dumps(summary['use_hashes'])}`")
    lines += ["", "## 2. Verifier Parity (Step 6)"]
    if summary["parity_mismatches"]:
        for m in summary["parity_mismatches"]:
            lines.append(f"- MISMATCH: {m}")
    else:
        lines.append("- Zero `odeverify` vs `verify2` parity mismatches detected.")
    lines += ["", "## 3. Automated Toolchain & Doc Smell Hits (Steps 4, 7, 8)"]
    if summary["smell_hits"]:
        for sname, files in summary["smell_hits"].items():
            lines.append(f"- **`{sname}`** ({len(files)}): {', '.join(files[:6])}")
    else:
        lines.append("- Zero known smell patterns triggered.")
    return "\n".join(lines) + "\n"


def cmd_audit(rev_range: str, out_dir: pathlib.Path, paths: list[str] | None = None) -> int:
    """Steps 1-2: run 4 parallel zero-history OpenRouter bug + Wirth simplicity audits."""
    out_dir.mkdir(parents=True, exist_ok=True)
    cmd = ["git", "-C", str(ROOT), "diff", rev_range, "--"] + (paths or [
        "proof-core/Core.lean", "proof-core/SoundStep.lean", "proof-core/SoundCallW.lean",
        "proof-core/verify2-rs/src/", "lang/ode_unified.py", "lang/ode_hl.py",
        "lang/hl_inline.py", "lang/ode_lib.py", "lang/ode_tool.py",
        "paper/EXPERIMENTS/run_suite.py", "docs/QUICKSTART.md",
    ])
    diff_text = subprocess.check_output(cmd, text=True)
    if not diff_text.strip():
        print(f"No diff for `{rev_range}` across audited paths.")
        return 0
    bug_sys = (
        "You are an independent, zero-context adversarial security and compiler/formal-methods auditor. "
        "Review this git diff and report ONLY real bugs, soundness holes, Lean-vs-Rust parity mismatches, "
        "aliasing/capture hazards, or security flaws, rated CRITICAL/HIGH/MEDIUM/LOW with file:line and repro."
    )
    simp_sys = (
        "You are an independent, zero-context software designer applying Niklaus Wirth's principles "
        "(simplicity, orthogonality, TOOWTDI, no documented gotchas where the tool can be fixed instead) "
        "and plain technical English. Identify redundant mechanisms, doc-vs-tool drift, and high-leverage simplifications."
    )
    usr = f"## Git Diff (`{rev_range}`, {len(diff_text)} chars)\n\n```diff\n{diff_text[:120000]}\n```\n"
    api_key = run_suite.load_openrouter_key()
    jobs = [
        ("bugs_gpt62sol", "openai/gpt-6.2-sol", bug_sys),
        ("bugs_sonnet55", "anthropic/claude-sonnet-5.5", bug_sys),
        ("simplicity_sonnet55", "anthropic/claude-sonnet-5.5", simp_sys),
        ("simplicity_gpt62sol", "openai/gpt-6.2-sol", simp_sys),
    ]

    def _run(tag, model, sys_p):
        content, usage, dt = run_suite.call_openrouter(
            model=model,
            messages=[{"role": "system", "content": sys_p}, {"role": "user", "content": usr}],
            api_key=api_key, max_tokens=8192, effort="medium", run_title=f"crucible-audit-{tag}",
        )
        cost = float((usage or {}).get("cost") or 0.0)
        fp = out_dir / f"{tag}.md"
        fp.write_text(f"# {tag} ({model}, {dt:.1f}s, ${cost:.4f})\n\n{content}\n", encoding="utf-8")
        return tag, model, dt, cost, fp

    total = 0.0
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        for fut in concurrent.futures.as_completed([ex.submit(_run, *j) for j in jobs]):
            tag, model, dt, cost, fp = fut.result()
            total += cost
            print(f"{tag:22s} {model:30s} {dt:5.1f}s ${cost:.4f} -> {fp}", flush=True)
    print(f"TOTAL_AUDIT_USD={total:.4f}")
    return 0


def build_report_scaffold(run_id: str, results_json: pathlib.Path, triage_summary: dict | None = None) -> str:
    with results_json.open("r", encoding="utf-8") as f:
        rj = json.load(f)
    cells = rj.get("cells") or []
    passes = sum(1 for c in cells if c.get("strict_pass"))
    cost = float(rj.get("total_cost_usd") or 0.0)
    lines = [
        f"# Ode Crucible Report: `{run_id}`",
        "",
        "## 1. Meta (Harness, Spend, Concurrency, Self-Loaded Experience)",
        f"- **Cells:** {len(cells)} | **Strict passes:** {passes}/{len(cells)} | "
        f"**Verify2:** {rj.get('verify2_passes', 0)} | **Native:** {rj.get('native_passes', 0)} | "
        f"**Spend:** `${cost:.4f}`",
        "",
        "## 2. Ode Toolchain Behavior (Steps 1–8)",
        "- **Steps 1–2 (Fresh-Context Audits):** <fill commit hashes & audit cost>",
        "- **Steps 4–5 (Harness Bugs & Speedups):** <fill>",
        "- **Step 6 (Verifiers):** <fill>",
        "- **Step 7 (Compiler / Prover / Adviser):** <fill>",
        "- **Step 8 (Docs & Error Messages):** <fill>",
        "",
        "## 3. Ode Language Learnings & Step 9 Residual Failure RCA",
        "- <fill root causes of surviving failures>",
    ]
    if triage_summary and triage_summary.get("smell_hits"):
        lines += ["", "### Automated Smell Hits", *(f"- `{k}`: {len(v)} files" for k, v in triage_summary["smell_hits"].items())]
    return "\n".join(lines) + "\n"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="The Ode Crucible deterministic automation CLI")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_hyg = sub.add_parser("hygiene", help="Public hygiene regex & commit-msg <=74-char check")
    p_hyg.add_argument("files", nargs="*")
    p_hyg.add_argument("--commit-msg", default=None)

    p_pre = sub.add_parser("prereg", help="Generate pre-registration markdown from suite JSON")
    p_pre.add_argument("suite_json")
    p_pre.add_argument("--out", default=None)

    p_tri = sub.add_parser("triage", help="Deterministically triage fetched experiment artifacts")
    p_tri.add_argument("run_dir")
    p_tri.add_argument("--results", default=None)
    p_tri.add_argument("--json", action="store_true")

    p_aud = sub.add_parser("audit", help="Run 4 parallel zero-history bug + Wirth simplicity audits")
    p_aud.add_argument("rev_range")
    p_aud.add_argument("--out-dir", required=True)
    p_aud.add_argument("paths", nargs="*")

    p_rep = sub.add_parser("report", help="Scaffold 3-layer + 9-step report from results JSON")
    p_rep.add_argument("run_id")
    p_rep.add_argument("--results", required=True)
    p_rep.add_argument("--run-dir", default=None)

    args = ap.parse_args(argv)
    if args.cmd == "hygiene":
        return cmd_hygiene(args.files, commit_msg=args.commit_msg)
    if args.cmd == "prereg":
        md = build_prereg_markdown(pathlib.Path(args.suite_json))
        if args.out:
            pathlib.Path(args.out).write_text(md, encoding="utf-8")
        else:
            print(md, end="")
        return 0
    if args.cmd == "triage":
        res_p = pathlib.Path(args.results) if args.results else None
        s = triage_run(pathlib.Path(args.run_dir), results_json=res_p)
        print(json.dumps(s, indent=2) if args.json else format_triage_markdown(s), end="")
        return 0
    if args.cmd == "audit":
        return cmd_audit(args.rev_range, pathlib.Path(args.out_dir), paths=args.paths or None)
    if args.cmd == "report":
        tri = triage_run(pathlib.Path(args.run_dir)) if args.run_dir else None
        print(build_report_scaffold(args.run_id, pathlib.Path(args.results), tri), end="")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

