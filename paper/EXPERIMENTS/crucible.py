#!/usr/bin/env python3
"""Deterministic automation CLI for The Ode Crucible (`paper/EXPERIMENTS/CRUCIBLE-LOOP.md`).

Subcommands:
  audit      BASE..HEAD --out DIR      Steps 1-2: 4 parallel zero-history bug & Wirth simplicity audits
  prereg     SUITE_JSON [--out MD]     Step 3: generate pre-registration markdown with exact BLAKE3 digests
  triage     RUN_DIR [--results JSON]  Steps 4-9: deterministic full-coverage dossier & failure clustering
  postmortem RUN_DIR --out-dir DIR     Steps 4-9: 4 parallel zero-history tool-using read-only sub-agents + gate
  report     RUN_ID --results JSON     Step 10: scaffold 3-layer report (enforces postmortem gate when --postmortem-dir given)
  hygiene    FILE [FILE ...]           Cross-cutting: public hygiene regex + commit-msg <=74-char check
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
import crucible_postmortem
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
    ("raw_need_held", re.compile(r"(?m)^\s*need held\s*\n\s*c\s+\d+")),
    ("framerun_join_or_multibyte", re.compile(r"a read that is neither of the frame nor of a run given")),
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
    try:
        rel_suite = str(suite_path.resolve().relative_to(ROOT))
    except ValueError:
        rel_suite = suite_path.name
    pinned = [
        "docs/QUICKSTART.md",
        "paper/EXPERIMENTS/run_suite.py",
        rel_suite,
        "std/xxh64.ode",
        "std/vec.ode",
        "std/bytes.ode",
        "std/int.ode",
    ]
    for tid in suite.get("tasks", []):
        tp = ROOT / "paper" / "EXPERIMENTS" / "tasks" / f"{tid}.json"
        if tp.exists():
            with tp.open("r", encoding="utf-8") as f:
                t = json.load(f)
            for k in ("spec_file", "native_harness", "native_c"):
                if t.get(k):
                    pinned.append(t[k])
    exp_dir = suite.get("experience_dir", "")
    if exp_dir:
        for p in sorted((ROOT / exp_dir).glob("*.json")):
            pinned.append(str(p.relative_to(ROOT)))
    for b in ("proof-core/.lake/build/bin/odeverify", "proof-core/verify2-rs/target/release/ode-verify2"):
        if (ROOT / b).exists():
            pinned.append(b)
    base_name = suite.get("baseline") or ""
    base_line = f"- **Baseline:** `{base_name or '(none)'}`"
    if base_name:
        bp = pathlib.Path(base_name) if os.path.isabs(base_name) else (ROOT / base_name)
        if not bp.is_file():
            bp = ROOT / "paper" / "EXPERIMENTS" / base_name
        if bp.is_file():
            try:
                with bp.open("r", encoding="utf-8") as bf:
                    bj = json.load(bf)
                btot = len(bj.get("cells") or [])
                bsp = bj.get("strict_passes", 0)
                bv2 = bj.get("verify2_passes", 0)
                bnat = bj.get("native_passes", 0)
                brounds = bj.get("total_rounds")
                bcost = float(bj.get("total_cost_usd") or 0.0)
                bwall = float(bj.get("wall_s") or 0.0)
                extra = []
                if brounds is not None:
                    extra.append(f"rounds=`{brounds}`")
                extra.append(f"cost=`${bcost:.2f}`")
                if bwall > 0:
                    extra.append(f"wall=`{bwall:.1f}s`")
                base_line = (
                    f"- **Baseline:** `{base_name}` "
                    f"(exact JSON counts: strict=`{bsp}/{btot}`, verify2=`{bv2}/{btot}`, "
                    f"native=`{bnat}/{btot}`, {', '.join(extra)})"
                )
            except Exception:
                pass
    lines = [
        f"# Pre-Registration: `{run_id}`",
        "",
        f"- **Run ID:** `{run_id}`",
        f"- **Suite JSON:** `{rel_suite}`",
        base_line,
        f"- **Tasks:** `{', '.join(suite.get('tasks', []))}`",
        f"- **Models:** `{', '.join(suite.get('models', []))}`",
        f"- **Targets:** `{', '.join(suite.get('targets', []))}`",
        f"- **Experience:** dir=`{exp_dir or '(none)'}`, mode=`{suite.get('experience_mode', 'prompt')}`",
        f"- **Parameters:** `max_rounds={suite.get('max_rounds', 5)}`, `max_tokens={suite.get('max_tokens', 32768)}`, "
        f"`history_mode={suite.get('history_mode', 'full')}`, "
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


def triage_run(
    run_dir: pathlib.Path,
    results_json: pathlib.Path | None = None,
    baseline_json: pathlib.Path | None = None,
) -> dict:
    """Deterministically analyze fetched experiment artifacts for Steps 4-8."""
    if not run_dir.exists():
        raise FileNotFoundError(f"crucible triage path not found: {run_dir}")
    use_counts = collections.Counter()
    smell_hits = collections.defaultdict(list)
    fail_kinds = collections.Counter()
    parity_mismatches = []
    cells_meta = []

    if run_dir.is_file() and run_dir.suffix == ".json":
        results_json = run_dir
        sibling_dir = run_dir.parent
        resolved_self = run_dir.resolve()
        sibling_cells = []
        for jp in sorted(sibling_dir.glob("*.json")):
            if jp.resolve() == resolved_self or jp.name.startswith("results-"):
                continue
            try:
                with jp.open("r", encoding="utf-8") as f:
                    cand = json.load(f)
            except Exception:
                continue
            if isinstance(cand, dict) and "rounds" in cand:
                sibling_cells.append(jp)
        if sibling_cells:
            run_dir = sibling_dir
        else:
            with results_json.open("r", encoding="utf-8") as f:
                rj = json.load(f)
            for k, v in (rj.get("failure_categories") or {}).items():
                fail_kinds[k] += int(v)
            for c in (rj.get("cells") or []):
                cid = f"{c.get('task', '?')}__{_short_model(c.get('model', '?'))}__{c.get('target', '?')}__{c.get('arm', '')}"
                cells_meta.append({
                    "cell": cid,
                    "strict_pass": bool(c.get("strict_pass")),
                    "cost_usd": round(float(c.get("total_cost_usd") or 0.0), 4),
                    "rounds": int(c.get("rounds_used") or 0),
                    "loads": 0,
                    "api_s": round(float(c.get("total_api_s") or 0.0), 1),
                    "tool_s": round(float(c.get("total_tool_s") or 0.0), 1),
                })
                if c.get("strict_pass") and c.get("verify2_pass") is False:
                    parity_mismatches.append((cid, "cell", True, False))
            return {
                "run_dir": str(run_dir),
                "cells": cells_meta,
                "fail_kinds": dict(fail_kinds.most_common()),
                "use_hashes": {},
                "smell_hits": {},
                "parity_mismatches": parity_mismatches,
                "results_total_cost_usd": rj.get("total_cost_usd"),
                "results_strict_passes": rj.get("strict_passes"),
                "results_verify2_passes": rj.get("verify2_passes"),
                "results_native_passes": rj.get("native_passes"),
            }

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
            if fk not in ('pass', 'passed') and r.get('stage') != 'passed':
                fail_kinds[fk] += 1
            v1_ok = r.get("odeverify_ok")
            if v1_ok is None and r.get("audit_rc") is not None:
                v1_ok = (r.get("audit_rc") == 0)
            v2_ok = r.get("verify2_ok") if r.get("verify2_ok") is not None else r.get("verify2_pass")
            if v1_ok is not None and v2_ok is not None and bool(v1_ok) != bool(v2_ok):
                parity_mismatches.append((cid, r.get("round"), v1_ok, v2_ok))

    # Count each submitted file once, not its winning copy, last draft or
    # the Workshop snapshots taken between submissions.
    for op in sorted(run_dir.glob("*.r[0-9]*.ode")):
        with op.open("r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for h in re.findall(r'^use\s+\S+\s*=\s*"([a-z2-7]{52})"', txt, re.M):
            use_counts[h] += 1

    for dp in sorted(run_dir.glob("*.r[0-9]*.diag.txt")):
        with dp.open("r", encoding="utf-8", errors="replace") as f:
            txt = f.read()
        for sname, pat in SMELL_PATTERNS:
            if pat.search(txt):
                smell_hits[sname].append(dp.name)

    dossier = crucible_postmortem.extract_postmortem_dossier(
        run_dir, results_json=results_json, baseline_json=baseline_json,
    )
    summary = {
        "run_dir": str(run_dir),
        "cells": cells_meta,
        "fail_kinds": dict(fail_kinds.most_common()),
        "use_hashes": dict(use_counts.most_common()),
        "smell_hits": {k: sorted(v) for k, v in sorted(smell_hits.items())},
        "parity_mismatches": parity_mismatches,
        "baseline_delta": dossier["baseline_delta"],
        "selfload_audit": dossier["selfload_audit"],
        "failure_clusters": dossier["failure_clusters"],
        "meta_profile": dossier["meta_profile"],
        "native_anomalies": dossier["native_anomalies"],
        "passing_anomalies": dossier["passing_anomalies"],
        "required_dispositions": dossier["required_dispositions"],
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
    if summary.get("baseline_delta"):
        lines += ["", crucible_postmortem.format_baseline_delta_markdown(summary["baseline_delta"]).rstrip()]
    if summary.get("selfload_audit"):
        lines += ["", crucible_postmortem.format_selfload_audit_markdown(summary["selfload_audit"]).rstrip()]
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
    if summary.get("failure_clusters"):
        lines += ["", f"## 4. Full Failure Clusters ({len(summary['failure_clusters'])} clusters, {len(summary.get('required_dispositions') or [])} required dispositions)"]
        for cl in summary["failure_clusters"][:20]:
            lines.append(
                f"- `{cl['cluster_id']}` [`{cl['category']}`] count={cl['count']} (final={cl['final_round_count']}): `{cl['signature']}`"
            )
    return "\n".join(lines) + "\n"


def _load_code_slices(code_specs: list[str] | None) -> str:
    """Load numbered source excerpts (`RELPATH` or `RELPATH:LO-HI`) under `ROOT`."""
    if not code_specs:
        return ""
    blocks: list[str] = []
    for raw in code_specs:
        spec = raw.strip()
        if not spec:
            continue
        lo: int | None = None
        hi: int | None = None
        rel = spec
        if ":" in spec:
            head, tail = spec.rsplit(":", 1)
            m = re.fullmatch(r"(\d+)-(\d+)", tail)
            if m:
                rel = head
                lo, hi = int(m.group(1)), int(m.group(2))
        fp = (ROOT / rel).resolve()
        try:
            fp.relative_to(ROOT.resolve())
        except ValueError as exc:
            raise ValueError(f"--code path escapes repository root: {raw}") from exc
        if not fp.is_file():
            raise FileNotFoundError(f"--code file not found: {rel}")
        lines = fp.read_text(encoding="utf-8").splitlines()
        start = max(1, lo) if lo is not None else 1
        end = min(len(lines), hi) if hi is not None else min(len(lines), start + 199)
        body = "\n".join(f"{i}: {lines[i - 1]}" for i in range(start, end + 1))
        blocks.append(f"### `{rel}:{start}-{end}`\n```\n{body}\n```")
    return "\n\n".join(blocks)


def _build_audit_jobs(
    rev_range: str,
    paths: list[str] | None = None,
    mode: str = "all",
    proposal: pathlib.Path | None = None,
    code_slices: list[str] | None = None,
) -> list[tuple[str, str, str, str]]:
    """Build zero-history audit jobs for Step 1 (bugs), Step 2 (whole-language Wirth), or Step 9/10 (proposal Wirth)."""
    need_diff = mode in ("all", "bugs", "wirth", "proposal")
    diff_text = ""
    if need_diff:
        cmd = ["git", "-C", str(ROOT), "diff", rev_range, "--"] + (paths or [
            "proof-core/Core.lean", "proof-core/SoundSpec.lean", "proof-core/SoundStep.lean",
            "proof-core/SoundCallW.lean", "proof-core/SoundTrace.lean",
            "proof-core/verify2-rs/src/", "proof-core/prove.py",
            "lang/ode_unified.py", "lang/ode_hl.py",
            "lang/ode2_parse.py", "lang/ode2_ocl.py", "lang/ode2_proto.py",
            "lang/ode2_type.py", "lang/ode2_lower.py",
            "lang/ode_lib.py", "lang/ode_tool.py",
            "paper/EXPERIMENTS/run_suite.py", "docs/QUICKSTART.md", "paper/ode.typ",
        ])
        diff_text = subprocess.check_output(cmd, text=True)

    qs_text = (ROOT / "docs" / "QUICKSTART.md").read_text(encoding="utf-8")
    ode_typ = (ROOT / "paper" / "ode.typ").read_text(encoding="utf-8")
    prop_text = proposal.read_text(encoding="utf-8") if proposal else ""
    code_text = _load_code_slices(code_slices)

    bug_sys = (
        "You are an independent, zero-context adversarial security and compiler/formal-methods auditor. "
        "Review this git diff and report ONLY real bugs, soundness holes, Lean-vs-Rust parity mismatches, "
        "aliasing/capture hazards, or security flaws, rated CRITICAL/HIGH/MEDIUM/LOW with file:line and repro."
    )
    wirth_2a_sys = (
        "You are an independent, zero-context software designer applying Niklaus Wirth's principles "
        "(simplicity, orthogonality, TOOWTDI, no documented gotchas where the tool can be fixed instead) "
        "and plain technical English. Review the recent diff alongside the live language docs and identify "
        "redundant mechanisms, contextual-flag plumbing, doc-vs-code drift, and high-leverage simplifications."
    )
    wirth_2b_sys = (
        "You are an independent, zero-context language designer seeing Ode for the first time with no history "
        "of recent changes. Apply Niklaus Wirth's principles (simplicity, orthogonality, TOOWTDI, minimal "
        "concepts, plain technical English) to the whole language as documented here. Report accumulated "
        "legacy cruft, redundant forms, orthogonality gaps, and the highest-leverage simplifications."
    )

    jobs: list[tuple[str, str, str, str]] = []
    if mode in ("all", "bugs"):
        if not diff_text.strip():
            return []
        bug_usr = f"## Git Diff (`{rev_range}`, {len(diff_text)} chars)\n\n```diff\n{diff_text[:120000]}\n```\n"
        jobs.extend([
            ("bugs_gpt62sol", "openai/gpt-6.2-sol", bug_sys, bug_usr),
            ("bugs_sonnet55", "anthropic/claude-sonnet-5.5", bug_sys, bug_usr),
        ])
    if mode in ("all", "wirth"):
        prop_sec = f"## Proposal (`{proposal.name}`)\n\n{prop_text[:30000]}\n\n" if prop_text else ""
        delta_usr = (
            f"{prop_sec}"
            f"## Git Diff (`{rev_range}`, {len(diff_text)} chars)\n\n```diff\n{diff_text[:90000]}\n```\n\n"
            f"## Current `docs/QUICKSTART.md`\n\n{qs_text[:30000]}\n\n"
            f"## Current `paper/ode.typ` (excerpt)\n\n{ode_typ[:40000]}\n"
        )
        cold_usr = (
            f"## Current `docs/QUICKSTART.md`\n\n{qs_text[:35000]}\n\n"
            f"## Current `paper/ode.typ` (excerpt)\n\n{ode_typ[:55000]}\n"
        )
        jobs.extend([
            ("wirth_2a_delta_sonnet55", "anthropic/claude-sonnet-5.5", wirth_2a_sys, delta_usr),
            ("wirth_2a_delta_gpt62sol", "openai/gpt-6.2-sol", wirth_2a_sys, delta_usr),
            ("wirth_2b_cold_sonnet55", "anthropic/claude-sonnet-5.5", wirth_2b_sys, cold_usr),
            ("wirth_2b_cold_gpt62sol", "openai/gpt-6.2-sol", wirth_2b_sys, cold_usr),
        ])
    if mode == "proposal":
        if not proposal or not proposal.is_file():
            raise ValueError("--mode proposal requires an existing --proposal FILE")
        prop_q = (
            f"Evaluate proposal `{proposal.name}` strictly through Niklaus Wirth's principles "
            "(simplicity, orthogonality, TOOWTDI, minimal verifier reliance set / Meter 1 & Meter 2, "
            "no documented gotchas where the design can be fixed instead).\n"
            "1. Compare every option in the proposal vs any cleaner Option 3.\n"
            "2. Check soundness, completeness, Lean-vs-Rust parity, and hidden interactions in the cited code.\n"
            "3. Give one concrete recommendation with exact Meter 1 / Meter 2 impact and acceptance tests.\n\n"
        )
        code_sec = f"## Live Code Excerpts\n\n{code_text[:60000]}\n\n" if code_text else ""
        prop_delta_sys = (
            "You are an independent, zero-context software and verifier designer applying Niklaus Wirth's "
            "principles in plain technical English. You are the DELTA-AWARE proposal auditor: you see the "
            "proposal, live code excerpts, recent git diff, and Quickstart. Catch redundant patches, subtle "
            "soundness/completeness interactions, and recommend the cleanest Wirthian path."
        )
        prop_fresh_sys = (
            "You are an independent, zero-context language and verifier designer seeing Ode for the first "
            "time with NO history of recent commits. Apply Niklaus Wirth's principles directly to the "
            "proposal, live code excerpts, Quickstart, and Language Report. Question underlying assumptions, "
            "compare every option vs any cleaner Option 3, and give a decisive recommendation."
        )
        prop_delta_usr = (
            f"{prop_q}## Proposal (`{proposal.name}`)\n\n{prop_text[:30000]}\n\n"
            f"{code_sec}"
            f"## Recent Git Diff (`{rev_range}`, {len(diff_text)} chars)\n\n```diff\n{diff_text[:60000]}\n```\n\n"
            f"## Current `docs/QUICKSTART.md`\n\n{qs_text[:30000]}\n"
        )
        prop_fresh_usr = (
            f"{prop_q}## Proposal (`{proposal.name}`)\n\n{prop_text[:30000]}\n\n"
            f"{code_sec}"
            f"## Current `docs/QUICKSTART.md`\n\n{qs_text[:30000]}\n\n"
            f"## Current `paper/ode.typ` (excerpt)\n\n{ode_typ[:45000]}\n"
        )
        jobs.extend([
            ("wirth_prop_delta_sonnet55", "anthropic/claude-sonnet-5.5", prop_delta_sys, prop_delta_usr),
            ("wirth_prop_delta_gpt62sol", "openai/gpt-6.2-sol", prop_delta_sys, prop_delta_usr),
            ("wirth_prop_fresh_sonnet55", "anthropic/claude-sonnet-5.5", prop_fresh_sys, prop_fresh_usr),
            ("wirth_prop_fresh_gpt62sol", "openai/gpt-6.2-sol", prop_fresh_sys, prop_fresh_usr),
        ])
    return jobs


def cmd_audit(
    rev_range: str,
    out_dir: pathlib.Path,
    paths: list[str] | None = None,
    mode: str = "all",
    proposal: pathlib.Path | None = None,
    code_slices: list[str] | None = None,
    dry_run: bool = False,
) -> int:
    """Steps 1-2 & Step 9/10 proposal gate: run parallel zero-history bug or Two-Way Wirth audits."""
    jobs = _build_audit_jobs(rev_range, paths=paths, mode=mode, proposal=proposal, code_slices=code_slices)
    if not jobs:
        print(f"No diff for `{rev_range}` across audited paths.")
        return 0
    if dry_run:
        for tag, model, sys_p, usr_p in jobs:
            print(f"DRY_RUN {tag:26s} {model:30s} sys={len(sys_p):4d}c usr={len(usr_p):6d}c")
        return 0
    out_dir.mkdir(parents=True, exist_ok=True)
    api_key = run_suite.load_openrouter_key()

    def _run(tag, model, sys_p, usr_p):
        content, usage, dt = run_suite.call_openrouter(
            model=model,
            messages=[{"role": "system", "content": sys_p}, {"role": "user", "content": usr_p}],
            api_key=api_key, max_tokens=24000, effort="medium", run_title=f"crucible-audit-{tag}",
        )
        cost = float((usage or {}).get("cost") or 0.0)
        fp = out_dir / f"{tag}.md"
        fp.write_text(f"# {tag} ({model}, {dt:.1f}s, ${cost:.4f})\n\n{content}\n", encoding="utf-8")
        return tag, model, dt, cost, fp

    total = 0.0
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs)) as ex:
        for fut in concurrent.futures.as_completed([ex.submit(_run, *j) for j in jobs]):
            tag, model, dt, cost, fp = fut.result()
            total += cost
            print(f"{tag:26s} {model:30s} {dt:5.1f}s ${cost:.4f} -> {fp}", flush=True)
    print(f"TOTAL_AUDIT_USD={total:.4f}")
    return 0


def _summarize_task_cells(cells: list[dict]) -> dict:
    n = len(cells)
    p = sum(1 for c in cells if c.get("strict_pass"))
    cost = sum(float(c.get("total_cost_usd") or 0.0) for c in cells)
    api = sum(float(c.get("total_api_s") or 0.0) for c in cells)
    tool = sum(float(c.get("total_tool_s") or 0.0) for c in cells)
    return {
        "n": n, "p": p, "pct": (100.0 * p / n) if n else 0.0,
        "cost": cost,
        "cost_per_task": (cost / n) if n else 0.0,
        "cost_per_pass": (cost / p) if p else None,
        "api_per_task": (api / n) if n else 0.0,
        "tool_per_task": (tool / n) if n else 0.0,
        "tot_per_task": ((api + tool) / n) if n else 0.0,
    }


def _load_merged_cells(paths: list[pathlib.Path]) -> list[dict]:
    """Load cells from one or more results JSONs; later files override matching (task, model, target, arm)."""
    merged: dict[tuple, dict] = {}
    order: list[tuple] = []
    for fp in paths:
        with fp.open("r", encoding="utf-8") as f:
            rj = json.load(f)
        for c in rj.get("cells") or []:
            key = (c.get("task"), c.get("model"), c.get("target"), c.get("arm", ""))
            if key not in merged:
                order.append(key)
            merged[key] = c
    return [merged[k] for k in order]


def _short_model(m: str) -> str:
    return m.split("/", 1)[-1]


def discover_crucible_results(exp_dir: pathlib.Path | None = None) -> list[tuple[str, pathlib.Path]]:
    """Auto-discover results-crucible*.json in natural numeric order."""
    base = exp_dir or (ROOT / "paper" / "EXPERIMENTS")
    found: list[tuple[int, str, pathlib.Path]] = []
    for fp in base.glob("results-crucible*.json"):
        m = re.match(r"results-crucible(\d+)-(.+)\.json$", fp.name)
        if not m:
            continue
        num = int(m.group(1))
        rest = m.group(2)
        cm = re.search(r"-(c\d+)$", rest)
        lbl = f"Crucible {num} ({cm.group(1)})" if cm else f"Crucible {num}"
        found.append((num, lbl, fp))
    found.sort(key=lambda t: (t[0], t[2].name))
    return [(lbl, fp) for _, lbl, fp in found]


def _fmt_cell_2d(cells: list[dict], *, pair_targets: tuple[str, str] | None = None) -> str:
    """Format one (row, model) cell: success marks plus mean $, API s, and Ode-tool s per task."""
    if not cells:
        return "—"
    if pair_targets is not None:
        by_t = {c.get("target"): c for c in cells}
        em = "".join(
            "⬜" if by_t.get(t) is None else ("🟩" if by_t[t].get("strict_pass") else "🟥")
            for t in pair_targets
        )
    else:
        ordered = sorted(cells, key=lambda x: (x.get("target", ""), x.get("arm", "")))
        em = "".join("🟩" if c.get("strict_pass") else "🟥" for c in ordered)
    s = _summarize_task_cells(cells)
    return f"{em} (${s['cost_per_task']:.3f} · {s['api_per_task']:.1f}s api · {s['tool_per_task']:.1f}s ode)"


def build_summary_markdown(
    crucible_paths: list[tuple[str, pathlib.Path]] | None = None,
    suite_specs: list[tuple[str, list[pathlib.Path]]] | None = None,
) -> str:
    """Deterministically build 2D Models x Tasks matrices and per-task dollar / API / Ode-tool tables."""
    lines: list[str] = []
    if crucible_paths:
        loaded: list[tuple[str, list[dict]]] = [(lbl, _load_merged_cells([fp])) for lbl, fp in crucible_paths]
        all_cells = [c for _, cs in loaded for c in cs]
        all_models = sorted({c.get("model", "?") for c in all_cells})
        lines += [
            "## 2D Matrix: Crucible × Task × Model (per task attempt, regardless of rounds)",
            "",
            "Each `(Crucible, Task) × Model` cell shows pass/fail marks (`🟩` = strict dual-verified + native pass, `🟥` = fail, sorted by target & arm) followed by that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (not per round).",
            "",
            "| Crucible | Task | " + " | ".join(f"`{_short_model(m)}`" for m in all_models) + " | All models |",
            "| --- | --- | " + " | ".join(":---:" for _ in all_models) + " | ---: |",
        ]
        for label, cells in loaded:
            tasks = sorted({c.get("task", "?") for c in cells})
            for t in tasks:
                tc = [c for c in cells if c.get("task") == t]
                cols = [_fmt_cell_2d([c for c in tc if c.get("model") == m]) for m in all_models]
                st = _summarize_task_cells(tc)
                all_col = (
                    f"**{st['p']}/{st['n']}** (${st['cost_per_task']:.3f} · "
                    f"{st['api_per_task']:.1f}s api · {st['tool_per_task']:.1f}s ode)"
                )
                lines.append(f"| {label} | `{t}` | " + " | ".join(cols) + f" | {all_col} |")
        tot_cols = []
        for m in all_models:
            mc = [c for c in all_cells if c.get("model") == m]
            sm = _summarize_task_cells(mc)
            tot_cols.append(
                f"**{sm['p']}/{sm['n']}** (${sm['cost_per_task']:.3f} · "
                f"{sm['api_per_task']:.1f}s api · {sm['tool_per_task']:.1f}s ode; tot ${sm['cost']:.2f})"
            )
        sa_all = _summarize_task_cells(all_cells)
        lines.append(
            f"| **All Crucibles** | **All tasks** | " + " | ".join(tot_cols) +
            f" | **{sa_all['p']}/{sa_all['n']}** (${sa_all['cost_per_task']:.3f}; tot ${sa_all['cost']:.2f}) |"
        )
        lines += [
            "",
            "## Per-Crucible × Per-Model Summary (per task attempt, regardless of rounds)",
            "",
            "Each row summarizes all task attempts for one model in one Crucible run: pass/fail emoji, succeeded %, $/task, and API wait + tool = total seconds per task.",
            "",
            "| Crucible | Model | Outcomes | Succeeded | $/task | API s / task | Tool s / task | Total s / task | Total $ |",
            "| --- | --- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        last_label, last_cells = "", []
        for label, cells in loaded:
            last_label, last_cells = label, cells
            models = sorted({c.get("model", "?") for c in cells})
            for m in models:
                mc = [c for c in cells if c.get("model") == m]
                s = _summarize_task_cells(mc)
                em = "".join("🟩" if c.get("strict_pass") else "🟥"
                             for c in sorted(mc, key=lambda x: (x.get("target", ""), x.get("arm", ""))))
                lines.append(
                    f"| {label} | `{_short_model(m)}` | {em} | {s['p']}/{s['n']} ({s['pct']:.1f}%) | "
                    f"${s['cost_per_task']:.3f} | {s['api_per_task']:.1f} s | {s['tool_per_task']:.1f} s | "
                    f"**{s['tot_per_task']:.1f} s** | ${s['cost']:.2f} |"
                )
            sa = _summarize_task_cells(cells)
            lines.append(
                f"| **{label}** | **All models** | — | **{sa['p']}/{sa['n']} ({sa['pct']:.1f}%)** | "
                f"**${sa['cost_per_task']:.3f}** | **{sa['api_per_task']:.1f} s** | **{sa['tool_per_task']:.1f} s** | "
                f"**{sa['tot_per_task']:.1f} s** | **${sa['cost']:.2f}** |"
            )
        if last_cells:
            multi_task = len({c.get("task", "?") for c in last_cells}) > 1
            hdr = (
                "| Task | Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |"
                if multi_task else
                "| Model | Target | Arm | Outcome | $/task | API s | Tool s | Total s |"
            )
            sep = (
                "| --- | --- | --- | --- | :---: | ---: | ---: | ---: | ---: |"
                if multi_task else
                "| --- | --- | --- | :---: | ---: | ---: | ---: | ---: |"
            )
            lines += [
                "",
                f"### {last_label} — Cell-by-Cell Outcomes",
                "",
                "Each row shows one task attempt in the latest Crucible run with its final verdict, $/task, and API wait + tool time.",
                "",
                hdr,
                sep,
            ]
            for c in last_cells:
                api_s = float(c.get("total_api_s") or 0.0)
                tool_s = float(c.get("total_tool_s") or 0.0)
                cost = float(c.get("total_cost_usd") or 0.0)
                v = "🟩 PASS" if c.get("strict_pass") else "🟥 FAIL"
                tcol = f"`{c.get('task', '?')}` | " if multi_task else ""
                lines.append(
                    f"| {tcol}`{_short_model(c.get('model', '?'))}` | `{c.get('target', '?')}` | `{c.get('arm', '')}` | "
                    f"{v} | ${cost:.3f} | {api_s:.1f} s | {tool_s:.1f} s | **{api_s + tool_s:.1f} s** |"
                )

    for label, paths in (suite_specs or []):
        cells = _load_merged_cells(paths)
        models_seen = sorted({c.get("model", "?") for c in cells})
        # Order models by pass rate desc, then name
        models = sorted(
            models_seen,
            key=lambda m: (-_summarize_task_cells([c for c in cells if c.get("model") == m])["pct"], m),
        )
        tasks = sorted({c.get("task", "?") for c in cells})
        if lines:
            lines.append("")
        lines += [
            f"## {label}",
            "",
            "Each `(Task, Model)` cell shows `x86_64` then `arm64` (`🟩` = strict dual-verified + native pass, `🟥` = fail, `⬜` = not run) plus that model's mean `$`, API wait seconds, and Ode tool seconds per task attempt (regardless of rounds).",
            "",
            "| Task | " + " | ".join(f"`{_short_model(m)}`" for m in models) + " | Succeeded | $/task | API s / task | Tool s / task | Total s / task |",
            "| --- | " + " | ".join(":---:" for _ in models) + " | ---: | ---: | ---: | ---: | ---: |",
        ]
        # Order tasks by pass rate desc, then name
        ordered_tasks = sorted(
            tasks,
            key=lambda t: (-_summarize_task_cells([c for c in cells if c.get("task") == t])["pct"], t),
        )
        for t in ordered_tasks:
            tc = [c for c in cells if c.get("task") == t]
            st = _summarize_task_cells(tc)
            em_cols = [
                _fmt_cell_2d([c for c in tc if c.get("model") == m], pair_targets=("x86_64", "arm64"))
                for m in models
            ]
            lines.append(
                f"| `{t}` | " + " | ".join(em_cols) +
                f" | {st['p']}/{st['n']} ({st['pct']:.1f}%) | ${st['cost_per_task']:.3f} | "
                f"{st['api_per_task']:.1f} s | {st['tool_per_task']:.1f} s | **{st['tot_per_task']:.1f} s** |"
            )
        lines += [
            "",
            f"### {label} — Per-Model Totals (per task attempt)",
            "",
            "Each row totals one model across all task attempts in this suite.",
            "",
            "| Model | Succeeded | Total $ | $/task | $/pass | API s / task | Tool s / task | Total s / task |",
            "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        for m in models:
            sm = _summarize_task_cells([c for c in cells if c.get("model") == m])
            cp = f"${sm['cost_per_pass']:.2f}" if sm["cost_per_pass"] is not None else "—"
            lines.append(
                f"| `{m}` | **{sm['p']}/{sm['n']} ({sm['pct']:.1f}%)** | ${sm['cost']:.2f} | "
                f"${sm['cost_per_task']:.3f} | {cp} | {sm['api_per_task']:.1f} s | "
                f"{sm['tool_per_task']:.1f} s | **{sm['tot_per_task']:.1f} s** |"
            )
        sall = _summarize_task_cells(cells)
        cp_all = f"${sall['cost_per_pass']:.2f}" if sall["cost_per_pass"] is not None else "—"
        lines.append(
            f"| **All {len(models)} models** | **{sall['p']}/{sall['n']} ({sall['pct']:.1f}%)** | "
            f"**${sall['cost']:.2f}** | **${sall['cost_per_task']:.3f}** | **{cp_all}** | "
            f"**{sall['api_per_task']:.1f} s** | **{sall['tool_per_task']:.1f} s** | **{sall['tot_per_task']:.1f} s** |"
        )
    return "\n".join(lines) + "\n"


def _parse_labeled_paths(specs: list[str]) -> list[tuple[str, list[pathlib.Path]]]:
    out = []
    for raw in specs:
        if "=" in raw:
            label, rhs = raw.split("=", 1)
        else:
            p0 = pathlib.Path(raw)
            label, rhs = p0.stem.replace("results-", ""), raw
        paths = [pathlib.Path(x) for x in rhs.split("+") if x]
        out.append((label, paths))
    return out


def build_report_scaffold(
    run_id: str,
    results_json: pathlib.Path,
    triage_summary: dict | None = None,
    disp_data: dict | None = None,
    baseline_json: pathlib.Path | None = None,
) -> str:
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
        build_summary_markdown(crucible_paths=[(run_id, results_json)]).rstrip(),
    ]
    if baseline_json is not None and baseline_json.is_file():
        bd = crucible_postmortem.compute_baseline_delta(results_json, baseline_json)
        lines += ["", crucible_postmortem.format_baseline_delta_markdown(bd).rstrip()]
    if triage_summary and triage_summary.get("selfload_audit"):
        lines += ["", crucible_postmortem.format_selfload_audit_markdown(triage_summary["selfload_audit"]).rstrip()]
    lines += [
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
    if disp_data:
        lines += ["", crucible_postmortem.format_dispositions_markdown(disp_data).rstrip()]
    else:
        lines += ["", "> NOTE: Draft scaffold only — run `crucible.py postmortem RUN_DIR --out-dir DIR`, resolve `dispositions.json`, and re-run `crucible.py report ... --postmortem-dir DIR` before finalizing."]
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
    p_tri.add_argument("--baseline", default=None, help="Prior Crucible results JSON for paired cell-flip and category-delta analysis")
    p_tri.add_argument("--json", action="store_true")

    p_aud = sub.add_parser("audit", help="Run zero-history Step 1 bug, Step 2 whole-language Wirth, or Step 9/10 proposal Wirth audits")
    p_aud.add_argument("rev_range")
    p_aud.add_argument("--out-dir", required=True)
    p_aud.add_argument("--mode", choices=["all", "bugs", "wirth", "proposal"], default="all")
    p_aud.add_argument("--proposal", default=None)
    p_aud.add_argument("--code", action="append", default=[], help="Repeatable RELPATH or RELPATH:LO-HI code slice for --mode proposal")
    p_aud.add_argument("--dry-run", action="store_true")
    p_aud.add_argument("paths", nargs="*")

    p_pm = sub.add_parser("postmortem", help="Steps 4-9: run 4 parallel read-only tool-using sub-agents + disposition checklist")
    p_pm.add_argument("run_dir", nargs="?", default=None, help="Fetched Crucible run directory")
    p_pm.add_argument("--out-dir", default=None, help="Output directory for dossier, sub-agent reports, and dispositions.json")
    p_pm.add_argument("--results", default=None)
    p_pm.add_argument("--baseline", default=None, help="Prior Crucible results JSON for paired delta injection into dossier & sub-agents")
    p_pm.add_argument("--model", default=None, help="Override model for selected sub-agents")
    p_pm.add_argument("--only", default=None, help="Comma-separated subset of sub-agent tags to run")
    p_pm.add_argument("--max-turns", type=int, default=14)
    p_pm.add_argument("--max-cost-per-agent", type=float, default=2.50)
    p_pm.add_argument("--no-repro", action="store_true", help="Disable live ode_tool.py repro tool")
    p_pm.add_argument("--dry-run", action="store_true", help="Write dossier & dispositions template and print planned jobs without API calls")
    p_pm.add_argument("--check-gate", default=None, help="Validate completed postmortem directory (4 reports + 0 open dispositions)")

    p_rep = sub.add_parser("report", help="Scaffold, brief, or mechanically verify a 3-layer Step 10 report")
    p_rep.add_argument("run_id")
    p_rep.add_argument("--results", required=True)
    p_rep.add_argument("--baseline", default=None, help="Prior Crucible results JSON for paired baseline delta & surge verification")
    p_rep.add_argument("--run-dir", default=None)
    p_rep.add_argument("--postmortem-dir", default=None, help="Enforce Steps 4-9 postmortem gate and embed dispositions table")
    p_rep.add_argument("--brief", action="store_true", help="Print a concise ready-to-deliver 3-layer empirical brief to stdout")
    p_rep.add_argument("--check-report", default=None, help="Mechanically verify completed Step 10 report markdown + postmortem gate + hygiene")

    p_sum = sub.add_parser("summary", help="Deterministically extract 2D Models x Tasks matrices and per-task $/API/Ode-tool scoreboards")
    p_sum.add_argument("--all-crucibles", action="store_true", help="Auto-discover paper/EXPERIMENTS/results-crucible*.json in natural order")
    p_sum.add_argument("--crucible", action="append", default=[], help="LABEL=RESULTS.json (repeatable)")
    p_sum.add_argument("--suite", action="append", default=[], help="LABEL=BASE.json[+OVERLAY.json] (repeatable)")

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
        base_p = pathlib.Path(args.baseline) if args.baseline else None
        s = triage_run(pathlib.Path(args.run_dir), results_json=res_p, baseline_json=base_p)
        print(json.dumps(s, indent=2) if args.json else format_triage_markdown(s), end="")
        return 0
    if args.cmd == "audit":
        prop_p = pathlib.Path(args.proposal) if args.proposal else None
        return cmd_audit(
            args.rev_range, pathlib.Path(args.out_dir),
            paths=args.paths or None, mode=args.mode, proposal=prop_p,
            code_slices=args.code or None, dry_run=args.dry_run,
        )
    if args.cmd == "postmortem":
        if args.check_gate:
            ok, errs, disp = crucible_postmortem.validate_postmortem_gate(pathlib.Path(args.check_gate))
            if ok:
                n_it = len((disp or {}).get("items") or [])
                print(f"POSTMORTEM_GATE_OK ({n_it} required items resolved)")
                return 0
            for e in errs:
                print(f"GATE_FAIL: {e}", file=sys.stderr)
            return 1
        if not args.run_dir or not args.out_dir:
            ap.error("postmortem requires RUN_DIR and --out-dir DIR (or --check-gate DIR)")
        only_tags = [t.strip() for t in args.only.split(",") if t.strip()] if args.only else None
        crucible_postmortem.run_postmortem(
            pathlib.Path(args.run_dir),
            pathlib.Path(args.out_dir),
            results_json=pathlib.Path(args.results) if args.results else None,
            baseline_json=pathlib.Path(args.baseline) if args.baseline else None,
            model_override=args.model,
            only_tags=only_tags,
            max_turns=args.max_turns,
            max_cost_per_agent=args.max_cost_per_agent,
            allow_repro=not args.no_repro,
            dry_run=args.dry_run,
        )
        return 0
    if args.cmd == "report":
        res_p = pathlib.Path(args.results)
        base_p = pathlib.Path(args.baseline) if args.baseline else None
        pm_p = pathlib.Path(args.postmortem_dir) if args.postmortem_dir else None
        run_p = pathlib.Path(args.run_dir) if args.run_dir else None
        if args.check_report:
            if pm_p is None:
                print("REPORT_FAIL: --check-report requires --postmortem-dir DIR", file=sys.stderr)
                return 1
            rep_p = pathlib.Path(args.check_report)
            ok, errs = crucible_postmortem.validate_report_markdown(
                rep_p, postmortem_dir=pm_p, results_json=res_p, baseline_json=base_p,
            )
            hyg_rc = cmd_hygiene([str(rep_p)])
            if ok and hyg_rc == 0:
                print(f"REPORT_GATE_OK ({rep_p.name})")
                return 0
            for e in errs:
                print(f"REPORT_FAIL: {e}", file=sys.stderr)
            return 1
        disp_data = None
        if pm_p:
            ok, errs, disp_data = crucible_postmortem.validate_postmortem_gate(pm_p)
            if not ok:
                for e in errs:
                    print(f"GATE_FAIL: {e}", file=sys.stderr)
                return 1
        if args.brief:
            print(crucible_postmortem.format_empirical_brief(
                args.run_id, res_p, baseline_json=base_p, run_dir=run_p, disp_data=disp_data,
            ), end="")
            return 0
        tri = triage_run(run_p, results_json=res_p, baseline_json=base_p) if run_p else None
        print(build_report_scaffold(args.run_id, res_p, tri, disp_data=disp_data, baseline_json=base_p), end="")
        return 0
    if args.cmd == "summary":
        crucibles = discover_crucible_results() if args.all_crucibles else []
        crucibles += [(lbl, ps[0]) for lbl, ps in _parse_labeled_paths(args.crucible)]
        suites = _parse_labeled_paths(args.suite)
        print(build_summary_markdown(crucible_paths=crucibles, suite_specs=suites), end="")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

