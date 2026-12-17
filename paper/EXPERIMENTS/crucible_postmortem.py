#!/usr/bin/env python3
"""Automated Steps 4-9 Crucible post-mortem: deterministic dossier, read-only
tool-using sub-agents (Option B), and Step 10 disposition gate.

Pure Python stdlib (no third-party dependencies). Designed to be invoked via
`paper/EXPERIMENTS/crucible.py postmortem` and `crucible.py triage`.
"""
from __future__ import annotations

import collections
import concurrent.futures
import datetime
import hashlib
import http.client
import json
import os
import pathlib
import re
import statistics
import subprocess
import sys
import time
import urllib.error
import urllib.request
import warnings

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import run_suite  # noqa: E402

REQUIRED_SUBAGENTS = (
    "pm_step45_meta_speedup",
    "pm_step7_prover_compiler",
    "pm_step8_docs_diagnostics",
    "pm_step9_language_design",
)
VALID_DISPOSITION_STATUSES = ("fixed", "proposal", "deferred", "model_limit")
SKIP_DIRS = {".git", ".lake", "target", "__pycache__", ".pytest_cache", "node_modules"}
CREDENTIAL_NAME_RE = re.compile(r"(auth\.json|\.env|secret|token|id_rsa|\.pem$|\.key$)", re.I)


def _short_model(m: str) -> str:
    return m.split("/")[-1] if "/" in m else m


def _percentile(vals: list[float], p: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round((p / 100.0) * (len(s) - 1)))))
    return round(s[idx], 2)


def _bijective_vnorm(sig: str) -> str:
    """Rename SSA temps `vNN` bijectively (`v0`, `v1`, ...) in first-seen order."""
    seen: dict[str, str] = {}
    def _repl(m: re.Match) -> str:
        tok = m.group(0)
        if tok not in seen:
            seen[tok] = f"v{len(seen)}"
        return seen[tok]
    return re.sub(r"\bv\d+\b", _repl, sig)


def _wall_elapsed_s(cell: dict) -> float | None:
    """Return saved monotonic `wall_elapsed_s`, or fall back to UTC timestamps."""
    saved = cell.get("wall_elapsed_s")
    if isinstance(saved, (int, float)) and saved >= 0:
        return round(float(saved), 2)
    s0 = cell.get("started_utc")
    s1 = cell.get("finished_utc")
    if not s0 or not s1:
        return None
    try:
        t0 = datetime.datetime.fromisoformat(str(s0).replace("Z", "+00:00"))
        t1 = datetime.datetime.fromisoformat(str(s1).replace("Z", "+00:00"))
        dt = (t1 - t0).total_seconds()
        return round(dt, 2) if dt >= 0 else None
    except Exception:
        return None


def normalize_diag_signature(category: str, diag_text: str, selected=None, stop_cause=None) -> str:
    """Prefer the recorded question and proof phase. Parse text for older runs."""
    if category == 'concrete_counterexample' or stop_cause == 'counterexample':
        # A separate probe can show an error after proof search stops.
        # Cluster those by the discrepancy, not the sampled search step.
        why = re.search(r'(?m)^\s*why:[ \t]+(.+)$', run_suite.extract_primary_diagnostic(diag_text))
        return _normalize_signature(why[1] if why else 'concrete counterexample')
    selected = selected or {}
    request = selected.get('request', '')
    if request.startswith('need '):
        site = selected.get('site') or {}
        phase = ' '.join(filter(None, [site.get('phase'), site.get('kind')]))
        goals = ((selected.get('arithmetic') or {}).get('goals') or
                 [(selected.get('spec') or {}).get('goal') or (selected.get('calls') or {}).get('needed')])
        sig = [request, phase, *goals]
        if stop_cause == 'search_limit' or selected.get('search_limited'):
            sig[0] = 'sampled ' + sig[0]
            sig.insert(0, 'search limit')
        return _normalize_signature(' | '.join(filter(None, sig)))
    primary = run_suite.extract_primary_diagnostic(diag_text or "")
    txt = primary.strip()
    if not txt:
        return f"{category}: <empty diagnostic>"
    lines = [ln.strip() for ln in txt.splitlines() if ln.strip()]
    # Prefer the request and its operands to any source/variable preamble.
    # A budget stop is not a failed arithmetic inference.
    request = next((ln for ln in lines if ln.startswith('need ')), None)
    goal = next((ln for ln in lines if ln.startswith((
        'goal at this step:', 'comparison at this step:', 'sampled specification goal:',
        'which case:', 'cannot show:', 'cannot decide:', 'specification goal to show:'))), None)
    picked = []
    if request:
        if stop_cause == 'search_limit' or any('Search limit reached.' in ln for ln in lines):
            picked.append('search limit')
        picked.append(request.split(' (', 1)[0])
        if goal:
            picked.append(goal)
    key_pats = (
        "statement:", "need entail", "need compare", "need spec", "need below", "need same",
        "cannot show:", "where the written places begin", "what a called function",
        "definitions opened one inside another", "does not fit the 12 bits",
        "no free ", "clobber", "not supported", "unexpected ", "expected",
        "HLErr", "UnifiedErr", "SpecErr", "error:", "output limit", "token limit",
        "more stack than", "a byte of the run is not known written",
        "a write to a run given only to read", "no `fn` implementation found",
        "no rule for", "every ode function must have a contract",
        "must include a postcondition", "invalid parameter", "unknown function",
        "a byte of what is no run of bytes", "declares `-> ",
    )
    for ln in (() if request else lines):
        low = ln.lower()
        if (
            low == "refused:"
            or re.match(r"^refused in [a-z0-9_]+ \(", low)
            or low.startswith(("lowered:", "note:", "hint:", "what did you mean", "vars:", "regs:", "frame:"))
        ):
            continue
        if any(k.lower() in low for k in key_pats) or (low.startswith("refused:") and len(low) > 9):
            picked.append(ln)
            if len(picked) >= 2:
                break
    if not picked:
        non_hdr = [
            ln for ln in lines
            if ln.lower() != "refused:"
            and not re.match(r"^refused in ", ln.lower())
            and not ln.lower().startswith(("lowered:", "note:", "hint:", "what did you mean", "vars:", "regs:", "frame:"))
        ]
        if not non_hdr:
            return f"{category}: <empty diagnostic>"
        picked = non_hdr[:2]
    return _normalize_signature(' | '.join(picked))


def _normalize_signature(sig):
    # A new workspace for each session must not split one diagnosis by author.
    sig = re.sub(r"(?:/[^\s:/]+)*/ode_(?:work|cell)_[^\s:/]+/", "", sig)
    sig = re.sub(r"/tmp/[^\s:)]+", "<tmp>", sig)
    sig = re.sub(r"the contract of [A-Za-z0-9_]+", "the contract of <fn>", sig)
    sig = re.sub(r"in fn `[A-Za-z0-9_]+`", "in fn `<fn>`", sig)
    sig = re.sub(r"(?:inline )?fn `[A-Za-z0-9_]+`", "fn `<fn>`", sig)
    sig = re.sub(r"has \d+ branch/select splits", "has N branch/select splits", sig)
    sig = re.sub(r"from \d+ inequalities", "from N inequalities", sig)
    sig = re.sub(r"line \d+", "line N", sig)
    sig = re.sub(r":\d+\b", ":N", sig)
    sig = re.sub(r"pc \+0x[0-9a-fA-F]+", "pc +0xN", sig)
    sig = _bijective_vnorm(sig)
    sig = re.sub(r"\b\d{5,}\b", "BIG", sig)
    sig = re.sub(r"\s+", " ", sig).strip()
    return sig[:220]


def _cluster_id(category: str, signature: str) -> str:
    h = hashlib.sha256(f"{category}\n{signature}".encode("utf-8")).hexdigest()[:8]
    cat_slug = re.sub(r"[^a-z0-9]+", "_", (category or "other").lower()).strip("_")[:24]
    return f"{cat_slug}_{h}"


def _load_cell_files(run_dir: pathlib.Path) -> list[tuple[pathlib.Path, dict]]:
    out = []
    for jp in sorted(run_dir.glob("*.json")):
        if jp.name.startswith("results-") or jp.name in ("triage_dossier.json", "dispositions.json"):
            continue
        try:
            with jp.open("r", encoding="utf-8") as f:
                j = json.load(f)
        except Exception:
            continue
        if isinstance(j, dict) and isinstance(j.get("rounds"), list):
            out.append((jp, j))
    return out


def _read_text_limited(path: pathlib.Path, limit: int = 2400) -> str:
    if not path.is_file():
        return ""
    try:
        with path.open("r", encoding="utf-8", errors="replace") as f:
            return f.read(limit)
    except Exception:
        return ""


def _extract_loaded_files(cell: dict) -> list[str]:
    out: list[str] = []
    for ld in cell.get("experience_loads") or []:
        if isinstance(ld, dict) and isinstance(ld.get("loaded"), list):
            out.extend(str(x) for x in ld["loaded"])
        elif isinstance(ld, dict):
            fnm = ld.get("file") or ld.get("name")
            if fnm:
                out.append(str(fnm))
        elif ld:
            out.append(str(ld))
    return out


def compute_baseline_delta(results_json: pathlib.Path, baseline_json: pathlib.Path) -> dict:
    """Compute paired cell-flip and round-category deltas between two Crucible results JSONs."""
    with results_json.open("r", encoding="utf-8") as f:
        cur = json.load(f)
    with baseline_json.open("r", encoding="utf-8") as f:
        base = json.load(f)

    def _cell_map(rj: dict) -> dict[tuple[str, str, str, str], dict]:
        return {
            (str(c.get("task", "")), str(c.get("model", "")), str(c.get("target", "")), str(c.get("arm", ""))): c
            for c in (rj.get("cells") or [])
        }

    bm, cm = _cell_map(base), _cell_map(cur)
    shared = sorted(set(bm) & set(cm))
    pass_to_fail, fail_to_pass, both_pass = [], [], []
    base_cats: collections.Counter = collections.Counter()
    cur_cats: collections.Counter = collections.Counter()

    for key in shared:
        bc, cc = bm[key], cm[key]
        bok, cok = bool(bc.get("strict_pass")), bool(cc.get("strict_pass"))
        br = list(bc.get("round_categories") or [])
        cr = list(cc.get("round_categories") or [])
        for cat in br:
            base_cats[str(cat)] += 1
        for cat in cr:
            cur_cats[str(cat)] += 1
        rec = {
            "task": key[0], "model": _short_model(key[1]), "target": key[2], "arm": key[3],
            "baseline_rounds": br, "current_rounds": cr,
        }
        if bok and not cok:
            pass_to_fail.append(rec)
        elif not bok and cok:
            fail_to_pass.append(rec)
        elif bok and cok:
            both_pass.append(rec)

    cat_deltas = []
    for cat in sorted(set(base_cats) | set(cur_cats)):
        b_n, c_n = int(base_cats[cat]), int(cur_cats[cat])
        if b_n or c_n:
            cat_deltas.append({"category": cat, "baseline": b_n, "current": c_n, "delta": c_n - b_n})
    cat_deltas.sort(key=lambda x: (-abs(x["delta"]), x["category"]))

    return {
        "baseline_file": baseline_json.name,
        "current_file": results_json.name,
        "matched_cells": len(shared),
        "baseline_passes": sum(1 for k in shared if bm[k].get("strict_pass")),
        "current_passes": sum(1 for k in shared if cm[k].get("strict_pass")),
        "baseline_cost_usd": round(float(base.get("total_cost_usd") or 0.0), 4),
        "current_cost_usd": round(float(cur.get("total_cost_usd") or 0.0), 4),
        "baseline_wall_s": round(float(base.get("wall_s") or base.get("elapsed_s") or 0.0), 1),
        "current_wall_s": round(float(cur.get("wall_s") or cur.get("elapsed_s") or 0.0), 1),
        "pass_to_fail": pass_to_fail,
        "fail_to_pass": fail_to_pass,
        "both_pass": both_pass,
        "category_deltas": cat_deltas,
    }


def _repair_audit(cell_files):
    """Compare feedback within case and model. Access to notes is a block, not the treatment."""
    pairs = {}
    parent_counts = {}
    observed = {c['arm'] for _, c in cell_files}
    arms = next((a for a in run_suite.REPAIR_ARMS if observed.issubset(a)), None)
    if not arms:
        raise ValueError('mixed repair comparisons')
    # The first repair study predates the per-session input record.
    if any('repair' in c for _, c in cell_files):
        for path, cell in cell_files:
            record = cell.get('repair', {})
            if tuple(record.get('arms', ())) != arms:
                raise ValueError(f'{path.name}: inconsistent repair arms')
            if not record.get('source_b3') or not record.get('feedback_b3'):
                raise ValueError(f'{path.name}: missing repair digest')
    for path, cell in cell_files:
        key = (cell['task'], cell['model'], cell['target'])
        arm = cell['arm']
        pair = pairs.setdefault(key, {})
        if arm in pair:
            raise ValueError(f'{path.name}: wrong or duplicate feedback arm for {key}')
        pair[arm] = cell
        parent = cell.get('parent_task')
        if parent:
            counts = parent_counts.setdefault(parent, {'sessions': 0, 'passes': 0})
            counts['sessions'] += 1
            counts['passes'] += int(cell['strict_pass'])
    totals = collections.Counter()
    for key, pair in pairs.items():
        if len(pair) != 2:
            totals['incomplete'] += 1
            continue
        left, right = (pair[arm] for arm in arms)
        if 'repair' in left:
            a, b = left['repair'], right['repair']
            if a['source_b3'] != b['source_b3'] or a['feedback_b3'] == b['feedback_b3']:
                raise ValueError(f'{key}: expected the same source and different reports')
        for field in ('parent_task', 'expected_contract_id', 'experience_mode'):
            if not left.get(field) or left[field] != right.get(field):
                raise ValueError(f'{key}: repair pair differs or lacks {field}')
        mode = left['experience_mode']
        if mode not in ('self-load', 'prompt'):
            raise ValueError(f'{key}: invalid repair experience mode {mode}')
        totals[mode] += 1
        passed = [arm for arm, c in pair.items() if c['strict_pass']]
        if len(passed) == 1:
            totals[passed[0]] += 1
        else:
            totals['both' if passed else 'neither'] += 1
        if mode == 'self-load':
            for arm, c in pair.items():
                totals[arm + '_read'] += int(bool(_extract_loaded_files(c)))
            if _extract_loaded_files(left) != _extract_loaded_files(right):
                totals['different_reads'] += 1
    return {'repair_pairs': dict(totals), 'repair_arms': list(arms), 'parents': parent_counts}


def _other_target(target, files):
    other = {'x86_64':'arm64', 'arm64':'x86_64'}.get(target)
    return [f for f in files if other and re.search(rf"__{other}(?:_\d+)?\.",f)]


def extract_selfload_audit(cell_files: list[tuple[pathlib.Path, dict]]) -> dict:
    """Distinguish assigned access to notes from the files each session read."""
    if any('trial' in c for _, c in cell_files):
        cells = [c for _, c in cell_files]
        notes = collections.Counter()
        wrong = []
        for c in cells:
            files = _extract_loaded_files(c)
            if files:
                notes[c['trial']['workflow']] += 1
                bad = _other_target(c['target'],files)
                if bad:
                    wrong.append(dict(cell_id=c['cell_id'],target=c['target'],loaded=bad))
        return {'timed': run_suite.workshop.measure(cells), 'readers': dict(notes), 'wrong_target_loads':wrong}
    if any('repair' in c or (c.get('parent_task') and any(c.get('arm') in arms for arms in run_suite.REPAIR_ARMS))
           for _, c in cell_files):
        return _repair_audit(cell_files)
    by_arm_key: dict[tuple[str, str, str, str], dict] = {}
    for jp, j in cell_files:
        cid = j.get("cell_id") or jp.stem
        task = j.get("task") or cid.split("__")[0]
        model = j.get("model") or (cid.split("__")[1] if "__" in cid else "unknown")
        target = j.get("target") or (cid.split("__")[2] if len(cid.split("__")) > 2 else "unknown")
        arm = j.get("arm") or (cid.split("__")[3] if len(cid.split("__")) > 3 else "")
        by_arm_key[(task, model, target, arm)] = {
            "cell_id": cid, "task": task, "model": _short_model(model), "model_full": model,
            "target": target, "arm": arm,
            "strict_pass": bool(j.get("strict_pass")), "loaded": _extract_loaded_files(j),
            "total_s": round(float(j.get("total_api_s") or 0.0) + float(j.get("total_tool_s") or 0.0), 1),
            "wall_s": round(float(j.get("wall_elapsed_s") or (float(j.get("total_api_s") or 0.0) + float(j.get("total_tool_s") or 0.0))), 1),
        }

    sl_cells = [v for k, v in sorted(by_arm_key.items()) if k[3] == "exp_selfload"]
    if not sl_cells:
        return {}
    zero_load, wrong_target, skipped_notes, zero_load_prompt_passed = [], [], [], []
    faster_pairs, matched_pairs, prompt_passes, sl_passes = 0, 0, 0, 0
    prompt_s_list, sl_s_list, prompt_wall_list, sl_wall_list = [], [], [], []

    for c in sl_cells:
        loaded = c["loaded"]
        if not loaded:
            zero_load.append(c["cell_id"])
        if "field_notes.md" not in loaded:
            skipped_notes.append(c["cell_id"])
        bad = _other_target(c['target'],loaded)
        if bad:
            wrong_target.append({"cell_id": c["cell_id"], "target": c["target"], "loaded": bad})
        sl_passes += 1 if c["strict_pass"] else 0
        # Match against exp_prompt twin by full model ID (avoid short-name collisions across providers)
        twin = by_arm_key.get((c["task"], c["model_full"], c["target"], "exp_prompt"))
        if twin is not None:
            matched_pairs += 1
            prompt_passes += 1 if twin["strict_pass"] else 0
            prompt_s_list.append(twin["total_s"])
            sl_s_list.append(c["total_s"])
            prompt_wall_list.append(twin["wall_s"])
            sl_wall_list.append(c["wall_s"])
            if c["wall_s"] < twin["wall_s"]:
                faster_pairs += 1
            if twin["strict_pass"] and not c["strict_pass"] and not loaded:
                zero_load_prompt_passed.append(c["cell_id"])

    return {
        "n_selfload_cells": len(sl_cells),
        "selfload_passes": sl_passes,
        "matched_prompt_pairs": matched_pairs,
        "prompt_passes": prompt_passes,
        "selfload_faster_pairs": faster_pairs,
        "selfload_mean_s": round(statistics.mean(sl_s_list), 1) if sl_s_list else 0.0,
        "prompt_mean_s": round(statistics.mean(prompt_s_list), 1) if prompt_s_list else 0.0,
        "selfload_mean_wall_s": round(statistics.mean(sl_wall_list), 1) if sl_wall_list else 0.0,
        "prompt_mean_wall_s": round(statistics.mean(prompt_wall_list), 1) if prompt_wall_list else 0.0,
        "zero_load_cells": zero_load,
        "skipped_field_notes": skipped_notes,
        "wrong_target_loads": wrong_target,
        "zero_load_where_prompt_passed": zero_load_prompt_passed,
    }


def extract_postmortem_dossier(
    run_dir: pathlib.Path,
    results_json: pathlib.Path | None = None,
    baseline_json: pathlib.Path | None = None,
) -> dict:
    """Deterministically build 100%-coverage failure clusters, Step 5 meta/latency
    profiles, Step 9 passing-code anomalies, and required disposition items."""
    cell_files = _load_cell_files(run_dir)
    clusters_map, workshop_stops = {}, {}
    late_calls = []
    local_tools = []
    mt_buckets: dict[tuple[str, str], dict] = {}
    all_cells_meta: list[dict] = []
    all_round_rows: list[dict] = []
    native_anomalies: list[dict] = []
    passing_anomalies: list[dict] = []
    parity_mismatches: list[dict] = []
    length_truncations: list[dict] = []
    storage_stops = []
    turns = collections.defaultdict(collections.Counter)

    for jp, j in cell_files:
        cid = j.get("cell_id") or jp.stem
        task = j.get("task") or cid.split("__")[0]
        model = j.get("model") or (cid.split("__")[1] if "__" in cid else "unknown")
        target = j.get("target") or (cid.split("__")[2] if len(cid.split("__")) > 2 else "unknown")
        arm = j.get("arm") or (cid.split("__")[3] if len(cid.split("__")) > 3 else "")
        rounds = j.get("rounds") or []
        strict_pass = bool(j.get("strict_pass"))
        raw_pr = j.get("passing_rounds")
        if isinstance(raw_pr, list):
            passing_rounds = [int(x) for x in raw_pr]
        elif raw_pr:
            br = j.get("best_round") or j.get("rounds_to_pass")
            passing_rounds = [int(br)] if br else [int(r.get("round") or (i + 1)) for i, r in enumerate(rounds) if r.get("stage") == "passed" or r.get("category") == "pass"]
        else:
            passing_rounds = []
        verify2_pass = j.get("verify2_pass")
        native_status = j.get("native_status") or "not_run"
        native_detail = str(j.get("native_detail") or "")
        total_api = float(j.get("total_api_s") or sum(float(r.get("api_s") or 0.0) for r in rounds))
        total_tool = float(j.get("total_tool_s") or sum(float(r.get("tool_s") or 0.0) for r in rounds))
        total_cost = float(j.get("total_cost_usd") or j.get("cost_usd") or sum(float(r.get("cost_usd") or 0.0) for r in rounds))
        loads = list(j.get("experience_loads") or [])
        local = [a for a in j.get('actions', []) if a['op'] != 'SUBMIT']

        def collect(table, event, category, pos, tag, diagnostic, final=False):
            sig = normalize_diag_signature(category, diagnostic, event.get('selected'), event.get('stop_cause'))
            key = category, sig
            if key not in table:
                table[key] = dict(cluster_id=_cluster_id(category, sig), category=category, signature=sig,
                    count=0, final_round_count=0, tasks=collections.Counter(), models=collections.Counter(),
                    targets=collections.Counter(), search_limits=0, examples=[])
            group = table[key]
            group['count'] += 1
            group['search_limits'] += int(event.get('stop_cause')=='search_limit')
            group['final_round_count'] += int(final)
            group['tasks'][task] += 1
            group['models'][_short_model(model)] += 1
            group['targets'][target] += 1
            if len(group['examples']) >= 3 and (not final or any(x['is_final'] for x in group['examples'])):
                return
            example = dict(cell_id=cid, round=pos, is_final=final, head=diagnostic.strip()[:360])
            for field, suffix in [('ode_file', 'ode'), ('diag_file', 'diag.txt')]:
                path = run_dir / f'{jp.stem}.{tag}.{suffix}'
                example[field] = path.name if path.is_file() else ''
            if len(group['examples']) < 3:
                group['examples'].append(example)
            else:
                group['examples'][-1] = example

        # A SUBMIT already has a round. Its API charge belongs there once.
        if 'trial' in j:
            flow = j['trial']['workflow']
            late = j.get('late_reply')
            if late:
                window = j['trial']['window_s'] * run_suite.workshop.NS
                end = late['elapsed_ns']
                late_calls.append(dict(cell_id=cid,api_s=late.get('api_s'),
                    over_ns=max(0,end-window),finish=late.get('finish_reason')))
                if late.get('finish_reason') == 'length':
                    length_truncations.append(dict(cell_id=cid,round='late_reply',category='late_token_limit',
                        prompt_tokens=late.get('prompt_tokens'),completion_tokens=late.get('completion_tokens'),
                        api_s=late.get('api_s')))
            # A helper disagreement is still a reader mismatch even if no
            # whole program was ever submitted. Keep its Workshop action ID.
            for i, action in enumerate(j.get('actions', []), 1):
                if action['op'] != 'SUBMIT':
                    step = f'w{i}'
                    if action.get('finish_reason') == 'length':
                        length_truncations.append(dict(cell_id=cid, round=step, category='local_token_limit',
                            prompt_tokens=action.get('prompt_tokens'), completion_tokens=action.get('completion_tokens'),
                            api_s=action.get('api_s')))
                    if action.get('tool_s'):
                        local_tools.append(dict(cell_id=cid,step=step,op=action['op'],
                            tool_s=action['tool_s'], queue_s=action.get('queue_s'),
                            forecast_s=action.get('forecast_s')))
                    # A repeat is a reference to an earlier report, not another stop.
                    status = action.get('result')
                    if status in ('stopped','rejected','needs bodies'):
                        diag = (_read_text_limited(run_dir / f'{jp.stem}.{step}.diag.txt',16384)
                                or action.get('reason') or status)
                        if action.get('stop_cause')=='workspace_storage' or run_suite.storage_failure(diag):
                            storage_stops.append((cid,step))
                        if status=='stopped':
                            category = run_suite.classify_failure('pack', diag, action.get('rc'), action.get('selected'))
                        else:
                            category = 'invalid_action' if status=='rejected' else 'needs_bodies'
                        collect(workshop_stops,action,category,step,step,diag)
                readers = action.get('verifiers', {})
                if action.get('stop_cause') == 'verifier_disagreement':
                    parity_mismatches.append(dict(cell_id=cid, round=f'w{i}',
                        odeverify_ok=readers.get('odeverify', {}).get('ok'),
                        verify2_ok=readers.get('verify2', {}).get('ok')))
            events = [('note', a) for a in loads] + [('action', a) for a in local]
            events += [('infrastructure' if r.get('stage') == 'api_error' else 'submission', r) for r in rounds]
            events += [(k, j[k]) for k in ('late_reply', 'stop_reply') if j.get(k)]
            for kind, event in events:
                bucket = turns[(flow, kind)]
                bucket['count'] += 1
                if event.get('op') == 'INVALID':
                    bucket['invalid'] += 1
                if event.get('finish_reason') == 'length':
                    bucket['length'] += 1
                for metric in ('api_s', 'tool_s', 'prompt_tokens', 'completion_tokens', 'cached_tokens', 'cost_usd'):
                    if event.get(metric) is not None:
                        bucket[metric] += event[metric]
                        bucket[metric + '_n'] += 1

        wall_s = _wall_elapsed_s(j)
        # Session tool time includes the parallel audit phase once, including
        # both slot waits. Only local/pack queues and native time remain.
        tool_queue = sum(r.get('pack_queue_s') or 0 for r in rounds) + sum(a.get('queue_s') or 0 for a in local)
        native = [r['native_s'] for r in rounds if r.get('native_s') is not None]
        native_sum = sum(native) if native else j.get('native_s')
        acct_s = round(total_api + total_tool + tool_queue + (native_sum or 0), 3)
        cmeta = {
            "cell_id": cid, "task": task, "model": model, "target": target, "arm": arm,
            "strict_pass": strict_pass, "passing_rounds": passing_rounds,
            "verify2_pass": verify2_pass, "native_status": native_status,
            "native_detail": native_detail[:200], "stopped_reason": j.get("stopped_reason") or "",
            "rounds": len(rounds), "loads": len(loads),
            'seat_queue_s': j.get('queue_wait_s'), 'late_pass': j.get('late_pass', False),
            'local_s': round(sum(a.get('tool_s') or 0 for a in local), 3),
            'pack_s': round(sum(r.get('pack_exec_s') or 0 for r in rounds), 3),
            'tool_queue_s': tool_queue,
            'audit_phase_s': sum(r['audit_phase_s'] for r in rounds if 'audit_phase_s' in r)
                             if any('audit_phase_s' in r for r in rounds) else None,
            'native_s': native_sum,
            "api_s": round(total_api, 2), "tool_s": round(total_tool, 2),
            "accounted_s": acct_s, "wall_elapsed_s": wall_s,
            "total_s": round(wall_s if wall_s is not None else acct_s, 2), "cost_usd": round(total_cost, 4),
        }
        all_cells_meta.append(cmeta)

        if (strict_pass or passing_rounds) and verify2_pass is False:
            parity_mismatches.append({"cell_id": cid, "round": "cell", "odeverify_ok": True, "verify2_ok": False})
        if (strict_pass or passing_rounds or verify2_pass is True) and native_status != "pass":
            native_anomalies.append({
                "cell_id": cid, "task": task, "model": _short_model(model), "target": target, "arm": arm,
                "passing_rounds": passing_rounds, "verify2_pass": verify2_pass,
                "native_status": native_status, "native_detail": native_detail[:240],
            })
        if strict_pass or passing_rounds:
            fm = j.get("final_metrics") or {}
            best_r = j.get("best_round") or (passing_rounds[-1] if passing_rounds else len(rounds))
            best_round_obj = next((r for r in rounds if int(r.get("round") or 0) == int(best_r)), {})
            nat_s = fm.get("native_s") if fm.get("native_s") is not None else best_round_obj.get("native_s")
            passing_anomalies.append({
                "cell_id": cid, "task": task, "model": _short_model(model), "target": target, "arm": arm,
                "pass_round": best_r, "cost_usd": round(total_cost, 4), 'late_pass': j.get('late_pass', False),
                "functions": fm.get("functions"), "instructions": fm.get("instructions"),
                "code_bytes": fm.get("code_bytes"), "proof_bytes": fm.get("proof_bytes"),
                "audit_s": fm.get("audit_s"), "pack_s": fm.get("pack_s"),
                "native_s": round(float(nat_s), 3) if nat_s is not None else None,
                "native_status": native_status, "native_detail": native_detail[:180],
                "ode_file": f"{jp.stem}.r{best_r}.ode",
            })

        bkey = (_short_model(model), task)
        bk = mt_buckets.setdefault(bkey, {
            "model": _short_model(model), "task": task, "n_cells": 0, "n_rounds": 0, "passes": 0,
            "cost_usd": 0.0, "cell_api": [], "cell_tool": [], "round_api": [], "round_tool": [],
            "prompt_by_r": collections.defaultdict(list), "comp_toks": [],
            "finish_reasons": collections.Counter(), "loads_by_file": collections.Counter(),
        })
        bk["n_cells"] += 1
        bk["n_rounds"] += len(rounds)
        bk["passes"] += 1 if strict_pass else 0
        bk["cost_usd"] += total_cost
        bk["cell_api"].append(total_api)
        bk["cell_tool"].append(total_tool)
        bk['loads_by_file'].update(_extract_loaded_files(j))

        for idx, r in enumerate(rounds):
            rnum = int(r.get("round") or (idx + 1))
            r_api = float(r.get("api_s") or 0.0)
            r_tool = float(r.get("tool_s") or 0.0)
            ptok = int(r.get("prompt_tokens") or 0)
            ctok = int(r.get("completion_tokens") or 0)
            frea = str(r.get("finish_reason") or "unknown")
            cat = str(r.get("category") or r.get("failure_kind") or ("pass" if r.get("strict_pass") else "unknown"))
            v1_ok = r.get("odeverify_ok")
            if v1_ok is None and r.get("audit_rc") is not None:
                v1_ok = (r.get("audit_rc") == 0)
            v2_ok = r.get("verify2_ok") if r.get("verify2_ok") is not None else r.get("verify2_pass")
            if v1_ok is not None and v2_ok is not None and bool(v1_ok) != bool(v2_ok):
                parity_mismatches.append({"cell_id": cid, "round": rnum, "odeverify_ok": v1_ok, "verify2_ok": v2_ok})
            if r.get('api_s') is not None:
                bk['round_api'].append(r_api)
            if r.get('tool_s') is not None:
                bk['round_tool'].append(r_tool)
            if ptok > 0:
                bk["prompt_by_r"][rnum].append(ptok)
            if ctok > 0:
                bk["comp_toks"].append(ctok)
            bk["finish_reasons"][frea] += 1
            path_s = r_api + r_tool + sum(r.get(k) or 0 for k in ('pack_queue_s','audit_phase_s','native_s'))
            all_round_rows.append({
                "cell_id": cid, "round": rnum, "api_s": round(r_api, 2), "tool_s": round(r_tool, 2),
                'path_s': round(path_s,3), 'pack_queue_s': r.get('pack_queue_s'), 'native_s': r.get('native_s'),
                'audit_phase_s': r.get('audit_phase_s'), 'lean_queue_s': r.get('lean_queue_s'),
                'rust_queue_s': r.get('rust_queue_s'),
                "prompt_tokens": ptok, "completion_tokens": ctok, "finish_reason": frea, "category": cat,
                "stop_cause": r.get('stop_cause'),
            })
            if frea == "length" or cat.startswith("output_token_limit"):
                length_truncations.append({
                    "cell_id": cid, "round": rnum, "category": cat,
                    "prompt_tokens": ptok, "completion_tokens": ctok, "api_s": round(r_api, 2),
                })
            is_pass_round = (cat == "pass" or r.get("stage") == "passed" or rnum in passing_rounds)
            if is_pass_round:
                continue
            diag_file = run_dir / f"{jp.stem}.r{rnum}.diag.txt"
            # Prefer full saved `.diag.txt` over 600-char truncated JSON `diagnostic_head` so signatures never clip mid-line.
            diag_txt = _read_text_limited(diag_file, 4000) or str(r.get("diagnostic_head") or "")
            if r.get('stop_cause') == 'workspace_storage' or run_suite.storage_failure(diag_txt):
                storage_stops.append((cid,f'r{rnum}'))
            if cat == 'api_error' and not diag_txt:
                kind = r.get('provider_error') or run_suite.provider_error_kind(r.get('error') or '')
                diag_txt = f'provider: {kind}'
            collect(clusters_map,r,cat,rnum,f'r{rnum}',diag_txt,idx==len(rounds)-1 and not strict_pass)

    def ranked(table):
        return sorted(table.values(),key=lambda c: (-c['final_round_count'], -c['count'], c['cluster_id']))
    clusters, local_clusters = ranked(clusters_map), ranked(workshop_stops)

    by_mt = []
    for (_m, _t), bk in sorted(mt_buckets.items()):
        by_mt.append({
            "model": bk["model"], "task": bk["task"], "n_cells": bk["n_cells"],
            "n_rounds": bk["n_rounds"], "passes": bk["passes"], "cost_usd": round(bk["cost_usd"], 4),
            "api_s_mean_cell": round(statistics.mean(bk["cell_api"]), 1) if bk["cell_api"] else 0.0,
            'api_samples': len(bk['round_api']), 'tool_samples': len(bk['round_tool']),
            "api_s_p50_round": _percentile(bk["round_api"], 50),
            "api_s_p95_round": _percentile(bk["round_api"], 95),
            "api_s_max_round": round(max(bk["round_api"]), 1) if bk["round_api"] else 0.0,
            "tool_s_mean_cell": round(statistics.mean(bk["cell_tool"]), 1) if bk["cell_tool"] else 0.0,
            "tool_s_max_round": round(max(bk["round_tool"]), 1) if bk["round_tool"] else 0.0,
            "prompt_tokens_by_round": {
                f"R{rn}": int(round(statistics.mean(vs))) for rn, vs in sorted(bk["prompt_by_r"].items())
            },
            "prompt_counts_by_round": {
                f"R{rn}": len(vs) for rn, vs in sorted(bk["prompt_by_r"].items())
            },
            "completion_tokens_mean": int(round(statistics.mean(bk["comp_toks"]))) if bk["comp_toks"] else 0,
            "completion_tokens_max": max(bk["comp_toks"]) if bk["comp_toks"] else 0,
            "finish_reasons": dict(bk["finish_reasons"]),
            "selfload_files": dict(bk["loads_by_file"].most_common(10)),
        })

    stragglers_cells = sorted(all_cells_meta, key=lambda x: -x["total_s"])[:8]
    stragglers_rounds = sorted(all_round_rows, key=lambda x: -(x["api_s"] + x["tool_s"]))[:8]
    median_cell_s = statistics.median([c["total_s"] for c in all_cells_meta]) if all_cells_meta else 0.0

    required_dispositions = []
    for cl in clusters + local_clusters:
        local_stop = isinstance(cl['examples'][0]['round'],str)
        if cl["count"] >= 2 or cl["final_round_count"] >= 1 or cl["category"] in (
            "other", "output_token_limit", "output_token_limit_partial"
        ) or cl['search_limits']:
            required_dispositions.append({
                "id": ('local:' if local_stop else 'cluster:') + cl['cluster_id'],
                "kind": "local_stop" if local_stop else "failure_cluster",
                "category": cl["category"],
                "count": cl["count"],
                "final_round_count": cl["final_round_count"],
                "summary": cl["signature"],
                "examples": [f"{e['cell_id']}.{'' if local_stop else 'r'}{e['round']}" for e in cl["examples"]],
                "status": "open", "note": "", "commit": "", "proposal_path": "",
            })
    for cid,step in storage_stops:
        required_dispositions.append(dict(id=f'storage:{cid}_{step}', kind='workspace_storage',
            category='workspace_storage', count=1, final_round_count=0, examples=[f'{cid}.{step}'],
            summary='Working file could not be written', status='open', note='', commit='', proposal_path=''))
    for t in length_truncations:
        if t['category'] == 'local_token_limit':
            cid,step = t['cell_id'],t['round']
            required_dispositions.append(dict(id=f'length:{cid}_{step}', kind='local_token_limit',
                category=t['category'], count=1, final_round_count=0, examples=[f'{cid}.{step}'],
                summary='Token limit before a local action', status='open', note='', commit='', proposal_path=''))
    for na in native_anomalies:
        required_dispositions.append({
            "id": f"native:{na['cell_id']}", "kind": "native_anomaly", "category": "native_anomaly",
            "count": 1, "final_round_count": 1,
            "summary": f"{na['cell_id']} verify2={na['verify2_pass']} native={na['native_status']}: {na['native_detail'][:120]}",
            "examples": [na["cell_id"]], "status": "open", "note": "", "commit": "", "proposal_path": "",
        })
    for pm in parity_mismatches:
        step = f"r{pm['round']}" if isinstance(pm['round'], int) else pm['round']
        required_dispositions.append({
            "id": f"parity:{pm['cell_id']}_{step}", "kind": "parity_mismatch", "category": "parity_mismatch",
            "count": 1, "final_round_count": 1, "summary": json.dumps(pm),
            "examples": [pm["cell_id"]], "status": "open", "note": "", "commit": "", "proposal_path": "",
        })
    if len(all_cells_meta) >= 4 and median_cell_s > 0:
        for sc in stragglers_cells:
            if sc["total_s"] >= 1.8 * median_cell_s:
                required_dispositions.append({
                    "id": f"straggler:{sc['cell_id']}", "kind": "straggler", "category": "meta_speedup",
                    "count": sc["rounds"], "final_round_count": 0,
                    "summary": f"{sc['cell_id']} total={sc['total_s']}s (api={sc['api_s']}s, tool={sc['tool_s']}s; median={median_cell_s:.1f}s)",
                    "examples": [sc["cell_id"]], "status": "open", "note": "", "commit": "", "proposal_path": "",
                })

    selfload_audit = extract_selfload_audit(cell_files)
    res_p = results_json
    if res_p is None:
        cands = sorted(run_dir.glob("results-*.json"))
        res_p = cands[0] if cands else None
    if res_p and res_p.is_file():
        with res_p.open(encoding='utf-8') as f:
            score = json.load(f)
        if score.get('status') == 'complete':
            # A missing or mislabeled record must not make a failure disappear.
            def identity(cell, rounds):
                return (cell['task'], cell['model'], cell['target'], cell.get('arm') or '',
                        bool(cell.get('strict_pass')), cell[rounds])
            saved = collections.Counter(identity(c,'rounds') for c in all_cells_meta)
            scored = collections.Counter(identity(c,'rounds_used') for c in score['cells'])
            if saved != scored or sum(saved.values()) != score['total_cells']:
                raise ValueError('session records do not match the complete score')
    baseline_delta = (
        compute_baseline_delta(res_p, baseline_json)
        if (baseline_json is not None and res_p is not None and baseline_json.is_file() and res_p.is_file())
        else None
    )
    if baseline_delta:
        for cd in baseline_delta["category_deltas"]:
            if cd["category"] not in ("passed", "pass") and cd["delta"] >= 5:
                required_dispositions.append({
                    "id": f"surge:{cd['category']}", "kind": "category_surge", "category": cd["category"],
                    "count": cd["current"], "final_round_count": 0,
                    "summary": f"{cd['category']} jumped {cd['baseline']} -> {cd['current']} ({cd['delta']:+d}) vs {baseline_delta['baseline_file']}",
                    "examples": [baseline_delta["baseline_file"]], "status": "open", "note": "", "commit": "", "proposal_path": "",
                })
    for cid in (selfload_audit.get("zero_load_where_prompt_passed") or []):
        required_dispositions.append({
            "id": f"selfload_zero:{cid}", "kind": "selfload_zero_load", "category": "meta_selfload",
            "count": 1, "final_round_count": 1,
            "summary": f"{cid} loaded 0 experience files while its matched exp_prompt twin passed",
            "examples": [cid], "status": "open", "note": "", "commit": "", "proposal_path": "",
        })

    return {
        "run_dir": str(run_dir),
        "n_cells": len(all_cells_meta),
        "cells": all_cells_meta,
        "n_rounds": len(all_round_rows),
        "n_failing_rounds": sum(cl["count"] for cl in clusters),
        "n_clusters": len(clusters),
        "stop_causes": dict(collections.Counter(r['stop_cause'] for r in all_round_rows if r['stop_cause'])),
        "median_cell_total_s": round(median_cell_s, 1),
        "baseline_delta": baseline_delta,
        "selfload_audit": selfload_audit,
        "failure_clusters": clusters,
        "local_clusters": local_clusters,
        "meta_profile": {
            'late_calls': late_calls,
            'slowest_local_tools': sorted(local_tools,key=lambda a:-a['tool_s'])[:8],
            'turns': [dict(flow=flow, kind=kind, **values) for (flow, kind), values in sorted(turns.items())],
            "by_model_task": by_mt,
            "stragglers_cells": stragglers_cells,
            "stragglers_rounds": stragglers_rounds,
            'full_path_rounds': sorted(all_round_rows,key=lambda x:-x['path_s'])[:8],
            'storage_stops': [f'{cid}.{step}' for cid,step in storage_stops],
            "length_truncations": length_truncations,
        },
        "native_anomalies": native_anomalies,
        "parity_mismatches": parity_mismatches,
        "passing_anomalies": passing_anomalies,
        "required_dispositions": required_dispositions,
    }


def format_baseline_delta_markdown(bd: dict) -> str:
    if not bd:
        return ""
    lines = [
        f"### Paired Baseline Delta (`{bd['baseline_file']}` -> `{bd['current_file']}`)",
        f"- **Matched cells:** {bd['matched_cells']} | **Strict passes:** {bd['baseline_passes']} -> **{bd['current_passes']}** "
        f"({bd['current_passes'] - bd['baseline_passes']:+d}) | "
        f"**Spend:** `${bd['baseline_cost_usd']:.2f}` -> `${bd['current_cost_usd']:.2f}`",
    ]
    if bd["fail_to_pass"]:
        lines.append("- **FAIL -> PASS flips:** " + ", ".join(
            f"`{r['task']}`/{r['model']}/{r['target']}/{r['arm']}" for r in bd["fail_to_pass"]
        ))
    if bd["pass_to_fail"]:
        lines.append("- **PASS -> FAIL flips:**")
        for r in bd["pass_to_fail"]:
            lines.append(
                f"  - `{r['task']}` `{r['model']}` `{r['target']}` `{r['arm']}`: "
                f"`{r['baseline_rounds']}` -> `{r['current_rounds']}`"
            )
    if bd["both_pass"]:
        lines.append("- **Passing in both:** " + ", ".join(
            f"`{r['task']}`/{r['model']}/{r['target']}/{r['arm']}" for r in bd["both_pass"]
        ))
    lines += [
        "",
        "| Failure / Round Category | Baseline | Current | Delta |",
        "| --- | ---: | ---: | ---: |",
    ]
    for cd in bd["category_deltas"]:
        if cd["baseline"] > 0 or cd["current"] > 0:
            lines.append(f"| `{cd['category']}` | {cd['baseline']} | {cd['current']} | **{cd['delta']:+d}** |")
    return "\n".join(lines) + "\n"


def format_selfload_audit_markdown(sa: dict) -> str:
    if not sa:
        return ""
    if 'timed' in sa:
        readers = collections.Counter(sa['readers'])
        groups = run_suite.workshop.workflows(sa['timed'])
        text = ', '.join(f"{'Workshop' if k == 'workshop' else k} {readers[k]}" for k in groups)
        wrong = ''.join(f"{item['cell_id']} read opposite-ISA files: {', '.join(item['loaded'])}.\n"
                        for item in sa.get('wrong_target_loads',[]))
        return (run_suite.workshop.format_score(sa['timed']) + '\n\n'
                f"Sessions reading notes from the index: {text}. Note access was matched; reads were choices.\n"+wrong)
    if 'repair_pairs' in sa:
        t = collections.Counter(sa['repair_pairs'])
        a, b = sa.get('repair_arms', ('old', 'new'))
        parents = ', '.join(f"`{name}` {v['passes']}/{v['sessions']}" for name, v in sorted(sa.get('parents', {}).items()))
        return (
            '### Matched feedback and access to notes\n\n'
            f"- **Strict passes by pair:** both {t['both']}, {a} only {t[a]}, {b} only {t[b]}, "
            f"neither {t['neither']}. Incomplete pairs: {t['incomplete']}.\n"
            f"- **Note delivery:** {t['prompt']} pairs with notes inline and {t['self-load']} with an index. "
            f"Of the latter, {t[a + '_read']} {a} and {t[b + '_read']} {b} sessions read files. "
            f"The files read differed in {t['different_reads']} pairs. Reads occur after assignment.\n"
            + (f'- **Strict passes by parent task:** {parents}.\n' if parents else '')
        )
    lines = [
        "### Self-Load Experience Audit (`exp_selfload` vs `exp_prompt`)",
        f"- **Matched pairs:** {sa['matched_prompt_pairs']} | "
        f"**Passes:** `exp_selfload` {sa['selfload_passes']}/{sa['n_selfload_cells']} vs `exp_prompt` {sa['prompt_passes']}/{sa['matched_prompt_pairs']} | "
        f"**Latency:** `exp_selfload` faster on {sa['selfload_faster_pairs']}/{sa['matched_prompt_pairs']} pairs by active wall time "
        f"(API+tool mean: {sa['selfload_mean_s']}s vs {sa['prompt_mean_s']}s)",
        f"- **No LOAD turns issued:** {len(sa['zero_load_cells'])}/{sa['n_selfload_cells']}"
        + (f" ({', '.join(f'`{c}`' for c in sa['zero_load_cells'])})" if sa["zero_load_cells"] else ""),
        f"- **Skipped `field_notes.md`:** {len(sa['skipped_field_notes'])}/{sa['n_selfload_cells']}",
    ]
    if sa["zero_load_where_prompt_passed"]:
        lines.append(
            "- **Zero-load where `exp_prompt` twin PASSED:** "
            + ", ".join(f"`{c}`" for c in sa["zero_load_where_prompt_passed"])
        )
    if sa["wrong_target_loads"]:
        lines.append(
            f"- **Opposite-ISA example loads ({len(sa['wrong_target_loads'])}):** "
            + ", ".join(f"`{w['cell_id']}` loaded {w['loaded']}" for w in sa["wrong_target_loads"][:6])
        )
    return "\n".join(lines) + "\n"


def local_summary(dossier, max_clusters):
    """Keep the Workshop evidence identical in triage and the review packets."""
    lines = []
    if dossier['meta_profile'].get('slowest_local_tools'):
        lines += ['', '### Longest local tools (forecast, if any, is included in tool time)']
        for a in dossier['meta_profile']['slowest_local_tools']:
            lines.append(f"- {a['cell_id']}.{a['step']} {a['op']}: tool {a['tool_s']} s, "
                         f"queue {a['queue_s']}, forecast {a['forecast_s']}")
    if dossier['meta_profile'].get('late_calls'):
        lines += ['', '### Replies after the window (never applied)']
        for call in dossier['meta_profile']['late_calls']:
            lines.append(f"- {call['cell_id']}: API {call['api_s']} s, "
                         f"{call['over_ns']/run_suite.workshop.NS:.3f} s past the window, {call['finish']}")
    local = dossier.get('local_clusters') or []
    if local:
        n = sum(cl['count'] for cl in local)
        lines += ['', f'### Workshop: {n} local stops in {len(local)} clusters, separate from submissions',
                  'Use .wN.ode and .wN.diag.txt for local tools; rejected edits have no saved source. '
                  'At a search limit the question is a sample, not a missing premise.']
        for i,cl in enumerate(local):
            if i >= max_clusters and cl['category'] != 'other':
                continue
            first = cl['examples'][0]
            lines.append(f"- {cl['count']} {cl['cluster_id']} {first['cell_id']}.{first['round']}: {cl['signature']}")
    return lines


def format_dossier_markdown(dossier: dict, max_clusters: int = 40, *, view='all') -> str:
    """Format the deterministic full-coverage dossier as compact markdown for sub-agents."""
    run_p = pathlib.Path(dossier["run_dir"])
    has_run_log = (run_p / "run.log").is_file() or (run_p.parent / "run.log").is_file()
    lines = [
        f"# Crucible Post-Mortem Dossier: `{run_p.name}`",
        "",
        f"- **Cells:** {dossier['n_cells']} | **Total rounds:** {dossier['n_rounds']} | "
        f"**Failing rounds:** {dossier['n_failing_rounds']} across **{dossier['n_clusters']}** clusters | "
        f"**Median cell total:** {dossier['median_cell_total_s']} s | "
        f"**Required dispositions:** {len(dossier['required_dispositions'])} | "
        f"**`run.log`:** {'available' if has_run_log else 'absent'}",
        "",
    ]
    if dossier.get('stop_causes'):
        lines += ['- **Recorded pack stops (separate from request categories):** ' + ', '.join(
            f'`{k}`: {v}' for k, v in sorted(dossier['stop_causes'].items())), '']
    if dossier.get("baseline_delta"):
        lines += [format_baseline_delta_markdown(dossier["baseline_delta"]).rstrip(), ""]
    if dossier.get("selfload_audit"):
        lines += [format_selfload_audit_markdown(dossier["selfload_audit"]).rstrip(), ""]
    turns = dossier['meta_profile'].get('turns')
    if turns:
        lines += ['### Model turns by workflow', '',
                  'Local actions exclude SUBMIT. A dash means missing data, not zero time. Length counts known token-limit replies.', '',
                  '| Workflow | Turn | Count | API s | Invalid | Length |', '| --- | --- | ---: | ---: | ---: | ---: |']
        for row in turns:
            api = f"{row['api_s']:.2f}" if row.get('api_s_n') == row['count'] else '—'
            lines.append(f"| {row['flow']} | {row['kind']} | {row['count']} | {api} | {row.get('invalid', 0)} | {row.get('length', 0)} |")
        lines.append('')
    if view in ('all','meta'):
        lines += [
            "## A. Step 5 Meta / Latency / Token Profile (by Model x Task)",
            'Cell totals cover all turns. Round percentiles and token counts cover recorded submission rounds only.', '',
            "| Model | Task | Pass | $ | API/cell | API p50/p95/max (r) | Tool/cell (max r) | Prompt by round | Comp mean/max | Finish |",
            "| --- | --- | ---: | ---: | ---: | --- | --- | --- | --- | --- |",
        ]
        for mt in dossier["meta_profile"]["by_model_task"]:
            pr = mt["prompt_tokens_by_round"]
            pc = mt.get("prompt_counts_by_round") or {}
            def _fmt_pr(k):
                n_k = pc.get(k)
                return f"{pr[k]}(n={n_k})" if (n_k is not None and n_k != mt["n_cells"]) else str(pr[k])
            p_s = "->".join(_fmt_pr(k) for k in sorted(pr.keys(), key=lambda x: int(x[1:]))) if pr else "-"
            fr_s = ", ".join(f"{k}:{v}" for k, v in sorted(mt["finish_reasons"].items()))
            n_api = mt.get('api_samples', mt.get('n_rounds'))
            n_tool = mt.get('tool_samples', mt.get('n_rounds'))
            api = f"{mt['api_s_p50_round']}/{mt['api_s_p95_round']}/{mt['api_s_max_round']}s" if n_api else '—'
            tool = f"{mt['tool_s_max_round']}s" if n_tool else '—'
            lines.append(
                f"| `{mt['model']}` | `{mt['task']}` | {mt['passes']}/{mt['n_cells']} | ${mt['cost_usd']:.2f} | "
                f"{mt['api_s_mean_cell']}s | {api} (n={n_api}) | "
                f"{mt['tool_s_mean_cell']}s ({tool}; n={n_tool}) | {p_s} | "
                f"{mt['completion_tokens_mean']}/{mt['completion_tokens_max']} | {fr_s} |"
            )
        lines += ['', '### Slowest cells (wall time or the sum of recorded phases)',
                  'Tool time includes parallel audits. Native execution and local or pack queues count separately.']
        for sc in dossier["meta_profile"]["stragglers_cells"]:
            w_s = f"wall={sc['wall_elapsed_s']}s, " if sc.get("wall_elapsed_s") is not None else ""
            if sc.get('seat_queue_s') is not None:
                w_s += (f"seat wait outside clock={sc['seat_queue_s']}s, local={sc['local_s']}s, pack={sc['pack_s']}s, "
                        f"tool queue={sc['tool_queue_s']:.3f}s, audits in parallel={sc['audit_phase_s']}, native={sc['native_s']}, ")
            lines.append(
                f"- `{sc['cell_id']}`: {w_s}accounted={sc['accounted_s']}s (api={sc['api_s']}s, tool={sc['tool_s']}s), "
                f"cost=${sc['cost_usd']:.3f}, rounds={sc['rounds']}, pass={sc['strict_pass']}, native={sc['native_status']}"
            )
        if dossier["meta_profile"].get("stragglers_rounds"):
            lines += ["", "### Slowest Rounds (top 6 by api+tool)"]
            for sr in dossier["meta_profile"]["stragglers_rounds"][:6]:
                lines.append(
                    f"- `{sr['cell_id']}.r{sr['round']}`: api={sr['api_s']}s, tool={sr['tool_s']}s, "
                    f"ptok={sr['prompt_tokens']}, ctok={sr['completion_tokens']}, "
                    f"finish={sr['finish_reason']}, cat=`{sr['category']}`"
                )
        if dossier['meta_profile'].get('full_path_rounds'):
            lines += ['', '### Longest submission paths (sum of recorded phases, seconds)',
                      'The two audit queues are inside the elapsed audit phase, not extra charges.']
            for r in dossier['meta_profile']['full_path_rounds']:
                lines.append(f"- `{r['cell_id']}.r{r['round']}`: {r['path_s']} (API {r['api_s']}, pack {r['tool_s']}, "
                             f"wait {r['pack_queue_s']}, audits {r['audit_phase_s']}, queues {r['lean_queue_s']}/"
                             f"{r['rust_queue_s']}, native {r['native_s']})")
    lines += local_summary(dossier, max_clusters)
    if dossier['meta_profile'].get('storage_stops'):
        lines += ['', '### Working storage failures', *['- `'+s+'`' for s in dossier['meta_profile']['storage_stops']]]
    if dossier["meta_profile"]["length_truncations"]:
        lines += ["", f"### Length / Token-Limit Truncations ({len(dossier['meta_profile']['length_truncations'])})"]
        for lt in dossier["meta_profile"]["length_truncations"]:
            step = f"r{lt['round']}" if isinstance(lt['round'],int) else lt['round']
            lines.append(
                f"- `{lt['cell_id']}.{step}`: cat=`{lt['category']}`, "
                f"ptok={lt['prompt_tokens']}, ctok={lt['completion_tokens']}, api={lt['api_s']}s"
            )
    if dossier["native_anomalies"]:
        lines += ["", "### Native / Relay Anomalies"]
        for na in dossier["native_anomalies"]:
            lines.append(f"- `{na['cell_id']}`: verify2={na['verify2_pass']}, native={na['native_status']} ({na['native_detail']})")
    if view in ('all','language'):
        lines += ["", "## B. Passing Cells & Code Size / Efficiency (Step 9)"]
        lines.append('Native time covers the harness and any relay. Relative comparisons are within task and target.')
        native_groups = collections.defaultdict(list)
        for pa in dossier['passing_anomalies']:
            if pa.get('native_s') is not None:
                native_groups[pa.get('task'), pa.get('target')].append(pa['native_s'])
        for pa in dossier["passing_anomalies"]:
            times = native_groups[pa.get('task'), pa.get('target')]
            nat_med = statistics.median(times) if times else None
            ns = pa.get("native_s")
            ns_s = f", native_s={ns}s" if ns is not None else ""
            if ns is not None and nat_med is not None and (ns >= 45.0 or (nat_med > 0 and ns >= 3.0 * nat_med)):
                ns_s += " [OUTLIER]"
            if pa.get('late_pass'):
                ns_s += ' [late, not an on-time delivery]'
            lines.append(
                f"- `{pa['cell_id']}` (R{pa['pass_round']}, `{pa['ode_file']}`): "
                f"{pa['functions']} fns, {pa['instructions']} insns, {pa['code_bytes']} B, "
                f"proof={pa['proof_bytes']} B, pack={pa['pack_s']}s, audit={pa['audit_s']}s{ns_s}, "
                f"native=`{pa['native_status']}` ({pa['native_detail']})"
            )
    shown_clusters = list(dossier["failure_clusters"][:max_clusters])
    shown_ids = {cl["cluster_id"] for cl in shown_clusters}
    for cl in dossier["failure_clusters"][max_clusters:]:
        if cl["category"] == "other" and cl["cluster_id"] not in shown_ids:
            shown_clusters.append(cl)
            shown_ids.add(cl["cluster_id"])
    lines += ["", f"## C. Ranked Failure Clusters (showing {len(shown_clusters)} of {len(dossier['failure_clusters'])})"]
    for cl in shown_clusters:
        exs = ", ".join(f"`{e['ode_file'] or e['cell_id']}` (R{e['round']}{'*' if e['is_final'] else ''})" for e in cl["examples"])
        lines.append(
            f"- **`{cl['cluster_id']}`** [`{cl['category']}`] count={cl['count']} (final={cl['final_round_count']}) "
            f"tasks={cl['tasks']} models={cl['models']} targets={cl['targets']}\n"
            f"  - sig: `{cl['signature']}`\n"
            f"  - examples: {exs}"
        )
    return "\n".join(lines) + "\n"


TOOL_SCHEMAS = [
    {
        "type": "function",
        "function": {
            "name": "list_files",
            "description": "List files under 'repo' (Ode codebase) or 'run_dir' (fetched Crucible artifacts) matching a glob pattern.",
            "parameters": {
                "type": "object",
                "properties": {
                    "root": {"type": "string", "enum": ["repo", "run_dir"]},
                    "glob_pattern": {"type": "string", "description": "Glob pattern like '*.ode', 'proof-core/*.py', '*zstd*diag.txt'"},
                    "limit": {"type": "integer", "description": "Max files to return (default 60, max 120)"},
                },
                "required": ["root", "glob_pattern"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "read_file",
            "description": "Read a line slice of a text file inside 'repo' or 'run_dir' (strictly read-only).",
            "parameters": {
                "type": "object",
                "properties": {
                    "root": {"type": "string", "enum": ["repo", "run_dir"]},
                    "rel_path": {"type": "string", "description": "Relative path from root"},
                    "start_line": {"type": "integer", "description": "1-indexed start line (default 1)"},
                    "max_lines": {"type": "integer", "description": "Max lines to read (default 160, max 300)"},
                },
                "required": ["root", "rel_path"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "grep_files",
            "description": "Regex search across UTF-8 text files inside 'repo' or 'run_dir'.",
            "parameters": {
                "type": "object",
                "properties": {
                    "root": {"type": "string", "enum": ["repo", "run_dir"]},
                    "pattern": {"type": "string", "description": "Python regex pattern"},
                    "rel_dir": {"type": "string", "description": "Optional subdirectory under root (default '.')"},
                    "max_hits": {"type": "integer", "description": "Max matching lines (default 50, max 100)"},
                },
                "required": ["root", "pattern"],
            },
        },
    },
    {
        "type": "function",
        "function": {
            "name": "run_ode_repro",
            "description": "Run read-only `ode_tool.py advise`, `check`, or `pack` (temp dir) on a failing `.ode` file from `run_dir` against current repo HEAD to verify whether a bug still reproduces.",
            "parameters": {
                "type": "object",
                "properties": {
                    "ode_rel_path": {"type": "string", "description": "Relative path to a `.ode` file inside `run_dir`"},
                    "target": {"type": "string", "enum": ["x86_64", "arm64"]},
                    "fn_name": {"type": "string", "description": "Optional `--fn` name (for `check` of one helper or `pack` of entry fn; omit on `check` to check all fns)"},
                    "mode": {"type": "string", "enum": ["advise", "check", "pack"], "description": "advise (fast compiler/alloc), check (single helper or whole file), pack (full multi-fn bottom-up proof)"},
                },
                "required": ["ode_rel_path", "target", "mode"],
            },
        },
    },
]


class PostmortemToolset:
    """Strict path-jailed read-only tool sandbox for Option B post-mortem sub-agents."""

    def __init__(self, repo_root: pathlib.Path, run_dir: pathlib.Path, *, allow_repro: bool = True, python_exe: str | None = None):
        self.roots = {"repo": repo_root.resolve(), "run_dir": run_dir.resolve()}
        self.allow_repro = allow_repro
        self.python_exe = python_exe or sys.executable

    def _safe_path(self, root_name: str, rel_path: str) -> pathlib.Path:
        if root_name not in self.roots:
            raise ValueError(f"invalid root: {root_name}")
        base = self.roots[root_name]
        p = (base / rel_path).resolve()
        if p != base and not p.is_relative_to(base):
            raise ValueError(f"path escapes {root_name}: {rel_path}")
        if CREDENTIAL_NAME_RE.search(p.name):
            raise ValueError(f"refused access to restricted file: {p.name}")
        return p

    def dispatch(self, name: str, args: dict) -> str:
        try:
            if name == "list_files":
                return self._list_files(args.get("root", "repo"), args.get("glob_pattern", "*"), int(args.get("limit", 60)))
            if name == "read_file":
                return self._read_file(args.get("root", "repo"), args["rel_path"], int(args.get("start_line", 1)), int(args.get("max_lines", 160)))
            if name == "grep_files":
                return self._grep_files(args.get("root", "repo"), args["pattern"], args.get("rel_dir", "."), int(args.get("max_hits", 50)))
            if name == "run_ode_repro":
                return self._run_ode_repro(args["ode_rel_path"], args["target"], args.get("fn_name"), args.get("mode", "advise"))
            return f"ERROR: unknown tool `{name}`"
        except Exception as exc:
            return f"ERROR: {exc}"

    @staticmethod
    def _files(root):
        """Omit build trees before descending. Stop walking as soon as the caller has enough."""
        if any(part in SKIP_DIRS for part in root.parts):
            return
        if root.is_file():
            yield root
            return
        for path, dirs, files in os.walk(root):
            dirs[:] = sorted(set(dirs) - SKIP_DIRS)
            for name in sorted(files):
                p = pathlib.Path(path)/name
                if not CREDENTIAL_NAME_RE.search(name) and not p.is_symlink() and p.is_file():
                    yield p

    def _list_files(self, root_name: str, pattern: str, limit: int) -> str:
        base = self.roots[root_name]
        limit = max(1, min(limit, 120))
        hits = []
        for p in self._files(base):
            rel = p.relative_to(base)
            if rel.match(pattern):
                hits.append(str(rel))
                if len(hits) >= limit:
                    break
        return "\n".join(hits) if hits else "(no matching files)"

    def _read_file(self, root_name: str, rel_path: str, start_line: int, max_lines: int) -> str:
        p = self._safe_path(root_name, rel_path)
        if not p.is_file() and root_name == "run_dir" and rel_path in ("run.log", "./run.log"):
            parent_dir = self.roots["run_dir"].parent.resolve()
            alt = parent_dir / "run.log"
            if not alt.is_symlink() and alt.resolve().parent == parent_dir and alt.is_file():
                p = alt
        if not p.is_file():
            return f"ERROR: file not found: {rel_path}"
        start_line = max(1, start_line)
        max_lines = max(1, min(max_lines, 300))
        with p.open("r", encoding="utf-8", errors="replace") as f:
            all_lines = f.readlines()
        end_line = min(len(all_lines), start_line - 1 + max_lines)
        body = "".join(f"{i}: {all_lines[i - 1]}" for i in range(start_line, end_line + 1))
        header = f"[{root_name}:{rel_path} lines {start_line}-{end_line} of {len(all_lines)}]\n"
        return (header + body)[:20000]

    def _grep_files(self, root_name: str, pattern: str, rel_dir: str, max_hits: int) -> str:
        target_dir = self._safe_path(root_name, rel_dir or ".")
        base = self.roots[root_name]
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", FutureWarning)
                rx = re.compile(pattern)
        except re.error as exc:
            return f"ERROR: invalid regex `{pattern}`: {exc}"
        max_hits = max(1, min(max_hits, 100))
        hits = []
        for p in self._files(target_dir):
            if p.suffix.lower() in (".o", ".proof", ".pdf", ".png", ".jpg", ".gz", ".tar", ".bin"):
                continue
            if p.stat().st_size > 2_000_000:
                continue
            try:
                with p.open("r", encoding="utf-8", errors="replace") as f:
                    for ln_no, ln in enumerate(f, 1):
                        if rx.search(ln):
                            hits.append(f"{p.relative_to(base)}:{ln_no}: {ln.rstrip()[:180]}")
                            if len(hits) >= max_hits:
                                return "\n".join(hits) + f"\n... (capped at {max_hits} hits)"
            except Exception:
                continue
        return "\n".join(hits) if hits else "(no grep matches)"

    def _run_ode_repro(self, ode_rel_path: str, target: str, fn_name: str | None, mode: str) -> str:
        if not self.allow_repro:
            return "REPRO_DISABLED: run_ode_repro is turned off for this run."
        if mode not in ("advise", "check", "pack") or target not in ("x86_64", "arm64"):
            return f"ERROR: invalid mode={mode} or target={target}"
        p = self._safe_path("run_dir", ode_rel_path)
        if not p.is_file() or p.suffix != ".ode":
            return f"ERROR: `.ode` file not found in run_dir: {ode_rel_path}"
        repo = self.roots["repo"]
        stores = [repo / "paper" / "EXPERIMENTS" / "tasks", repo / "std"]
        task_prefix = pathlib.Path(ode_rel_path).name.split("__", 1)[0]
        task_json = (
            repo / "paper" / "EXPERIMENTS" / "tasks" / f"{task_prefix}.json"
            if re.fullmatch(r"[A-Za-z0-9_-]+", task_prefix)
            else None
        )
        entry_fn = fn_name
        if task_json is not None and task_json.is_file():
            try:
                tj = json.loads(task_json.read_text(encoding="utf-8"))
                if not entry_fn and tj.get("entry_fn"):
                    entry_fn = str(tj["entry_fn"])
                for em in (tj.get("extra_modules") or []):
                    d = (repo / em).parent
                    if d.is_dir() and d not in stores:
                        stores.append(d)
            except Exception:
                pass
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        # Match run_suite.py's exact default prover budgets (never starve imported modules)
        env.pop("ODE_PROVE_MAX_ASKS", None)
        env.pop("ODE_PROVE_MAX_WORK", None)
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            cmd = [self.python_exe, str(repo / "lang" / "ode_tool.py"), mode, str(p), "--target", target]
            for sd in stores:
                cmd.extend(["--store", str(sd)])
            if mode == "pack":
                cmd.append("--c-abi")
            if entry_fn:
                cmd.extend(["--fn", entry_fn])
            if mode == "pack":
                cmd.extend(["--out", os.path.join(td, "repro.o"), "--verifier", "odeverify"])
            r = subprocess.run(cmd, cwd=str(repo), env=env, capture_output=True, text=True)
        out = (r.stdout + ("\n--- STDERR ---\n" + r.stderr if r.stderr else "")).strip()
        return f"exit_code={r.returncode}\n{out[:12000]}"


def call_openrouter_tools(
    model: str, messages: list[dict], api_key: str, *,
    tools: list[dict] | None = None, tool_choice: str = "auto",
    max_tokens: int = 12000, effort: str = "medium",
    run_title: str = "crucible-postmortem", timeout: int = 240,
) -> tuple[dict, dict, float]:
    """Single OpenRouter chat/completions turn supporting OpenAI-compatible tool calls."""
    payload = run_suite._build_openrouter_payload(
        model, messages, temperature=0.2, max_tokens=max_tokens, effort=effort,
    )
    if tools:
        payload["tools"] = tools
        payload["tool_choice"] = tool_choice
    last_err = None
    for attempt in range(4):
        req = urllib.request.Request(
            "https://openrouter.ai/api/v1/chat/completions",
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "Authorization": f"Bearer {api_key}",
                "Content-Type": "application/json",
                "HTTP-Referer": "https://github.com/samshackleton-tech/ode",
                "X-Title": run_title,
            },
            method="POST",
        )
        t0 = time.monotonic()
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            ch = data["choices"][0]
            msg = ch["message"]
            usage = data.get("usage") or {}
            usage["finish_reason"] = ch.get("finish_reason")
            return msg, usage, time.monotonic() - t0
        except (urllib.error.HTTPError, urllib.error.URLError, http.client.HTTPException,
                json.JSONDecodeError, TimeoutError, OSError) as exc:
            last_err = exc
            if isinstance(exc, urllib.error.HTTPError) and exc.code < 500 and exc.code != 429:
                body = exc.read().decode("utf-8", "replace")[:400]
                raise RuntimeError(f"HTTP {exc.code}: {body}") from exc
            time.sleep(min(12.0, 1.5 * (2 ** attempt)))
    raise RuntimeError(f"OpenRouter tool call failed after 4 attempts: {last_err}")


def run_tool_subagent(
    tag: str, model: str, system_prompt: str, user_prompt: str,
    toolset: PostmortemToolset, api_key: str, *,
    max_turns: int = 14, max_cost_usd: float = 2.50, effort: str = "medium",
    chat_fn=None,
) -> dict:
    """Execute one zero-history read-only tool-using sub-agent until completion or budget limit."""
    chat = chat_fn or call_openrouter_tools
    messages: list[dict] = [
        {"role": "system", "content": system_prompt},
        {"role": "user", "content": user_prompt},
    ]
    trace_steps: list[dict] = []
    tot_cost = 0.0
    tot_api_s = 0.0
    tot_tool_s = 0.0
    tot_tool_errs = 0
    tot_ptok = 0
    tot_ctok = 0
    hit_turn_cap = False
    final_content = ""
    t_agent_start = time.monotonic()

    active_tools = (
        TOOL_SCHEMAS
        if toolset.allow_repro
        else [t for t in TOOL_SCHEMAS if (t.get("function") or {}).get("name") != "run_ode_repro"]
    )

    for turn in range(1, max_turns + 1):
        is_last = (turn == max_turns) or (tot_cost >= max_cost_usd)
        if turn == max_turns - 1 and max_turns >= 4 and turn > 1:
            messages.append({
                "role": "user",
                "content": f"Turn {turn}/{max_turns}: this is your final tool-call turn before synthesis. Finish any last file checks now so you can emit your complete report on the next turn.",
            })
        elif is_last and turn > 1:
            hit_turn_cap = True
            messages.append({
                "role": "user",
                "content": "You have reached the tool-turn limit. Emit your complete final structured report now without calling more tools.",
            })
        msg, usage, dt = chat(
            model, messages, api_key,
            tools=(None if is_last else active_tools),
            tool_choice=("none" if is_last else "auto"),
            max_tokens=12000, effort=effort, run_title=f"crucible-pm-{tag}",
        )
        cost = float((usage or {}).get("cost") or 0.0)
        tot_cost += cost
        tot_api_s += dt
        tot_ptok += int((usage or {}).get("prompt_tokens") or 0)
        tot_ctok += int((usage or {}).get("completion_tokens") or 0)
        tcalls = msg.get("tool_calls") or []
        content = (msg.get("content") or "").strip()

        if not tcalls or is_last:
            final_content = content
            trace_steps.append({"turn": turn, "api_s": round(dt, 2), "cost_usd": round(cost, 4), "tool_calls": [], "final": True})
            break

        messages.append({
            "role": "assistant",
            "content": content or None,
            "tool_calls": tcalls,
        })
        step_calls = []
        for tc in tcalls:
            fn = tc.get("function") or {}
            fname = fn.get("name") or ""
            raw_args = fn.get("arguments") or "{}"
            try:
                args = json.loads(raw_args) if isinstance(raw_args, str) else dict(raw_args)
            except Exception:
                args = {}
            t0 = time.monotonic()
            result = toolset.dispatch(fname, args)
            tool_dt = time.monotonic() - t0
            tot_tool_s += tool_dt
            is_err = result.startswith(("ERROR:", "REFUSED:", "REPRO_DISABLED:"))
            if is_err:
                tot_tool_errs += 1
            step_calls.append({
                "name": fname, "args": args, "tool_s": round(tool_dt, 2),
                "result_chars": len(result), "error": is_err,
            })
            messages.append({
                "role": "tool",
                "tool_call_id": tc.get("id") or f"call_{turn}_{len(step_calls)}",
                "content": result,
            })
        trace_steps.append({"turn": turn, "api_s": round(dt, 2), "cost_usd": round(cost, 4), "tool_calls": step_calls, "final": False})

    return {
        "tag": tag, "model": model, "content": final_content,
        "turns": len(trace_steps), "max_turns": max_turns, "hit_turn_cap": hit_turn_cap,
        "tool_errors": tot_tool_errs, "tool_s": round(tot_tool_s, 2),
        "wall_s": round(time.monotonic() - t_agent_start, 2),
        "cost_usd": round(tot_cost, 4),
        "api_s": round(tot_api_s, 2), "prompt_tokens": tot_ptok, "completion_tokens": tot_ctok,
        "trace": trace_steps,
    }


def build_postmortem_jobs(dossier: dict, *, model_override: str | None = None, allow_repro=True) -> list[tuple[str, str, str, str]]:
    """Build the 4 zero-history Step 4-9 post-mortem sub-agent jobs."""
    # Keep one complete index on disk. Reviewers share the score, cases,
    # anomalies and local stops; only the relevant large table travels.
    md_dossier = ''
    if dossier.get('selfload_audit', {}).get('timed'):
        md_dossier += ('\nCompare workflows at equal wall time. Only on-time deliveries count. '
                       'Distinguish local Workshop actions (.wN) from whole submissions (.rN), '
                       'and explain the cost of each. Never equate a helper check with delivery.\n')
        if 'headers' in dossier['selfload_audit']['timed']:
            md_dossier += ('Both workflows allow PROVE on entries and helpers, and retain work in a session. '
                           'Only headers offers HEADER. Distinguish a conditional proof from a delivery. '
                           'What changed before a body arrived? Count a BLOCKED submit as a local action. '
                           'Measure both gains and costs. Wording or tool use is not an assignment.\n')
        if 'triplets' in dossier['selfload_audit']['timed']:
            md_dossier += ('All three groups can edit. Only split and shared have PROVE. Split keeps separate '
                           'producer caches for helpers and submissions; shared reuses work across both. '
                           'Waves are independent repetitions, not new tasks. Repeated diagnostics report no new check.\n')
    if dossier.get('selfload_audit', {}).get('repair_pairs'):
        md_dossier += ('\nThis is a matched repair study. Compare the single submissions within each case and model. '
                       'Access to notes is paired; reading them is a later choice.\n')
    replay = ('Use `run_ode_repro` to test whether the failures still occur.' if allow_repro else
              'There is no execution tool. Separate source inspection from evidence in the recorded run.')
    if dossier.get('local_clusters'):
        md_dossier += ('Read the local stop clusters too. A Workshop .wN attempt can expose a real '
                       'defect without ever appearing as a .rN submission. Count the two separately.\n')
    common_rules = (
        "You have read-only tools over `repo` (current Ode HEAD) and `run_dir` (all saved Crucible "
        "cell JSONs, `.rN.ode`, `.rN.diag.txt`, and `run.log`). Always verify claims by reading the "
        "actual files before proposing fixes — distinguish defects ALREADY fixed on current `repo` HEAD "
        "from defects STILL OPEN on `repo` HEAD. Use plain technical English (never write 'trust', "
        "'checker', 'secret'/'public' of data, or rare 'un-' adjectives). Rate every finding CRITICAL / "
        "HIGH / MEDIUM / LOW with exact `file:line`, `cluster_id` or `cell.rN` evidence, root cause, "
        "concrete fix, and Meter 1 (language complexity) / Meter 2 (verifier size) impact."
    )
    meta = format_dossier_markdown(dossier,view='meta') + md_dossier
    tools = format_dossier_markdown(dossier,view='tools') + md_dossier
    language = format_dossier_markdown(dossier,view='language') + md_dossier
    m_default = model_override or "openai/gpt-6.2-sol"
    return [
        (
            "pm_step45_meta_speedup", m_default,
            f"You are a zero-history Steps 4 & 5 Crucible harness, meta-optimization, and speedup auditor. {common_rules}",
            f"{meta}\n\n## Mission (Steps 4 & 5)\n"
            "1. Inspect `run.log`, straggler cells/rounds, `length` truncations, native anomalies, and "
            "`paper/EXPERIMENTS/run_suite.py` + `crucible.py`.\n"
            "2. Separate queue, API, pack and native costs. Inspect prompt growth and truncation only where recorded.\n"
            "3. Check `classify_failure` on every `other` cluster in `run_dir`.\n"
            "4. Propose ranked harness/prompt/panel speedups & bug fixes (never suggest adding wall-clock timeouts on local tools!).\n",
        ),
        (
            "pm_step7_prover_compiler", m_default,
            f"You are a zero-history Step 7 Ode prover, compiler, and lowering auditor. {common_rules}",
            f"{tools}\n\n## Mission (Step 7)\n"
            "1. Read actual failing `.rN.ode` and `.rN.diag.txt` files for the top `arith_need_entail`, `arith_need_below`, `proof_choice`, "
            "`arith_need_compare`, `place_error`, `reg_alloc_no_free_reg`, `compile_or_parse_error`, "
            "`spec_depth_limit`, `spec_need_open`, and `other` clusters.\n"
            "2. Inspect actual source code in `proof-core/prove.py`, `proof-core/ProveMain.lean`, `proof-core/Core.lean`, "
            f"`lang/ode_hl.py`, `lang/ode_unified.py`, and `lang/hl_alloc.py`. {replay}\n"
            "3. Separate already-fixed bugs from STILL-OPEN prover completeness gaps and compiler bugs. Never guess root causes without reading the responsible source lines.\n"
            "4. Propose concrete, minimal, Wirth-clean fixes ranked by (Crucible cells lifted / complexity cost).\n",
        ),
        (
            "pm_step8_docs_diagnostics", m_default,
            f"You are a zero-history Step 8 Ode diagnostics and documentation auditor applying What Would Wirth Do (WWWD). {common_rules}",
            f"{tools}\n\n## Mission (Step 8)\n"
            "1. Compare saved edits and `run_dir` `.rN.diag.txt` files to find "
            "misleading, noisy, or missing diagnostics, plus every `unsupported_spec_or_hl` and `compile_or_parse_error` cluster.\n"
            "2. Cross-check against current `lang/ode_tool.py`, `lang/ode_hl.py`, `lang/ode_unified.py`, and `docs/QUICKSTART.md`.\n"
            "3. Apply WWWD: whenever a documented 'gotcha' can be fixed directly in the parser/compiler/diagnostic instead, say so first.\n"
            "4. Rank concrete error-message and doc improvements. Keep `docs/QUICKSTART.md` concise.\n",
        ),
        (
            "pm_step9_language_design", m_default,
            f"You are a zero-history Step 9 Ode language-design and residual-RCA auditor. {common_rules}",
            f"{language}\n\n## Mission (Step 9)\n"
            "1. Read ALL passing `.rN.ode` solutions listed in Section B and identify ugly workarounds or performance cliffs "
            "(e.g. redundant calls, awkward scalar-indexed helpers, byte-split hacks).\n"
            "2. Compare the final submissions across the recorded tasks with `paper/EXPERIMENTS/tasks/` and `proof-core/Core.lean`.\n"
            f"3. Verify top claims against the current source using `read_file`. {replay}\n"
            "4. Separate genuine model capability limits from structural Ode language/spec/contract friction, and rank top 3-5 "
            "Ode language or proof-rule proposals by (expected Crucible lift) vs (Meter 1 + Meter 2 cost).\n",
        ),
    ]


def run_postmortem(
    run_dir: pathlib.Path,
    out_dir: pathlib.Path,
    *,
    repo_root: pathlib.Path | None = None,
    results_json: pathlib.Path | None = None,
    baseline_json: pathlib.Path | None = None,
    model_override: str | None = None,
    only_tags: list[str] | None = None,
    max_turns: int = 14,
    max_cost_per_agent: float = 2.50,
    allow_repro: bool = True,
    dry_run: bool = False,
    chat_fn=None,
) -> dict:
    """Run deterministic dossier extraction + parallel Option B tool-using sub-agents."""
    repo = (repo_root or ROOT).resolve()
    dossier = extract_postmortem_dossier(run_dir, results_json=results_json, baseline_json=baseline_json)
    has_odeverify = (repo / 'proof-core' / '.lake' / 'build' / 'bin' / 'odeverify').is_file()
    eff_repro = bool(allow_repro and has_odeverify)
    jobs = build_postmortem_jobs(dossier, model_override=model_override, allow_repro=eff_repro)
    if only_tags:
        want = set(only_tags)
        unknown = sorted(want - set(REQUIRED_SUBAGENTS))
        if unknown:
            raise ValueError(f"unknown sub-agent tag(s): {unknown} (valid: {list(REQUIRED_SUBAGENTS)})")
        jobs = [j for j in jobs if j[0] in want]
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "triage_dossier.json").write_text(json.dumps(dossier, indent=2) + "\n", encoding="utf-8")
    (out_dir / "triage_dossier.md").write_text(format_dossier_markdown(dossier), encoding="utf-8")

    disp_path = out_dir / "dispositions.json"
    if not disp_path.exists():
        disp_payload = {
            "run_dir": str(run_dir),
            "valid_statuses": list(VALID_DISPOSITION_STATUSES),
            "items": dossier["required_dispositions"],
        }
        disp_path.write_text(json.dumps(disp_payload, indent=2) + "\n", encoding="utf-8")

    if dry_run:
        for tag, model, sys_p, usr_p in jobs:
            print(f"DRY_RUN {tag:26s} {model:30s} sys={len(sys_p):4d}c usr={len(usr_p):6d}c clusters={dossier['n_clusters']} req_disp={len(dossier['required_dispositions'])}")
        return {"dossier": dossier, "agents": [], "total_cost_usd": 0.0, "out_dir": str(out_dir)}

    api_key = "" if chat_fn is not None else run_suite.load_openrouter_key()
    toolset = PostmortemToolset(repo, run_dir, allow_repro=eff_repro)

    def _exec(job):
        tag, model, sys_p, usr_p = job
        res = run_tool_subagent(
            tag, model, sys_p, usr_p, toolset, api_key,
            max_turns=max_turns, max_cost_usd=max_cost_per_agent, chat_fn=chat_fn,
        )
        header = (
            f"# {tag} ({model}, {res['turns']} turns, {res['api_s']:.1f}s API, "
            f"{sum(len(s['tool_calls']) for s in res['trace'])} tool calls, ${res['cost_usd']:.4f})\n\n"
        )
        (out_dir / f"{tag}.md").write_text(header + res["content"] + "\n", encoding="utf-8")
        (out_dir / f"{tag}.trace.json").write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
        return res

    agents = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(jobs)) as ex:
        futs = [ex.submit(_exec, j) for j in jobs]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            agents.append(res)
            n_tc = sum(len(s["tool_calls"]) for s in res["trace"])
            print(
                f"{res['tag']:26s} {res['model']:30s} turns={res['turns']:2d} tools={n_tc:2d} "
                f"api={res['api_s']:5.1f}s ${res['cost_usd']:.4f} -> {out_dir / (res['tag'] + '.md')}",
                flush=True,
            )

    all_agents_by_tag: dict[str, dict] = {}
    for tag in REQUIRED_SUBAGENTS:
        tp = out_dir / f"{tag}.trace.json"
        if tp.is_file():
            try:
                all_agents_by_tag[tag] = json.loads(tp.read_text(encoding="utf-8"))
            except Exception:
                pass
    for a in agents:
        all_agents_by_tag[a["tag"]] = a
    merged_agents = [all_agents_by_tag[t] for t in sorted(all_agents_by_tag.keys())]
    tot_cost = round(sum(float(a.get("cost_usd") or 0.0) for a in merged_agents), 4)
    run_cost = round(sum(a["cost_usd"] for a in agents), 4)
    sum_lines = [
        f"# Crucible Post-Mortem Summary: `{run_dir.name}`",
        "",
        f"- **Failing rounds / clusters:** {dossier['n_failing_rounds']} / {dossier['n_clusters']}",
        f"- **Required dispositions:** {len(dossier['required_dispositions'])} (edit `{disp_path.name}` before finalizing Step 10 report)",
        f"- **Sub-agent spend (all active reports):** `${tot_cost:.4f}` (this invocation: `${run_cost:.4f}`)",
        "",
        "| Sub-Agent | Model | Turns | Cap? | Tool Calls (Errs) | API s | Tool s | Wall s | Cost | Report |",
        "| --- | --- | ---: | :---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for a in merged_agents:
        n_tc = sum(len(s.get("tool_calls") or []) for s in (a.get("trace") or []))
        n_err = int(a.get("tool_errors") or 0)
        cap_s = "HIT_TURN_CAP" if a.get("hit_turn_cap") else "ok"
        mt_s = f"{a['turns']}/{a.get('max_turns', '?')}"
        sum_lines.append(
            f"| `{a['tag']}` | `{a['model']}` | {mt_s} | {cap_s} | {n_tc} ({n_err}) | "
            f"{a['api_s']}s | {a.get('tool_s', 0.0)}s | {a.get('wall_s', a['api_s'])}s | ${a['cost_usd']:.4f} | `{a['tag']}.md` |"
        )
    (out_dir / "POSTMORTEM-SUMMARY.md").write_text("\n".join(sum_lines) + "\n", encoding="utf-8")
    print(f"TOTAL_POSTMORTEM_USD={run_cost:.4f} (ALL_REPORTS_USD={tot_cost:.4f})")
    return {"dossier": dossier, "agents": agents, "total_cost_usd": run_cost, "out_dir": str(out_dir)}


def validate_postmortem_gate(
    postmortem_dir: pathlib.Path,
    repo_root: pathlib.Path | None = None,
) -> tuple[bool, list[str], dict]:
    """Verify all 4 sub-agent reports exist and 100% of required dispositions are resolved."""
    root = repo_root if repo_root is not None else ROOT
    errors: list[str] = []
    if not postmortem_dir.is_dir():
        return False, [f"postmortem directory not found: {postmortem_dir}"], {}
    for tag in REQUIRED_SUBAGENTS:
        fp = postmortem_dir / f"{tag}.md"
        if not fp.is_file():
            errors.append(f"missing sub-agent report: {fp.name}")
        elif len(fp.read_text(encoding="utf-8", errors="replace").strip()) < 200:
            errors.append(f"sub-agent report too short (<200 chars): {fp.name}")
    disp_path = postmortem_dir / "dispositions.json"
    disp_data: dict = {}
    if not disp_path.is_file():
        errors.append("missing dispositions.json")
    else:
        try:
            disp_data = json.loads(disp_path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"invalid dispositions.json: {exc}")
        items = disp_data.get("items") if isinstance(disp_data, dict) else None
        if not isinstance(items, list):
            errors.append("dispositions.json missing `items` list")
        else:
            seen_ids: set[str] = set()
            for item in items:
                if not isinstance(item, dict) or not isinstance(item.get('id'), str) or not item['id']:
                    errors.append('dispositions.json contains an item without an id')
                    continue
                iid = item['id']
                if iid in seen_ids:
                    errors.append(f"duplicate disposition id `{iid}`")
                seen_ids.add(iid)
                st = item.get("status", "open")
                note = str(item.get("note") or "").strip()
                if st not in VALID_DISPOSITION_STATUSES:
                    errors.append(f"open disposition `{iid}`: status=`{st}` (must be one of {VALID_DISPOSITION_STATUSES})")
                elif not note:
                    errors.append(f"disposition `{iid}` has status=`{st}` but empty `note`")
                elif st == "fixed" and not str(item.get("commit") or "").strip():
                    errors.append(f"disposition `{iid}` has status=`fixed` but empty `commit`")
                elif st == "proposal":
                    prop_rel = str(item.get("proposal_path") or "").strip()
                    if not prop_rel:
                        errors.append(f"disposition `{iid}` has status=`proposal` but empty `proposal_path`")
                    else:
                        prop_raw = pathlib.Path(prop_rel)
                        proposals_dir = (root / "paper" / "PROPOSALS").resolve()
                        if prop_raw.is_absolute():
                            errors.append(
                                f"disposition `{iid}` proposal `{prop_rel}` must be a repo-relative path under `paper/PROPOSALS/`"
                            )
                        else:
                            prop_p = (root / prop_raw).resolve()
                            if proposals_dir not in prop_p.parents:
                                errors.append(
                                    f"disposition `{iid}` proposal `{prop_rel}` escapes `paper/PROPOSALS/`"
                                )
                            elif not prop_p.is_file():
                                errors.append(f"disposition `{iid}` cites missing proposal file `{prop_rel}`")
                            else:
                                ptxt = prop_p.read_text(encoding="utf-8", errors="replace")
                                # Strip fenced code blocks so a heading inside ```...``` cannot pass the gate.
                                stripped = re.sub(r"(?ms)^[ \t]*```[^\n]*\n.*?^[ \t]*```[ \t]*$", "", ptxt)
                                m_dw = re.search(
                                    r"(?im)^(#{2,3})\s+Dual-Wirth Review\b[^\n]*\n(.*?)(?=^#{1,3}\s|\Z)",
                                    stripped,
                                    re.S,
                                )
                                body_ok = bool(m_dw and any(ln.strip() for ln in m_dw.group(2).splitlines()))
                                if not body_ok:
                                    errors.append(
                                        f"disposition `{iid}` proposal `{prop_rel}` lacks a non-empty `## Dual-Wirth Review` section "
                                        "(run `crucible.py audit BASE..HEAD --mode proposal --proposal ...` first)"
                                    )
                elif st == "deferred" and len(note) < 30:
                    errors.append(
                        f"disposition `{iid}` has status=`deferred` with terse note (<30 chars); "
                        "state concrete blocking cause or fix it before closing"
                    )
            dossier_path = postmortem_dir / "triage_dossier.json"
            if not dossier_path.is_file():
                errors.append('missing triage_dossier.json')
            else:
                try:
                    dos = json.loads(dossier_path.read_text(encoding="utf-8"))
                except Exception as exc:
                    errors.append(f"invalid triage_dossier.json: {exc}")
                else:
                    req_items = dos.get("required_dispositions") if isinstance(dos, dict) else None
                    if not isinstance(req_items, list):
                        errors.append('triage_dossier.json missing `required_dispositions` list')
                    else:
                        expected_ids = {it['id'] for it in req_items if isinstance(it, dict)
                                        and isinstance(it.get('id'), str) and it['id']}
                        if len(expected_ids) != len(req_items):
                            errors.append('triage_dossier.json requires distinct nonempty disposition ids')
                        missing_ids = sorted(expected_ids - seen_ids)
                        extra_ids = sorted(seen_ids - expected_ids)
                        if missing_ids:
                            errors.append(
                                f"dispositions.json missing {len(missing_ids)} required disposition(s) from triage_dossier.json: "
                                + ", ".join(missing_ids[:5])
                            )
                        if extra_ids:
                            errors.append(
                                f"dispositions.json has {len(extra_ids)} unknown disposition(s) not in triage_dossier.json: "
                                + ", ".join(extra_ids[:5])
                            )
                    dos_run = str(dos.get("run_dir") or "").strip() if isinstance(dos, dict) else ""
                    disp_run = str(disp_data.get("run_dir") or "").strip() if isinstance(disp_data, dict) else ""
                    if dos_run and disp_run and dos_run != disp_run:
                        errors.append(f"dispositions.json run_dir `{disp_run}` != triage_dossier.json run_dir `{dos_run}`")
    return (len(errors) == 0), errors, disp_data


def format_dispositions_markdown(disp_data: dict) -> str:
    items = (disp_data or {}).get("items") or []
    if not items:
        return ""
    lines = [
        "### Post-Mortem Disposition Gate (100% of Required Clusters & Anomalies)",
        "| ID | Category | Count (Final) | Status | Ref / Note |",
        "| --- | --- | ---: | --- | --- |",
    ]
    for it in items:
        ref = it.get("commit") or it.get("proposal_path") or ""
        note = " ".join(str(it.get("note") or "").splitlines()).replace("|", r"\|")
        ref_note = f"`{ref}` — {note}" if ref else note
        lines.append(
            f"| `{it.get('id')}` | `{it.get('category')}` | {it.get('count', 0)} ({it.get('final_round_count', 0)}) | "
            f"`{it.get('status')}` | {ref_note} |"
        )
    return "\n".join(lines) + "\n"


def format_empirical_brief(
    run_id: str,
    results_json: pathlib.Path,
    *,
    baseline_json: pathlib.Path | None = None,
    run_dir: pathlib.Path | None = None,
    disp_data: dict | None = None,
) -> str:
    """Emit a concise, ready-to-deliver 3-layer empirical synthesis from run artifacts."""
    with results_json.open("r", encoding="utf-8") as f:
        rj = json.load(f)
    cells = rj.get("cells") or []
    passes = sum(1 for c in cells if c.get("strict_pass"))
    cost = float(rj.get("total_cost_usd") or 0.0)
    lines = [
        f"## Empirical Learning Brief: `{run_id}`",
        f"- **Strict passes:** {passes}/{len(cells)} | **Verify2:** {rj.get('verify2_passes', 0)} | "
        f"**Native:** {rj.get('native_passes', 0)} | **Spend:** `${cost:.2f}`",
    ]
    if baseline_json is not None and baseline_json.is_file():
        bd = compute_baseline_delta(results_json, baseline_json)
        lines += ["", format_baseline_delta_markdown(bd).rstrip()]
    if run_dir is not None and run_dir.is_dir():
        sa = extract_selfload_audit(_load_cell_files(run_dir))
        if sa:
            lines += ["", format_selfload_audit_markdown(sa).rstrip()]
    if disp_data and disp_data.get("items"):
        items = disp_data["items"]
        counts = collections.Counter(str(it.get("status") or "open") for it in items)
        lines += [
            "",
            "### Learning-Loop Closure Breakdown",
            f"- **Dispositions ({len(items)} total):** "
            + ", ".join(f"`{k}`={v}" for k, v in sorted(counts.items())),
        ]
        for st, hdr in (("fixed", "Items covered by a fix"), ("proposal", "Items covered by a proposal"),
                        ("model_limit", "Author or service limits"), ("deferred", "Deferred items to review")):
            sub = [it for it in items if it.get("status") == st]
            if sub:
                examples = sub[:8]
                scope = f"first {len(examples)} of " if len(examples) < len(sub) else ""
                lines.append(f"- **{hdr} ({scope}{len(sub)}):**")
                for it in examples:
                    ref = it.get("commit") or it.get("proposal_path") or ""
                    ref_s = f" [`{ref}`]" if ref else ""
                    note = ' '.join(str(it.get('note') or '').splitlines())
                    lines.append(f"  - `{it['id']}`{ref_s}: {note}")
    return "\n".join(lines) + "\n"


def validate_report_markdown(
    report_path: pathlib.Path,
    *,
    postmortem_dir: pathlib.Path | None = None,
    results_json: pathlib.Path | None = None,
    baseline_json: pathlib.Path | None = None,
) -> tuple[bool, list[str]]:
    """Mechanically verify a completed Step 10 Crucible report before publication or user delivery."""
    errors: list[str] = []
    if not report_path.is_file():
        return False, [f"report not found: {report_path}"]
    txt = report_path.read_text(encoding="utf-8")
    if re.search(r"<fill\b", txt, re.I):
        errors.append("report still contains open `<fill ...>` scaffold placeholder(s)")
    for label, pat in (
        ("Layer 1 / Meta", r"(?m)^#{1,4}\s+(?:Layer\s*1|1\.\s*Meta)"),
        ("Layer 2 / Toolchain", r"(?m)^#{1,4}\s+(?:Layer\s*2|2\.\s*Ode Toolchain)"),
        ("Layer 3 / Language & RCA", r"(?m)^#{1,4}\s+(?:Layer\s*3|3\.\s*Ode Language)"),
        ("Post-Mortem Disposition Gate", r"(?m)^#{1,4}\s+Post-Mortem Disposition Gate"),
    ):
        if not re.search(pat, txt, re.I):
            errors.append(f"report missing required section heading: {label}")
    if postmortem_dir is not None:
        ok, pm_errs, _ = validate_postmortem_gate(postmortem_dir)
        if not ok:
            errors.extend(pm_errs)
    if baseline_json is not None and results_json is not None:
        bd = compute_baseline_delta(results_json, baseline_json)
        for cd in bd["category_deltas"]:
            if cd["category"] not in ("passed", "pass") and abs(cd["delta"]) >= 5:
                if cd["category"] not in txt:
                    errors.append(
                        f"report omits major paired category shift `{cd['category']}` "
                        f"({cd['baseline']} -> {cd['current']}, {cd['delta']:+d})"
                    )
        for flip in bd["pass_to_fail"]:
            if flip["task"] not in txt or flip["model"] not in txt:
                errors.append(
                    f"report omits PASS->FAIL flip `{flip['task']}` / `{flip['model']}`"
                )
    return (len(errors) == 0), errors





