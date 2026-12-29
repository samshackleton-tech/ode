#!/usr/bin/env python3
"""Pre-registered Crucible 36 runner: `[N]Rec` SoA vs AoS vs parallel arrays.

Usage:
    # Verify all 24 (task, arm, target) reference controls cold + native C/ctypes:
    python3 paper/EXPERIMENTS/c36_rec_array/run_c36.py --dry-run

    # Execute the pre-registered 60-cell live run (cold grading):
    python3 paper/EXPERIMENTS/c36_rec_array/run_c36.py --out-dir c36_run --max-usd 45
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
for d in (ROOT / "lang", ROOT / "proof-core", HERE):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import delivered
import ode_audit
import ode_canon
import ode2_parse as P
import rec_array_arms
import tasks as T

SEED = "crucible36-rec-array-20261229"
ARMS = ("parallel", "soa", "aos")
MODELS = (
    "openai/gpt-6.2-astra",
    "anthropic/claude-fable-5.2",
    "google/gemini-helium",
    "meta/muse-glimmer-1.5",
    "anthropic/claude-haiku-5.5",
)
TASK_ORDER = ("tri_prefix", "fse_table", "zstd_ranks", "prefix_pairs")


def _load_api_key() -> str:
    key = os.environ.get("OPENROUTER_API_KEY")
    if key:
        return key.strip()
    auth = Path.home() / ".pi" / "agent" / "auth.json"
    if auth.is_file():
        data = json.loads(auth.read_text())
        for k in ("openrouter", "OPENROUTER_API_KEY"):
            v = data.get(k)
            if isinstance(v, str) and v.strip():
                return v.strip()
            if isinstance(v, dict) and isinstance(v.get("key"), str) and v["key"].strip():
                return v["key"].strip()
    raise RuntimeError("No OpenRouter API key found in OPENROUTER_API_KEY or ~/.pi/agent/auth.json")


def _extract_code(text: str) -> str | None:
    blocks = re.findall(r"```(?:ode)?\s*\n(.*?)```", text, re.S)
    if blocks:
        return max(blocks, key=len).strip() + "\n"
    m = re.search(r"```(?:ode)?\s*\n(.*)", text, re.S)
    if m and ("extern" in m.group(1) or "spec fn" in m.group(1)):
        return m.group(1).strip() + "\n"
    if "extern \"C\" fn " in text:
        return text.strip() + "\n"
    return None


def _classify_error(msg: str) -> str:
    low = msg.lower()
    if "parse" in low or "unexpected token" in low or "expected `" in low:
        return "parse_error"
    if "contract id mismatch" in low:
        return "cid_mismatch"
    if "native oracle" in low:
        return "native_fail"
    if "type" in low or "vartime" in low or "capability" in low or "unknown identifier" in low or "not supported" in low:
        return "type_or_cap_error"
    if "lower" in low or "stack usage" in low or "register" in low or "illegal" in low:
        return "lower_or_ir_error"
    if "refused" in low or "no proof" in low or "invariant" in low or "ensures" in low or "entail" in low:
        return "proof_error"
    return "other_error"


def _table_used(src: str, arm: str) -> bool:
    try:
        ast = P.parse_ode2(src, src="<check>")
    except Exception:
        return False
    recs = rec_array_arms._analyze_records(ast)
    n_rec_arr = 0
    n_prim_arr = 0

    def walk(blk):
        nonlocal n_rec_arr, n_prim_arr
        if not isinstance(blk, P.Block):
            return
        for st in blk.stmts:
            if isinstance(st, P.VarStmt) and isinstance(st.ty.base, P.ArrayType):
                if rec_array_arms._rec_array_type(st.ty, recs) is not None:
                    n_rec_arr += 1
                else:
                    n_prim_arr += 1
            elif isinstance(st, (P.ForStmt, P.WhileStmt)):
                walk(st.body)
            elif isinstance(st, P.IfStmt):
                walk(st.then_blk)
                if isinstance(st.else_blk, P.Block):
                    walk(st.else_blk)

    for it in ast.items:
        if isinstance(it, P.FnDecl) and isinstance(it.body, P.Block):
            walk(it.body)
    return (n_rec_arr >= 1) if arm in ("soa", "aos") else (n_prim_arr >= 2)


def _grade_one(src: str, task_id: str, arm: str, pinned_cid: str, *, target: str = "x86_64", run_native: bool = True) -> dict:
    task = T.TASKS[task_id]
    t0 = time.time()
    os.environ["ODE_PROOF_CACHE"] = "0"
    with tempfile.TemporaryDirectory(prefix="c36_") as td:
        td_p = Path(td)
        ode_p = td_p / f"{task_id}.ode"
        obj_p = td_p / f"{task_id}.o"
        ode_p.write_text(src)
        try:
            r = ode_audit.pack_verified(
                str(ode_p), str(obj_p), fn_name=task["fn"], target=target,
                verifier="both", root_parser=rec_array_arms.parse_arm(arm),
            )
        except ode_audit.PackProofError as exc:
            diag = rec_array_arms.neutralize_diag(exc.format_diagnostic(), arm)
            return {
                "ok": False, "tool_s": round(time.time() - t0, 3),
                "category": _classify_error(diag), "diagnostic": diag[:3000],
            }
        except (Exception, SystemExit) as exc:
            diag = rec_array_arms.neutralize_diag(str(exc), arm)
            return {
                "ok": False, "tool_s": round(time.time() - t0, 3),
                "category": _classify_error(diag), "diagnostic": diag[:3000],
            }
        got_cid = r["contract_b32"]
        if got_cid != pinned_cid:
            diag = (
                f"contract ID mismatch: got {got_cid}, expected {pinned_cid}. "
                "Keep all `spec fn` definitions and the `extern \"C\" fn` signature/contract verbatim."
            )
            return {
                "ok": False, "tool_s": round(time.time() - t0, 3),
                "category": "cid_mismatch", "diagnostic": diag,
            }
        verifiers = {k: v["ok"] for k, v in r.get("verifiers", {}).items()}
        if not (r.get("verdict") == "shown" and all(verifiers.values())):
            diag = rec_array_arms.neutralize_diag(f"verdict={r.get('verdict')} verifiers={verifiers}", arm)
            return {
                "ok": False, "tool_s": round(time.time() - t0, 3),
                "category": "proof_error", "diagnostic": diag,
            }
        f = delivered.File.of(obj_p.read_bytes())
        code_b = sum(len(fn.code) for fn in f.functions)
        proof_b = len(f.proof)
        native_ok = None
        if run_native and sys.platform == "linux" and target == "x86_64" and platform.machine().lower() in ("x86_64", "amd64"):
            so_p = td_p / f"lib_{task_id}.so"
            try:
                subprocess.run(["cc", "-shared", "-Wl,-z,noexecstack", str(obj_p), "-o", str(so_p)], check=True, capture_output=True)
                lib = ctypes.CDLL(str(so_p))
                T.check_native(task_id, lib, f"accord_{got_cid}")
                native_ok = True
            except Exception as exc:
                return {
                    "ok": False, "tool_s": round(time.time() - t0, 3),
                    "category": "native_fail", "diagnostic": f"native oracle failed: {exc}",
                }
        return {
            "ok": True, "tool_s": round(time.time() - t0, 3),
            "cid": got_cid, "code_bytes": code_b, "proof_bytes": proof_b,
            "verifiers": verifiers, "native_ok": native_ok,
            "table_used": _table_used(src, arm),
        }


def _call_openrouter(api_key: str, model: str, messages: list[dict], max_tokens: int = 8192) -> dict:
    payload = {
        "model": model,
        "messages": messages,
        "temperature": 0.0,
        "max_tokens": max_tokens,
        "usage": {"include": True},
    }
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/chat/completions",
        data=json.dumps(payload).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "X-Title": "Ode Crucible 36 RecArray",
        },
        method="POST",
    )
    t0 = time.time()
    last_err = None
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=300) as resp:
                body = json.loads(resp.read().decode("utf-8"))
            dt = time.time() - t0
            if "error" in body:
                raise RuntimeError(f"OpenRouter error: {body['error']}")
            ch = body["choices"][0]
            usage = body.get("usage") or {}
            return {
                "content": (ch.get("message") or {}).get("content") or "",
                "finish_reason": ch.get("finish_reason"),
                "api_s": round(dt, 3),
                "prompt_tokens": int(usage.get("prompt_tokens") or 0),
                "completion_tokens": int(usage.get("completion_tokens") or 0),
                "cost_usd": float(usage.get("cost") or 0.0),
            }
        except (urllib.error.URLError, urllib.error.HTTPError, TimeoutError, RuntimeError) as exc:
            last_err = exc
            time.sleep(min(2 ** attempt * 3, 20))
    raise RuntimeError(f"OpenRouter failed after retries ({model}): {last_err}")


def _build_system_prompt(arm: str) -> str:
    return (
        "You are an expert systems programmer writing formally verified Ode 2.0 code.\n"
        "Your goal is to write a complete, self-contained `.ode` file that passes both "
        "independent Ode verifiers (`odeverify` in Lean 4 and `ode-verify2` in Rust) "
        "on x86-64 Linux with the exact required contract ID and passes native C-ABI tests.\n\n"
        "## Ode 2.0 Quick Rules\n"
        "- Statements are separated by newlines (no semicolons). `=` binds `let`, `:=` assigns, `==` compares.\n"
        "- Wrapping arithmetic: `+%`, `-%`, `*%`, right-rotate `>>>`, shifts `<<`/`>>`, bitwise `&`, `|`, `^`.\n"
        "- Exact `+`, `-`, `*` prove no overflow; use `+%` or explicit casts `u8(...)`, `u16(...)`, `u32(...)`, `u64(...)` when wrapping.\n"
        "- `for i in 0..N invariant ... { ... }` introduces `i` in `0..N` (always `vartime`).\n"
        "- Local mutable scalars: `var acc: vartime u32 := 0`. Local arrays: `var a: [N]vartime u32`.\n"
        "- Do not alter the given `spec fn` definitions or the `extern \"C\" fn` signature/contract.\n"
        "- Output ONLY one fenced ```ode ... ``` code block containing the complete `.ode` file.\n\n"
        + T.ARM_GUIDES[arm]
    )


def _build_task_prompt(task_id: str, arm: str, pinned_cid: str) -> str:
    t = T.TASKS[task_id]
    idiom = {
        "parallel": "separate parallel local arrays (one per field)",
        "soa": "a local `[N]Record` array (Structure-of-Arrays layout)",
        "aos": "a local `[N]Record` array (Array-of-Structures layout)",
    }[arm]
    return (
        f"Implement `{t['fn']}` in Ode 2.0 using {idiom} to materialize the intermediate multi-field table "
        f"before performing the lookup pass.\n\n"
        f"Keep these `spec fn` definitions and the `extern \"C\" fn` signature/contract verbatim "
        f"(required contract ID: `{pinned_cid}`):\n\n"
        f"```ode\n{t['spec']}\n\n{t['sig']}\n```\n\n"
        f"Return one complete ```ode ... ``` file."
    )


def verify_refs() -> dict[str, str]:
    """Verify all 24 (task, arm, target) reference controls cold and return pinned CIDs."""
    pinned: dict[str, str] = {}
    print("=== DRY-RUN: 24/24 REFERENCE CONTROLS (COLD, DUAL-VERIFIER, DUAL-ISA + NATIVE) ===")
    for task_id in TASK_ORDER:
        t = T.TASKS[task_id]
        # Compute canonical contract ID from parallel reference first
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / f"{task_id}.ode"
            p.write_text(t["refs"]["parallel"])
            c = ode_canon.canonicalize_ode(t["refs"]["parallel"], fn_name=t["fn"], target="x86_64")
            cid = c["contract_id"]
        pinned[task_id] = cid
        for arm in ARMS:
            src = t["refs"][arm]
            for tgt in ("x86_64", "arm64"):
                res = _grade_one(src, task_id, arm, cid, target=tgt, run_native=(tgt == "x86_64"))
                if not res["ok"]:
                    raise RuntimeError(f"Reference FAILED ({task_id}, {arm}, {tgt}): {res}")
                print(
                    f"  OK {task_id:13s} {arm:8s} {tgt:6s} | cid={cid[:12]} "
                    f"code={res['code_bytes']:4d}B proof={res['proof_bytes']:5d}B "
                    f"table={res['table_used']} native={res['native_ok']} tool={res['tool_s']:.2f}s"
                )
    print(f"ALL 24/24 REFERENCE CONTROLS GREEN ({len(pinned)} unique pinned CIDs).")
    return pinned


def run_live(args) -> None:
    pinned = verify_refs()
    api_key = _load_api_key()
    out_dir = Path(args.out_dir)
    cells_dir = out_dir / "cells"
    cells_dir.mkdir(parents=True, exist_ok=True)

    cells = [(t, m, a) for t in TASK_ORDER for m in MODELS for a in ARMS]
    spend_lock = threading.Lock()
    total_usd = [0.0]
    results: list[dict] = []

    def run_cell(task_id: str, model: str, arm: str) -> dict:
        slug = f"{task_id}__{arm}__{model.replace('/', '_')}.json"
        cell_path = cells_dir / slug
        if args.resume and cell_path.is_file():
            rec = json.loads(cell_path.read_text())
            with spend_lock:
                total_usd[0] += float(rec.get("cost_usd") or 0.0)
            print(f"[SKIP] {task_id:12s} {arm:8s} {model:30s} | cached passed={rec['passed']}", flush=True)
            return rec
        cid = pinned[task_id]
        messages = [
            {"role": "system", "content": _build_system_prompt(arm)},
            {"role": "user", "content": _build_task_prompt(task_id, arm, cid)},
        ]
        rounds = []
        cell_usd = 0.0
        cell_api_s = 0.0
        cell_tool_s = 0.0
        passed = False
        final_grade = None
        for rnd in range(1, args.max_rounds + 1):
            with spend_lock:
                if total_usd[0] >= args.max_usd:
                    rounds.append({"round": rnd, "stopped": "budget_cap"})
                    break
            reply = _call_openrouter(api_key, model, messages)
            cell_usd += reply["cost_usd"]
            cell_api_s += reply["api_s"]
            with spend_lock:
                total_usd[0] += reply["cost_usd"]
            src = _extract_code(reply["content"])
            if not src:
                grade = {"ok": False, "tool_s": 0.0, "category": "no_code_block", "diagnostic": "No ```ode ... ``` code block found."}
            else:
                grade = _grade_one(src, task_id, arm, cid, target="x86_64", run_native=True)
            cell_tool_s += grade["tool_s"]
            rounds.append({
                "round": rnd,
                "finish_reason": reply["finish_reason"],
                "api_s": reply["api_s"],
                "cost_usd": reply["cost_usd"],
                "prompt_tokens": reply["prompt_tokens"],
                "completion_tokens": reply["completion_tokens"],
                "grade": grade,
                "code": src,
            })
            final_grade = grade
            if grade["ok"]:
                passed = True
                break
            # Keep history concise (`latest` mode: system + initial user + last assistant + last diagnostic)
            messages = [
                messages[0],
                messages[1],
                {"role": "assistant", "content": reply["content"]},
                {
                    "role": "user",
                    "content": (
                        f"Verification failed on round {rnd} ({grade['category']}):\n\n"
                        f"```\n{grade['diagnostic']}\n```\n\n"
                        f"Fix the issue and return the complete corrected ```ode ... ``` file."
                    ),
                },
            ]
        rec = {
            "task": task_id,
            "model": model,
            "arm": arm,
            "pinned_cid": cid,
            "passed": passed,
            "rounds_used": len(rounds),
            "failed_turns": sum(1 for r in rounds if not (r.get("grade") or {}).get("ok")),
            "cost_usd": round(cell_usd, 6),
            "api_s": round(cell_api_s, 3),
            "tool_s": round(cell_tool_s, 3),
            "final_grade": final_grade,
            "rounds": rounds,
        }
        cell_path.write_text(json.dumps(rec, indent=2))
        mark = "PASS" if passed else "FAIL"
        print(
            f"[{mark}] {task_id:12s} {arm:8s} {model:30s} | r={len(rounds)} "
            f"fail={rec['failed_turns']} ${cell_usd:.3f} api={cell_api_s:.1f}s tool={cell_tool_s:.1f}s "
            f"{(final_grade or {}).get('category', 'ok')}",
            flush=True,
        )
        return rec

    t_start = time.time()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futs = [pool.submit(run_cell, t, m, a) for t, m, a in cells]
        for fut in as_completed(futs):
            results.append(fut.result())

    summary = {
        "run_id": "crucible36-rec-array",
        "seed": SEED,
        "wall_s": round(time.time() - t_start, 2),
        "total_usd": round(sum(r["cost_usd"] for r in results), 4),
        "arms": list(ARMS),
        "models": list(MODELS),
        "tasks": list(TASK_ORDER),
        "pinned_cids": pinned,
        "cells": results,
    }
    (out_dir / "results.json").write_text(json.dumps(summary, indent=2))
    print(f"DONE: {sum(r['passed'] for r in results)}/{len(results)} passed, ${summary['total_usd']:.2f} in {summary['wall_s']}s")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--out-dir", default="c36_run")
    ap.add_argument("--max-rounds", type=int, default=6)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--max-usd", type=float, default=45.0)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    if args.dry_run:
        verify_refs()
    else:
        run_live(args)


if __name__ == "__main__":
    main()
