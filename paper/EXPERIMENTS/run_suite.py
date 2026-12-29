#!/usr/bin/env pypy3
"""Push-button automated pre-registered cold-room experiment harness for Ode.

Runs a declarative bank of tasks across frontier models and target architectures
(x86-64 and AArch64), automatically:
  1. Verifying a clean git tree and pinging every model API schema (1-token preflight).
  2. Writing and (optionally) committing `paper/EXPERIMENTS/prereg-<run-id>.md`
     with full 64-hex BLAKE3 hashes BEFORE any task API call begins.
  3. Executing all `(task x model x target)` cells concurrently in isolated sandboxes
     with a cumulative USD cost circuit breaker.
  4. On every passing cell, running `accord verify`, independent dual verification with
     `proof-core/verify2-rs` (`accord-verify-rust`), and real-silicon native hardware tests.
  5. Emitting `paper/EXPERIMENTS/results-<run-id>.json` and `.md` with an automatic
     before/after delta table against an optional `--baseline` results JSON.

No hostnames, IP addresses, or private paths are ever written into published reports.
"""
import argparse
import concurrent.futures
import datetime
import http.client
import json
import os
import platform
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import itertools
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

if __package__:
    from . import workshop
else:
    import workshop

ROOT = Path(__file__).resolve().parent.parent.parent
EXP_DIR = ROOT / "paper" / "EXPERIMENTS"
TASKS_DIR = EXP_DIR / "tasks"
SUITES_DIR = EXP_DIR / "suites"
QUICKSTART_PATH = ROOT / "docs" / "QUICKSTART.md"
ODE_TOOL = ROOT / "lang" / "ode_tool.py"
ACCORD_TOOL = ROOT / "lang" / "accord_tool.py"
VERIFY2_DIR = ROOT / "proof-core" / "verify2-rs"
VERIFY2 = VERIFY2_DIR / "target" / "release" / "accord-verify-rust"
ODE_PYTHON = shutil.which("pypy3") or sys.executable
ODEVERIFY = ROOT / "proof-core" / ".lake" / "build" / "bin" / "accord-verify-lean"

sys.path[:0] = [str(ROOT / "lang"), str(ROOT / "proof-core"), str(ROOT / "kcheck")]


SYSTEM_PROMPT = """\
You are a systems programmer writing verified native machine code in Ode.
You have NEVER seen an implementation of this task before. You are given:
1. The complete Ode Quickstart (`docs/QUICKSTART.md`).
2. The complete target instruction table (`core/x86.tab` or `arm64/arm64.tab`).
3. The complete specification file, which already sits in the working directory
   alongside your `.ode` file.

Your goal is to write ONE complete, self-contained `.ode` file that imports the
specification file and implements the requested entry function for the requested
target architecture so that `ode pack --c-abi` and `accord verify` return `shown`
against the exact canonical contract header in the task prompt.

Rules:
- Keep the exact exported function signature and contract clauses given in the task
  prompt (so its canonical contract ID matches the expected 52-character BLAKE3 ID).
- Write pure Ode 2.0 (`spec fn`, `const`, `struct`, `let x = e`, `var i: u64 := 0`,
  `==` for equality, exact `+`/`-`/`* K` vs wrapping `+%`/`-%`/`*%`, `select(cond, a, b)`,
  `for`/`while` with `invariant`, `join invariant`, `frame(x86_64)` typed stack structs,
  and typed SIMD `u32x4`/`u32x16`) inside either a portable `{ ... }` body or the target
  block shown in the task prompt (`for x86_64 ... { ... }` / `for arm64 { ... }`).
- You may define private helper `fn`s in the same file (in any order);
  plain helper `fn`s automatically use Ode's fast calling convention with exact
  auto-derived `preserves` (or add `calling { preserves_all }` to preserve every
  non-return GPR). Raw assembly inside `for <arch> asm { ... }` also remains valid.
- Output the complete `.ode` source file inside a single fenced code block
  (` ```ode ... ``` `). The evaluation harness runs `ode pack`, `accord verify`,
  `accord-verify-rust`, and native tests automatically on your submission — always
  output your best complete `.ode` candidate (do not withhold code in prose
  because you cannot run the tools locally), except on an optional `LOAD` turn
  when an experience library index is offered.
- Correctness first, compact code always: write a clean, verified implementation
  first, and factor repeated rounds/blocks or multi-stage sub-specs into small
  contracted helper `fn`s, `inline fn` templates, or `unroll k in 0..N { ... }`
  loops rather than copy-pasting hundreds of lines so your entire `.ode` file
  stays compact and never hits the output token limit.
- Do NOT modify the specification file; reference its definitions through the
  `use` alias shown in the task prompt.
- If the compiler, prover, or verifier reports an error, diagnose it and return a
  complete updated `.ode` file in a single ` ```ode ... ``` ` block.\
"""


_LOG_LOCK = threading.Lock()


def _log(msg: str) -> None:
    """Write a complete single-line log event atomically across worker threads."""
    with _LOG_LOCK:
        sys.stdout.write(msg + "\n")
        sys.stdout.flush()


def blake3_bytes_hex(data: bytes) -> str:
    import ode_canon
    return ode_canon.blake3_256(data).hex()


def is_partial_ode_truncation(reply: str, ode_src: str, finish_reason: str | None) -> bool:
    """True when `finish_reason == 'length'` truncated a reply mid-source (unclosed fence
    or unbalanced braces in the extracted `.ode` source)."""
    if finish_reason != "length":
        return False
    normalized = re.sub(r"([^\n`])```([a-zA-Z0-9_]*)[ \t]*(?=\n|$)", r"\1\n```\2", reply or "")
    fence_count = sum(1 for ln in normalized.splitlines() if ln.strip().startswith("```"))
    if fence_count % 2 == 1:
        return True
    # Strip line comments and string literals before counting braces
    depth = 0
    for raw in (ode_src or "").splitlines():
        s = raw.split("//", 1)[0]
        in_str = False
        for ch in s:
            if ch == '"':
                in_str = not in_str
            elif not in_str:
                if ch == "{":
                    depth += 1
                elif ch == "}":
                    depth -= 1
    return depth != 0


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def blake3_hex(path: Path) -> str:
    if shutil.which("b3sum"):
        r = subprocess.run(["b3sum", "--no-names", str(path)], capture_output=True, text=True, check=True)
        return r.stdout.strip().split()[0]
    import ode_canon
    return ode_canon.blake3_256(path.read_bytes()).hex()


def git_head() -> str:
    return subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"],
                          capture_output=True, text=True, check=True).stdout.strip()


def git_dirty() -> str:
    return subprocess.run(["git", "-C", str(ROOT), "status", "--porcelain"],
                          capture_output=True, text=True, check=True).stdout.strip()


def load_openrouter_key() -> str:
    key = os.environ.get("OPENROUTER_API_KEY")
    if key:
        return key.strip()
    auth_path = Path.home() / ".pi" / "agent" / "auth.json"
    if auth_path.exists():
        with auth_path.open("r", encoding="utf-8") as f:
            data = json.load(f)
        ent = data.get("openrouter")
        if isinstance(ent, dict) and ent.get("key"):
            return str(ent["key"]).strip()
        if isinstance(ent, str) and ent:
            return ent.strip()
    raise RuntimeError("No OpenRouter API key found in OPENROUTER_API_KEY or ~/.pi/agent/auth.json")


def _format_messages_for_model(model: str, messages: list[dict]) -> list[dict]:
    """Attach Anthropic ephemeral prompt caching to the static system + initial user prefix."""
    if not model.startswith("anthropic/"):
        return messages
    out = []
    cached_user = False
    for m in messages:
        role = m.get("role")
        content = m.get("content")
        if isinstance(content, str) and (role == "system" or (role == "user" and not cached_user)):
            if role == "user":
                cached_user = True
            out.append({
                "role": role,
                "content": [{"type": "text", "text": content, "cache_control": {"type": "ephemeral"}}],
            })
        else:
            out.append(m)
    return out


def _build_openrouter_payload(
    model: str, messages: list[dict], *, temperature: float = 0.2,
    max_tokens: int = 16000, effort: str = "medium", provider_sort: str = "throughput",
    stream: bool = False,
) -> dict:
    if model.startswith("z-ai/"):
        reasoning_cfg = {"max_tokens": 12288}
    else:
        reasoning_cfg = {"effort": effort}
    payload = {
        "model": model,
        "max_tokens": max_tokens,
        "reasoning": reasoning_cfg,
        "messages": _format_messages_for_model(model, messages),
    }
    # Models that enforce mandatory reasoning and do not advertise `temperature` on OpenRouter.
    if not model.startswith(("amazon/ergo", "anthropic/claude-fable", "openai/gpt-6")):
        payload["temperature"] = temperature
    if provider_sort:
        payload["provider"] = {"sort": provider_sort}
    if stream:
        payload["stream"] = True
        payload["stream_options"] = {"include_usage": True}
    return payload


class _HedgeCancelled(Exception):
    """Raised internally when a losing hedged SSE stream is aborted after the winner arrives."""


class _TransientStreamError(RuntimeError):
    """Retryable mid-stream server/rate-limit error emitted inside an OpenRouter SSE chunk."""


def _is_transient_stream_error(err: dict) -> bool:
    code = err.get("code")
    if isinstance(code, int) and (code >= 500 or code in (408, 429)):
        return True
    msg = str(err.get("message") or "").lower()
    return any(tok in msg for tok in (
        "server had an error",
        "internal server error",
        "overloaded",
        "rate limit",
        "temporarily unavailable",
        "bad gateway",
        "service unavailable",
        "gateway timeout",
        "upstream",
    ))


def _extract_response_socket(resp):
    """Best-effort extraction of the underlying socket from a urllib/http.client response."""
    fp = getattr(resp, "fp", None)
    raw = getattr(fp, "raw", None)
    sock = getattr(raw, "_sock", None)
    if sock is None:
        sock = getattr(raw, "sock", None)
    if sock is None:
        sock = getattr(fp, "_sock", None)
    return sock


def _abort_transport(resp, sock):
    """Interrupt a blocked HTTP/TLS read by shutting down and closing the underlying socket."""
    if sock is not None:
        try:
            sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            sock.close()
        except OSError:
            pass
    else:
        try:
            resp.close()
        except Exception:
            pass


def _read_sse_response(
    resp, *, cancel_event: "threading.Event | None" = None,
    stall_timeout_s: float = 0.0, max_wait_s: float = 240.0,
    deadline_monotonic: float | None = None,
) -> tuple[str, dict]:
    """Read an OpenRouter SSE chat-completions stream, assembling content, finish_reason,
    and usage/cost. Uses a blocking read with an interrupt watchdog (never short retryable
    socket timeouts, which poison CPython's `socket.SocketIO` on timeout) so silently
    thinking models survive arbitrarily long TTFT pauses while losing hedges and absolute
    deadlines still abort immediately even mid-line."""
    t_start = time.monotonic()
    abs_deadline = deadline_monotonic
    if max_wait_s > 0:
        cap = t_start + float(max_wait_s)
        abs_deadline = cap if abs_deadline is None else min(abs_deadline, cap)

    sock = _extract_response_socket(resp)
    # Set the socket timeout strictly to the terminal wait bound (never a short poll).
    if sock is not None and hasattr(sock, "settimeout"):
        term_s = None
        if abs_deadline is not None:
            term_s = max(0.05, abs_deadline - t_start)
        if stall_timeout_s > 0:
            term_s = float(stall_timeout_s) if term_s is None else min(term_s, float(stall_timeout_s))
        if term_s is not None:
            try:
                sock.settimeout(term_s)
            except OSError:
                pass

    last_activity = [t_start]
    abort_reason: list[str | None] = [None]
    done_event = threading.Event()
    wd_thread = None

    if cancel_event is not None or abs_deadline is not None or stall_timeout_s > 0:
        def _watchdog():
            while not done_event.wait(0.05):
                if cancel_event is not None and cancel_event.is_set():
                    abort_reason[0] = "cancel"
                    _abort_transport(resp, sock)
                    return
                now_w = time.monotonic()
                if stall_timeout_s > 0 and (now_w - last_activity[0]) >= stall_timeout_s:
                    abort_reason[0] = "stall"
                    _abort_transport(resp, sock)
                    return
                if abs_deadline is not None and now_w >= abs_deadline:
                    abort_reason[0] = "deadline"
                    _abort_transport(resp, sock)
                    return

        wd_thread = threading.Thread(target=_watchdog, name="sse-watchdog", daemon=True)
        wd_thread.start()

    content_parts: list[str] = []
    usage: dict = {}
    finish_reason: str | None = None
    saw_done = False
    ttfb_s: float | None = None
    first_reasoning_s: float | None = None
    first_content_s: float | None = None
    provider_name: str | None = None

    def _check_limits(now_t: float):
        if cancel_event is not None and cancel_event.is_set() or abort_reason[0] == "cancel":
            raise _HedgeCancelled("losing hedge stream cancelled")
        if abort_reason[0] == "stall" or (stall_timeout_s > 0 and (now_t - last_activity[0]) >= stall_timeout_s):
            raise TimeoutError(
                f"OpenRouter SSE stream stalled for {now_t - last_activity[0]:.1f}s without token activity"
            )
        if abort_reason[0] == "deadline" or (abs_deadline is not None and now_t >= abs_deadline):
            raise TimeoutError(
                f"OpenRouter SSE stream exceeded {max_wait_s:.0f}s wait limit"
            )

    try:
        while True:
            _check_limits(time.monotonic())
            try:
                raw_line = resp.readline()
            except (TimeoutError, OSError, http.client.HTTPException, ValueError) as exc:
                now = time.monotonic()
                if cancel_event is not None and cancel_event.is_set() or abort_reason[0] == "cancel":
                    raise _HedgeCancelled("losing hedge stream cancelled") from exc
                if abort_reason[0] == "stall":
                    raise TimeoutError(
                        f"OpenRouter SSE stream stalled for {now - last_activity[0]:.1f}s without token activity"
                    ) from exc
                if abort_reason[0] == "deadline":
                    raise TimeoutError(
                        f"OpenRouter SSE stream exceeded {max_wait_s:.0f}s wait limit"
                    ) from exc
                if isinstance(exc, ValueError):
                    raise
                if isinstance(exc, TimeoutError) or "timed out" in str(exc).lower():
                    if stall_timeout_s > 0 and (now - last_activity[0]) >= stall_timeout_s:
                        raise TimeoutError(
                            f"OpenRouter SSE stream stalled for {now - last_activity[0]:.1f}s without token activity"
                        ) from exc
                    raise TimeoutError(
                        f"OpenRouter SSE stream exceeded {max_wait_s:.0f}s wait limit"
                    ) from exc
                raise

            now = time.monotonic()
            _check_limits(now)
            if not raw_line:
                break
            line = raw_line.decode("utf-8", "replace").strip()
            if not line or line.startswith(":"):
                continue
            if not line.startswith("data:"):
                continue
            data_str = line[5:].strip()
            if data_str == "[DONE]":
                saw_done = True
                break
            try:
                chunk = json.loads(data_str)
            except json.JSONDecodeError as exc:
                if not raw_line.endswith(b"\n"):
                    raise http.client.IncompleteRead("".join(content_parts).encode("utf-8"), None) from exc
                raise
            if isinstance(chunk.get("error"), dict):
                err = chunk["error"]
                msg = f"OpenRouter stream error: {err.get('message') or err}"
                if _is_transient_stream_error(err):
                    raise _TransientStreamError(msg)
                raise RuntimeError(msg)
            if ttfb_s is None:
                ttfb_s = round(now - t_start, 2)
            if provider_name is None and isinstance(chunk.get("provider"), str) and chunk["provider"].strip():
                provider_name = chunk["provider"].strip()
            if isinstance(chunk.get("usage"), dict):
                usage.update(chunk["usage"])
                last_activity[0] = now
            choices = chunk.get("choices") or []
            if choices:
                ch = choices[0]
                delta = ch.get("delta") or {}
                piece = delta.get("content")
                if piece:
                    if first_content_s is None:
                        first_content_s = round(now - t_start, 2)
                    content_parts.append(piece)
                    last_activity[0] = now
                elif delta.get("reasoning") or delta.get("reasoning_content") or delta.get("reasoning_details"):
                    if first_reasoning_s is None:
                        first_reasoning_s = round(now - t_start, 2)
                    last_activity[0] = now
                if ch.get("finish_reason"):
                    finish_reason = ch["finish_reason"]
                    last_activity[0] = now
    finally:
        done_event.set()
        if wd_thread is not None:
            wd_thread.join(timeout=1.0)
        try:
            resp.close()
        except Exception:
            pass

    if not saw_done and finish_reason is None:
        raise http.client.IncompleteRead("".join(content_parts).encode("utf-8"), None)
    usage["finish_reason"] = finish_reason
    if ttfb_s is not None:
        usage["ttfb_s"] = ttfb_s
    if first_reasoning_s is not None:
        usage["first_reasoning_s"] = first_reasoning_s
    if first_content_s is not None:
        usage["first_content_s"] = first_content_s
    if provider_name is not None:
        usage["provider_name"] = provider_name
    return "".join(content_parts).strip(), usage


def call_openrouter(model: str, messages: list[dict], api_key: str,
                    temperature: float = 0.2, max_tokens: int = 16000,
                    effort: str = "medium", timeout: int = 240,
                    run_title: str = "Ode Pre-Registered Suite",
                    provider_sort: str = "throughput",
                    slow_drop_s: float = 120.0,
                    admit_until_ns: int | None = None,
                    deadline_monotonic: float | None = None,
                    stream: bool = False,
                    stall_timeout_s: float = 0.0,
                    cancel_event: "threading.Event | None" = None) -> tuple[str, dict, float]:
    payload = _build_openrouter_payload(
        model, messages, temperature=temperature, max_tokens=max_tokens,
        effort=effort, provider_sort=provider_sort, stream=stream,
    )
    last_err = None
    max_attempts = 5
    slow_drops = 0
    t_call0 = time.monotonic()
    for attempt in range(max_attempts):
        if admit_until_ns is not None and time.monotonic_ns() >= admit_until_ns:
            raise RuntimeError('session window ended before API request')
        if cancel_event is not None and cancel_event.is_set():
            raise _HedgeCancelled("cancelled before attempt")
        eff_timeout = timeout
        if deadline_monotonic is not None:
            rem = deadline_monotonic - time.monotonic()
            if rem <= 0:
                raise RuntimeError(f"OpenRouter request deadline exceeded before attempt {attempt + 1}: {last_err}")
            eff_timeout = min(eff_timeout, rem)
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
        attempt_deadline = t0 + float(eff_timeout)
        if deadline_monotonic is not None:
            attempt_deadline = min(attempt_deadline, deadline_monotonic)
        try:
            with urllib.request.urlopen(req, timeout=eff_timeout) as resp:
                if stream:
                    content, usage = _read_sse_response(
                        resp, cancel_event=cancel_event,
                        stall_timeout_s=stall_timeout_s,
                        max_wait_s=eff_timeout,
                        deadline_monotonic=attempt_deadline,
                    )
                else:
                    data = json.loads(resp.read().decode("utf-8"))
                    ch = data["choices"][0]
                    content = (ch["message"].get("content") or "").strip()
                    usage = data.get("usage", {})
                    usage["finish_reason"] = ch.get("finish_reason")
                    if isinstance(data.get("provider"), str) and data["provider"].strip():
                        usage["provider_name"] = data["provider"].strip()
            dt = time.monotonic() - t0
            total_dt = time.monotonic() - t_call0
            usage["api_attempts"] = attempt + 1
            usage["api_last_attempt_s"] = round(dt, 2)
            return content, usage, total_dt
        except _HedgeCancelled:
            raise
        except (
            urllib.error.HTTPError,
            urllib.error.URLError,
            http.client.HTTPException,
            json.JSONDecodeError,
            TimeoutError,
            OSError,
            _TransientStreamError,
        ) as exc:
            dt = time.monotonic() - t0
            last_err = exc
            try:
                if cancel_event is not None and cancel_event.is_set():
                    raise _HedgeCancelled("cancelled during error recovery") from exc
                if isinstance(exc, urllib.error.HTTPError) and exc.code < 500 and exc.code != 429:
                    body = exc.read().decode("utf-8", "replace")[:400]
                    raise RuntimeError(f"HTTP {exc.code}: {body}") from exc
            finally:
                if isinstance(exc, urllib.error.HTTPError):
                    exc.close()
            if dt >= slow_drop_s:
                slow_drops += 1
                if slow_drops >= 2:
                    raise RuntimeError(
                        f"OpenRouter request failed after {attempt + 1} slow attempts ({dt:.0f}s): {last_err}"
                    ) from last_err
            if attempt + 1 >= max_attempts:
                break
            backoff = min(16.0, 1.5 * (2 ** attempt))
            if deadline_monotonic is not None:
                rem_after = deadline_monotonic - time.monotonic()
                if rem_after <= 0:
                    raise RuntimeError(
                        f"OpenRouter request deadline exceeded after attempt {attempt + 1}: {last_err}"
                    ) from last_err
                backoff = min(backoff, rem_after)
            if cancel_event is not None:
                if cancel_event.wait(backoff):
                    raise _HedgeCancelled("cancelled during retry backoff") from exc
            else:
                time.sleep(backoff)
    raise RuntimeError(f"OpenRouter request failed after {max_attempts} attempts: {last_err}") from last_err


def call_openrouter_hedged(
    model: str, messages: list[dict], api_key: str, *,
    hedge_after_s: float = 0.0, budget: "BudgetGuard | None" = None, **kwargs,
) -> tuple[str, dict, float]:
    """Strict latency-only speculative hedging: if the primary HTTP call has not returned
    within `hedge_after_s` seconds, launch one duplicate request and return whichever HTTP
    response arrives first (cancelling the losing SSE stream immediately)."""
    if hedge_after_s <= 0.0:
        return call_openrouter(model, messages, api_key, **kwargs)
    import queue
    q: queue.Queue = queue.Queue()
    done_flag = threading.Event()
    call_kw = dict(kwargs)
    call_kw["cancel_event"] = done_flag

    def _worker():
        try:
            res = call_openrouter(model, messages, api_key, **call_kw)
            if done_flag.is_set():
                if budget is not None:
                    budget.add(float(res[1].get("cost") or 0.0))
            else:
                q.put((True, res))
        except _HedgeCancelled:
            pass
        except Exception as exc:
            if not done_flag.is_set():
                q.put((False, exc))

    t1 = threading.Thread(target=_worker, daemon=True)
    t1.start()
    try:
        ok, val = q.get(timeout=hedge_after_s)
        done_flag.set()
        if ok:
            return val
        raise val
    except queue.Empty:
        pass

    t2 = threading.Thread(target=_worker, daemon=True)
    t2.start()
    last_exc = None
    for _ in range(2):
        ok, val = q.get()
        if ok:
            done_flag.set()
            return val
        last_exc = val
    done_flag.set()
    raise last_exc


def preflight_ping(models: list[str], api_key: str, effort: str,
                   provider_sort: str = "throughput") -> dict[str, dict]:
    """Send a tiny 1-word ping to every model in parallel to verify ID & schema before spending."""
    def _ping(m: str) -> tuple[str, dict]:
        content, usage, dt = call_openrouter(
            m, [{"role": "user", "content": "Reply with the single word OK."}],
            api_key, temperature=0.0, max_tokens=64, effort="low", timeout=60,
            run_title="Ode Suite Preflight", provider_sort=provider_sort,
        )
        return m, {"ok": True, "reply": content[:32], "cost_usd": float(usage.get("cost") or 0.0), "s": round(dt, 2)}

    out = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=len(models)) as ex:
        futs = [ex.submit(_ping, m) for m in models]
        for fut in concurrent.futures.as_completed(futs):
            m, info = fut.result()
            out[m] = info
    return out


def has_ode_declaration(src: str) -> bool:
    """Return True iff `src` contains at least one top-level Ode 2.0 declaration (not pure prose)."""
    return bool(re.search(
        r"^\s*(?:(?:extern\s+\"C\"\s+)?(?:override\s+)?(?:inline\s+|spec\s+)?fn\s+[A-Za-z_][A-Za-z0-9_]*\b"
        r"|use\s+[A-Za-z_][A-Za-z0-9_]*\s*=\s*\""
        r"|const\s+[A-Za-z_][A-Za-z0-9_]*\s*:"
        r"|(?:struct|type|proto|mixin|module)\s+[A-Za-z_][A-Za-z0-9_]*\b)",
        src or "",
        re.M,
    ))


def _append_repair_turn(
    messages: list[dict],
    base_prefix_len: int,
    prior_round_notes: list[str],
    history_mode: str,
    assistant_content: str,
    user_content: str,
    retained_loads: list[str] | None = None,
) -> list[dict]:
    """Append one repair round, compacting earlier turns when `history_mode == 'latest'`
    while preserving any experience files loaded on later rounds."""
    if history_mode == "latest":
        messages = list(messages[:base_prefix_len])
        if retained_loads:
            messages.append({
                "role": "user",
                "content": "Retained experience files loaded during repair:\n\n" + "\n\n".join(retained_loads),
            })
        if len(prior_round_notes) > 1:
            messages.append({
                "role": "user",
                "content": "Prior attempt summary: " + "; ".join(prior_round_notes[:-1]),
            })
    messages.append({"role": "assistant", "content": assistant_content})
    messages.append({"role": "user", "content": user_content})
    return messages


def extract_ode_source(reply: str, entry_fn: str) -> str:
    """Extract the `.ode` source from fenced markdown blocks cleanly (line-based parser).
    Handles prose containing earlier backticks, nested/repeated fences, inline fences after
    model commentary tags (e.g. `<|eom|>```ode`), and unclosed trailing fences."""
    # If a model emitted an inline opening or closing fence glued directly onto preceding prose
    # or a control tag (e.g. `<|eom|>```ode` or `Fixed stack usage.```ode`), break before the ```
    # so the line-based parser sees the fence cleanly.
    normalized = re.sub(r"([^\n`])```([a-zA-Z0-9_]*)[ \t]*(?=\n|$)", r"\1\n```\2", reply)
    blocks: list[str] = []
    cur: list[str] | None = None
    for raw_ln in normalized.splitlines():
        s = raw_ln.strip()
        if s.startswith("```"):
            tag = s[3:].strip()
            if cur is None:
                cur = []
            elif tag:
                # A fence line with an explicit language tag (e.g. ```ode) starts a fresh block
                # rather than closing an earlier unclosed prose fence.
                if cur:
                    blocks.append("\n".join(cur))
                cur = []
            else:
                blocks.append("\n".join(cur))
                cur = None
        elif cur is not None:
            cur.append(raw_ln)
    if cur:
        blocks.append("\n".join(cur))
    if blocks:
        fn_re = re.compile(rf"\bfn\s+{re.escape(entry_fn)}\b")
        for b in reversed(blocks):
            if fn_re.search(b):
                return b.strip() + "\n"
        return blocks[-1].strip() + "\n"
    return reply.strip() + "\n"


def extract_primary_diagnostic(out: str) -> str:
    """Return the primary failure block of a tool diagnostic, stripping appended speculative
    lookahead, secondary modular helper summaries, and follow-on `also, in fn` compile blocks."""
    primary = out or ""
    for sep in (
        "\n  with these declarations written,",
        "\nalso, other functions in this file also fail proof",
        "\nalso, in fn ",
    ):
        idx = primary.find(sep)
        if idx >= 0:
            primary = primary[:idx]
    return primary


def storage_failure(output: str) -> bool:
    """Resource stops from the tool or the final line of an older traceback."""
    return (output.startswith('ode: workspace storage exhausted:') or
            bool(re.search(r'(?m)^OSError: \[Errno (?:28|122)\] (?:No space left on device|Disk quota exceeded)', output)))


def pack_feedback(output: str, record: dict) -> str:
    """Give the cOder the diagnostic. Keep search measurements separate.

    Compile errors can precede JSON output. A search limit is a stop cause,
    while the selected request remains useful for paired category counts.
    """
    if storage_failure(output):
        record['stop_cause'] = 'workspace_storage'
        return 'Tool storage exhausted. The system could not write a working file; this is not a source diagnostic.'
    try:
        payload, end = json.JSONDecoder().raw_decode(output)
    except ValueError:
        return output
    if not isinstance(payload, dict):
        return output
    if payload.get('draft'):
        record['draft'] = payload['draft']
    if payload.get('stop_cause'):
        record['stop_cause'] = payload['stop_cause']
    if payload.get('selected'):
        record['selected'] = payload['selected']
    if payload.get('stop_cause') in ('verifier_disagreement', 'evidence_rejected'):
        record['verifiers'] = payload['verifiers']
    if payload.get('search'):
        # Discard the per-query transcript, not the distinction between the
        # main search, cache reuse, and probes of other functions.
        search = payload['search']
        if not isinstance(search, dict):
            raise ValueError('pack search metadata must be a function map')
        for fn in search.values():
            if not isinstance(fn, dict):
                raise ValueError('pack search metadata must describe each function')
            for attempt in fn.get('attempts', []):
                attempt.pop('events', None)
        record['proof_search'] = search
    diag = payload.get('diagnostic')
    return (diag + output[end:]).strip() if isinstance(diag, str) else output


def classify_failure(stage: str, out: str, rc: int, selected=None) -> str:
    if storage_failure(out) or out.startswith('Tool storage exhausted.'):
        return 'workspace_storage'
    primary = extract_primary_diagnostic(out)
    low = primary.lower()
    if "refused with a proof" in low or "false on probe #" in low:
        return "concrete_counterexample"
    if re.search(r'a (?:tail )?call of \S+, which is not a function shown before this one', low):
        return 'call_target_not_shown'
    if rc == 124 or "timeout after" in low:
        return "prover_timeout"
    if "4095-byte immediate limit" in low:
        return "frame_encoding"
    if "list equality in a scalar invariant" in low:
        return "unsupported_spec_or_hl"
    if ("exceeding explicit `stack" in low
            or "exceeding declared `stack" in low
            or "more stack than this function's contract allows" in low
            or "call/bl stack budget exhausted" in low
            or "exceeds the contract's `stack` budget" in low):
        return "stack_budget_exceeded"
    if ("has no free register" in low
            or "needs another temporary register" in low
            or "no free call-preserved register" in low
            or ("live across call(s)" in low and "silent stack spilling is disabled" in low)):
        return "reg_alloc_no_free_reg"
    if "prover resource limit reached" in low or "symbolic state grew past" in low:
        return "prover_fact_cap"
    if "fast-fail prover stopped" in low:
        return "prover_fast_fail"
    if 'no proof rule for this and mask' in low:
        return 'mask_shape'
    # Classify the request separately from the reason the search stopped.
    # Archived reports can lack the structured record.
    recorded = (selected or {}).get('request')
    match = (re.match(r'(need \w+)\b', recorded) if recorded else
             re.search(r'(?m)^\s*(?:refused:\s*(?:arith:\s*)?)?(need \w+)\b', low))
    request = match[1] if match else ''
    if request in ('need know', 'need branch', 'need branch_neq', 'need shift', 'need samebyte'):
        return 'proof_choice'
    if request == 'need below':
        return 'arith_need_below'
    if request == 'need compare' or 'cannot decide: is ' in low:
        return 'arith_need_compare'
    if recorded and request in ('need entail', 'need same'):
        return 'arith_need_entail'
    if request in ('need held', 'need spec'):
        return 'spec_need_open'
    if 'a condition that is not true or false' in low:
        return 'spec_condition_not_decided'
    if 'an output field bound (`outbelow`) was not shown at return' in low:
        return 'output_field_bound'
    if 'a `let`: not here yet' in low:
        return 'unsupported_spec_or_hl'
    if "malformed `writes` clause" in low:
        return "compile_or_parse_error"
    if ("ode does not use semicolons" in low or "calling {" in low or "calling `" in low
            or "in `calling`" in low or "expected `=`" in low or "expected '='" in low
            or "unexpected `;`" in low or "unexpected ';'" in low or "calling" in low and "unexpected" in low):
        return "calling_syntax_error"
    if "no row in" in low and ".tab matches" in low:
        return "isa_table_error"
    if 'list length or width disagrees with the written range' in low:
        return 'spec_fact_form'
    if "a byte of what is no run of bytes" in low:
        return "spec_operand_kind"
    if (
        "return address (x30)" in low
        or "stack pointer (sp)" in low
        or "values kept out of the trace" in low
        or "respect the caller's trace contract" in low
        or "must be `trace`-authorized" in low
    ):
        return "trace_refusal"
    if "the address to return to" in low:
        return "return_address_refusal"
    if "a register a callee keeps" in low:
        return "kept_reg_refusal"
    if "contract_id_mismatch" in low or "the contract in this file is" in low or "expected contract" in low:
        return "contract_id_mismatch"
    if ("the specification's words are not followed" in low
            or "bytes of the frame that are not known words" in low
            or "bytes at a place of a run that is no number" in low
            or "no turn of each word" in low):
        return "word_vector_rule"
    if "definitions opened one inside another, too many deep" in low:
        return "spec_depth_limit"
    if ("need spec" in low or "need held" in low
            or "a use of a definition opened where a number is needed" in low
            or "a number is expected (or a use of a definition whose value is held)" in low):
        return "spec_need_open"
    if (
        "is not one run" in low
        or ("writes " in low and "not one run" in low)
        or "writes a run of bytes for its caller and does more" in low
        or "byte-output call rule does not cover" in low
        or "call output must cover whole" in low
        or "bytes to write that are not seen to lie in" in low
        or "but not one array of which its contract says" in low
        or "a called function is given to write what is not whole words" in low
    ):
        return "call_write_contract"
    if "what a called function" in low or "a called function is given a run of bytes" in low or "bytes to change that are no `mut` array" in low:
        return "call_contract_args"
    non_hint_low = "\n".join(
        ln for ln in low.splitlines() if not ln.lstrip().startswith("hint:")
    )
    if (
        "place`" in low or "place {" in low or "at the place" in low or "does not drop" in low
        or "a byte of the run is not known written" in low
        or "word terms cover this element" in low
        or "where the written places begin is not known" in low
        or "what is written does not reach from where the place says" in low
        or "a place says what is written" in low
        or "what a place says is written is said by the use of a definition" in low
        or "local buffer" in non_hint_low
        or ("a write to a run given only to read" in low and ("constant offset" in low or "buf`" in low))
        or "a read of the frame where nothing was written" in low
        or "the proof has no value for this frame read" in low
        or "a read that is neither of the frame nor of a run given" in low
        or "the frame does not hold what it held on first coming there" in low
        or "a write at a place not known apart from one written before" in low
    ):
        return "place_error"
    if request in ('need entail', 'need same'):
        return 'arith_need_entail'
    if "a write to a run given only to read" in low:
        return "write_permission_error"
    if ("a use of a definition can only be said to be equal to a number" in low
            or "can only say a definition equals" in low
            or "a fact that is no comparison" in low
            or "is not a comparison" in low
            or "a list is expected" in low):
        return "spec_fact_form"
    if "stands for nothing here" in low or "no such name" in low or "no definition " in low:
        return "spec_name_scope"
    if "lt or ge is expected" in low:
        return "proof_step_mismatch"
    if "no rule for >>" in low or "no rule for <<" in low:
        return "spec_unsupported_op"
    if "unsupported return type" in low:
        return "compile_or_parse_error"
    if ("cannot be named directly" in low or "unknown vector intrinsic" in low or "unsupported" in low
            or "does not read yet" in low or "a product of two unknowns" in low
            or "a list made thing by thing" in low or "a part of a list: not here yet" in low
            or "a list written out where a number" in low
            or "a called function's `ensures` that is not the list" in low):
        return "unsupported_spec_or_hl"
    if re.search(r"\bfunction\s+\S+\s+not found\b|\bno function [a-z_]\w*\b", low):
        return "entry_missing"
    if "takes another number of things" in low:
        return "compile_or_parse_error"
    if stage == "pack" and (
        "statement:" in low
        or (
            not (
                "refused in " in low or "\nrefused:" in low or low.startswith("refused:")
                or "need entail" in low or "need compare" in low or "need spec" in low
                or "need held" in low or "need below" in low
            ) and (
                ("line " in low and ":" in low)
                or "every ode function must have a contract" in low
                or "which is a specification `def`" in low
                or "which is a specification `spec fn`" in low
                or "no `fn` implementation found for target" in low
                or "in c-abi registers" in low
                or "abi register arguments" in low
                or "does not fit" in low
                or "hlerr" in low or "unifiederr" in low or "specerr" in low
            )
        )
    ):
        return "compile_or_parse_error"
    return "other"


CORRECTNESS_ONLY_ARMS = frozenset({"exp_prompt", "exp_selfload"})


def _extract_usage_details(usage: dict | None) -> tuple[int | None, int | None]:
    """Extract (reasoning_tokens, cached_tokens) from OpenRouter usage payloads."""
    if not isinstance(usage, dict):
        return None, None
    cdet = usage.get("completion_tokens_details") or {}
    pdet = usage.get("prompt_tokens_details") or {}
    rtok = cdet.get("reasoning_tokens") if isinstance(cdet, dict) else None
    ctok = pdet.get("cached_tokens") if isinstance(pdet, dict) else None
    return (int(rtok) if rtok is not None else None), (int(ctok) if ctok is not None else None)


def provider_error_kind(message):
    """Describe the recorded service response, not the candidate program."""
    low = message.lower()
    if 'flagged' in low and 'usage policy' in low:
        return 'policy'
    if 'rate limit' in low or 'http 429' in low:
        return 'rate_limit'
    return 'request_failed'


def _is_native_transport_error(out: str) -> bool:
    low = (out or "").lower()
    return any(tok in low for tok in (
        "timed out", "timeout", "connection refused", "connection reset",
        "broken pipe", "relay error", "urlerror", "ssh:", "remote closed",
        "could not connect", "name or service not known",
    ))


ARM_ENV = {
    "auto": {"ODE_HL_NO_SPILL": "0"},
    "no_spill": {"ODE_HL_NO_SPILL": "1"},
    "legacy": {
        "ODE_HL_AUTO_KEEPS": "0",
        "ODE_HL_RECLAIM_PARAMS": "0",
        "ODE_HL_NO_SPILL": "0",
    },
    "ode_reg": {
        "ODE_HL_AUTO_KEEPS": "1",
        "ODE_HL_RECLAIM_PARAMS": "1",
        "ODE_HL_NO_SPILL": "1",
    },
    "ode": {},
}


def run_tool(cmd: list[str], cwd: Path, extra_env: dict | None = None) -> tuple[int, str, float]:
    t0 = time.monotonic()
    env = None
    if extra_env:
        env = dict(os.environ)
        env.update(extra_env)
    r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, env=env)
    return r.returncode, (r.stdout + "\n" + r.stderr).strip(), time.monotonic() - t0


def expected_contract_id_for(task: dict, target: str) -> str:
    by_t = task.get("expected_contract_ids")
    if isinstance(by_t, dict) and target in by_t:
        return by_t[target]
    return task["expected_contract_id"]


def run_verify2_on_bundle(out_o: Path, target: str, expected: str) -> tuple[bool, str, float]:
    """Ask the Rust reader about the same order as the separate Lean audit."""
    import delivered
    import ode_audit
    t0 = time.monotonic()
    try:
        result = ode_audit.audit_binary(str(out_o), contract=expected, verifier="rust")
        if result["verdict"] != "shown":
            raise ValueError("; ".join(result["errors"]))
        if result["target"] != target.replace("_", "-"):
            raise ValueError(f"expected {target}, got {result['target']}")
        n = result["coverage"]["functions"]
        return True, f"shown ({n} functions, verify2)", time.monotonic() - t0
    except Exception as exc:
        return False, f"refused: {exc}", time.monotonic() - t0


def run_native_test(out_o: Path, task: dict, target: str, x86_exec_script: str | None,
                    arm64_exec_script: str | None = None) -> tuple[str, str]:
    """Execute the verified binary on real silicon matching the target."""
    harness = ROOT / task['native_harness']
    if not harness.exists():
        return 'skipped', 'no native harness configured'
    if not task.get('native_header'):
        return _native(out_o, task, target, harness, x86_exec_script, arm64_exec_script)
    # The relay takes one translation unit. Feed identical source on both targets.
    header = ROOT / task['native_header']
    include = f'#include "{header.name}"'
    code = harness.read_text(encoding='utf-8')
    if code.count(include) != 1 or harness.parent != header.parent:
        raise ValueError('native test requires one adjacent header')
    with tempfile.TemporaryDirectory(prefix='ode_fixture_') as tmp:
        unit = Path(tmp) / harness.name
        unit.write_text(code.replace(include, header.read_text(encoding='utf-8')), encoding='utf-8')
        return _native(out_o, task, target, unit, x86_exec_script, arm64_exec_script)


def _native(out_o, task, target, harness, x86_exec_script, arm64_exec_script):
    if target == "arm64":
        if platform.system() == "Darwin" and platform.machine() == "arm64":
            import struct
            import ode_audit
            raw = out_o.read_bytes()
            elf = delivered.parse_elf64(raw)
            text_bytes = bytearray(elf["by_name"][".text"][0]["body"])
            syms_by_idx = {s["index"]: s for s in elf["symbols"]}
            # Apply internal AArch64 branch/call relocations (R_AARCH64_JUMP26=282, R_AARCH64_CALL26=283)
            for rsec in elf["by_name"].get(".rela.text", []):
                rbody = rsec["body"]
                for off in range(0, len(rbody), 24):
                    r_offset, r_info, r_addend = struct.unpack_from("<QQq", rbody, off)
                    r_sym = r_info >> 32
                    r_type = r_info & 0xFFFFFFFF
                    if r_type in (282, 283):
                        target_off = syms_by_idx[r_sym]["value"] + r_addend
                        disp = (target_off - r_offset) >> 2
                        word = struct.unpack_from("<I", text_bytes, r_offset)[0]
                        word = (word & 0xFC000000) | (disp & 0x03FFFFFF)
                        struct.pack_into("<I", text_bytes, r_offset, word)
            cid = expected_contract_id_for(task, target)
            sym_names = {f"accord_{cid}", f"ode_{cid}"}
            entry_off = None
            for s in elf["symbols"]:
                if s["name"] in sym_names:
                    entry_off = s["value"]
                    break
            if entry_off is None:
                return "fail", f"symbol accord_{cid} not found in .o"
            with tempfile.TemporaryDirectory(prefix="ode_nat_arm64_") as td:
                td_p = Path(td)
                bin_p = td_p / "text.bin"
                exe_p = td_p / "run_arm64"
                bin_p.write_bytes(text_bytes)
                rc_c, out_c, _ = run_tool(["cc", "-O2", "-DNATIVE_JIT_BIN", str(harness), "-o", str(exe_p)], td_p)
                if rc_c != 0:
                    return "fail", f"cc failed: {out_c[:200]}"
                rc_r, out_r, _ = run_tool([str(exe_p), str(bin_p), str(entry_off)], td_p)
                if rc_r == 0 and "NATIVE_PASS" in out_r:
                    return "pass", out_r.splitlines()[-1].strip()
                return "fail", out_r[:200]
        if arm64_exec_script:
            cid = expected_contract_id_for(task, target)
            rc_r, out_r, _ = run_tool([arm64_exec_script, str(out_o), str(harness), cid], out_o.parent)
            if rc_r == 0 and "NATIVE_PASS" in out_r:
                return "pass", [l for l in out_r.splitlines() if "NATIVE_PASS" in l][-1].strip()
            st = "transport_error" if _is_native_transport_error(out_r) else "fail"
            return st, out_r[:200]
        return "skipped", f"local host is {platform.system()}/{platform.machine()}"
    if target == "x86_64":
        if platform.system() == "Linux" and platform.machine() == "x86_64":
            cid = expected_contract_id_for(task, target)
            import ode_audit
            syms = {s["name"] for s in delivered.parse_elf64(out_o.read_bytes())["symbols"]}
            alias = [f"-Dode_{cid}=accord_{cid}"] if f"accord_{cid}" in syms and f"ode_{cid}" not in syms else []
            with tempfile.TemporaryDirectory(prefix="ode_nat_x86_") as td:
                td_p = Path(td)
                exe_p = td_p / "run_x86"
                rc_c, out_c, _ = run_tool(["cc", "-O2", *alias, str(harness), str(out_o), "-o", str(exe_p)], td_p)
                if rc_c != 0:
                    return "fail", f"cc failed: {out_c[:200]}"
                rc_r, out_r, _ = run_tool([str(exe_p)], td_p)
                if rc_r == 0 and "NATIVE_PASS" in out_r:
                    return "pass", out_r.splitlines()[-1].strip()
                return "fail", out_r[:200]
        if x86_exec_script:
            rc_r, out_r, _ = run_tool([x86_exec_script, str(out_o), str(harness)], out_o.parent)
            if rc_r == 0 and "NATIVE_PASS" in out_r:
                return "pass", [l for l in out_r.splitlines() if "NATIVE_PASS" in l][-1].strip()
            st = "transport_error" if _is_native_transport_error(out_r) else "fail"
            return st, out_r[:200]
        return "skipped", "no x86_64 native runner configured"
    return "skipped", f"unknown target {target}"


def parse_audit_metrics(audit_out: str) -> dict:
    m = {}
    binary = re.search(r"BLAKE3\(binary\):\s+([a-z2-7]{52})", audit_out)
    if binary:
        m['binary_id'] = binary.group(1)
    proof = re.search(r"PROOF:\s+(\d+) B in \.(?:accord|ode)\.proof", audit_out)
    if proof:
        m["proof_bytes"] = int(proof.group(1))
    cov = re.search(r"COVERAGE:\s+.*?\((\d+) functions?.*?, (\d+) instructions?, (\d+)(?:/\d+)? B", audit_out)
    if cov:
        m["functions"] = int(cov.group(1))
        m["instructions"] = int(cov.group(2))
        m["code_bytes"] = int(cov.group(3))
    cid = re.search(r"BLAKE3\(contract\):\s+([a-z2-7]{52})", audit_out)
    if cid:
        m["contract_id"] = cid.group(1)
    ver = re.search(r"VERDICT:\s+(\S+)", audit_out)
    if ver:
        m["verdict"] = ver.group(1)
    return m


def load_experience_packs(exp_dir: Path, models: list[str], eval_tasks: list[dict], *, omit=()) -> dict[str, dict]:
    """Load per-model prior-task experience packs from `exp_dir` and enforce strict zero-leakage.

    Each model `<provider>/<name>` reads `<exp_dir>/<slug(name)>.json`, containing:
      - `model`: full model identifier
      - `warmup_tasks`: list of warmup task IDs solved earlier (must be strictly disjoint from `eval_tasks`)
      - `field_notes`: model's own concise Ode notes learned during warmup
      - `verified_examples`: list of `{task, target, code}` verified snippets from warmup
    """
    eval_ids = {t["id"] for t in eval_tasks}
    eval_specs = {t["spec_basename"] for t in eval_tasks if t.get("spec_basename")}
    eval_fns = {t["entry_fn"] for t in eval_tasks if t.get("entry_fn")}
    out: dict[str, dict] = {}
    for m in models:
        mslug = slug(m.split("/")[-1])
        p = exp_dir / f"{mslug}.json"
        if not p.is_file():
            raise SystemExit(f"Experience pack missing for model `{m}`: expected `{p}`")
        with p.open("r", encoding="utf-8") as f:
            pack = json.load(f)
        warm_ids = list(pack.get("warmup_tasks") or [])
        overlap = sorted(set(warm_ids) & eval_ids)
        if overlap:
            raise SystemExit(
                f"Experience leakage in `{p}` for `{m}`: warmup_tasks overlaps eval tasks {overlap}"
            )
        notes = str(pack.get("field_notes") or "").strip()
        examples = list(pack.get("verified_examples") or [])
        if omit:
            if set(omit) - set(warm_ids):
                raise ValueError(f'{m}: example exclusion does not match this note pack')
            warm_ids = [name for name in warm_ids if name not in omit]
            examples = [ex for ex in examples if ex['task'] not in omit]
        for ex in examples:
            if ex.get("task") in eval_ids:
                raise SystemExit(
                    f"Experience leakage in `{p}` for `{m}`: verified_example task `{ex.get('task')}` is in eval tasks"
                )
        combined_text = notes + "\n" + "\n".join(str(ex.get("code") or "") for ex in examples)
        for sp in sorted(eval_specs):
            if sp in combined_text:
                raise SystemExit(
                    f"Experience leakage in `{p}` for `{m}`: eval spec `{sp}` appears in experience pack"
                )
        for fn in sorted(eval_fns):
            if re.search(rf"\bfn\s+{re.escape(fn)}\b", combined_text):
                raise SystemExit(
                    f"Experience leakage in `{p}` for `{m}`: eval entry_fn `{fn}` appears in experience pack"
                )
        sec_lines = [
            "## Prior Ode Experience (Your Own Earlier Verified Tasks & Notes)",
            "",
            f"You previously solved and verified these separate Ode tasks: {', '.join(f'`{w}`' for w in warm_ids)}.",
            "Below are your own notes and verified examples from that prior work. Use them as reference",
            "for Ode syntax, proof patterns, and diagnostics; the current task below is completely new.",
            "",
        ]
        if notes:
            sec_lines += ["### Your Prior Ode Field Notes", "", notes, ""]
        if examples:
            sec_lines += ["### Your Prior Verified Examples", ""]
            for ex in examples:
                sec_lines += [
                    f"#### `{ex.get('task')}` (`{ex.get('target')}`)",
                    "```ode",
                    str(ex.get("code") or "").rstrip(),
                    "```",
                    "",
                ]
        exp_files: dict[str, str] = {}
        if notes:
            exp_files["field_notes.md"] = notes + "\n"
        seen_ex_names: dict[str, int] = {}
        for ex in examples:
            t_slug = slug(str(ex.get("task") or "task"))
            tgt_slug = slug(str(ex.get("target") or "any"))
            base_nm = f"examples/{t_slug}__{tgt_slug}.ode"
            if base_nm in seen_ex_names:
                seen_ex_names[base_nm] += 1
                base_nm = f"examples/{t_slug}__{tgt_slug}_{seen_ex_names[base_nm]}.ode"
            else:
                seen_ex_names[base_nm] = 1
            exp_files[base_nm] = str(ex.get("code") or "").rstrip() + "\n"

        idx_lines = [
            "## Prior Ode Experience Library (Self-Loadable On Demand)",
            "",
            f"You previously solved and verified these separate Ode tasks: {', '.join(f'`{w}`' for w in warm_ids)}.",
            "Your own notes and verified `.ode` files from that prior work are available to load on demand:",
            "",
        ]
        for fname, content in exp_files.items():
            idx_lines.append(f"- `{fname}` ({len(content)} bytes, {len(content.splitlines())} lines)")
        idx_lines += [
            "",
            "To inspect one or more files before or between implementation attempts, reply with lines of the form:",
            "```",
            "LOAD field_notes.md",
            "```",
            "(list ALL files you want to inspect in ONE turn — one filename per `LOAD` line, with no ```ode",
            "implementation block — to minimize round-trips). Load turns do NOT consume your compilation/proof",
            "rounds (up to 3 load turns per cell). You may also skip loading and go straight to emitting a",
            "single ```ode ... ``` implementation block.",
        ]

        out[m] = {
            "path": p,
            "blake3": blake3_hex(p),
            "warmup_tasks": warm_ids,
            "notes": notes,
            "examples": examples,
            "prompt_section": "\n".join(sec_lines).strip(),
            "self_load_section": "\n".join(idx_lines).strip(),
            "files": exp_files,
        }
    return out


def build_target_experience_views(pack: dict, target: str) -> tuple[str, str, dict[str, str]]:
    """Build target-filtered (prompt_section, self_load_section, files) for one cell target.

    Keeps target-neutral files (`field_notes.md`) and examples matching `target` while excluding
    opposite-ISA examples so `arm64` cells never load `__x86_64.ode` (and vice versa).
    """
    warm_ids = list(pack.get("warmup_tasks") or [])
    notes = str(pack.get("notes") or "")
    examples = list(pack.get("examples") or [])
    tgt_slug = slug(target)
    other_slug = "x86_64" if tgt_slug == "arm64" else ("arm64" if tgt_slug == "x86_64" else "")

    matched_ex = [
        ex for ex in examples
        if not other_slug or slug(str(ex.get("target") or "")) != other_slug
    ]
    sec_lines = [
        "## Prior Ode Experience (Your Own Earlier Verified Tasks & Notes)",
        "",
        f"You previously solved and verified these separate Ode tasks: {', '.join(f'`{w}`' for w in warm_ids)}.",
        f"Below are your own notes and verified `{target}` examples from that prior work. Use them as reference",
        "for Ode syntax, proof patterns, and diagnostics; the current task below is completely new.",
        "",
    ]
    if notes:
        sec_lines += ["### Your Prior Ode Field Notes", "", notes, ""]
    if matched_ex:
        sec_lines += [f"### Your Prior Verified `{target}` Examples", ""]
        for ex in matched_ex:
            sec_lines += [
                f"#### `{ex.get('task')}` (`{ex.get('target')}`)",
                "```ode",
                str(ex.get("code") or "").rstrip(),
                "```",
                "",
            ]

    exp_files: dict[str, str] = {}
    if notes:
        exp_files["field_notes.md"] = notes + "\n"
    seen_ex_names: dict[str, int] = {}
    for ex in matched_ex:
        t_slug = slug(str(ex.get("task") or "task"))
        ex_tgt = slug(str(ex.get("target") or tgt_slug))
        base_nm = f"examples/{t_slug}__{ex_tgt}.ode"
        if base_nm in seen_ex_names:
            seen_ex_names[base_nm] += 1
            base_nm = f"examples/{t_slug}__{ex_tgt}_{seen_ex_names[base_nm]}.ode"
        else:
            seen_ex_names[base_nm] = 1
        exp_files[base_nm] = str(ex.get("code") or "").rstrip() + "\n"

    idx_lines = [
        f"## Prior Ode Experience Library (`{target}`, Self-Loadable On Demand)",
        "",
        f"You previously solved and verified these separate Ode tasks: {', '.join(f'`{w}`' for w in warm_ids)}.",
        f"Your own notes and verified `{target}` `.ode` files from that prior work are available to load on demand:",
        "",
    ]
    for fname, content in exp_files.items():
        idx_lines.append(f"- `{fname}` ({len(content)} bytes, {len(content.splitlines())} lines)")
    idx_lines += [
        "",
        "Recommended before Round 1: load `field_notes.md` (and any relevant matching example) in ONE single",
        "batched turn by replying ONLY with `LOAD <filename>` lines (one per line, no ```ode block), e.g.:",
        "```",
        "LOAD field_notes.md",
        "```",
        "Load turns do NOT consume your compilation/proof rounds (up to 3 load turns per cell; batch all files",
        "you need into one turn to avoid extra round-trips).",
    ]
    return "\n".join(sec_lines).strip(), "\n".join(idx_lines).strip(), exp_files


def parse_experience_load_requests(reply: str, entry_fn: str) -> list[str]:
    """Recognize note requests, not complete or partial source declarations."""
    if ('```' in reply or re.search(r'\bfn\s+\w+\s*\(', reply)
            or re.search(r'(?m)^\s*(?:extern\s+"C"\s+|inline\s+|spec\s+)?fn\b', reply)):
        return []
    reqs: list[str] = []
    seen: set[str] = set()
    for raw_ln in reply.splitlines():
        s = raw_ln.strip().strip("`")
        m = re.match(r"^LOAD\s+([A-Za-z0-9_./-]+)\s*$", s)
        if m:
            nm = m.group(1)
            if nm not in seen:
                seen.add(nm)
                reqs.append(nm)
    return reqs


def build_initial_user_prompt(task: dict, target: str, experience_text: str | None = None) -> str:
    quickstart = QUICKSTART_PATH.read_text(encoding="utf-8")
    tab_rel = "arm64/arm64.tab" if target == "arm64" else "core/x86.tab"
    tab_text = (ROOT / tab_rel).read_text(encoding="utf-8")
    spec_text = (ROOT / task["spec_file"]).read_text(encoding="utf-8")
    exp_cid = expected_contract_id_for(task, target)
    blk_hdr = (task.get("target_block_header") or {}).get(target, f"for {target} {{ ... }}")
    has_target_clauses = bool(re.search(r"\b(?:needs|requires|stack)\b", blk_hdr))
    if has_target_clauses:
        body_instr = (
            f"Return a single complete `.ode` file implementing `{task['entry_fn']}`: for target `{target}`, "
            f"you MUST wrap the body of `{task['entry_fn']}` in `{blk_hdr}` (required so the canonical contract ID "
            f"matches `{exp_cid}`; a portable `{{ ... }}` body without those target clauses will fail contract-ID check), "
            f"plus any optional private helper `fn`s or `inline fn`s defined before `{task['entry_fn']}`."
        )
    else:
        body_instr = (
            f"Return a single complete `.ode` file implementing `{task['entry_fn']}` "
            f"(either as a portable High-Level Ode body `{{ ... }}` or inside `{blk_hdr}`, "
            f"plus any optional private helper `fn`s or `inline fn`s defined before `{task['entry_fn']}`)."
        )
    flow = task.get('trial', {}).get('workflow')
    if flow in workshop.ENTRY_PROOF:
        body_instr = body_instr.replace(
            f"optional private helper `fn`s or `inline fn`s defined before `{task['entry_fn']}`",
            'optional helper `fn`s or `inline fn`s in any order')
    extra_spec_sections = ""
    for rel in task.get("prompt_extra_specs") or []:
        ep = ROOT / rel
        extra_spec_sections += (
            f"\n---\n\n"
            f"## Imported Specification (`{ep.name}`)\n\n"
            f"```ode\n{ep.read_text(encoding='utf-8')}\n```\n"
        )
    if flow in workshop.FORECAST:
        import forecast
        seed = (ROOT/task['reference_solution']).read_text(encoding='utf-8')
        lines = '\n'.join(f'{i}: {line}' for i,line in enumerate(seed.splitlines(),1))
        math = '' if task['reference_solution'] == task['spec_file'] else (
            f"\n\n## Specification (`{task['spec_basename']}`)\n```ode\n{spec_text}```")
        prompt = (f"## Task\n\n{task['task_summary']}\nTarget: {target}, {forecast.TARGET[target]}. "
                  f"Entry: `{task['entry_fn']}`. Required contract: `{exp_cid}`.\n"
                  f"{forecast.workload(task['id'])} Hardware runs different examples from the same workload.\n"
                  f"\n## Starting file (already in your editor)\n{lines}{math}"
                  f"\n\n## Quickstart\n{quickstart}\n\n## Target instruction table\n```\n{tab_text}```"
                  + (f"\n\n{experience_text}" if experience_text else ''))
        if flow == 'forecast':
            prompt += ('\n\n## Pipeline estimates\nPROVE on the entry updates this estimate after both verifiers accept '
                       'the ordered entry.\n' + task['practice'][target])
        return prompt
    return (
        f"## Task\n\n"
        f"{task['task_summary']} Target architecture: `{target}`.\n\n"
        f"Use this EXACT import and exported contract header for `{task['entry_fn']}` "
        f"(expected canonical contract ID: `{exp_cid}`):\n\n"
        f"```ode\n{task['contract_header']}```\n\n"
        f"{body_instr} "
        f"The build harness already passes `--store std`, so you may import any `std/` "
        f"module listed in `docs/QUICKSTART.md` directly by its 52-character BLAKE3-256 `use` digest.\n\n"
        f"---\n\n"
        f"## Complete Ode Quickstart (`docs/QUICKSTART.md`)\n\n{quickstart}\n\n"
        f"---\n\n"
        f"## Complete Target Instruction Table (`{tab_rel}`)\n\n```\n{tab_text}\n```\n\n"
        f"---\n\n"
        f"## Complete Specification (`{task['spec_basename']}`)\n\n```ode\n{spec_text}\n```\n"
        f"{extra_spec_sections}"
        + (f"\n---\n\n{experience_text}\n" if experience_text else "")
    )


def initial_messages(task, target, experience_text):
    """Start fresh. A repair pair differs only in the diagnostic at the end."""
    system = SYSTEM_PROMPT
    user = build_initial_user_prompt(task, target, experience_text=experience_text)
    if 'trial' in task:
        system, user = workshop.prompts(system, user, task['trial'])
        user = user.replace('up to 3 load turns per cell; batch all files', 'batch all files')
    if 'repair' in task:
        system = system.replace('You have NEVER seen an implementation of this task before.',
                                'You are repairing an existing implementation.')
        user += (
            '\n\n## Repair task\n\n'
            'Make a focused edit that resolves the reported difficulty. Keep the entry contract and '
            'the intended computation. Preserve helper interfaces and the existing approach where '
            'possible. Return the complete edited file, not a patch. You have one submission.\n\n'
            '### Starting file\n\n```ode\n' + task['repair']['source'] + '\n```\n\n'
            '### Tool report\n\n```\n' + task['repair']['diagnostic'] + '\n```\n'
        )
    return [{'role': 'system', 'content': system}, {'role': 'user', 'content': user}]


REPAIR_ARMS = (('old', 'new'), ('facts', 'advice'))


def repair_jobs(cases, folder, tasks, models, targets, arms=('old', 'new')):
    """Pair reports within case and model. Read each pinned input once."""
    arms = tuple(arms)
    if arms not in REPAIR_ARMS:
        raise ValueError('expected two known repair arms')
    by_id = {t['id']: t for t in tasks}
    seen = set()
    jobs = []
    if not cases or not folder or not models or len(set(models)) != len(models):
        raise ValueError('repair runs need cases, --repair-dir and distinct models')
    for i, case in enumerate(cases):
        name, target = case['case'], case['target']
        if not re.fullmatch(r'[a-z][a-z0-9_]*', name) or name in seen:
            raise ValueError(f'bad or duplicate repair case: {name}')
        seen.add(name)
        if target not in targets or case['task'] not in by_id:
            raise ValueError(f'{name}: task and target must be among the reference controls')
        pins = case.get('blake3')
        if (not isinstance(pins, dict) or set(pins) != {'ode', *arms}
                or ('suggestion' in case) != ('advice' in arms)):
            raise ValueError(f'{name}: inconsistent repair arms')
        inputs = {}
        for suffix in ('ode', *arms):
            if suffix == 'advice':
                # Only the registered hint is independent. Derive the treatment
                # from the exact control bytes and verify the delivered digest.
                suggestion = case['suggestion']
                facts = inputs['facts']
                if (not isinstance(suggestion, str) or not suggestion.strip() or suggestion.splitlines() != [suggestion]
                        or not facts.endswith('\n') or re.search(r'(?im)^\s*hint:', facts)):
                    raise ValueError(f'{name}: advice must append exactly the registered hint to the facts')
                data = (facts + '  hint: ' + suggestion + '\n').encode('utf-8')
            else:
                data = (Path(folder) / f'{name}.{suffix}').read_bytes()
            if not data.strip() or blake3_bytes_hex(data) != pins[suffix]:
                detail = ' after appending the registered hint' if suffix == 'advice' else ''
                raise ValueError(f'{name}.{suffix}: empty or different from the registered bytes{detail}')
            inputs[suffix] = data.decode('utf-8')
        if inputs[arms[0]] == inputs[arms[1]]:
            raise ValueError(f'{name}: identical reports do not test a feedback change')
        for j, model in enumerate(models):
            experience = 'exp_selfload' if (i + j) % 2 else 'exp_prompt'
            order = arms[::-1] if (i // 2 + j) % 2 else arms
            for arm in order:
                repair = dict(source=inputs['ode'], diagnostic=inputs[arm], experience=experience,
                              arms=arms, source_b3=pins['ode'], feedback_b3=pins[arm])
                task = dict(by_id[case['task']], case=name, repair=repair)
                jobs.append((task, model, target, arm))
    return jobs


def contract_first_inputs():
    """Include the active translators, both replay paths and the scoring code."""
    for rel in ('draft.py', 'workshop_pairs.py', 'incremental.py', 'tasks/codec_test.h'):
        yield EXP_DIR / rel
    for rel in ('statement.py', 'session.py', 'DraftMain.lean', 'Core.lean', 'Reader.lean',
                'verify2-rs/workshop.rs', 'verify2-rs/Cargo.toml'):
        yield ROOT / 'proof-core' / rel
    for d in ('lang', 'kcheck', 'core', 'arm64', 'advice'):
        for f in sorted((ROOT / d).glob('*.py')):
            if not f.name.startswith('test_'):
                yield f
    for exe in (ODEVERIFY, ODEVERIFY.with_name('odespec'), ODEVERIFY.with_name('ode-draft'),
                VERIFY2, VERIFY2.with_name('ode-draft2')):
        yield exe


def forecast_inputs(tasks, targets):
    import forecast
    for task in tasks:
        task['practice'] = {a:forecast.starting(task, a, expected_contract_id_for(task,a)) for a in targets}
    files = [EXP_DIR / f'forecast{suffix}' for suffix in ('.py','_receipt.py','_bench.py','_clock.rs','_score.py')]
    return files + [ROOT/'advice/arch.json', ROOT/'advice/uops_ports.json']


def workshop_inputs(jobs, packs):
    """Pin order, individual messages and all material the cOder can request."""
    def digest(value):
        return blake3_bytes_hex(json.dumps(value, sort_keys=True, ensure_ascii=True,
                                           separators=(',', ':')).encode('ascii'))
    rows = []
    for task, model, target, arm in jobs:
        prompt, index, files = build_target_experience_views(packs[model], target)
        trial = task['trial']
        optional = trial['experience'] == 'exp_selfload'
        messages = initial_messages(task, target, index if optional else prompt)
        rows.append([task['id'], model, target, arm, trial, digest([messages, files if optional else None])])
    return digest(rows)


class BudgetGuard:
    def __init__(self, max_usd: float):
        self.max_usd = max_usd
        self.spent = 0.0
        self.lock = threading.Lock()

    def exceeded(self) -> bool:
        with self.lock:
            return self.spent >= self.max_usd

    def add(self, usd: float) -> float:
        with self.lock:
            self.spent += usd
            return self.spent


def slug(s: str) -> str:
    return re.sub(r"[^a-zA-Z0-9._-]+", "_", s).strip("_")


def parse_advise_metrics(advise_txt: str, target: str, input_bytes_per_call: int | None = None) -> dict:
    """Extract hot-loop or straight-line static `cyc/B`, `cyc/iter`, `load_bytes`, stack bytes, spills, and cross-CPU `cyc/B`."""
    default_arch = "apple_m" if target == "arm64" else "zen5"
    loops = []
    cur = None
    whole_sim = None
    whole_all_archs = {}
    in_whole_aa = False
    fn_code_count = 0
    hl_stack_bytes = 0
    hl_spills = 0
    hl_callee_saved = 0
    hl_stack_vars = 0
    saw_hl = False
    for line in advise_txt.splitlines():
        if re.match(r"^\s*code:\s+\d+\s+instructions\b", line):
            fn_code_count += 1
            continue
        m_hl = re.search(r"High-Level Ode lowering\s*\([^)]*\):\s*stack\s+(\d+)\s*B,\s*callee-saved:\s*(.+?),\s*spills:\s*(\d+)", line)
        if m_hl:
            saw_hl = True
            hl_stack_bytes += int(m_hl.group(1))
            saved_txt = m_hl.group(2).strip()
            if saved_txt and saved_txt != "none":
                hl_callee_saved += len([r for r in saved_txt.split(",") if r.strip()])
            hl_spills += int(m_hl.group(3))
            continue
        if "(stack var)" in line and "->" in line:
            hl_stack_vars += 1
        m_ws = re.search(r"^\s*sim:\s+pipeline sim ~([0-9.]+) cyc/call \(bottleneck:\s*([^,)]+)", line)
        if m_ws:
            m_wex = re.search(r"excludes (\d+) callee\(s\)", line)
            whole_sim = {
                "cycles_per_call": float(m_ws.group(1)),
                "bottleneck": m_ws.group(2).strip(),
                "excludes_callees": int(m_wex.group(1)) if m_wex else 0,
            }
            in_whole_aa = False
            continue
        if "all-archs pipeline estimate (no execution):" in line and cur is None:
            in_whole_aa = True
            continue
        if in_whole_aa and cur is None:
            m_wa = re.match(r"^\s+(\w+)\s*:\s*~\s*([0-9.]+) cyc/call", line)
            if m_wa:
                whole_all_archs[m_wa.group(1)] = float(m_wa.group(2))
                continue
            in_whole_aa = False
        m_lp = re.search(
            r"loop\s+(\d+):.*pipeline sim ~([0-9.]+) cyc/iter \(([^,]+),\s*(\d+) fused"
            r"(?:,\s*(?:([0-9.]+) cyc/B\s+)?across (\d+) load\(s\)/(\d+) B)?"
            r"(?:,\s*\+(\d+) stack reload\(s\)/(\d+) B)?"
            r"(?:,\s*excludes (\d+) callee\(s\))?\)",
            line,
        )
        if m_lp:
            excl_c = int(m_lp.group(10)) if m_lp.group(10) else 0
            cur = {
                "loop_idx": int(m_lp.group(1)),
                "cycles_per_iter": float(m_lp.group(2)),
                "bottleneck": m_lp.group(3).strip(),
                "fused_pairs": int(m_lp.group(4)),
                "cyc_per_b": (float(m_lp.group(5)) if (m_lp.group(5) and excl_c == 0) else None),
                "load_count": int(m_lp.group(6)) if m_lp.group(6) else 0,
                "load_bytes": int(m_lp.group(7)) if m_lp.group(7) else 0,
                "stack_load_count": int(m_lp.group(8)) if m_lp.group(8) else 0,
                "stack_load_bytes": int(m_lp.group(9)) if m_lp.group(9) else 0,
                "excludes_callees": excl_c,
                "secondary_backedge": "[secondary back-edge" in line,
                "all_archs_cyc_per_b": {},
                "all_archs_cyc_per_iter": {},
                "lints": 0,
            }
            loops.append(cur)
            continue
        if cur is not None:
            if "hint [" in line:
                cur["lints"] += 1
            m_aa = re.match(r"^\s+(\w+)\s*:\s*~\s*([0-9.]+) cyc/iter(?:,\s*([0-9.]+) cyc/B)?", line)
            if m_aa:
                cur["all_archs_cyc_per_iter"][m_aa.group(1)] = float(m_aa.group(2))
                if m_aa.group(3) and cur["excludes_callees"] == 0:
                    cur["all_archs_cyc_per_b"][m_aa.group(1)] = float(m_aa.group(3))
    hl_extra = (
        {
            "stack_bytes": hl_stack_bytes,
            "spills": hl_spills,
            "callee_saved_regs": hl_callee_saved,
            "stack_vars": hl_stack_vars,
        }
        if saw_hl else {}
    )
    load_loops = [lp for lp in loops if lp["load_bytes"] > 0 and lp["cyc_per_b"] is not None]
    if not load_loops:
        if (
            whole_sim is not None
            and input_bytes_per_call
            and whole_sim.get("excludes_callees", 0) == 0
            and fn_code_count <= 1
            and not loops
        ):
            cpb = whole_sim["cycles_per_call"] / float(input_bytes_per_call)
            aa_cpb = {k: round(v / float(input_bytes_per_call), 4) for k, v in whole_all_archs.items()}
            return {
                "hot_loop": "straight",
                "primary_arch": default_arch,
                "cyc_per_b": round(cpb, 4),
                "cycles_per_iter": round(whole_sim["cycles_per_call"], 2),
                "load_bytes": int(input_bytes_per_call),
                "load_count": 0,
                "bottleneck": whole_sim["bottleneck"],
                "lints": 0,
                "all_archs_cyc_per_b": aa_cpb,
                "loop_count": 0,
                **hl_extra,
            }
        return {"hot_loop": None, "primary_arch": default_arch, "cyc_per_b": None, "load_bytes": 0, "loops": loops, **hl_extra}
    # Prefer primary (shortest) back-edge per loop header so cold enclosing slices spanning multiple
    # branches never masquerade as wide unrolled loops; then most bytes/iter, zero callees, lowest cyc/B.
    primary_loops = [lp for lp in load_loops if not lp.get("secondary_backedge")]
    cand_loops = primary_loops if primary_loops else load_loops
    hot = min(cand_loops, key=lambda lp: (-lp["load_bytes"], lp["excludes_callees"] > 0, lp["cyc_per_b"]))
    return {
        "hot_loop": hot["loop_idx"],
        "primary_arch": default_arch,
        "cyc_per_b": round(hot["cyc_per_b"], 4),
        "cycles_per_iter": round(hot["cycles_per_iter"], 3),
        "load_bytes": hot["load_bytes"],
        "load_count": hot["load_count"],
        "excludes_callees": hot["excludes_callees"],
        "bottleneck": hot["bottleneck"],
        "lints": hot["lints"],
        "all_archs_cyc_per_b": hot["all_archs_cyc_per_b"],
        "loop_count": len(loops),
        **hl_extra,
    }


def run_static_advise(cand: Path, entry_fn: str, target: str, work: Path, input_bytes_per_call: int | None = None, extra_env: dict | None = None) -> tuple[str, dict]:
    cmd = [ODE_PYTHON, str(ODE_TOOL), "advise", "--asm", str(cand), "--fn", entry_fn, "--target", target, "--all-archs", "--store", str(ROOT / "std")]
    rc, out, _ = run_tool(cmd, work, extra_env=extra_env)
    if rc != 0:
        return f"(ode advise exited {rc}: {out[:300]})", {"cyc_per_b": None}
    metrics = parse_advise_metrics(out, target, input_bytes_per_call=input_bytes_per_call)
    # Keep full variable->reg/spill map + pipeline simulation while bounding huge unrolled asm dumps
    if len(out) > 6000:
        marker = "\n  lowering (source -> exact instructions):"
        sim_idx = out.find("\n\n=== ")
        if sim_idx < 0:
            sim_idx = out.find("\nfunction ")
        m_idx = out.find(marker)
        if m_idx >= 0 and sim_idx > m_idx:
            hdr = out[:m_idx]
            body = out[m_idx:sim_idx]
            tail = out[sim_idx:]
            if len(body) > 2200:
                body = body[:1400] + "\n    ... [middle of unrolled lowering omitted] ...\n" + body[-600:]
            out = hdr + body + tail
        if len(out) > 6500:
            out = out[:3200] + "\n... [truncated] ...\n" + out[-3000:]
    return out, metrics


def _is_heavy_reasoning(rtok, ctok_tot, eff_max_tokens):
    """True when a truncated reply spent its completion budget almost entirely on reasoning."""
    if not isinstance(rtok, int) or rtok <= 0:
        return False
    if rtok >= max(1, eff_max_tokens - 64):
        return True
    return isinstance(ctok_tot, int) and ctok_tot > 0 and rtok * 100 >= 85 * ctok_tot


def run_cell(task: dict, model: str, target: str, args, api_key: str,
             budget: BudgetGuard, out_dir: Path, prover_sem: threading.BoundedSemaphore,
             arm: str | None = None, experience_text: str | None = None,
             experience_files: dict[str, str] | None = None,
             experience_mode: str = "prompt", max_exp_loads: int = 3,
             gen_sem: threading.BoundedSemaphore | None = None,
             submitted_utc: str | None = None,
             submitted_mono: float | None = None) -> dict:
    t_sub = submitted_mono if submitted_mono is not None else time.monotonic()
    gen_sem_box = [False]
    if gen_sem is not None:
        gen_sem.acquire()
        gen_sem_box[0] = True
    queue_wait_s = round(max(0.0, time.monotonic() - t_sub), 2)
    try:
        return _run_cell_inner(
            task, model, target, args, api_key, budget, out_dir, prover_sem,
            arm=arm, experience_text=experience_text, experience_files=experience_files,
            experience_mode=experience_mode, max_exp_loads=max_exp_loads,
            gen_sem=gen_sem, gen_sem_box=gen_sem_box,
            submitted_utc=submitted_utc,
            queue_wait_s=queue_wait_s,
        )
    finally:
        if gen_sem is not None and gen_sem_box[0]:
            gen_sem.release()
            gen_sem_box[0] = False


def _workshop_turn(reply, usage, api_s, cost, task, target, cand, folder, cell, prover_sem, env, last_stop=None):
    """A tool action can edit one file but cannot set the cell's verdict."""
    reasoning, cached = _extract_usage_details(usage)
    event = dict(op='INVALID', api_s=round(api_s, 3), cost_usd=cost, tool_s=0,
                 cumulative_usd=cell['total_cost_usd'], finish_reason=usage.get('finish_reason'),
                 prompt_tokens=usage.get('prompt_tokens'), completion_tokens=usage.get('completion_tokens'),
                 first_content_s=usage.get('first_content_s'), reasoning_tokens=reasoning, cached_tokens=cached)
    cell['actions'].append(event)
    prefix = folder / f"{cell['cell_id']}.w{len(cell['actions'])}"
    Path(str(prefix) + '.reply.txt').write_text(reply, encoding='utf-8')
    source = cand.read_text(encoding='utf-8') if cand.exists() else ''
    flow = task.get('trial', {}).get('workflow')
    history = cell['actions'][:-1]

    def saved(index, suffix):
        return (folder / f"{cell['cell_id']}.w{index}.{suffix}").read_text(encoding='utf-8')

    def local_report(report):
        Path(str(prefix) + '.diag.txt').write_text(report, encoding='utf-8')
        return report

    def reject(exc):
        event.update(result='rejected', reason=str(exc))
        return source, local_report(f'No changes. {exc}')

    try:
        if usage.get('finish_reason') == 'length':
            raise ValueError('Reply hit the token limit. The previous file is intact. '
                             'Send a small edit, or SUBMIT the saved file if ready.')
        earlier = workshop.earlier(reply,history) if flow in workshop.FORECAST else None
        if earlier:
            i, number = earlier
            if number is not None:
                report = saved(i,'diag.txt').replace(str(cand.parent)+os.sep,'')
                output = workshop.page(report,i,number)
                event.update(op='SHOW',result='page',saved_report=f'W{i}',page=number)
                return source, output
        else:
            text, op, name, edits = workshop.apply_action(source, reply, task['entry_fn'],
                                                         helpers=flow != 'editor', workflow=flow)
    except ValueError as exc:
        return reject(exc)
    # A broken saved file is an archive failure, not an author's syntax error.
    if earlier:
        text, op, name, edits = saved(i,'ode'), 'SUBMIT', None, []
        event['chosen'] = f'W{i}'
    digest = blake3_bytes_hex(text.encode())
    if earlier and digest != history[i-1]['source_b3']:
        raise ValueError('saved snapshot differs from the selected preview')
    try:
        gaps, bodies = [], None
        if flow in workshop.FORECAST:
            import forecast
            forecast.high_level(text, complete=op == 'SUBMIT')
        if flow in workshop.ENTRY_PROOF:
            if __package__:
                from .draft import snapshot
            else:
                from draft import snapshot
            gaps, bodies = snapshot(text)
            if gaps and flow != 'headers':
                raise ValueError('only complete declarations are available')
            event.update(pending=gaps, bodies=bodies, is_entry=name == task['entry_fn'])
    except ValueError as exc:
        return reject(exc)
    if flow in workshop.ENTRY_PROOF:
        entry = None if bodies is None else task['entry_fn'] in bodies
    else:
        code = re.sub(r'//[^\n]*', '', text)
        entry = bool(re.search(rf"\bfn\s+{re.escape(task['entry_fn'])}\b", code))
    event.update(op=op, fn=name, edits=edits, entry_present=entry, source_b3=digest)
    cand.write_text(text, encoding='utf-8')
    Path(str(prefix) + '.ode').write_text(text, encoding='utf-8')
    if op == 'SUBMIT' and gaps:
        event.update(op='BLOCKED', result='needs bodies')
        return text, 'Not submitted. Fill the body rows for: ' + ', '.join(gaps)
    if op == 'SUBMIT':
        event['round'] = len(cell['rounds']) + 1
        return text, None
    if op == 'SHOW':
        event['result'] = 'saved'
        return text, 'Saved.'
    external = (bodies or {}).get(name, False)
    preview = flow in workshop.FORECAST and op == 'PROVE' and name == task['entry_fn']
    listing = flow in workshop.FORECAST and op == 'ASM'
    if preview or listing:
        step = workshop.previous_report(history,event)
        if step:
            if saved(step,'ode') != text:
                raise ValueError('snapshot differs from the earlier tool input')
            event.update(result='repeat',saved_report=f'W{step}',repeat_of=f'W{step}')
            return text, local_report(f'Same source and operation as W{step}. Saved report; no new check.\n'
                                      + saved(step,'diag.txt'))
    if preview:
        image = cand.with_suffix('.preview.o')
        cmd = [ODE_PYTHON, str(ODE_TOOL), 'pack', str(cand), '--target', target, '--fn', name,
               '--store', str(ROOT/'std'), '--verifier', 'both', '--c-abi', '--json', '--search-summary',
               '--out', str(image)]
    elif gaps or listing:
        cmd = [ODE_PYTHON, str(EXP_DIR/'draft.py'), str(cand), target, op, name, task['entry_fn']]
    else:
        cmd = workshop.tool_command(ODE_PYTHON, str(ODE_TOOL), ROOT/'std', cand, target, op, name,
                                    entry=task['entry_fn'] if flow in workshop.ENTRY_PROOF else None,
                                    external=external)
    prior = last_stop.recall(cmd, text) if last_stop else None
    if prior:
        step, _, report = prior
        event.update(result='repeat', repeat_of=step)
        return text, local_report(report)
    if op == 'PROVE' and 'trial' in task:
        env = workshop.cache_env(cand.parent, task['trial'], op)
        event['cache'] = Path(env['ODE_PROOF_CACHE']).name
    queued = time.monotonic()
    with prover_sem:
        event['queue_s'] = round(time.monotonic() - queued, 3)
        rc, output, seconds = run_tool(cmd, cand.parent, extra_env=env)
    cell['total_tool_s'] += seconds
    event.update(rc=rc, tool_s=round(seconds, 3))
    result = 'run'
    if op == 'PROVE' or gaps or listing or (rc and storage_failure(output)):
        if rc == 0 and op == 'PROVE':
            proof = json.loads(output)
            required = proof['draft']['required'] if gaps else {}
            if (proof['verdict'] != (None if required else 'shown')
                    or not set(required) <= set(gaps)
                    or not all(proof['verifiers'][v]['ok'] for v in ('lean', 'rust'))):
                raise ValueError('proof did not pass both readers for this selection')
            result = 'conditional' if required else 'shown'
            event['verifiers'] = proof['verifiers']
        output = pack_feedback(output, event)
        if op == 'PROVE' and not gaps:
            if rc == 0:
                output = f'{name}: shown by both verifiers for this function. No delivery.'
                if preview:
                    cid = expected_contract_id_for(task, target)
                    if proof['contract_b32'] != cid:
                        output += '\nThis is not the requested entry contract.'
                    else:
                        # Both seats pay for the same simulation. Only its display differs.
                        before = time.monotonic()
                        report = forecast.predict(image, task['id'], target, cid, practice=True)
                        elapsed = time.monotonic() - before
                        cell['total_tool_s'] += elapsed
                        event.update(forecast=report, forecast_s=elapsed, tool_s=round(seconds+elapsed, 3))
                        if flow == 'forecast':
                            output += '\n' + forecast.feedback(report, proof.get('helper_map'))
            if name != task['entry_fn'] and not external:
                output = f'Private helper check for {name}, not a C export:\n{output}'
        if rc and last_stop:
            last_stop.remember(cmd, text, f"W{len(cell['actions'])}", rc, output, event.get('stop_cause'))
    event['result'] = result if rc == 0 else 'stopped'
    return text, local_report(output)


def _run_cell_inner(task: dict, model: str, target: str, args, api_key: str,
                    budget: BudgetGuard, out_dir: Path, prover_sem: threading.BoundedSemaphore,
                    arm: str | None = None, experience_text: str | None = None,
                    experience_files: dict[str, str] | None = None,
                    experience_mode: str = "prompt", max_exp_loads: int = 3,
                    gen_sem: threading.BoundedSemaphore | None = None,
                    gen_sem_box: list[bool] | None = None,
                    submitted_utc: str | None = None,
                    queue_wait_s: float = 0.0) -> dict:
    arm_tag = f"__{arm}" if arm else ""
    case_id = task.get('case', task['id'])
    cell_id = f"{case_id}__{slug(model.split('/')[-1])}__{target}{arm_tag}"
    _log(f"[start] {cell_id}")
    t_cell_start = time.monotonic()
    trial = task.get('trial')
    clock = workshop.SessionClock(trial) if trial else None
    consec_trunc = 0
    exp_load_turns = 0
    retained_loads: list[str] = []
    messages = initial_messages(task, target, experience_text)
    started = utc_now()
    cell = {
        "cell_id": cell_id,
        "task": case_id,
        "parent_task": task['id'],
        "model": model,
        "target": target,
        "arm": arm,
        "experience_mode": experience_mode if (experience_text or experience_files) else "none",
        "experience_loads": [],
        "expected_contract_id": expected_contract_id_for(task, target),
        "submitted_utc": submitted_utc or started,
        "started_utc": started,
        "queue_wait_s": queue_wait_s,
        "dual_verified": False,
        "strict_pass": False,
        "rounds_to_pass": None,
        "passing_rounds": 0,
        "total_cost_usd": 0.0,
        "total_api_s": 0.0,
        "total_tool_s": 0.0,
        "wall_elapsed_s": 0.0,
        "verify2_pass": None,
        "verify2_detail": None,
        "verify2_s": None,
        "native_status": "not_run",
        "native_detail": None,
        "native_s": None,
        "advise_s": 0.0,
        "initial_perf": None,
        "best_perf": None,
        "best_round": None,
        "stopped_reason": None,
        "final_metrics": {},
        "rounds": [],
    }
    if 'repair' in task:
        cell['repair'] = {k: task['repair'][k] for k in ('arms', 'source_b3', 'feedback_b3')}
    interactive = trial and trial['workflow'] != 'batch'
    if trial:
        cell.update(trial=trial, actions=[], clock_start_ns=clock.start)
    is_perf_arm = not trial and 'repair' not in task and bool(arm) and (arm not in CORRECTNESS_ONLY_ARMS)
    opt_rounds_left = args.opt_rounds if is_perf_arm else 0
    best_rank = None
    history_mode = str(getattr(args, "history_mode", "full") or "full")
    base_prefix_len = len(messages)
    prior_round_notes: list[str] = []

    spec_src = ROOT / task["spec_file"]
    last_ode = ""
    effort_override: str | None = None
    # Keep session-long files, including one fragment per distinct function,
    # on the run's volume. The system temporary directory is shared by jobs.
    with tempfile.TemporaryDirectory(dir=out_dir, prefix='ode_work_' if trial else f'ode_cell_{cell_id}_') as td:
        work = Path(td)
        shutil.copy2(spec_src, work / task["spec_basename"])
        for rel in task.get("extra_modules") or []:
            ep = ROOT / rel
            shutil.copy2(ep, work / ep.name)
        cand = work / f"{task['id']}.ode"
        out_o = work / "out.o"
        if trial and trial['workflow'] in workshop.FORECAST:
            shutil.copy2(ROOT/task['reference_solution'], cand)
        # No session inherits producer work from another session.
        last_stop = workshop.LastStop() if trial else None
        arm_env = {'ODE_PROOF_CACHE': '0'} if 'repair' in task else ARM_ENV.get(arm)
        if trial:
            arm_env = workshop.cache_env(work, trial, 'SUBMIT')

        def desk_messages(source, feedback):
            feedback = feedback.replace(str(work) + os.sep, '')
            if (trial['workflow'] in workshop.FORECAST and
                    cell['actions'][-1]['op'] in ('ASM','PROBE','PROVE')):
                feedback = workshop.excerpt(feedback,len(cell['actions']))
            elif len(feedback) > 6000:
                feedback = feedback[:4200] + '\n... [truncated] ...\n' + feedback[-1500:]
            return _append_repair_turn(messages, base_prefix_len, [], 'latest',
                cell['actions'][-1]['op'], workshop.status(source, cell, feedback), retained_loads)

        rounds = itertools.count(1) if clock else range(1, args.max_rounds + 1)
        for rnum in rounds:
            if cell["strict_pass"]:
                if arm is None or opt_rounds_left <= 0:
                    break
                opt_rounds_left -= 1
            if budget.exceeded():
                cell["stopped_reason"] = f"budget_cap_{args.max_usd}"
                _log(f"[stop]  {cell_id}: cumulative budget cap ${args.max_usd:.2f} reached")
                break
            if args.cell_timeout > 0 and (time.monotonic() - t_cell_start) >= args.cell_timeout:
                cell["stopped_reason"] = f"cell_timeout_{args.cell_timeout}s"
                _log(f"[stop]  {cell_id}: cell wall-clock cap {args.cell_timeout}s reached before R{rnum}")
                break
            eff_max_tokens = _resolve_max_tokens(model, args.max_tokens, getattr(args, "max_tokens_by_model", None))
            eff_effort = effort_override or _resolve_effort_for_model(model, args.effort, getattr(args, "effort_by_model", None))
            cell_dl = (t_cell_start + args.cell_timeout) if args.cell_timeout > 0 else None
            # Allow up to `max_exp_loads` non-consuming `LOAD <filename>` turns when self-load mode is active.
            api_failed = False
            while True:
                if clock and not clock.remaining():
                    cell['stopped_reason'] = 'window_closed'
                    api_failed = True
                    break
                if budget.exceeded():
                    cell["stopped_reason"] = f"budget_cap_{args.max_usd}"
                    api_failed = True
                    break
                if args.cell_timeout > 0 and (time.monotonic() - t_cell_start) >= args.cell_timeout:
                    cell["stopped_reason"] = f"cell_timeout_{args.cell_timeout}s"
                    api_failed = True
                    break
                sent = messages
                if clock and len(messages) > 2:
                    reminder = f"\nTime left: {clock.remaining():.1f} seconds, including all checks."
                    sent = messages[:-1] + [dict(messages[-1], content=messages[-1]['content'] + reminder)]
                request_ns = clock.elapsed() if clock else None
                try:
                    reply, usage, api_s = call_openrouter_hedged(
                        model, sent, api_key,
                        **({'admit_until_ns': clock.start + clock.limit} if clock else {}),
                        hedge_after_s=float(getattr(args, "hedge_after", 0.0) or 0.0),
                        budget=budget,
                        temperature=args.temperature, max_tokens=eff_max_tokens,
                        effort=eff_effort, timeout=args.api_timeout,
                        run_title=f"Ode Suite {args.run_id}",
                        provider_sort=getattr(args, "provider_sort", "throughput"),
                        deadline_monotonic=cell_dl,
                        stream=bool(getattr(args, "stream", True)),
                        stall_timeout_s=float(getattr(args, "stall_timeout", 0.0) or 0.0),
                    )
                except Exception as exc:
                    failure = dict(round=rnum, stage='api_error', category='api_error', error=str(exc)[:400],
                                   provider_error=provider_error_kind(str(exc)))
                    if clock:
                        ended = clock.elapsed()
                        duration = (ended - request_ns) / workshop.NS
                        cell['total_api_s'] += duration
                        failure.update(request_ns=request_ns, elapsed_ns=ended, api_s=duration,
                                       after_action=len(cell['actions']), after_load=len(cell['experience_loads']))
                        cell['stopped_reason'] = 'window_closed' if ended >= clock.limit else 'api_error'
                    cell['rounds'].append(failure)
                    _log(f"[err]   {cell_id} R{rnum}: API error: {exc}")
                    api_failed = True
                    break

                reply_ns = clock.elapsed() if clock else None
                cost = float(usage.get("cost") or 0.0)
                cell["total_cost_usd"] += cost
                cell["total_api_s"] += api_s
                budget.add(cost)
                reply_utc = utc_now()

                late = clock is not None and not clock.remaining()
                if late or (trial and reply.strip() == 'STOP'):
                    # Both calls used model time. A late STOP is a late reply.
                    if late:
                        (out_dir / f'{cell_id}.late.txt').write_text(reply, encoding='utf-8')
                    cell['late_reply' if late else 'stop_reply'] = dict(
                        api_s=api_s, cost_usd=cost, request_ns=request_ns, elapsed_ns=reply_ns,
                        finish_reason=usage.get('finish_reason'), prompt_tokens=usage.get('prompt_tokens'),
                        completion_tokens=usage.get('completion_tokens'), first_content_s=usage.get('first_content_s'),
                        reasoning_tokens=_extract_usage_details(usage)[0], cached_tokens=_extract_usage_details(usage)[1])
                    cell['stopped_reason'] = 'window_closed' if late else 'voluntary_stop'
                    api_failed = True
                    break
                if experience_files and (clock or exp_load_turns < max_exp_loads):
                    load_reqs = parse_experience_load_requests(reply, task["entry_fn"])
                    if trial and not all(re.fullmatch(r'LOAD\s+[A-Za-z0-9_./-]+', line.strip().strip('`'))
                                         for line in reply.splitlines() if line.strip()):
                        load_reqs = []
                    if load_reqs:
                        exp_load_turns += 1
                        loaded_names: list[str] = []
                        missing_names: list[str] = []
                        loaded_bytes = 0
                        resp_parts = ['Experience files:' if clock else f"Experience load turn {exp_load_turns}/{max_exp_loads} (does not consume a compilation round):"]
                        for req_nm in load_reqs:
                            if req_nm in experience_files:
                                txt = experience_files[req_nm]
                                loaded_names.append(req_nm)
                                loaded_bytes += len(txt)
                                fence = "ode" if req_nm.endswith(".ode") else "markdown"
                                resp_parts.append(f"\n### `{req_nm}`\n```{fence}\n{txt.rstrip()}\n```")
                            else:
                                missing_names.append(req_nm)
                        if missing_names:
                            avail = ", ".join(f"`{k}`" for k in experience_files)
                            resp_parts.append(f"\nUnknown file(s): {', '.join(missing_names)}. Available: {avail}.")
                        rem_loads = max_exp_loads - exp_load_turns
                        if clock:
                            resp_parts.append('Continue with your next action.' if interactive else 'Return your complete file or request more notes.')
                        elif rem_loads > 0:
                            resp_parts.append(f"\nYou may `LOAD` more files ({rem_loads} load turn(s) remaining) or emit your complete ```ode ... ``` implementation now.")
                        else:
                            resp_parts.append("\nNo load turns remaining; emit your complete ```ode ... ``` implementation now.")
                        l_rtok, l_ctok = _extract_usage_details(usage)
                        cell["experience_loads"].append({
                            "before_round": rnum, "reply_utc": reply_utc,
                            **(dict(request_ns=request_ns, elapsed_ns=reply_ns) if clock else {}),
                            "load_turn": exp_load_turns,
                            "requested": load_reqs,
                            "loaded": loaded_names,
                            "missing": missing_names,
                            "loaded_bytes": loaded_bytes,
                            "api_s": round(api_s, 2),
                            "api_attempts": int(usage.get("api_attempts") or 1),
                            "api_last_attempt_s": usage.get("api_last_attempt_s"),
                            "ttfb_s": usage.get("ttfb_s"),
                            "first_reasoning_s": usage.get("first_reasoning_s"),
                            "first_content_s": usage.get("first_content_s"),
                            "provider_name": usage.get("provider_name"),
                            "prompt_tokens": usage.get("prompt_tokens"),
                            "completion_tokens": usage.get("completion_tokens"),
                            "reasoning_tokens": l_rtok,
                            "cached_tokens": l_ctok,
                            "cost_usd": round(cost, 4),
                        })
                        _log(f"[load]  {cell_id} R{rnum} L{exp_load_turns}: loaded={loaded_names} ({loaded_bytes} B, {api_s:.1f}s, ${cost:.3f})")
                        resp_text = "\n".join(resp_parts)
                        commands = '\n'.join('LOAD ' + name for name in load_reqs)
                        messages.append({'role': 'assistant', 'content': commands})
                        messages.append({"role": "user", "content": resp_text})
                        if interactive:
                            if resp_text not in retained_loads:
                                retained_loads.append(resp_text)
                            continue
                        if rnum == 1:
                            base_prefix_len = len(messages)
                        elif loaded_names:
                            retained_loads.append(resp_text)
                        continue
                if interactive:
                    text, feedback = _workshop_turn(reply, usage, api_s, cost, task, target, cand,
                                                     out_dir, cell, prover_sem, arm_env, last_stop)
                    cell['actions'][-1].update(request_ns=request_ns, reply_ns=reply_ns, elapsed_ns=clock.elapsed())
                    if feedback is not None:
                        messages = desk_messages(text, feedback)
                        continue
                    reply = text
                break
            if api_failed:
                break

            rtok, ctok_cached = _extract_usage_details(usage)
            # A reply cut off by the token limit before it holds the function (or mid-function with
            # unclosed fence/braces) is an output-length truncation, NOT a syntax error.
            has_entry = bool(re.search(rf"\bfn\s+{re.escape(task['entry_fn'])}\b", reply))
            cand_preview = extract_ode_source(reply, task["entry_fn"]) if has_entry else ""
            is_partial_trunc = has_entry and is_partial_ode_truncation(reply, cand_preview, usage.get("finish_reason"))
            if usage.get("finish_reason") == "length" and (not has_entry or is_partial_trunc):
                consec_trunc += 1
                cat_t = "output_token_limit_partial" if is_partial_trunc else "output_token_limit"
                if cand_preview:
                    (out_dir / f"{cell_id}.r{rnum}.ode").write_text(cand_preview, encoding="utf-8")
                diag_t = (
                    f"{cat_t}: finish_reason=length at {usage.get('completion_tokens') or eff_max_tokens} tokens "
                    f"(reasoning={rtok}, partial_saved={bool(cand_preview)}, compiled=False)"
                )
                (out_dir / f"{cell_id}.r{rnum}.diag.txt").write_text(diag_t + "\n", encoding="utf-8")
                next_eff = None
                ctok_tot = usage.get("completion_tokens") or eff_max_tokens
                heavy_reasoning = _is_heavy_reasoning(rtok, ctok_tot, eff_max_tokens)
                if heavy_reasoning:
                    step_down = {"high": "medium", "medium": "low"}
                    if str(eff_effort or "").lower() in step_down:
                        next_eff = step_down[str(eff_effort).lower()]
                        effort_override = next_eff
                cell["rounds"].append({
                    "round": rnum, "api_s": round(api_s, 2),
                    "api_attempts": int(usage.get("api_attempts") or 1),
                    "api_last_attempt_s": usage.get("api_last_attempt_s"),
                    "ttfb_s": usage.get("ttfb_s"),
                    "first_reasoning_s": usage.get("first_reasoning_s"),
                    "first_content_s": usage.get("first_content_s"),
                    "provider_name": usage.get("provider_name"),
                    "tool_s": 0.0, "cost_usd": round(cost, 4),
                    "effort_used": eff_effort,
                    "next_effort": next_eff,
                    "prompt_tokens": usage.get("prompt_tokens"),
                    "completion_tokens": usage.get("completion_tokens"),
                    "reasoning_tokens": rtok,
                    "cached_tokens": ctok_cached,
                    "finish_reason": "length",
                    "source_lines": len(cand_preview.splitlines()) if cand_preview else 0,
                    "source_b3": blake3_bytes_hex(cand_preview.encode("utf-8")) if cand_preview else None,
                    "stage": "truncated_partial" if is_partial_trunc else "no_candidate",
                    "category": cat_t,
                    "diagnostic_head": diag_t,
                })
                _log(f"[fail]  {cell_id} R{rnum} ({cat_t} #{consec_trunc}, reply=${cost:.2f})")
                if args.max_truncations > 0 and consec_trunc >= args.max_truncations:
                    cell["stopped_reason"] = f"consecutive_truncations_{consec_trunc}"
                    _log(f"[stop]  {cell_id}: {consec_trunc} consecutive truncation replies")
                    break
                # Do NOT carry the bloated cut-off reply verbatim into subsequent rounds.
                stub = f"[Round {rnum} output truncated at {usage.get('completion_tokens') or eff_max_tokens} tokens ({cat_t})]"
                prior_round_notes.append(f"R{rnum}: {cat_t}")
                if is_partial_trunc:
                    trunc_msg = (
                        f"Round {rnum}: your reply hit the output limit of {eff_max_tokens} tokens mid-function "
                        f"and was cut off before closing the `.ode` file (NOT a syntax error in Ode). "
                        f"Reason concisely and factor repeated work into small contracted `fn` helpers "
                        f"(reserve `inline fn`/`unroll` for tiny fixed bodies) so the complete `.ode` file fits cleanly in one ```ode ... ``` block."
                    )
                else:
                    trunc_msg = (
                        f"Round {rnum}: your reply reached the output limit of {eff_max_tokens} tokens before it "
                        f"contained the `.ode` file, so nothing was compiled. Reason more briefly and factor "
                        f"repeated code into small contracted `fn` helpers so the complete `.ode` file fits in one ```ode ... ``` block."
                    )
                messages = _append_repair_turn(
                    messages, base_prefix_len, prior_round_notes, history_mode, stub, trunc_msg,
                    retained_loads=retained_loads,
                )
                continue

            consec_trunc = 0
            ode_src = reply if interactive else extract_ode_source(reply, task["entry_fn"])
            if not has_ode_declaration(ode_src):
                (out_dir / f"{cell_id}.r{rnum}.raw.txt").write_text(reply, encoding="utf-8")
                diag_nc = "no `.ode` source code found in reply (prose-only response; nothing compiled)"
                (out_dir / f"{cell_id}.r{rnum}.diag.txt").write_text(diag_nc + "\n", encoding="utf-8")
                cell["rounds"].append({
                    "round": rnum, "api_s": round(api_s, 2),
                    "api_attempts": int(usage.get("api_attempts") or 1),
                    "api_last_attempt_s": usage.get("api_last_attempt_s"),
                    "ttfb_s": usage.get("ttfb_s"),
                    "first_reasoning_s": usage.get("first_reasoning_s"),
                    "first_content_s": usage.get("first_content_s"),
                    "provider_name": usage.get("provider_name"),
                    "tool_s": 0.0, "cost_usd": round(cost, 4),
                    "prompt_tokens": usage.get("prompt_tokens"),
                    "completion_tokens": usage.get("completion_tokens"),
                    "reasoning_tokens": rtok,
                    "cached_tokens": ctok_cached,
                    "finish_reason": usage.get("finish_reason"),
                    "source_lines": 0, "source_b3": None,
                    "stage": "no_candidate", "category": "no_candidate",
                    "diagnostic_head": diag_nc,
                })
                _log(f"[fail]  {cell_id} R{rnum} (no_candidate, reply=${cost:.2f})")
                prior_round_notes.append(f"R{rnum}: no_candidate")
                if interactive:
                    cell['actions'][-1]['result'] = 'no_candidate'
                    messages = desk_messages(ode_src, diag_nc)
                    continue
                nc_msg = (
                    f"Round {rnum}: your reply contained no complete `.ode` file (nothing reached the compiler). "
                    f"Do not withhold code in prose even if unsure whether every proof obligation passes yet: "
                    f"reply with your best complete `.ode` file defining `fn {task['entry_fn']}` inside one ```ode ... ``` block "
                    f"so the harness can run `ode pack` and return the exact first diagnostic."
                )
                messages = _append_repair_turn(
                    messages, base_prefix_len, prior_round_notes, history_mode, reply[:1500], nc_msg,
                    retained_loads=retained_loads,
                )
                continue
            last_ode = ode_src
            src_b3 = blake3_bytes_hex(ode_src.encode("utf-8"))
            cand.write_text(ode_src, encoding="utf-8")
            (out_dir / f"{cell_id}.r{rnum}.ode").write_text(ode_src, encoding="utf-8")
            out_o.unlink(missing_ok=True)

            # The last submission cannot need a further model call. The local
            # pool remains bounded separately, including when every pack is slow.
            if not clock and rnum == args.max_rounds and gen_sem is not None and gen_sem_box and gen_sem_box[0]:
                gen_sem.release()
                gen_sem_box[0] = False
            # Step A: `ode pack --c-abi` (bounded local prover concurrency so parallel API cells do not starve each other)
            pack_cmd = [
                ODE_PYTHON, str(ODE_TOOL), "pack", str(cand),
                "--c-abi", "--fn", task["entry_fn"], "--target", target,
                "--json", "--search-summary", "--out", str(out_o),
                "--store", str(ROOT / "std"), "--verifier", "both",
            ]
            prior = last_stop.recall(pack_cmd, ode_src) if last_stop else None
            if prior:
                _, rc_p, out_p_txt = prior
                pack_queue_s = dt_p = 0.0
            else:
                t_q0 = time.monotonic()
                with prover_sem:
                    pack_queue_s = round(time.monotonic() - t_q0, 3)
                    rc_p, out_p_txt, dt_p = run_tool(pack_cmd, work, extra_env=arm_env)
            cell["total_tool_s"] += dt_p

            rec = {
                "round": rnum,
                "api_s": round(api_s, 2),
                "api_attempts": int(usage.get("api_attempts") or 1),
                "api_last_attempt_s": usage.get("api_last_attempt_s"),
                "ttfb_s": usage.get("ttfb_s"),
                "first_reasoning_s": usage.get("first_reasoning_s"),
                "first_content_s": usage.get("first_content_s"),
                "provider_name": usage.get("provider_name"),
                "tool_s": round(dt_p, 2),
                "reply_utc": reply_utc,
                "pack_finished_utc": utc_now(),
                "pack_queue_s": pack_queue_s,
                "pack_exec_s": round(dt_p, 2),
                "effort_used": eff_effort,
                "cost_usd": round(cost, 4),
                "prompt_tokens": usage.get("prompt_tokens"),
                "completion_tokens": usage.get("completion_tokens"),
                "reasoning_tokens": rtok,
                "cached_tokens": ctok_cached,
                "finish_reason": usage.get("finish_reason"),
                "source_lines": len(ode_src.splitlines()),
                "source_b3": src_b3,
                "pack_rc": rc_p,
                "prove_settings": {
                    "arm_env": dict(arm_env) if arm_env else {},
                },
            }

            if clock:
                rec['pack_finished_ns'] = clock.elapsed()
                rec['cumulative_usd'] = cell['total_cost_usd']
                rec['cache'] = Path(arm_env['ODE_PROOF_CACHE']).name
                rec['prove_settings']['arm_env'] = {'ODE_PROOF_CACHE': 'session'}
            out_p_txt = pack_feedback(out_p_txt, rec)
            if prior:
                rec['repeat_of'] = prior[0]
                rec['pack_rc'] = None
                rec.pop('pack_finished_ns', None)
                rec.pop('pack_finished_utc', None)
            elif last_stop:
                last_stop.remember(pack_cmd, ode_src, f'R{rnum}', rc_p, out_p_txt, rec.get('stop_cause'))
            if rc_p == 0 and out_o.exists():
                # Run both audits and static advice in parallel. The native runner gets
                # the library only after both verifiers accept it for the chosen contract.
                audit_cmd = [
                    ODE_PYTHON, str(ACCORD_TOOL), "verify", str(out_o),
                    "--contract", expected_contract_id_for(task, target),
                ]
                def _do_audit():
                    queued = time.monotonic()
                    with prover_sem:
                        rec['lean_queue_s'] = round(time.monotonic() - queued, 3)
                        return run_tool(audit_cmd, work)
                def _do_verify2():
                    queued = time.monotonic()
                    with prover_sem:
                        rec['rust_queue_s'] = round(time.monotonic() - queued, 3)
                        return run_verify2_on_bundle(out_o, target, cell['expected_contract_id'])
                def _do_advise():
                    if not is_perf_arm:
                        return "", None, 0.0
                    t_a0 = time.monotonic()
                    txt_a, perf_a = run_static_advise(
                        cand, task["entry_fn"], target, work,
                        input_bytes_per_call=task.get("input_bytes_per_call"),
                        extra_env=arm_env,
                    )
                    return txt_a, perf_a, round(time.monotonic() - t_a0, 3)
                t_audit = time.monotonic()
                with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pex:
                    f_aud = pex.submit(_do_audit)
                    f_v2 = pex.submit(_do_verify2)
                    f_adv = pex.submit(_do_advise)
                    rc_a, out_a_txt, dt_a = f_aud.result()
                    v2_ok, v2_msg, v2_s = f_v2.result()
                    adv_txt, perf, dt_adv = f_adv.result()
                rec['audit_phase_s'] = round(time.monotonic() - t_audit, 3)
                audit_shown = (rc_a == 0 and "VERDICT:           shown" in out_a_txt)
                if audit_shown:
                    metrics = parse_audit_metrics(out_a_txt)
                    if not metrics.get("proof_bytes"):
                        raise ValueError("audit did not report an embedded certificate")
                if audit_shown and v2_ok is True:
                    # Release the generation slot before a remote run, but keep it for repairs.
                    if gen_sem is not None and gen_sem_box and gen_sem_box[0] and not is_perf_arm:
                        gen_sem.release()
                        gen_sem_box[0] = False
                    t_n0 = time.monotonic()
                    nat_st, nat_det = run_native_test(
                        out_o, task, target, args.x86_exec_script or None,
                        getattr(args, "arm64_exec_script", None) or None,
                    )
                    if clock and nat_st == 'pass':
                        cell['delivery_ns'] = clock.elapsed()
                    dt_nat = round(time.monotonic() - t_n0, 3)
                else:
                    nat_st, nat_det, dt_nat = "not_run", "requires both audits", 0.0
                # The two readers can overlap. Account for the elapsed phase
                # once, not only the first reader or the sum of both readers.
                cell["total_tool_s"] += rec['audit_phase_s'] if clock else dt_a
                cell["advise_s"] = round(cell["advise_s"] + dt_adv, 3)
                rec["audit_rc"] = rc_a
                rec["audit_s"] = round(dt_a, 3)
                rec["verify2_s"] = round(v2_s, 3)
                rec["verify2_pass"] = v2_ok
                rec["verify2_detail"] = v2_msg
                rec["native_s"] = dt_nat
                rec["native_status"] = nat_st
                rec["native_detail"] = nat_det
                rec["advise_s"] = dt_adv
                if audit_shown:
                    metrics["audit_s"] = round(dt_a, 3)
                    metrics["pack_s"] = round(dt_p, 3)
                    metrics["native_s"] = dt_nat
                    dual_ok = (v2_ok is True)
                    has_native_harness = bool(task.get("native_harness"))
                    native_ok = (nat_st == "pass") or (nat_st == "skipped" and not has_native_harness)
                    full_gate_ok = dual_ok and native_ok
                    rec["stage"] = "passed" if full_gate_ok else ("native_transport_error" if nat_st == "transport_error" else "native_or_verify2_failed")
                    rec["category"] = "passed" if full_gate_ok else rec["stage"]
                    rec["dual_verified"] = dual_ok
                    rec["verify2_pass"] = v2_ok
                    rec["verify2_detail"] = v2_msg
                    rec["native_status"] = nat_st
                    rec["native_detail"] = nat_det
                    if is_perf_arm:
                        rec["perf"] = perf

                    cpb = perf.get("cyc_per_b") if perf else None
                    excl = int(perf.get("excludes_callees", 0)) if perf else 0
                    cand_rank = (
                        1 if excl > 0 else 0,
                        round(cpb, 4) if cpb is not None else 1e9,
                        int(metrics.get("instructions") or 10**9),
                        int(metrics.get("code_bytes") or 10**9),
                    )
                    if dual_ok:
                        cell["dual_verified"] = True
                    first_pass = full_gate_ok and not cell["strict_pass"]
                    improved = (full_gate_ok and (first_pass or (best_rank is None) or (cand_rank < best_rank))) or (
                        dual_ok and not cell["strict_pass"] and cell["final_metrics"] == {}
                    )
                    if first_pass:
                        cell["strict_pass"] = True
                        cell["rounds_to_pass"] = rnum
                        cell["initial_perf"] = perf
                        if is_perf_arm:
                            shutil.copy2(cand, out_dir / f"{cell_id}.r{rnum}.ode")
                            shutil.copy2(out_o, out_dir / f"{cell_id}.r{rnum}.o")
                    if full_gate_ok:
                        cell["passing_rounds"] += 1
                    if improved:
                        if full_gate_ok:
                            best_rank = cand_rank
                            cell["best_perf"] = perf
                            cell["best_round"] = rnum
                        cell["final_metrics"] = metrics
                        cell["verify2_pass"] = v2_ok
                        cell["verify2_detail"] = v2_msg
                        cell["verify2_s"] = round(v2_s, 3)
                        cell["native_status"] = nat_st
                        cell["native_detail"] = nat_det
                        cell["native_s"] = dt_nat
                        shutil.copy2(cand, out_dir / f"{cell_id}.ode")
                        shutil.copy2(out_o, out_dir / f"{cell_id}.o")
                    elif not cell["strict_pass"]:
                        cell["verify2_pass"] = v2_ok
                        cell["verify2_detail"] = v2_msg
                        cell["verify2_s"] = round(v2_s, 3)
                        cell["native_status"] = nat_st
                        cell["native_detail"] = nat_det
                        cell["native_s"] = dt_nat

                    cell["rounds"].append(rec)
                    perf_tag = f" hot={cpb:.2f}cyc/B({perf.get('load_bytes')}B/it)" if cpb is not None else ""
                    tag_lbl = "[PASS]" if full_gate_ok else ("[PEND]" if nat_st == "transport_error" else "[FAIL]")
                    if clock and full_gate_ok and cell['delivery_ns'] > clock.limit:
                        tag_lbl = '[LATE]'
                    _log(
                        f"{tag_lbl:7s} {cell_id} R{rnum} (cell=${cell['total_cost_usd']:.2f}) "
                        f"{metrics.get('functions')}fns {metrics.get('instructions')}insns "
                        f"{metrics.get('code_bytes')}B verify2={v2_ok} native={nat_st}{perf_tag}"
                    )
                    if not full_gate_ok:
                        if nat_st == "transport_error":
                            cell["stopped_reason"] = "native_transport_error"
                        break
                    if not is_perf_arm or opt_rounds_left <= 0 or rnum >= args.max_rounds or cpb is None:
                        break
                    messages.append({"role": "assistant", "content": reply})
                    opt_goal = task.get("opt_goal", "reduce loop cycles per byte (`cyc/B`) further for large `n`")
                    if arm != "blind":
                        messages.append({
                            "role": "user",
                            "content": (
                                f"Round {rnum} PASSED verification (`shown`, {metrics.get('functions')} fn(s), "
                                f"{metrics.get('instructions')} instructions, {metrics.get('code_bytes')} B, "
                                f"verify2={v2_ok}, native={nat_st}).\n\n"
                                f"Here is the instant static `ode advise --asm --all-archs` report on your verified code "
                                f"(register/spill map, lowered assembly, and static pipeline sim — no execution):\n"
                                f"```\n{adv_txt}\n```\n\n"
                                f"You have {opt_rounds_left} optimization attempt(s) left (until round {args.max_rounds}). "
                                f"Use this static report (register/spill map, stack frame, cycles, `cyc/B`, bottlenecks, "
                                f"critical path, port utilization, i-cache alignment, and lints) to {opt_goal} "
                                f"while keeping `ode pack`, `accord verify`, and native tests passing. "
                                f"Return a complete updated `.ode` file in a single ```ode ... ``` block."
                            ),
                        })
                    else:
                        messages.append({
                            "role": "user",
                            "content": (
                                f"Round {rnum} PASSED verification (`shown`, {metrics.get('functions')} fn(s), "
                                f"{metrics.get('instructions')} instructions, {metrics.get('code_bytes')} B, "
                                f"verify2={v2_ok}, native={nat_st}).\n\n"
                                f"You have {opt_rounds_left} optimization attempt(s) left (until round {args.max_rounds}). "
                                f"Try to make the code significantly faster ({opt_goal}) "
                                f"while keeping `ode pack`, `accord verify`, and native tests passing. "
                                f"Return a complete updated `.ode` file in a single ```ode ... ``` block."
                            ),
                        })
                    continue
                else:
                    fb = out_a_txt
                    if "the contract in this file is" in fb.lower() and out_o.exists():
                        with prover_sem:
                            _, show_txt, _ = run_tool(
                                [ODE_PYTHON, str(ACCORD_TOOL), "inspect", str(out_o), "--show-contract"],
                                work,
                            )
                        m_ct = re.search(r"(contract\s+\S+[\s\S]*?\})", show_txt)
                        if m_ct:
                            diff_block = ""
                            ref_rel = task.get("reference_ode")
                            if ref_rel:
                                try:
                                    import difflib, ode_canon
                                    ref_path = ROOT / ref_rel
                                    if ref_path.exists():
                                        exp_ocl = ode_canon.canonicalize_file(
                                            str(ref_path),
                                            contract_name=task["entry_fn"],
                                            target=target,
                                            stores=(str(TASKS_DIR), str(ROOT / "std")),
                                        )["canonical"]
                                        m_exp = re.search(r"(contract\s+\S+[\s\S]*?\})", exp_ocl)
                                        if m_exp:
                                            dlines = list(difflib.unified_diff(
                                                m_exp.group(1).splitlines(),
                                                m_ct.group(1).splitlines(),
                                                fromfile="required_contract",
                                                tofile="your_binary_contract",
                                                lineterm="",
                                            ))
                                            if dlines:
                                                diff_block = "\nExact contract clause diff:\n" + "\n".join(dlines[:30]) + "\n"
                                except Exception:
                                    pass
                            hint_blk = task.get("impl_hints", {}).get(target, "")
                            fb = (
                                fb + "\n\nYour binary passed verification, but its canonical `.ocl` contract "
                                "clauses differed from the task's required contract (check `needs`, `stack`, "
                                "`trace` types, `requires`, `ensures`):\n"
                                + (diff_block if diff_block else m_ct.group(1))
                                + (f"\nTarget header hint for `{target}`: {hint_blk}" if hint_blk else "")
                            )
                    cat = classify_failure("audit", fb, rc_a)
                    rec["stage"] = "audit_failed"
                    rec["category"] = cat
                    rec["diagnostic_head"] = fb[-600:] if "Traceback" in fb else fb[:600]
                    (out_dir / f"{cell_id}.r{rnum}.diag.txt").write_text(fb, encoding="utf-8")
            else:
                fb = out_p_txt
                cat = 'repeat_submission' if prior else classify_failure('pack', fb, rc_p, rec.get('selected'))
                rec['stage'] = 'repeat' if prior else 'pack_failed'
                rec["category"] = cat
                rec["diagnostic_head"] = fb[-600:] if "Traceback" in fb else fb[:600]
                (out_dir / f"{cell_id}.r{rnum}.diag.txt").write_text(fb, encoding="utf-8")

            cell["rounds"].append(rec)
            _log(f"[fail]  {cell_id} R{rnum} ({cat}, {dt_p:.1f}s, reply=${cost:.2f})")

            if interactive:
                cell['actions'][-1]['result'] = cat
                messages = desk_messages(ode_src, fb)
                continue
            # Truncate huge feedback cleanly while keeping start + end
            fb_send = fb if len(fb) <= 6000 else (fb[:4200] + "\n... [truncated] ...\n" + fb[-1500:])
            prior_round_notes.append(f"R{rnum}: {cat} ({rec['stage']})")
            next_action = "Diagnose the root cause and return the complete updated `.ode` file in a single ```ode ... ``` block."
            asst_msg = f"```ode\n{ode_src}\n```" if history_mode == "latest" else reply
            usr_msg = (
                f"Round {rnum}: {rec['stage']}.\n\n"
                f"Tool output:\n```\n{fb_send}\n```\n\n"
                f"{next_action}"
            )
            messages = _append_repair_turn(
                messages, base_prefix_len, prior_round_notes, history_mode, asst_msg, usr_msg,
                retained_loads=retained_loads,
            )

        if not cell["strict_pass"] and last_ode:
            (out_dir / f"{cell_id}.last.ode").write_text(last_ode, encoding="utf-8")

    if gen_sem is not None and gen_sem_box and gen_sem_box[0]:
        gen_sem.release()
        gen_sem_box[0] = False
    if cell["stopped_reason"] is None:
        cell["stopped_reason"] = "passed" if cell["strict_pass"] else ('delivery_failed' if clock else 'max_rounds')
    if clock:
        clock.finish(cell)
        cell['clock_finish_ns'] = clock.start + clock.elapsed()
    if interactive:
        for action in cell['actions']:
            if action.get('round'):
                action['result'] = cell['rounds'][action['round'] - 1]['category']
    cell["finished_utc"] = utc_now()
    cell["wall_elapsed_s"] = round(time.monotonic() - t_cell_start, 2)
    cell["total_cost_usd"] = round(cell["total_cost_usd"], 4)
    cell["total_api_s"] = round(cell["total_api_s"], 2)
    cell["total_tool_s"] = round(cell["total_tool_s"], 2)

    # Save verbatim per-cell log privately in out_dir
    with (out_dir / f"{cell_id}.json").open("w", encoding="utf-8") as f:
        json.dump(cell, f, indent=2)
    return cell


def write_prereg(run_id: str, tasks: list[dict], models: list[str], targets: list[str],
                 args, hashes: dict[str, str], commit_sha: str, started_utc: str,
                 arms: list[str | None] | None = None) -> Path:
    arms = arms or [None]
    path = EXP_DIR / f"prereg-{run_id}.md"
    lines = [
        f"# Pre-Registration: Cold-Room Suite `{run_id}`",
        "",
        f"Committed before any task API call begins.",
        "",
        "## Frozen Configuration",
        "",
        f"- **Run ID:** `{run_id}`",
        f"- **UTC timestamp:** `{started_utc}`",
        f"- **Repository commit (HEAD before pre-registration):** `{commit_sha}`",
        f"- **Tasks:** {', '.join('`' + t['id'] + '`' for t in tasks)}",
        f"- **Models ({len(models)}):** {', '.join(f'`{m}`' for m in models)}",
        f"- **Targets ({len(targets)}):** {', '.join(f'`{t}`' for t in targets)}",
        f"- **Experimental arms:** {', '.join('`' + (a or 'default') + '`' for a in arms)}" + (f" (`--opt-rounds {args.opt_rounds}` after first pass)" if any(arms) else ""),
        f"- **Total cells:** {len(tasks) * len(models) * len(targets) * len(arms)}",
        f"- **Budget cap:** max `{args.max_rounds}` rounds per cell, no subprocess tool timeout "
        f"(deterministic query cap `ODE_PROVE_MAX_ASKS`), "
        f"`{args.cell_timeout}s` wall-clock cap per cell (`0` = off), early stop after `{args.max_truncations}` consecutive "
        f"`output_token_limit` replies, `{args.prover_slots}` concurrent local prover slots, "
        f"provider sort `{getattr(args, 'provider_sort', 'throughput') or 'default'}`, "
        f"temperature `{args.temperature}`, reasoning effort `{args.effort}`, max_tokens `{args.max_tokens}`, "
        f"cumulative suite cap `${args.max_usd:.2f}`.",
        "",
        "## Frozen Input BLAKE3-256 Hashes",
        "",
        "The table below lists the full 64-hex BLAKE3-256 hash of every frozen prompt input and verifier artifact.",
        "",
        "| Artifact | BLAKE3-256 (64 hex) |",
        "| --- | --- |",
    ]
    for k, h in sorted(hashes.items()):
        lines.append(f"| `{k}` | `{h}` |")
    lines += [
        "",
        "## Expected Canonical Contract IDs",
        "",
        "The table below lists each task's required 52-character base-32 contract identifier.",
        "",
        "| Task | Entry function | Expected contract ID |",
        "| --- | --- | --- |",
    ]
    for t in tasks:
        if isinstance(t.get("expected_contract_ids"), dict):
            cids = ", ".join(f"{k}: `{v}`" for k, v in sorted(t["expected_contract_ids"].items()))
            lines.append(f"| `{t['id']}` | `{t['entry_fn']}` | {cids} |")
        else:
            lines.append(f"| `{t['id']}` | `{t['entry_fn']}` | `{t['expected_contract_id']}` |")
    lines += [
        "",
        "## Strict Pass Criteria",
        "",
        "A cell counts as a **strict pass** if and only if, within the round limit and with no manual intervention:",
        "1. `ode pack` produces one proof-carrying ELF64 object matching the task's exact expected contract ID.",
        "2. `accord verify --contract <ID>` returns `VERDICT: shown` with 100% executable coverage and 0 hooks.",
        "3. Secondary automated checks recorded on every passing cell: independent Rust second verifier (`proof-core/verify2-rs` / `accord-verify-rust`) and real-silicon native execution against the task harness.",
        "",
    ]
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def summarize_categories(cells: list[dict]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for c in cells:
        for r in c["rounds"]:
            cat = r.get("category", "other")
            if cat != "passed":
                counts[cat] = counts.get(cat, 0) + 1
    return dict(sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))


def write_results(run_id: str, prereg_commit: str, tasks: list[dict], models: list[str],
                  targets: list[str], cells: list[dict], baseline_path: Path | None,
                  expected_total: int | None = None, wall_s: float | None = None) -> tuple[Path, Path]:
    cells_sorted = sorted(cells, key=lambda c: (c["task"], c["model"], c["target"], c.get("arm") or ""))
    has_arms = any(c.get("arm") for c in cells_sorted)
    total_expected = expected_total if expected_total is not None else len(cells_sorted)
    in_progress = len(cells_sorted) < total_expected
    strict_passes = sum(1 for c in cells_sorted if c["strict_pass"])
    dual_verified_passes = sum(1 for c in cells_sorted if c.get("dual_verified", c["strict_pass"]))
    v2_passes = sum(1 for c in cells_sorted if c["verify2_pass"] is True)
    nat_passes = sum(1 for c in cells_sorted if c["native_status"] == "pass")
    dual_and_nat = sum(
        1 for c in cells_sorted
        if c["strict_pass"] and c["verify2_pass"] is True and c["native_status"] == "pass"
    )
    total_cost = round(sum(c["total_cost_usd"] for c in cells_sorted), 4)
    total_rounds = sum(len(c["rounds"]) for c in cells_sorted)
    cats = summarize_categories(cells_sorted)

    summary = {
        "run_id": run_id,
        "prereg_commit": prereg_commit,
        "status": "in_progress" if in_progress else "complete",
        "completed_cells": len(cells_sorted),
        "finished_utc": utc_now(),
        "tasks": [t["id"] for t in tasks],
        "models": models,
        "targets": targets,
        "strict_passes": strict_passes,
        "dual_verified_passes": dual_verified_passes,
        "total_cells": total_expected,
        "verify2_passes": v2_passes,
        "native_passes": nat_passes,
        "dual_and_native_passes": dual_and_nat,
        "total_rounds": total_rounds,
        "total_cost_usd": total_cost,
        "wall_s": round(float(wall_s), 2) if wall_s is not None else None,
        "failure_categories": cats,
        "cells": [
            {
                "task": c["task"],
                "model": c["model"],
                "target": c["target"],
                "arm": c.get("arm"),
                "experience_mode": c.get("experience_mode", "none"),
                **({'repair': c['repair'], 'parent_task': c['parent_task']} if 'repair' in c else {}),
                **(workshop.summary(c) if 'trial' in c else {}),
                "dual_verified": c.get("dual_verified", c["strict_pass"]),
                "strict_pass": c["strict_pass"],
                "rounds_used": len(c["rounds"]),
                "rounds_to_pass": c["rounds_to_pass"],
                "passing_rounds": c.get("passing_rounds", 1 if c["strict_pass"] else 0),
                "best_round": c.get("best_round"),
                "initial_perf": c.get("initial_perf"),
                "best_perf": c.get("best_perf"),
                "stopped_reason": c.get("stopped_reason"),
                "total_cost_usd": c["total_cost_usd"],
                "total_api_s": round(c.get("total_api_s", 0.0), 2),
                "total_tool_s": round(c.get("total_tool_s", 0.0), 2),
                "wall_elapsed_s": c.get("wall_elapsed_s"),
                "native_s": c.get("native_s"),
                "verify2_pass": c["verify2_pass"],
                "native_status": c["native_status"],
                "native_detail": c["native_detail"],
                "final_metrics": c["final_metrics"],
                "round_categories": [r.get("category") for r in c["rounds"]],
            }
            for c in cells_sorted
        ],
    }

    timed = any('trial' in c for c in cells_sorted)
    if timed:
        # A provider stop gets a round number for the log. It submits no file.
        for row in summary['cells']:
            row['submissions'] = row['rounds_used'] - row['round_categories'].count('api_error')
        summary['submissions'] = sum(row['submissions'] for row in summary['cells'])
        summary['service_stops'] = total_rounds - summary['submissions']
        if not in_progress:
            summary['paired_outcomes'] = workshop.measure(cells_sorted)
    json_path = EXP_DIR / f"results-{run_id}.json"
    tmp_json = EXP_DIR / f".results-{run_id}.json.tmp"
    with tmp_json.open("w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    os.replace(tmp_json, json_path)

    status_tag = f" (in progress: {len(cells_sorted)}/{total_expected} cells finished)" if in_progress else ""
    md_lines = [
        f"# Results: Pre-Registered Cold-Room Suite `{run_id}`{status_tag}",
        "",
        f"- **Pre-registration commit:** `{prereg_commit}`",
        f"- **Updated (UTC):** `{summary['finished_utc']}`" if in_progress else f"- **Finished (UTC):** `{summary['finished_utc']}`",
        f"- **Strict pass rate:** **{strict_passes}/{len(cells_sorted)}** finished cells" + (f" ({total_expected} scheduled)" if in_progress else ""),
        f"- **Independent second verifier (`accord-verify-rust`):** {v2_passes} successful audits, including late results",
        f"- **Real-silicon native harness:** {nat_passes} passes on matching hardware, including late results",
        f"- **Dual-verified + native intersection:** **{dual_and_nat}/{len(cells_sorted)}** finished cells",
        f"- **Total rounds / API spend:** {total_rounds} rounds, **${total_cost:.2f}** USD",
        "",
    ]
    if timed:
        md_lines += [f"The {total_rounds} round records cover {summary['submissions']} submissions and "
                     f"{summary['service_stops']} service stops. Local previews are separate.", '']
    if 'paired_outcomes' in summary:
        md_lines += [workshop.format_score(summary['paired_outcomes']), '']
    distinct_arms = sorted({c.get("arm") for c in summary["cells"] if c.get("arm")})
    if len(distinct_arms) >= 2 and not any('trial' in c for c in cells_sorted):
        md_lines += [
            "## Arm-by-Arm Controlled A/B Comparison",
            "",
            "Each row summarizes all cells assigned to one experimental arm: pass rate, rounds and time to pass, API cost, and efficiency of verified code.",
            "",
            "| Arm | Passes | Mean rounds (pass) | Mean tool s | Mean total s | Cost (USD) | Mean insns | Mean `cyc/B` | Mean saved regs | Mean stack B | Spills / `stack var` |",
            "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        ]
        for anm in distinct_arms:
            ac = [c for c in summary["cells"] if c.get("arm") == anm]
            ap_cells = [c for c in ac if c["strict_pass"]]
            n_ac = len(ac)
            n_ap = len(ap_cells)
            mr = f"{sum(c['rounds_to_pass'] for c in ap_cells) / n_ap:.2f}" if n_ap else "—"
            mt = f"{sum(c.get('total_tool_s', 0.0) for c in ac) / n_ac:.2f}" if n_ac else "—"
            mw = f"{sum(c.get('total_api_s', 0.0) + c.get('total_tool_s', 0.0) for c in ac) / n_ac:.1f}" if n_ac else "—"
            mc = sum(c["total_cost_usd"] for c in ac)
            ins_vals = [c["final_metrics"]["instructions"] for c in ap_cells if c["final_metrics"].get("instructions") is not None]
            mi = f"{sum(ins_vals) / len(ins_vals):.1f}" if ins_vals else "—"
            cpb_vals = [(c.get("best_perf") or {}).get("cyc_per_b") for c in ap_cells if (c.get("best_perf") or {}).get("cyc_per_b") is not None]
            mcpb = f"{sum(cpb_vals) / len(cpb_vals):.3f}" if cpb_vals else "—"
            sav_vals = [(c.get("best_perf") or {}).get("callee_saved_regs") for c in ap_cells if (c.get("best_perf") or {}).get("callee_saved_regs") is not None]
            msav = f"{sum(sav_vals) / len(sav_vals):.2f}" if sav_vals else "—"
            stk_vals = [(c.get("best_perf") or {}).get("stack_bytes") for c in ap_cells if (c.get("best_perf") or {}).get("stack_bytes") is not None]
            mstk = f"{sum(stk_vals) / len(stk_vals):.1f}" if stk_vals else "—"
            sp_vals = [(c.get("best_perf") or {}).get("spills") for c in ap_cells if (c.get("best_perf") or {}).get("spills") is not None]
            sv_vals = [(c.get("best_perf") or {}).get("stack_vars") for c in ap_cells if (c.get("best_perf") or {}).get("stack_vars") is not None]
            sp_s = f"{sum(sp_vals)} / {sum(sv_vals)}" if sp_vals else "—"
            md_lines.append(
                f"| `{anm}` | **{n_ap}/{n_ac}** | {mr} | {mt} | {mw} | ${mc:.2f} | {mi} | {mcpb} | {msav} | {mstk} | {sp_s} |"
            )
        md_lines.append("")

    md_lines += ["## Cell-by-Cell Outcomes", "",
                 "Each row shows what one session delivered, its API cost and the results of the second verifier and native test.", ""]
    if has_arms:
        metrics = "Submissions | Code | Proof" if timed else "Rounds | Initial -> Best `cyc/B` | Unroll (B/it)"
        md_lines += [
            f"| Task | Model | Target | Arm | Verdict | {metrics} | Cost (USD) | `accord-verify-rust` | Native CPU |",
            "| --- | --- | --- | --- | --- | ---: | ---: | ---: | ---: | --- | --- |",
        ]
        for c in summary["cells"]:
            verdict = f"PASS (R{c['rounds_to_pass']}, best R{c['best_round']})" if c["strict_pass"] else f"FAIL ({c['round_categories'][-1] if c['round_categories'] else 'none'})"
            if 'trial' in c:
                if c['delivery_ns'] is not None:
                    verdict = ('PASS' if c['strict_pass'] else 'LATE') + f" ({c['delivery_ns']/workshop.NS:.3f} s)"
                else:
                    verdict = f"MISS ({c['stopped_reason']})"
                fm = c['final_metrics'] or {}
                sizes = [f'{fm[k]} B' if k in fm else '—' for k in ('code_bytes','proof_bytes')]
                measures = f"{c['submissions']} | {sizes[0]} | {sizes[1]}"
            else:
                ip = (c.get("initial_perf") or {}).get("cyc_per_b")
                bp = (c.get("best_perf") or {}).get("cyc_per_b")
                lb = (c.get("best_perf") or {}).get("load_bytes")
                perf_s = f"{ip:.2f} -> **{bp:.2f}**" if (ip is not None and bp is not None) else "—"
                measures = f"{c['rounds_used']} | {perf_s} | " + (f"{lb} B" if lb else "—")
            v2_s = "shown" if c["verify2_pass"] is True else ("refused" if c["verify2_pass"] is False else "—")
            nat_s = c["native_detail"] if c["native_status"] == "pass" else c["native_status"]
            md_lines.append(
                f"| `{c['task']}` | `{c['model']}` | `{c['target']}` | `{c.get('arm') or ''}` | {verdict} | "
                f"{measures} | ${c['total_cost_usd']:.2f} | {v2_s} | {nat_s} |"
            )
    else:
        md_lines += [
            "| Task | Model | Target | Verdict | Rounds | Cost (USD) | Code | `accord-verify-rust` | Native CPU |",
            "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
        ]
        for c in summary["cells"]:
            verdict = f"PASS (R{c['rounds_to_pass']})" if c["strict_pass"] else f"FAIL ({c['round_categories'][-1] if c['round_categories'] else 'none'})"
            fm = c["final_metrics"]
            code_s = f"{fm.get('functions')} fns / {fm.get('instructions')} insns / {fm.get('code_bytes')} B" if c["strict_pass"] else "—"
            v2_s = "shown" if c["verify2_pass"] is True else ("refused" if c["verify2_pass"] is False else "—")
            nat_s = c["native_detail"] if c["native_status"] == "pass" else c["native_status"]
            md_lines.append(
                f"| `{c['task']}` | `{c['model']}` | `{c['target']}` | {verdict} | {c['rounds_used']} | "
                f"${c['total_cost_usd']:.2f} | {code_s} | {v2_s} | {nat_s} |"
            )

    md_lines += [
        "",
        "## Failing Round Breakdown",
        "",
        "Each row counts failing rounds across all cells by root-cause category.",
        "",
        "| Failure category | Failing rounds |",
        "| --- | --- |",
    ]
    if cats:
        for k, v in cats.items():
            md_lines.append(f"| `{k}` | {v} |")
    else:
        md_lines.append("| *(none)* | 0 |")

    if baseline_path and baseline_path.exists():
        with baseline_path.open("r", encoding="utf-8") as f:
            base = json.load(f)
        b_id = base.get("run_id", baseline_path.stem)
        # Totals are compared over the cells both runs have (same task, model, target, and arm), so that
        # blind/advised arms never overwrite each other and runs with different task counts stay aligned.
        def _bkey(c):
            return (c["task"], c["model"], c["target"], c.get("arm"))
        b_all = {_bkey(c): c for c in base.get("cells", [])}
        both = [(b_all[_bkey(c)], c) for c in summary["cells"] if _bkey(c) in b_all]
        def tot(cs):
            fc = {}
            for c in cs:
                for cat in c["round_categories"]:
                    if cat != "passed":
                        fc[cat] = fc.get(cat, 0) + 1
            return (sum(1 for c in cs if c["strict_pass"]), sum(c["rounds_used"] for c in cs),
                    round(sum(c["total_cost_usd"] for c in cs), 2), fc)
        bp, br, bc, bf = tot([b for b, _ in both])
        np_, nr, nc, nf = tot([c for _, c in both])
        md_lines += [
            "",
            f"## Before vs. After Comparison (`{b_id}` -> `{run_id}`)",
            "",
            f"The first table compares totals over the {len(both)} cells that both runs have (the same task, model, target, and arm); "
            "each cell was run once in each run, so a difference in one cell may be chance. "
            "The second table sets each such cell of the two runs side by side.",
            "",
            f"| Metric (over the {len(both)} shared cells) | `{b_id}` | `{run_id}` | Delta |",
            "| --- | --- | --- | --- |",
            f"| Strict passes | {bp}/{len(both)} | {np_}/{len(both)} | {np_ - bp:+d} |",
            f"| Total rounds | {br} | {nr} | {nr - br:+d} |",
            f"| Total API spend (USD) | ${bc:.2f} | ${nc:.2f} | ${nc - bc:+.2f} |",
        ]
        for ck in sorted(set(bf) | set(nf)):
            md_lines.append(f"| Failing rounds: `{ck}` | {bf.get(ck, 0)} | {nf.get(ck, 0)} | {nf.get(ck, 0) - bf.get(ck, 0):+d} |")

        if has_arms:
            md_lines += [
                "",
                f"| Task | Model | Target | Arm | `{b_id}` | `{run_id}` |",
                "| --- | --- | --- | --- | --- | --- |",
            ]
        else:
            md_lines += [
                "",
                f"| Task | Model | Target | `{b_id}` | `{run_id}` |",
                "| --- | --- | --- | --- | --- |",
            ]
        for c in summary["cells"]:
            bc = b_all.get(_bkey(c))
            b_str = (f"PASS (R{bc['rounds_to_pass']}, ${bc['total_cost_usd']:.2f})" if bc["strict_pass"]
                     else f"FAIL (${bc['total_cost_usd']:.2f})") if bc else "—"
            n_str = (f"PASS (R{c['rounds_to_pass']}, ${c['total_cost_usd']:.2f})" if c["strict_pass"]
                     else f"FAIL (${c['total_cost_usd']:.2f})")
            if has_arms:
                md_lines.append(f"| `{c['task']}` | `{c['model']}` | `{c['target']}` | `{c.get('arm') or '-'}` | {b_str} | {n_str} |")
            else:
                md_lines.append(f"| `{c['task']}` | `{c['model']}` | `{c['target']}` | {b_str} | {n_str} |")

    md_path = EXP_DIR / f"results-{run_id}.md"
    tmp_md = EXP_DIR / f".results-{run_id}.md.tmp"
    tmp_md.write_text("\n".join(md_lines) + "\n", encoding="utf-8")
    os.replace(tmp_md, md_path)
    return json_path, md_path


def self_test_cli(targets: list[str]) -> None:
    """Verify Lean binaries + `ode pack`, `accord verify`, and `accord-verify-rust` CLI wiring locally in <2s before any API call."""
    bin_dir = ROOT / "proof-core" / ".lake" / "build" / "bin"
    missing_bins = [b for b in ("accord-verify-lean", "odeprove", "odespec") if not (bin_dir / b).exists()]
    if missing_bins:
        raise SystemExit(
            f"CLI self-test failed: missing Lean binary(ies) {missing_bins} in {bin_dir}. "
            "Without `odeprove`, proving falls back to subprocess-per-step and loses source-located diagnostics."
        )
    trivial = (
        'extern "C" fn id_fn(x: trace u64) -> trace u64\n'
        "    ensures result == x\n"
        "    stack(0)\n"
        "{\n"
        "    return x\n"
        "}\n"
    )
    with tempfile.TemporaryDirectory(prefix="ode_selftest_") as td:
        td_p = Path(td)
        src = td_p / "id.ode"
        src.write_text(trivial, encoding="utf-8")
        for tgt in targets:
            out_o = td_p / f"id_{tgt}.o"
            rc_p, out_p_txt, _ = run_tool([
                ODE_PYTHON, str(ODE_TOOL), "pack", str(src), "--c-abi",
                "--fn", "id_fn", "--target", tgt,
                "--out", str(out_o),
            ], td_p)
            if rc_p != 0 or not out_o.exists():
                raise SystemExit(f"CLI self-test failed on `ode pack` ({tgt}): {out_p_txt}")
            cid_m = re.search(r"BLAKE3\(contract\):\s+([a-z2-7]{52})", out_p_txt)
            if not cid_m:
                raise SystemExit(f"CLI self-test failed: no BLAKE3(contract) in pack output ({tgt}): {out_p_txt}")
            rc_a, out_a_txt, _ = run_tool([
                ODE_PYTHON, str(ACCORD_TOOL), "verify", str(out_o),
                "--contract", cid_m.group(1),
            ], td_p)
            if rc_a != 0 or "VERDICT:           shown" not in out_a_txt:
                raise SystemExit(f"CLI self-test failed on `accord verify` ({tgt}): {out_a_txt}")
            v2_ok, v2_msg, _ = run_verify2_on_bundle(out_o, tgt, cid_m.group(1))
            if not v2_ok:
                raise SystemExit(f"CLI self-test failed on `accord-verify-rust` ({tgt}): {v2_msg}")


REF_CACHE_PATH = Path.home() / ".cache" / "ode-exp-ref-cache.json"

DEFAULT_FAST_MODELS = [
    "openai/gpt-6.2-astra",
    "openai/gpt-6.2-sol",
    "qwen/qwen4-max",
    "anthropic/claude-haiku-5.5",
]

_LPT_TASK_WEIGHT = {
    "x25519": 100,
    "zstd_huffman_literals": 85,
    "chacha20_poly1305": 80,
    "zstd_compressed_block": 75,
    "aes128_gcm": 72,
    "poly1305_mac": 68,
    "zstd_frame_decode": 65,
    "aes128_ctr64": 64,
    "aes128_encrypt": 60,
    "verifier_x86_decode": 56,
    "aes_sbox16": 54,
    "verifier_arm64_decode": 52,
    "blake3_compress_4way": 48,
    "sha256_4way": 48,
    "ct_base32_decode": 44,
    "verifier_farkas_arena": 42,
    "chacha20_4way": 42,
    "blake3_compress1": 36,
    "ebpf": 36,
    "siphash24": 36,
    "ct_base64_decode": 32,
    "der_valid": 24,
    "dns_qname_valid": 22,
    "utf16_utf8_len": 16,
    "uleb128_valid": 15,
    "ipv4_valid": 14,
}
_LPT_MODEL_WEIGHT = {
    "qwen/qwen3.8-2.4t-a95b": 60,
    "anthropic/claude-fable-5.2": 50,
    "moonshotai/kimi-k3.1-pro": 42,
    "openai/gpt-6.2-astra-pro": 38,
    "z-ai/glm-5.3-prime": 32,
    "qwen/qwen4-max": 32,
    "anthropic/claude-haiku-5.5": 20,
    "meta/muse-wonder": 28,
    "amazon/ergo-1.0": 26,
    "meta/muse-spark-open": 26,
    "anthropic/claude-sonnet-5.5": 24,
    "x-ai/grok-4.7": 24,
    "google/gemini-4-hydrogen": 20,
    "openai/gpt-6.2-sol": 62,
    "openai/gpt-6.2-astra": 54,
}


def _resolve_workers_arg(cli_workers: int | None, preset: dict | None) -> int:
    """Resolve explicit CLI --workers > preset['workers'] > 0 (all-at-once)."""
    if cli_workers is not None:
        return int(cli_workers)
    if preset and preset.get("workers") is not None:
        return int(preset["workers"])
    return 0


def _resolve_workers(requested: int, total_jobs: int) -> int:
    """Resolve concurrent API worker count: 0 launches all jobs immediately (zero queueing)."""
    if total_jobs <= 0:
        return 1
    if requested <= 0:
        return total_jobs
    return min(requested, total_jobs)


def schedule_jobs_lpt(jobs: list[tuple]) -> list[tuple]:
    """Longest-Processing-Time-First scheduling so the slowest model/task cells start first."""
    return sorted(
        jobs,
        key=lambda item: (
            -(_LPT_TASK_WEIGHT.get(item[0]["id"], 25) + _LPT_MODEL_WEIGHT.get(item[1], 25)),
            item[2],
            item[0]["id"],
            item[1],
        ),
    )


def _ref_cache_key(task: dict, tgt: str) -> str:
    """BLAKE3 content key for one `(task, target)` reference check across inputs, compiler, and verifiers."""
    paths = [
        ROOT / task["spec_file"],
        ROOT / task["reference_solution"],
        ROOT / ("core/x86.tab" if tgt == "x86_64" else "arm64/arm64.tab"),
        VERIFY2_DIR / "Cargo.toml",
        VERIFY2_DIR / "Cargo.lock",
        ROOT / "proof-core/prove.py",
        ROOT / "lang/ode_hl.py",
        ROOT / "lang/ode_unified.py",
        ROOT / "lang/ode_audit.py",
    ]
    if (VERIFY2_DIR / "src").is_dir():
        paths.extend(sorted((VERIFY2_DIR / "src").glob("*.rs")))
    if VERIFY2.exists():
        paths.append(VERIFY2)
    for key in ('native_harness', 'native_header'):
        if task.get(key):
            paths.append(ROOT / task[key])
    for rel in task.get("extra_modules") or []:
        paths.append(ROOT / rel)
    std_dir = ROOT / "std"
    if std_dir.is_dir():
        paths.extend(sorted(std_dir.glob("*.ode")))
    if ODEVERIFY.exists():
        paths.append(ODEVERIFY)
    parts = [f"{task['id']}|{tgt}|{expected_contract_id_for(task, tgt)}"]
    for p in paths:
        parts.append(f"{p.name}:{blake3_hex(p) if p.exists() else 'missing'}")
    return "|".join(parts)


def check_references(tasks: list[dict], targets: list[str], x86_exec_script: str | None,
                     arm64_exec_script: str | None = None, use_cache: bool = True,
                     max_workers: int = 8) -> None:
    """Before any model is asked: every task with a reference solution must be solvable as posed.

    Runs uncached `(task, target)` reference checks in parallel and caches passing verdicts by full
    BLAKE3 hashes of the task, reference, compiler, and verifiers."""
    cache = {}
    if use_cache and REF_CACHE_PATH.exists():
        try:
            with REF_CACHE_PATH.open("r", encoding="utf-8") as cf:
                cache = json.load(cf)
        except Exception:
            cache = {}

    todo = []
    for task in tasks:
        ref = task.get("reference_solution")
        if not ref:
            print(f"[reference] {task['id']}: no reference solution named (solvability not shown beforehand)", flush=True)
            continue
        for tgt in targets:
            ckey = _ref_cache_key(task, tgt) if use_cache else None
            cached = cache.get(ckey) if use_cache else None
            if cached:
                print(f"[reference] {task['id']} {tgt}: CACHED ({cached})", flush=True)
            else:
                todo.append((task, tgt, ckey))

    if not todo:
        return

    def _run_one(item):
        task, tgt, ckey = item
        ref = task["reference_solution"]
        with tempfile.TemporaryDirectory(prefix="ode_ref_") as td:
            td_p = Path(td)
            shutil.copy2(ROOT / task["spec_file"], td_p / task["spec_basename"])
            for rel in task.get("extra_modules") or []:
                ep = ROOT / rel
                shutil.copy2(ep, td_p / ep.name)
            cand = td_p / f"{task['id']}.ode"
            shutil.copy2(ROOT / ref, cand)
            out_o = td_p / "out.o"
            rc_p, txt_p, _ = run_tool([
                ODE_PYTHON, str(ODE_TOOL), "pack", str(cand), "--c-abi", "--fn", task["entry_fn"],
                "--target", tgt, "--store", str(ROOT / "std"), "--out", str(out_o),
                "--verifier", "both"], td_p, extra_env={'ODE_PROOF_CACHE':'0'})
            if rc_p != 0 or not out_o.exists():
                raise SystemExit(f"reference of task `{task['id']}` fails `ode pack` ({tgt}): {txt_p[-800:]}")
            rc_a, txt_a, _ = run_tool([
                ODE_PYTHON, str(ACCORD_TOOL), "verify", str(out_o),
                "--contract", expected_contract_id_for(task, tgt)], td_p)
            if rc_a != 0 or "VERDICT:           shown" not in txt_a:
                raise SystemExit(f"reference of task `{task['id']}` fails `accord verify` ({tgt}): {txt_a[-800:]}")
            v2_ok, v2_msg, _ = run_verify2_on_bundle(out_o, tgt, expected_contract_id_for(task, tgt))
            if v2_ok is not True:
                raise SystemExit(f"reference of task `{task['id']}` fails `accord-verify-rust` ({tgt}): {v2_msg}")
            nat_st, nat_det = run_native_test(out_o, task, tgt, x86_exec_script, arm64_exec_script)
            if nat_st in ('fail', 'transport_error') or (task.get('native_harness') and nat_st != 'pass'):
                raise SystemExit(f"reference of task `{task['id']}` fails the native harness ({tgt}, {nat_st}): {nat_det}")
            summary = f"pack+audit shown; verify2: {v2_msg}; native: {nat_st} ({nat_det})"
            print(f"[reference] {task['id']} {tgt}: {summary}", flush=True)
            return ckey, summary, nat_st, bool(v2_ok)

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(len(todo), max(1, max_workers))) as ex:
        futs = [ex.submit(_run_one, it) for it in todo]
        for fut in concurrent.futures.as_completed(futs):
            ckey, summary, nat_st, v2_ok = fut.result()
            if use_cache and nat_st == "pass" and v2_ok:
                cache[ckey] = summary

    if use_cache:
        try:
            REF_CACHE_PATH.parent.mkdir(parents=True, exist_ok=True)
            tmp_c = REF_CACHE_PATH.with_suffix(".json.tmp")
            with tmp_c.open("w", encoding="utf-8") as cf:
                json.dump(cache, cf, indent=2, sort_keys=True)
            tmp_c.replace(REF_CACHE_PATH)
        except Exception:
            pass


def check_quickstart_leakage(tasks: list[dict]) -> None:
    """Refuse a task whose specification file or entry function appears verbatim in docs/QUICKSTART.md."""
    qs = QUICKSTART_PATH.read_text(encoding="utf-8")
    for task in tasks:
        if task.get("allow_quickstart_overlap"):
            continue
        hits = []
        if task["spec_basename"] in qs:
            hits.append(f"spec_basename `{task['spec_basename']}`")
        if re.search(rf"\bfn\s+{re.escape(task['entry_fn'])}\b", qs):
            hits.append(f"fn `{task['entry_fn']}`")
        if hits:
            raise SystemExit(
                f"Task `{task['id']}` overlaps docs/QUICKSTART.md ({', '.join(hits)}); "
                f"models receive the Quickstart verbatim, so this would test copying rather than coding. "
                f"Choose an unseen task (or set `allow_quickstart_overlap: true` in the task JSON to override)."
            )


def load_preset(name: str) -> tuple[Path, dict]:
    p = SUITES_DIR / f"{name}.json"
    if not p.exists():
        avail = sorted(x.stem for x in SUITES_DIR.glob("*.json")) if SUITES_DIR.exists() else []
        raise SystemExit(f"Unknown suite preset `{name}` (missing {p}; available: {', '.join(avail) or 'none'})")
    with p.open("r", encoding="utf-8") as f:
        return p, json.load(f)


def _resolve_effort(cli_effort: str | None, preset: dict) -> str:
    return cli_effort if cli_effort is not None else str(preset.get("effort", "medium"))


def _resolve_effort_for_model(model: str, default_effort: str, by_model: dict | None = None) -> str:
    if by_model and model in by_model:
        return str(by_model[model])
    return str(default_effort)


def _resolve_api_timeout(cli_timeout: int | None, preset: dict) -> int:
    return cli_timeout if cli_timeout is not None else int(preset.get("api_timeout", 360))


def _resolve_max_tokens(model: str, default_max_tokens: int, by_model: dict | None = None) -> int:
    if by_model and model in by_model:
        return int(by_model[model])
    return int(default_max_tokens)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Push-button pre-registered cold-room experiment runner for Ode.")
    ap.add_argument("--run-id", required=True, help="Short run identifier, e.g. ebpf-v2")
    ap.add_argument("--preset", default="", help="Named fixed suite JSON in paper/EXPERIMENTS/suites/ (e.g. regression-v1)")
    ap.add_argument('--repair-dir', type=Path, help='Directory with each frozen source and its factual report (both reports for old/new)')
    ap.add_argument("--tasks", default=None, help="Comma-separated task IDs from paper/EXPERIMENTS/tasks/")
    ap.add_argument("--models", default=None)
    ap.add_argument("--targets", default=None)
    ap.add_argument("--max-rounds", type=int, default=None)
    ap.add_argument("--perf-arms", default=None, help="Comma-separated optimization arms (e.g. blind,advised); empty = single-pass correctness suite")
    ap.add_argument("--opt-rounds", type=int, default=None, help="Extra optimization rounds after first verified pass when --perf-arms is active")
    ap.add_argument("--cell-timeout", type=int, default=None, help="Optional per-cell wall-clock cap in seconds (0 = off)")
    ap.add_argument("--max-truncations", type=int, default=None, help="Stop a cell after N consecutive output_token_limit replies (0 = off)")
    ap.add_argument("--prover-slots", type=int, default=None, help="Max simultaneous local ode pack/audit runs (default: 75%% of CPUs)")
    ap.add_argument("--api-timeout", type=int, default=None)
    ap.add_argument("--max-tokens", type=int, default=None)
    ap.add_argument("--temperature", type=float, default=0.2)
    ap.add_argument("--effort", default=None)
    ap.add_argument("--effort-by-model", dest="effort_by_model_cli", default="", help="Optional comma-separated model=effort overrides (e.g. anthropic/claude-haiku-5.5=low)")
    ap.add_argument("--provider-sort", default="throughput", help="OpenRouter provider.sort preference (throughput, latency, price, or empty)")
    ap.add_argument("--hedge-after", type=float, default=None, help="Seconds before firing a latency-only duplicate request (0 = off; default 60)")
    ap.add_argument("--no-stream", dest="stream", action="store_false", default=True, help="Disable OpenRouter SSE streaming (streaming is on by default)")
    ap.add_argument("--stall-timeout", type=float, default=None, help="Optional seconds of zero SSE token activity before aborting a stalled stream (0 = off, default)")
    ap.add_argument("--max-usd", type=float, default=None, help="Cumulative API spend circuit breaker")
    ap.add_argument("--workers", type=int, default=None, help="Concurrent generation workers (0 = all at once; omitted = preset or 0)")
    ap.add_argument("--history-mode", default=None, choices=["full", "latest"], help="Repair conversation history mode (full or compact latest)")
    ap.add_argument("--baseline", default="", help="Optional baseline results JSON for before/after diff")
    ap.add_argument("--experience-dir", default=None, help="Optional directory of per-model prior-task experience JSON packs (leakage-checked)")
    ap.add_argument("--experience-mode", default=None, choices=["prompt", "self-load", "both"], help="How to deliver experience packs: upfront prompt, on-demand self-load, or both arms paired")
    ap.add_argument("--out-dir", required=True, help="Private directory for full JSON transcripts and .o/.ode artifacts")
    ap.add_argument("--x86-exec-script", default="", help="Optional executable taking `<obj.o> <harness.c>` to run x86_64 native tests")
    ap.add_argument("--arm64-exec-script", default="", help="Optional executable taking `<obj.o> <harness.c> <contract_id>` to run arm64 native tests")
    ap.add_argument("--no-ref-cache", action="store_true", help="Disable BLAKE3 reference-check cache")
    ap.add_argument("--commit-prereg", action="store_true", help="Commit prereg-<run-id>.md before starting any task call")
    ap.add_argument("--allow-dirty", action="store_true", help="Allow running with uncommitted files (for dry-runs)")
    ap.add_argument("--dry-run", action="store_true", help="Run preflight & print plan without writing prereg or calling models")
    args = ap.parse_args(argv)

    preset_path: Path | None = None
    preset: dict = {}
    if args.preset:
        preset_path, preset = load_preset(args.preset)

    default_models = list(DEFAULT_FAST_MODELS)
    task_ids = [t.strip() for t in args.tasks.split(",") if t.strip()] if args.tasks is not None else list(preset.get("tasks", ["ebpf"]))
    models = [m.strip() for m in args.models.split(",") if m.strip()] if args.models is not None else list(preset.get("models", default_models))
    targets = [t.strip() for t in args.targets.split(",") if t.strip()] if args.targets is not None else list(preset.get("targets", ["x86_64", "arm64"]))
    raw_arms = args.perf_arms if args.perf_arms is not None else str(preset.get("perf_arms", ""))
    arms: list[str | None] = [a.strip() for a in raw_arms.split(",") if a.strip()] or [None]
    args.max_rounds = args.max_rounds if args.max_rounds is not None else int(preset.get("max_rounds", 5))
    args.cell_timeout = args.cell_timeout if args.cell_timeout is not None else int(preset.get("cell_timeout", 0))
    args.hedge_after = args.hedge_after if args.hedge_after is not None else float(preset.get("hedge_after", 60.0))
    args.stall_timeout = args.stall_timeout if args.stall_timeout is not None else float(preset.get("stall_timeout", 0.0))
    args.opt_rounds = args.opt_rounds if args.opt_rounds is not None else int(preset.get("opt_rounds", 3))
    args.max_truncations = args.max_truncations if args.max_truncations is not None else int(preset.get("max_truncations", 2))
    args.max_tokens = args.max_tokens if args.max_tokens is not None else int(preset.get("max_tokens", 32768))
    args.max_tokens_by_model = dict(preset.get("max_tokens_by_model") or {})
    args.effort_by_model = dict(preset.get("effort_by_model") or {})
    for part in str(getattr(args, "effort_by_model_cli", "") or "").split(","):
        part = part.strip()
        if not part:
            continue
        if "=" not in part:
            raise SystemExit(f"Invalid --effort-by-model entry {part!r} (expected model=effort)")
        mk, mv = part.split("=", 1)
        args.effort_by_model[mk.strip()] = mv.strip()
    args.effort = _resolve_effort(args.effort, preset)
    args.api_timeout = _resolve_api_timeout(args.api_timeout, preset)
    args.max_usd = args.max_usd if args.max_usd is not None else float(preset.get("max_usd", 60.0))
    args.workers = _resolve_workers_arg(args.workers, preset)
    args.history_mode = str((args.history_mode if args.history_mode is not None else preset.get("history_mode", "full")) or "full")
    exp_dir_val = args.experience_dir if args.experience_dir is not None else preset.get("experience_dir", "")
    args.experience_dir = str(exp_dir_val or "").strip()
    exp_mode_val = args.experience_mode if args.experience_mode is not None else preset.get("experience_mode", "prompt")
    args.experience_mode = str(exp_mode_val or "prompt").strip()
    if args.experience_dir and args.experience_mode == "both":
        if arms == [None]:
            arms = ["exp_prompt", "exp_selfload"]
        elif not set(arms).issubset({"exp_prompt", "exp_selfload"}):
            raise SystemExit(
                f"--experience-mode both cannot be combined with explicit arms {arms}; "
                "use `--experience-mode prompt` or `--experience-mode self-load`."
            )
    if args.prover_slots is None:
        args.prover_slots = preset.get('prover_slots', max(6, (os.cpu_count() or 8) * 3 // 4))

    tasks = []
    for tid in task_ids:
        tp = TASKS_DIR / f"{tid}.json"
        if not tp.exists():
            raise SystemExit(f"Unknown task `{tid}` (missing {tp})")
        with tp.open("r", encoding="utf-8") as f:
            tasks.append(json.load(f))

    if not args.allow_dirty and git_dirty():
        raise SystemExit("Refusing to run on dirty git tree (commit or pass --allow-dirty for dry-run).")

    hashes = {
        "docs/QUICKSTART.md": blake3_hex(QUICKSTART_PATH),
        "core/x86.tab": blake3_hex(ROOT / "core/x86.tab"),
        "arm64/arm64.tab": blake3_hex(ROOT / "arm64/arm64.tab"),
        "proof-core/verify2-rs/Cargo.lock": blake3_hex(VERIFY2_DIR / "Cargo.lock"),
        "paper/EXPERIMENTS/run_suite.py": blake3_hex(EXP_DIR / "run_suite.py"),
    }
    if VERIFY2.exists():
        hashes["proof-core/verify2-rs/target/release/accord-verify-rust"] = blake3_hex(VERIFY2)
    for rsp in sorted((VERIFY2_DIR / "src").glob("*.rs")):
        hashes[str(rsp.relative_to(ROOT))] = blake3_hex(rsp)
    if preset_path is not None:
        hashes[str(preset_path.relative_to(ROOT))] = blake3_hex(preset_path)
    if ODEVERIFY.exists():
        hashes["proof-core/.lake/build/bin/accord-verify-lean"] = blake3_hex(ODEVERIFY)
    std_dir = ROOT / "std"
    if std_dir.is_dir():
        for sp in sorted(std_dir.glob("*.ode")):
            hashes[str(sp.relative_to(ROOT))] = blake3_hex(sp)
    for t in tasks:
        hashes[t["spec_file"]] = blake3_hex(ROOT / t["spec_file"])
        for key in ('native_harness', 'native_header'):
            if t.get(key):
                hashes[t[key]] = blake3_hex(ROOT / t[key])

    check_quickstart_leakage(tasks)

    exp_packs: dict[str, dict] = {}
    if args.experience_dir:
        exp_p = Path(args.experience_dir)
        if not exp_p.is_absolute():
            exp_p = ROOT / exp_p
        exp_packs = load_experience_packs(exp_p, models, tasks, omit=preset.get('omit_warmups', ()))
        for m, info in sorted(exp_packs.items()):
            rel_p = str(info["path"].relative_to(ROOT)) if info["path"].is_relative_to(ROOT) else str(info["path"])
            hashes[rel_p] = info["blake3"]

    repair = 'repair_cases' in preset
    study = 'workshop' in preset
    repeated = study and 'waves' in preset['workshop']
    contrast = preset['workshop'].get('contrast') if study else None
    width = 3 if repeated and contrast not in workshop.PAIRS else 2 if study else 1
    if repair or study:
        if (args.run_id != preset['name'] or args.max_rounds != (1 if repair else 0) or args.opt_rounds or args.hedge_after
                or args.perf_arms or args.commit_prereg or not exp_packs or args.experience_mode != ('self-load' if repeated else 'both')
                or models != preset['models'] or task_ids != preset['tasks'] or targets != preset['targets']):
            raise SystemExit('matched studies require the registered matrix, note modes and rounds with no optimization or hedge')
        prereg = EXP_DIR / f'prereg-{args.run_id}.md'
        for path in (prereg, preset_path):
            blob = subprocess.run(['git', '-C', str(ROOT), 'show', 'HEAD:' + str(path.relative_to(ROOT))],
                                  capture_output=True)
            if blob.returncode or not blob.stdout.strip() or path.read_bytes() != blob.stdout:
                raise SystemExit(f'{path.name}: register these study inputs in git before running')
    if study:
        settings = ('max_rounds', 'max_tokens', 'max_truncations', 'max_usd', 'workers', 'effort',
                    'effort_by_model', 'history_mode', 'experience_dir', 'experience_mode', 'api_timeout')
        if repeated:
            settings += ('prover_slots',)
            if args.allow_dirty or args.workers < width or args.workers % width:
                raise SystemExit(f'require a clean checkout and complete groups of {width} seats')
        if (repair or args.repair_dir or args.cell_timeout or args.stall_timeout or args.temperature != 0.2
                or not args.stream or args.provider_sort != 'throughput'
                or any(getattr(args, k) != preset[k] for k in settings)):
            raise SystemExit('use the registered Workshop settings without overrides')
        if contrast == 'forecast':
            for path in forecast_inputs(tasks,targets):
                hashes[str(path.relative_to(ROOT))] = blake3_hex(path)
        jobs = workshop.jobs(tasks, models, targets, preset['workshop'])
        arms = sorted({job[3] for job in jobs})
        hashes['workshop_inputs'] = workshop_inputs(jobs, exp_packs)
        hashes['paper/EXPERIMENTS/workshop.py'] = blake3_hex(EXP_DIR / 'workshop.py')
        hashes['proof-core/.lake/build/bin/odeprove'] = blake3_hex(ODEVERIFY.with_name('odeprove'))
        for task in tasks:
            for rel in task.get('extra_modules') or ():
                hashes[rel] = blake3_hex(ROOT / rel)
        if contrast in workshop.PAIRS:
            for path in contract_first_inputs():
                hashes[str(path.relative_to(ROOT))] = blake3_hex(path)
        if repeated:
            for task in tasks:
                for path in (TASKS_DIR / (task['id'] + '.json'), ROOT / task['reference_solution']):
                    hashes[str(path.relative_to(ROOT))] = blake3_hex(path)
            for rel in ('proof-core/prove.py', 'proof-core/proof_cache.py'):
                hashes[rel] = blake3_hex(ROOT / rel)
        registered = prereg.read_text(encoding='utf-8').splitlines()
        required = hashes if repeated else ('workshop_inputs', 'paper/EXPERIMENTS/run_suite.py',
            'paper/EXPERIMENTS/workshop.py', str(preset_path.relative_to(ROOT)), 'proof-core/.lake/build/bin/odeprove',
            str(ODEVERIFY.relative_to(ROOT)), str(VERIFY2.relative_to(ROOT)))
        for key in required:
            if f'- `{key}`: `{hashes[key]}`' not in registered:
                raise SystemExit(f'Workshop digest differs from registration: {key}')
    elif repair:
        arms = preset.get('repair_arms', ['old', 'new'])
        jobs = repair_jobs(preset['repair_cases'], args.repair_dir, tasks, models, targets, arms)
    else:
        if args.repair_dir:
            raise SystemExit('--repair-dir requires a preset with repair_cases')
        jobs = schedule_jobs_lpt([(t, m, tgt, arm) for t in tasks for m in models for tgt in targets for arm in arms])

    if args.dry_run:
        self_test_cli(targets)
        check_references(
            tasks, targets, args.x86_exec_script or None, args.arm64_exec_script or None,
            use_cache=not args.no_ref_cache, max_workers=args.prover_slots,
        )
        print(f"DRY-RUN OK (CLI self-test passed on {targets}): run_id={args.run_id} tasks={task_ids} models={len(models)} targets={targets} arms={arms} cells={len(jobs)}")
        for k, v in sorted(hashes.items()):
            print(f"  {v[:16]}...  {k}")
        return 0

    api_key = load_openrouter_key()
    print(f"[preflight] starting CLI self-test + parallel reference checks + {len(models)}-model ping concurrently...", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as st_ex:
        f_cli = st_ex.submit(self_test_cli, targets)
        f_ref = st_ex.submit(
            check_references, tasks, targets, args.x86_exec_script or None, args.arm64_exec_script or None,
            not args.no_ref_cache, args.prover_slots,
        )
        f_ping = st_ex.submit(preflight_ping, models, api_key, args.effort, args.provider_sort)
        f_cli.result()
        f_ref.result()
        pings = f_ping.result()
    for m, info in pings.items():
        print(f"[preflight] {m}: OK ({info['s']}s, ${info['cost_usd']:.4f}, reply={info['reply']!r})", flush=True)

    started_utc = utc_now()
    base_sha = git_head()
    if not repair and not study:
        prereg_path = write_prereg(args.run_id, tasks, models, targets, args, hashes, base_sha, started_utc, arms=arms)
        print(f"[prereg] wrote {prereg_path.relative_to(ROOT)}", flush=True)

    prereg_sha = base_sha
    if args.commit_prereg:
        subprocess.run(["git", "-C", str(ROOT), "add", str(prereg_path.relative_to(ROOT))], check=True)
        env = dict(os.environ, TZ="UTC")
        subprocess.run(
            ["git", "-C", str(ROOT), "commit", "-m", f"Pre-register cold-room experiment suite {args.run_id}"],
            check=True, env=env,
        )
        prereg_sha = git_head()
        print(f"[prereg] committed {prereg_sha}", flush=True)

    out_dir = Path(args.out_dir).expanduser().resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    budget = BudgetGuard(args.max_usd)
    prover_sem = threading.BoundedSemaphore(max(1, args.prover_slots))

    baseline_p = Path(args.baseline) if args.baseline else None
    if baseline_p and not baseline_p.is_absolute():
        baseline_p = ROOT / baseline_p

    if repair:
        # Results group by the individual starting program, not the parent task.
        tasks = [{'id': case['case']} for case in preset['repair_cases']]
    cells = []
    t_run_start = time.monotonic()
    n_workers = _resolve_workers(args.workers, len(jobs))
    # Decouple generation concurrency (`gen_sem`) from remote native relay waits so a slow native run
    # never starves queued LLM generation cells.
    gen_sem = threading.BoundedSemaphore(n_workers) if n_workers < len(jobs) else None
    def _exp_for_cell(m: str, arm: str | None, tgt: str) -> tuple[str | None, dict[str, str] | None, str]:
        if m not in exp_packs:
            return None, None, "none"
        prompt_sec, self_sec, tgt_files = build_target_experience_views(exp_packs[m], tgt)
        if arm == "exp_selfload":
            mode = "self-load"
        elif arm == "exp_prompt":
            mode = "prompt"
        else:
            mode = "self-load" if args.experience_mode == "self-load" else "prompt"
        if mode == "self-load":
            return self_sec, tgt_files, "self-load"
        return prompt_sec, None, "prompt"

    # Group members get their clocks after admission. Drain a whole wave
    # (including late calls) before any repetition can start.
    pool_cap = n_workers if study else min(max(len(jobs), 1), max(n_workers * 2, 1))
    if n_workers < width or n_workers % width:
        raise ValueError(f'timed studies need groups of {width} workers')

    def start_session(barrier, *params):
        if barrier:
            barrier.wait()
        return run_cell(*params)

    with concurrent.futures.ThreadPoolExecutor(max_workers=pool_cap) as ex:
        for _, wave in itertools.groupby(jobs, key=lambda j: j[0].get('trial', {}).get('wave')):
            futs = []
            for index, (t, m, tgt, arm) in enumerate(wave):
                if index % width == 0:
                    barrier = threading.Barrier(width) if study else None
                mode = t['trial']['experience'] if study else t['repair']['experience'] if repair else arm
                exp_txt, exp_files, exp_m = _exp_for_cell(m, mode, tgt)
                futs.append(
                    ex.submit(
                        start_session, barrier, t, m, tgt, args, api_key, budget, out_dir, prover_sem, arm,
                        exp_txt, exp_files, exp_m, 3, None if study else gen_sem, utc_now(), time.monotonic(),
                    )
                )
            for fut in concurrent.futures.as_completed(futs):
                cells.append(fut.result())
                # Progressive atomic summary update so finished cells are readable immediately without waiting for stragglers.
                write_results(args.run_id, prereg_sha, tasks, models, targets, cells, baseline_p,
                              expected_total=len(jobs), wall_s=time.monotonic() - t_run_start)
                if len(cells) % 10 == 0 or len(cells) == len(jobs):
                    n_ok = sum(1 for c in cells if c.get("strict_pass"))
                    el_m = (time.monotonic() - t_run_start) / 60.0
                    _log(f"[progress] {len(cells)}/{len(jobs)} done in {el_m:.1f}m | {n_ok} pass | ${budget.spent:.2f}")

    j_path, m_path = write_results(args.run_id, prereg_sha, tasks, models, targets, cells, baseline_p,
                                   expected_total=len(jobs), wall_s=time.monotonic() - t_run_start)
    print(f"[done] wrote {j_path.relative_to(ROOT)} and {m_path.relative_to(ROOT)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
