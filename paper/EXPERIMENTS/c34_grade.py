#!/usr/bin/env python3
"""Strict 5-stage grader for Crucible 34 (Ode Syntax Contrast).

Stages:
  1. Strict arm-specific syntax parse (`syntax_variants.parse_variant`)
  2. Ode 2.0 typing, lowering, x86-64 compilation, proof discovery, and
     cold dual-verification (`ODE_PROOF_CACHE=0`, `verifier="both"`:
     Lean 4 `odeverify` + independent Rust `ode-verify2`)
  3. Exact pinned 52-char BLAKE3-256 Accord contract ID match
  4. Native Linux x86-64 `ctypes` execution against independent Python oracles
  5. Diagnostic neutralization into the active syntax arm + error classification
"""
from __future__ import annotations

import ctypes
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TASKS_DIR = HERE / "c34_tasks"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import ode2_parse
import ode_audit
import syntax_variants as sv

TASK_META = {
    "arena_hist": {
        "entry": "arena_hist",
        "spec_file": "arena_hist_spec.ode",
        "expected_cid": "qzv3kxucfjxyzbhv5iygfdtha75fpiqbtcvqm3pg7xmbwhmaxheq",
        "signature_current": (
            'extern "C" fn arena_hist(dst: &out [trace u8; 16], src: &[trace u8]) -> trace u64<0..257>\n'
            '  requires src.len <= 256\n'
            '  ensures result == src.len, dst == s.hist_out(src, src.len)\n'
            '  stack(1024)'
        ),
        "description": (
            "Compute a 16-bucket byte histogram modulo 16 (`src[i] & 15`) of `src` using a "
            "256-byte local stack mutable byte arena (`align(16)`), initialized by a write-only "
            "helper and updated by a read-write helper matching `s.hist_step` / `s.hist_n`, then "
            "write the first 16 bucket counts to `dst` and return `src.len`."
        ),
    },
    "tag_codec": {
        "entry": "tag_codec",
        "spec_file": "tag_codec_spec.ode",
        "expected_cid": "gdvfzaqvahr3ua6j7nolew67yosfzzx7o3wgb4travdznfudmbsq",
        "signature_current": (
            'extern "C" fn tag_codec(dst: &out [trace u8; 8], src: &[trace u8]) -> trace u64<0..5>\n'
            '  requires src.len <= 64\n'
            '  ensures result == s.tag_status(src, src.len), dst == s.tag_bytes(src, src.len)\n'
            '  stack(256)'
        ),
        "description": (
            "Decode a tagged command packet `src` into 8 output bytes `dst` and return a status "
            "code in `0..5` matching `s.tag_status` and `s.tag_bytes`. Dispatch on the first byte "
            "(`0`, `1`/`2`, `7`, fallback) using flat constant dispatch."
        ),
    },
    "ct_limbs": {
        "entry": "ct_limbs",
        "spec_file": "ct_limbs_spec.ode",
        "expected_cid": "ctuud3omxyzowsltq5jrtjjeik7wfr7lgesm37qe5damwfrde6jq",
        "signature_current": (
            'extern "C" fn ct_limbs(dst: &out [u64; 4], src: &[u64; 4]) -> u64\n'
            '  ensures dst == s.norm_out(src[0], src[1], src[2], src[3]),\n'
            '          result == s.norm_top(src[0], src[1], src[2], src[3])\n'
            '  stack(128)'
        ),
        "description": (
            "Constant-time (zero data-dependent branches — inputs and outputs are oblivious, not "
            "`trace`) 4-limb radix-2^32 carry normalization matching `s.norm_out` and `s.norm_top`. "
            "You may structure intermediate limbs in a local record/struct with `frame(x86_64)`."
        ),
    },
    "ring_vm": {
        "entry": "ring_vm",
        "spec_file": "ring_vm_spec.ode",
        "expected_cid": "r6wxvmrsm2allhsfes4cg7o45xtqaqx6fja3wkm2i6qm5dj6guqa",
        "signature_current": (
            'extern "C" fn ring_vm(arena: &mut [trace u8; 4096], ops: &[trace u8]) -> trace u64<0..33>\n'
            '  requires ops.len <= 64\n'
            '  ensures result == s.vm_valid(ops, ops.len / 2),\n'
            '          arena == s.vm_run(old(arena), ops, ops.len / 2)\n'
            '  stack(512)'
        ),
        "description": (
            "Interpret `ops.len / 2` two-byte `(op, arg)` instructions in place on a 4096-byte "
            "mutable byte arena `arena` matching `s.vm_run` and `s.vm_valid`: opcode 0 zeroes "
            "`arena[arg & 255]`, 1 increments it mod 256, 2 XORs it with 90, 3 copies it to "
            "`(arg + 1) & 255`, and any other opcode leaves `arena` unchanged."
        ),
    },
}


def render_task_signature(task_id: str, arm: str) -> str:
    """Render the task's required entry header in `arm` syntax (no body)."""
    sig_cur = TASK_META[task_id]["signature_current"]
    dummy = f'use s = "{TASK_META[task_id]["spec_file"]}"\n\n{sig_cur}\n{{\n  return 0\n}}\n'
    ast = sv.parse_variant(dummy, "current")
    rendered = sv.render_ast(ast, arm)
    # Strip the `use`/`import` line and the dummy body `{ return 0 }` / `do return 0 end`
    lines = rendered.splitlines()
    # Skip import line + blank line
    i = 0
    while i < len(lines) and (lines[i].startswith(("use ", "import ")) or not lines[i].strip()):
        i += 1
    out = []
    for ln in lines[i:]:
        if ln.strip() in ("{", "do"):
            break
        out.append(ln)
    return "\n".join(out)


def classify_error(stage: str, raw_src: str, err_msg: str, arm: str) -> str:
    """Classify a failed turn to track false-familiarity vs syntax vs proof defects."""
    if stage == "cid_mismatch":
        return "cid_mismatch"
    if stage == "native":
        return "native_error"
    low = err_msg.lower()
    if stage == "parse":
        # Detect Rust false-familiarity patterns
        rust_pats = (
            r"\blet\s+mut\b",
            r"\bas\s+u(?:8|16|32|64|size)\b",
            r"\busize\b|\bi(?:8|16|32|64)\b",
            r"\.len\(\)",
            r"'[a-z]+\b",
            r"->\s*\(\s*\)",
        )
        if any(re.search(pat, raw_src) for pat in rust_pats):
            return "false_familiarity_rust"
        if "use `:=` (not `=`)" in err_msg or "use `=` (not `:=`)" in err_msg:
            return "false_familiarity_assign"
        if arm != "current" and (
            "&" in err_msg
            or "`struct`" in err_msg
            or "`match`" in err_msg
            or "<lo..hi>" in err_msg
            or "[T; N]" in err_msg
            or "`_ =>" in err_msg
        ):
            return "false_familiarity_rust"
        if arm == "wirth" and ("`{ ... }`" in err_msg or "`fn`" in err_msg or "`use`" in err_msg or "`->`" in err_msg):
            return "arm_syntax_slip"
        return "parse_other"
    if "proved" in low or "refused" in low or "no proof" in low or "need " in low:
        return "proof_error"
    if "cannot silently narrow" in low or "trace" in low or "oblivious" in low or "capability" in low or "alias" in low or "write-only" in low or "read-only" in low:
        return "type_or_cap_error"
    if "local buffer/struct" in low or "output range" in low or "requires" in low or "stack" in low or "register" in low or "old(" in low:
        return "lower_or_ir_error"
    return "compile_other"


def _run_native_oracle(task_id: str, obj_path: pathlib.Path) -> tuple[bool, str]:
    """Link `.o` into a shared library and test against Python reference oracle via ctypes."""
    if sys.platform != "linux":
        return False, f"native ctypes check requires Linux x86-64 (got {sys.platform})"
    so_path = obj_path.with_suffix(".so")
    link = subprocess.run(
        ["gcc", "-shared", "-Wl,-z,noexecstack", str(obj_path), "-o", str(so_path)],
        capture_output=True,
        text=True,
    )
    if link.returncode != 0:
        return False, f"gcc link failed: {link.stderr[:400]}"
    lib = ctypes.CDLL(str(so_path))
    sym_name = f"accord_{TASK_META[task_id]['expected_cid']}"
    rng = random.Random(34001)

    if task_id == "arena_hist":
        fn = getattr(lib, sym_name)
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
        fn.restype = ctypes.c_uint64
        cases = [b"", b"\x00", b"\xff" * 256, bytes(range(256))]
        for _ in range(30):
            n = rng.randint(0, 256)
            cases.append(bytes(rng.randint(0, 255) for _ in range(n)))
        for idx, data in enumerate(cases):
            dst = (ctypes.c_uint8 * 16)(*([0xAA] * 16))
            src_arr = (ctypes.c_uint8 * max(1, len(data)))(*data)
            got_ret = fn(ctypes.byref(dst), ctypes.byref(src_arr), len(data))
            want = [0] * 16
            for b in data:
                want[b & 15] = (want[b & 15] + 1) & 255
            if got_ret != len(data) or list(dst) != want:
                return False, f"arena_hist case {idx} (len={len(data)}): ret={got_ret} dst={list(dst)} want={want}"
        return True, f"{len(cases)} cases ok"

    if task_id == "tag_codec":
        fn = getattr(lib, sym_name)
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
        fn.restype = ctypes.c_uint64
        cases = [
            b"",
            b"\x00",
            b"\x00" + bytes(range(1, 20)),
            b"\x01short",
            b"\x01" + bytes(range(10, 18)),
            b"\x02" + bytes(range(20, 35)),
            b"\x07short",
            b"\x07" + bytes(range(1, 10)),
            b"\x09" + bytes(range(15)),
        ]
        for _ in range(30):
            n = rng.randint(0, 64)
            if n == 0:
                cases.append(b"")
            else:
                tag = rng.choice([0, 1, 2, 3, 7, 8, 255])
                cases.append(bytes([tag] + [rng.randint(0, 255) for _ in range(n - 1)]))
        for idx, data in enumerate(cases):
            dst = (ctypes.c_uint8 * 8)(*([0xCC] * 8))
            src_arr = (ctypes.c_uint8 * max(1, len(data)))(*data)
            got_ret = fn(ctypes.byref(dst), ctypes.byref(src_arr), len(data))
            if not data:
                w_ret, w_dst = 2, [0] * 8
            elif data[0] == 0:
                w_ret, w_dst = 0, [0] * 8
            elif data[0] in (1, 2):
                if len(data) >= 9:
                    w_ret, w_dst = 0, [data[i + 1] ^ data[0] for i in range(8)]
                else:
                    w_ret, w_dst = 3, [0] * 8
            elif data[0] == 7:
                if len(data) >= 9:
                    w_ret, w_dst = 0, [data[8 - i] for i in range(8)]
                else:
                    w_ret, w_dst = 3, [0] * 8
            else:
                w_ret, w_dst = 4, [0] * 8
            if got_ret != w_ret or list(dst) != w_dst:
                return False, f"tag_codec case {idx}: ret={got_ret}/{w_ret} dst={list(dst)}/{w_dst}"
        return True, f"{len(cases)} cases ok"

    if task_id == "ct_limbs":
        fn = getattr(lib, sym_name)
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        fn.restype = ctypes.c_uint64
        M = (1 << 32) - 1
        U64 = (1 << 64) - 1
        cases = [
            (0, 0, 0, 0),
            (M, M, M, M),
            ((1 << 40) - 1, (1 << 40) - 1, (1 << 40) - 1, (1 << 40) - 1),
            (U64, U64, U64, U64),
        ]
        for _ in range(30):
            cases.append(tuple(rng.getrandbits(64) for _ in range(4)))
        for idx, (a0, a1, a2, a3) in enumerate(cases):
            dst = (ctypes.c_uint64 * 4)(1, 2, 3, 4)
            src = (ctypes.c_uint64 * 4)(a0, a1, a2, a3)
            got_top = fn(ctypes.byref(dst), ctypes.byref(src))
            r0, c0 = a0 & M, a0 >> 32
            t1 = (a1 + c0) & U64
            r1, c1 = t1 & M, t1 >> 32
            t2 = (a2 + c1) & U64
            r2, c2 = t2 & M, t2 >> 32
            t3 = (a3 + c2) & U64
            r3, w_top = t3 & M, t3 >> 32
            if got_top != w_top or list(dst) != [r0, r1, r2, r3]:
                return False, f"ct_limbs case {idx}: top={got_top}/{w_top} dst={list(dst)}"
        return True, f"{len(cases)} cases ok"

    if task_id == "ring_vm":
        fn = getattr(lib, sym_name)
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint64]
        fn.restype = ctypes.c_uint64
        cases = [
            b"",
            b"\x01\x00\x01\x00\x02\x00\x03\x00\x00\x00",
            b"\x01\xff\x03\xff\x09\x05\x02\x00",
            b"\x01\x05\x02",  # odd length -> 1 pair
        ]
        for _ in range(30):
            n = rng.randint(0, 64)
            cases.append(bytes(rng.choice([0, 1, 2, 3, 4, 7, 255]) if k % 2 == 0 else rng.randint(0, 255) for k in range(n)))
        for idx, ops in enumerate(cases):
            init = [rng.randint(0, 255) for _ in range(4096)]
            arena = (ctypes.c_uint8 * 4096)(*init)
            ops_arr = (ctypes.c_uint8 * max(1, len(ops)))(*ops)
            got_valid = fn(ctypes.byref(arena), ctypes.byref(ops_arr), len(ops))
            want = list(init)
            w_valid = 0
            for k in range(len(ops) // 2):
                op, arg = ops[2 * k], ops[2 * k + 1]
                i = arg & 255
                if op == 0:
                    want[i] = 0; w_valid += 1
                elif op == 1:
                    want[i] = (want[i] + 1) & 255; w_valid += 1
                elif op == 2:
                    want[i] = want[i] ^ 90; w_valid += 1
                elif op == 3:
                    want[(i + 1) & 255] = want[i]; w_valid += 1
            if got_valid != w_valid or list(arena) != want:
                return False, f"ring_vm case {idx}: valid={got_valid}/{w_valid}"
        return True, f"{len(cases)} cases ok"

    return False, f"unknown task_id {task_id}"


def grade_candidate(task_id: str, arm: str, source: str, *, run_native: bool = True) -> dict:
    """Grade one candidate source string in `arm` for `task_id`."""
    t0 = time.monotonic()
    meta = TASK_META[task_id]
    entry = meta["entry"]
    expected_cid = meta["expected_cid"]
    os.environ["ODE_PROOF_CACHE"] = "0"

    # Stage 1: strict arm-specific parse
    try:
        cur_src = sv.to_ode2_source(source, arm, src=f"{task_id}.ode")
    except ode2_parse.Ode2ParseErr as e:
        raw_err = str(e)
        return {
            "strict_pass": False,
            "stage": "parse",
            "error_class": classify_error("parse", source, raw_err, arm),
            "error_msg": sv.neutralize_diag(raw_err, arm),
            "contract_b32": None,
            "expected_cid": expected_cid,
            "native_ok": False,
            "verify_s": round(time.monotonic() - t0, 3),
        }

    # Stage 2: cold compile + prove + dual-verify (Lean odeverify + Rust ode-verify2)
    with tempfile.TemporaryDirectory() as td:
        tdp = pathlib.Path(td)
        sp = TASKS_DIR / meta["spec_file"]
        (tdp / sp.name).write_text(sp.read_text(encoding="utf-8"), encoding="utf-8")
        src_f = tdp / f"{task_id}.ode"
        src_f.write_text(cur_src, encoding="utf-8")
        obj_f = tdp / f"{task_id}.o"
        try:
            res = ode_audit.pack_verified(
                str(src_f), str(obj_f), fn_name=entry, target="x86_64", verifier="both",
            )
        except BaseException as e:
            if isinstance(e, KeyboardInterrupt):
                raise
            raw_err = str(e)
            # Clean temp directory paths from diagnostic
            raw_err = raw_err.replace(str(tdp) + "/", "")
            return {
                "strict_pass": False,
                "stage": "verify",
                "error_class": classify_error("verify", source, raw_err, arm),
                "error_msg": sv.neutralize_diag(raw_err, arm)[:3500],
                "contract_b32": None,
                "expected_cid": expected_cid,
                "native_ok": False,
                "verify_s": round(time.monotonic() - t0, 3),
            }

        got_cid = res.get("contract_b32")
        # Stage 3: exact Accord contract ID match
        if got_cid != expected_cid:
            err = (
                f"Contract mismatch: your `{entry}` proved `shown` against contract "
                f"`{got_cid}`, but the order requires exact contract `{expected_cid}`. "
                f"Check that your entry signature, `requires`, `ensures`, `stack(...)`, "
                f"and `extern \"C\"` match the required signature verbatim."
            )
            return {
                "strict_pass": False,
                "stage": "cid_mismatch",
                "error_class": "cid_mismatch",
                "error_msg": err,
                "contract_b32": got_cid,
                "expected_cid": expected_cid,
                "native_ok": False,
                "verify_s": round(time.monotonic() - t0, 3),
            }

        # Stage 4: native Linux x86-64 ctypes oracle check
        if run_native:
            nat_ok, nat_msg = _run_native_oracle(task_id, obj_f)
            if not nat_ok:
                return {
                    "strict_pass": False,
                    "stage": "native",
                    "error_class": "native_error",
                    "error_msg": nat_msg,
                    "contract_b32": got_cid,
                    "expected_cid": expected_cid,
                    "native_ok": False,
                    "verify_s": round(time.monotonic() - t0, 3),
                }

        return {
            "strict_pass": True,
            "stage": "passed",
            "error_class": None,
            "error_msg": "",
            "contract_b32": got_cid,
            "expected_cid": expected_cid,
            "native_ok": True,
            "verify_s": round(time.monotonic() - t0, 3),
        }


def main() -> int:
    req = json.loads(sys.stdin.read())
    out = grade_candidate(req["task_id"], req["arm"], req["source"], run_native=req.get("run_native", True))
    sys.stdout.write(json.dumps(out) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
