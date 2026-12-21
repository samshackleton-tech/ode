#!/usr/bin/env python3
"""Strict grader for Crucible 35 (Post-Fix Hard + Stage 9B Syntax Contrast).

Arms: `current` vs `mode` (Round 2: implicit `in`, `vartime` / `vartime fn`,
directional `vartime`, `record`, braced `case` / `else { ... }`, `~>`).
Tasks (6 total, LPT order):
  zstd_huffman_literals, x25519, zstd_frame_decode,
  sym_join, sval_intern, ustar_file

Wires in all four C34B bottleneck fixes:
  #1 PackProofError.format_diagnostic() (demangled fn names + exact obligation/pc)
  #2 Multi-error collection across reachable functions
  #3 Round 2 `mode` (`vartime` + `vartime fn` + implicit `in`)
  #4 Disjunctive invariants (`||`, `!=`, `if/else`) & scalar `postfact`s
"""
from __future__ import annotations

import ctypes
import json
import os
import pathlib
import random
import re
import struct
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TASKS_B = HERE / "c34b_tasks"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import ode2_parse
import ode_audit
import syntax_variants as sv

EXISTING_TASKS = ("ustar_file", "zstd_frame_decode", "x25519", "zstd_huffman_literals")
NEW_TASKS = {
    "sym_join": {
        "entry": "sym_join",
        "spec_basename": "sym_join_spec.ode",
        "spec_file": "paper/EXPERIMENTS/c34b_tasks/sym_join_spec.ode",
        "expected_contract_id": "2s5d663nrglkwbgodikc2demizadfyerbxatthzl2zgxlrs5spva",
        "contract_header": (
            'use s = "sym_join_spec.ode"\n\n'
            'extern "C" fn sym_join(st: &mut [trace u8; 4096]) -> trace u64<0..4294967296>\n'
            '  ensures st == s.join_n(old(st), 16), result == s.join_mask(old(st))\n'
            '  stack(512)'
        ),
        "task_summary": (
            "Implement Stage 9B `ode-verify-ode` M4's 16-register symbolic-execution `join` "
            "inside a 4 KiB mutable byte arena `st` (State A at `64..256`, State B at `256..448`, "
            "12 bytes per slot `(tag: u32, val_id: u32, clean: u32)` little-endian; `next_id` at "
            "`0..4`, `changed_mask` at `4..8`). On each register `r` in `0..16`: intersect "
            "`clean := ca & cb`; if `ta == tb && va == vb` keep `(tag, val_id)`, else write "
            "`tag := 1`, `val_id := next_id`, increment `next_id` mod 2^32, and OR `s.reg_bit(r)` "
            "into `changed_mask`. Return `changed_mask`."
        ),
    },
    "sval_intern": {
        "entry": "sval_intern",
        "spec_basename": "sval_intern_spec.ode",
        "spec_file": "paper/EXPERIMENTS/c34b_tasks/sval_intern_spec.ode",
        "expected_contract_id": "dxgztpz4cdgxwklruqbtembfq5mjd4smhlzj6zms56okmksds4iq",
        "contract_header": (
            'use s = "sval_intern_spec.ode"\n\n'
            'extern "C" fn sval_intern(\n'
            '  st: &mut [trace u8; 4096],\n'
            '  tag: trace u64,\n'
            '  a: trace u64,\n'
            '  b: trace u64,\n'
            '  c: trace u64\n'
            ') -> trace u64<0..129>\n'
            '  ensures result == s.intern_id(old(st), tag, a, b, c),\n'
            '          st == s.intern_arena(old(st), tag, a, b, c)\n'
            '  stack(512)'
        ),
        "task_summary": (
            "Implement Stage 9B `ode-verify-ode` M3's 128-slot `SVal`/`SExpr` DAG node interning "
            "table inside a 4 KiB mutable byte arena `st` (`n_nodes: u32` at `0..4`, 128 slots of "
            "16 bytes `(tag, a, b, c)` little-endian `u32` at `64..2112`). If `n > 128`, return "
            "128 without modifying `st`. Scan `0..n` for the first matching 4-word slot (remember: "
            "a read-only loop over a mutable buffer needs `invariant st == old(st)`); if found return "
            "its index. Else if `n >= 128`, return 128; otherwise append `(tag, a, b, c)` at slot "
            "`n`, write `n + 1` to `0..4`, and return `n`."
        ),
    },
}


def load_task_info(task_id: str) -> dict:
    if task_id in NEW_TASKS:
        return dict(NEW_TASKS[task_id], id=task_id, is_existing=False, extra_modules=[], prompt_extra_specs=[])
    j = json.loads((ROOT / f"paper/EXPERIMENTS/tasks/{task_id}.json").read_text(encoding="utf-8"))
    return {
        "id": task_id,
        "is_existing": True,
        "entry": j["entry_fn"],
        "spec_basename": j["spec_basename"],
        "spec_file": j["spec_file"],
        "expected_contract_id": j["expected_contract_id"],
        "contract_header": j["contract_header"],
        "task_summary": j["task_summary"],
        "native_harness": j["native_harness"],
        "native_header": j.get("native_header"),
        "extra_modules": list(j.get("extra_modules") or []),
        "prompt_extra_specs": list(j.get("prompt_extra_specs") or []),
    }


def classify_error(stage: str, raw_src: str, err_msg: str, arm: str) -> str:
    if stage == "cid_mismatch":
        return "cid_mismatch"
    if stage == "native":
        return "native_error"
    low = err_msg.lower()
    if stage == "parse":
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
        if arm != "current" and any(
            k in err_msg
            for k in (
                "`&`", "`struct`", "`match`", "<lo..hi>", "[T; N]", "`_ =>",
                "do not use `&`", "not `trace`", "not `in x:", "not `f(in x)`", "no `=>` on `else`",
            )
        ):
            return "false_familiarity_rust"
        if "vartime" in low or "aliasing conflict" in low or "kept out of the trace" in low:
            return "type_or_cap_error"
        return "parse_other"
    if "no proof" in low or "refused" in low or "need " in low or "verification failed" in low:
        return "proof_error"
    if "no free register" in low or "call-live" in low:
        return "reg_pressure"
    if "exceeding declared `stack(" in low:
        return "stack_budget"
    if any(
        k in low
        for k in (
            "cannot silently narrow", "trace", "vartime", "oblivious",
            "capability", "alias", "write-only", "read-only",
        )
    ):
        return "type_or_cap_error"
    if any(
        k in low
        for k in (
            "local buffer/struct", "output range", "requires", "old(", "nested function call",
        )
    ):
        return "lower_or_ir_error"
    return "compile_other"


def _run_new_native(task_id: str, obj_path: pathlib.Path, expected_cid: str) -> tuple[bool, str]:
    if sys.platform != "linux":
        return False, f"native ctypes check requires Linux x86-64 (got {sys.platform})"
    so_path = obj_path.with_suffix(".so")
    lk = subprocess.run(["gcc", "-shared", "-Wl,-z,noexecstack", str(obj_path), "-o", str(so_path)], capture_output=True, text=True)
    if lk.returncode != 0:
        return False, f"gcc link failed: {lk.stderr[:400]}"
    lib = ctypes.CDLL(str(so_path))
    fn = getattr(lib, f"accord_{expected_cid}")
    rng = random.Random(35201)

    if task_id == "sym_join":
        fn.argtypes = [ctypes.c_void_p]
        fn.restype = ctypes.c_uint64
        for idx in range(40):
            buf = bytearray(rng.getrandbits(8) for _ in range(4096))
            nid = rng.randint(10, 500000)
            struct.pack_into("<II", buf, 0, nid, 0xDEAD)
            for r in range(16):
                ta = rng.randint(0, 5)
                va = rng.randint(0, 100)
                ca = rng.randint(0, 1)
                if rng.random() < 0.5:
                    tb, vb = ta, va
                else:
                    tb, vb = rng.randint(0, 5), rng.randint(0, 100)
                cb = rng.randint(0, 1)
                struct.pack_into("<III", buf, 64 + r * 12, ta, va, ca)
                struct.pack_into("<III", buf, 256 + r * 12, tb, vb, cb)
            want = bytearray(buf)
            struct.pack_into("<I", want, 4, 0)
            for r in range(16):
                oa, ob = 64 + r * 12, 256 + r * 12
                ta, va, ca = struct.unpack_from("<III", want, oa)
                tb, vb, cb = struct.unpack_from("<III", want, ob)
                struct.pack_into("<I", want, oa + 8, ca & cb)
                if not (ta == tb and va == vb):
                    cur_nid, cur_msk = struct.unpack_from("<II", want, 0)
                    struct.pack_into("<II", want, oa, 1, cur_nid)
                    struct.pack_into("<II", want, 0, (cur_nid + 1) & 0xFFFFFFFF, cur_msk | (1 << r))
            w_mask = struct.unpack_from("<I", want, 4)[0]
            arr = (ctypes.c_uint8 * 4096)(*buf)
            got_mask = fn(ctypes.byref(arr))
            if got_mask != w_mask or bytes(arr) != bytes(want):
                return False, f"sym_join trial {idx}: mask={got_mask}/{w_mask}"
        return True, "40 trials ok"

    if task_id == "sval_intern":
        fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
        fn.restype = ctypes.c_uint64
        buf = bytearray(4096)
        seq = [(k % 7, k * 3, k ^ 5, k) for k in range(128)]
        seq.extend([(0, 0, 0, 0), (5, 15, 0, 5), (9, 9, 9, 9), (1, 3, 4, 1)])
        for idx, (tag, a, b, c) in enumerate(seq):
            n = struct.unpack_from("<I", buf, 0)[0]
            want = bytearray(buf)
            found = 128
            for i in range(n):
                t0, a0, b0, c0 = struct.unpack_from("<IIII", buf, 64 + i * 16)
                if (t0, a0, b0, c0) == (tag, a, b, c):
                    found = i
                    break
            if found < n:
                w_ret = found
            elif n >= 128:
                w_ret = 128
            else:
                struct.pack_into("<IIII", want, 64 + n * 16, tag, a, b, c)
                struct.pack_into("<I", want, 0, n + 1)
                w_ret = n
            arr = (ctypes.c_uint8 * 4096)(*buf)
            got_ret = fn(ctypes.byref(arr), tag, a, b, c)
            if got_ret != w_ret or bytes(arr) != bytes(want):
                return False, f"sval_intern step {idx}: ret={got_ret}/{w_ret}"
            buf = bytearray(arr)
        bad = bytearray(4096)
        struct.pack_into("<I", bad, 0, 129)
        arr = (ctypes.c_uint8 * 4096)(*bad)
        got_ret = fn(ctypes.byref(arr), 1, 2, 3, 4)
        if got_ret != 128 or bytes(arr) != bytes(bad):
            return False, f"sval_intern n=129: ret={got_ret}"
        return True, f"{len(seq) + 1} steps ok"

    return False, f"unknown new task {task_id}"


def _run_existing_native(info: dict, obj_path: pathlib.Path, work_dir: pathlib.Path) -> tuple[bool, str]:
    if sys.platform != "linux":
        return False, f"native C harness requires Linux x86-64 (got {sys.platform})"
    c_src = ROOT / info["native_harness"]
    exe = work_dir / f"{info['id']}_test"
    inc = [f"-I{ROOT / 'paper/EXPERIMENTS/tasks'}", f"-I{work_dir}"]
    cid = info["expected_contract_id"]
    alias_s = work_dir / "alias.s"
    alias_s.write_text(
        ".text\n"
        f".globl {info['entry']}\n"
        f".type {info['entry']}, @function\n"
        f"{info['entry']}:\n"
        f"  jmp accord_{cid}\n"
        f".globl ode_{cid}\n"
        f".type ode_{cid}, @function\n"
        f"ode_{cid}:\n"
        f"  jmp accord_{cid}\n"
        '.section .note.GNU-stack,"",@progbits\n',
        encoding="utf-8",
    )
    cmd = ["gcc", "-O2", *inc, str(c_src), str(obj_path), str(alias_s), "-o", str(exe)]
    comp = subprocess.run(cmd, capture_output=True, text=True)
    if comp.returncode != 0:
        return False, f"gcc harness build failed: {comp.stderr[:500]}"
    run = subprocess.run([str(exe)], capture_output=True, text=True)
    if run.returncode != 0:
        return False, f"native harness rc={run.returncode}: {(run.stdout + run.stderr)[:500]}"
    return True, (run.stdout.strip().splitlines() or ["ok"])[-1][:120]


def grade_candidate(task_id: str, arm: str, source: str, *, run_native: bool = True) -> dict:
    t0 = time.monotonic()
    info = load_task_info(task_id)
    entry = info["entry"]
    expected_cid = info["expected_contract_id"]
    os.environ["ODE_PROOF_CACHE"] = "0"

    with tempfile.TemporaryDirectory() as td:
        tdp = pathlib.Path(td)
        # Copy spec + any extra_modules needed by the task FIRST so `mode` elaboration can inspect imported sigs.
        sp = ROOT / info["spec_file"]
        (tdp / info["spec_basename"]).write_text(sp.read_text(encoding="utf-8"), encoding="utf-8")
        for em in info["extra_modules"]:
            ep = ROOT / em
            (tdp / ep.name).write_text(ep.read_text(encoding="utf-8"), encoding="utf-8")

        # Stage 1: strict arm-specific parse + Round 2 `mode` elaboration
        try:
            sv.parse_variant(source, arm, src=f"{task_id}.ode", base_dir=tdp)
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

        # Stage 2: cold compile + prove + dual-verify directly from verbatim source
        # (preserving exact original line numbers and source snippets on both arms!)
        src_f = tdp / f"{task_id}.ode"
        src_f.write_text(source, encoding="utf-8")
        obj_f = tdp / f"{task_id}.o"
        root_parser = (
            None
            if arm == "current"
            else (lambda txt, src: sv.parse_variant(txt, arm, src=src, base_dir=tdp))
        )
        try:
            res = ode_audit.pack_verified(
                str(src_f), str(obj_f), fn_name=entry, target="x86_64", verifier="both",
                root_parser=root_parser,
            )
        except BaseException as e:
            if isinstance(e, KeyboardInterrupt):
                raise
            # Bottleneck #1 fix: always surface rich demangled PackProofError diagnostics
            if isinstance(e, ode_audit.PackProofError):
                raw_err = e.format_diagnostic()
            else:
                raw_err = str(e)
            raw_err = raw_err.replace(str(tdp) + "/", "")
            return {
                "strict_pass": False,
                "stage": "verify",
                "error_class": classify_error("verify", source, raw_err, arm),
                "error_msg": sv.neutralize_diag(raw_err, arm)[:4500],
                "contract_b32": None,
                "expected_cid": expected_cid,
                "native_ok": False,
                "verify_s": round(time.monotonic() - t0, 3),
            }

        got_cid = res.get("contract_b32")
        if got_cid != expected_cid:
            return {
                "strict_pass": False,
                "stage": "cid_mismatch",
                "error_class": "cid_mismatch",
                "error_msg": (
                    f"Contract mismatch: your `{entry}` proved `shown` against `{got_cid}`, "
                    f"but the order requires exact contract `{expected_cid}`. Check your entry "
                    f"signature, `requires`, `ensures`, `stack(...)`, and `extern \"C\"`."
                ),
                "contract_b32": got_cid,
                "expected_cid": expected_cid,
                "native_ok": False,
                "verify_s": round(time.monotonic() - t0, 3),
            }

        if run_native:
            if info["is_existing"]:
                nat_ok, nat_msg = _run_existing_native(info, obj_f, tdp)
            else:
                nat_ok, nat_msg = _run_new_native(task_id, obj_f, expected_cid)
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


if __name__ == "__main__":
    req = json.loads(sys.stdin.read())
    out = grade_candidate(req["task_id"], req["arm"], req["source"], run_native=req.get("run_native", True))
    sys.stdout.write(json.dumps(out) + "\n")
