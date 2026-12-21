#!/usr/bin/env python3
"""Verify all 12 Crucible 35 reference solutions (`6 tasks x 2 arms`) cold via `c35_grade`."""
from __future__ import annotations

import os
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "lang"))

import c34b_verify_refs
import c35_grade
import syntax_variants as sv

LPT_TASKS = (
    "zstd_huffman_literals",
    "x25519",
    "zstd_frame_decode",
    "sym_join",
    "sval_intern",
    "ustar_file",
)

REF_SRCS = {
    "sym_join": c34b_verify_refs.SYM_JOIN_REF,
    "sval_intern": c34b_verify_refs.SVAL_INTERN_REF,
}


def load_ref_current(task_id: str) -> str:
    if task_id in REF_SRCS:
        return REF_SRCS[task_id]
    p = ROOT / f"paper/EXPERIMENTS/tasks/{task_id}_reference.ode"
    return p.read_text(encoding="utf-8")


def main() -> int:
    os.environ["ODE_PROOF_CACHE"] = "0"
    run_native = sys.platform == "linux"
    ok_n = 0
    tot = 0
    for tid in LPT_TASKS:
        cur_src = load_ref_current(tid)
        ast = sv.parse_variant(cur_src, "current", src=f"{tid}_reference.ode")
        for arm in ("current", "mode"):
            tot += 1
            src = cur_src if arm == "current" else sv.render_ast(ast, "mode")
            res = c35_grade.grade_candidate(tid, arm, src, run_native=run_native)
            status = "PASS" if res["strict_pass"] else f"FAIL({res['stage']}:{res['error_class']})"
            print(
                f"[{tot:2d}/12] {tid:22s} {arm:7s} -> {status:28s} "
                f"cid={str(res['contract_b32'])[:12]} {res['verify_s']:.2f}s",
                flush=True,
            )
            if not res["strict_pass"]:
                print("  ERR:", res["error_msg"][:600], flush=True)
            else:
                ok_n += 1
    print(f"\nSUMMARY: {ok_n}/{tot} reference solutions verified cold (native={run_native})", flush=True)
    return 0 if ok_n == tot else 1


if __name__ == "__main__":
    raise SystemExit(main())
