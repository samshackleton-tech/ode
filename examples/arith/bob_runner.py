#!/usr/bin/env python3
"""Bob's independent `_start` runner builder for the standalone `arith-verify` Linux executable.

Takes ONLY Carol's library order (A), Carol's executable contract (B), and Bob's own
verdict formatter (`bob_fmt.ode` / `.o`). Never sees Alice's `stream.ode` or `library.a`.
"""
import argparse
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice"):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import ode_audit
import ode_canon
import ode_exec
import ode_exec_prove as ep
import ode_link

MAX_STDIN = 32768
FRAME = 32816          # [sp+0..2): out, [sp+16..17): tag, [sp+32..32816): 32784 B stdin buffer (>= 32769)
TAG_OFF = 16
BUF_OFF = 32
READ_LIM = MAX_STDIN + 1
OUT_LEN = 2

STREAM_CID = "m7cxchrsc5t2oowt4to23pqk3hfljyjxxpko3emgsnvmocjwcpia"
OUT_SEXPR = "(call verdict_line (call f0 (name stdin)))"


def build_arith_start(target, stream_sym, fmt_sym):
    """Assemble Bob's zero-libc Linux `_start` for `arith-verify` (`x86-64` or `arm64`)."""
    if target == "x86-64":
        lines = [
            f"sub rsp, {FRAME}",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {READ_LIM}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            f"cmp rax, {READ_LIM}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lread_loop",
            ".Lread_done:",
            f"lea rdi, [rsp + {TAG_OFF}]",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "mov rdx, rbx",
            f"call {stream_sym}",
            "mov rdi, rsp",
            f"lea rsi, [rsp + {TAG_OFF}]",
            f"call {fmt_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            f"cmp rbx, {OUT_LEN}",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "mov rsi, rsp",
            "add rsi, rbx",
            f"mov rdx, {OUT_LEN}",
            "sub rdx, rbx",
            "syscall",
            f"cmp rax, {OUT_LEN}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwrite_loop",
            ".Lwrite_done:",
            "mov rax, 231",
            "mov rdi, 0",
            "syscall",
            ".Lio_err:",
            "mov rax, 231",
            "mov rdi, 1",
            "syscall",
        ]
        where = {}
        o_bytes = ep.x86_asm.build_elf("_start", "_start", lines, [], [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = ep._reg_idx(False, "rbx")
    elif target == "arm64":
        # 8 * 4080 + 176 = 32816 (each immediate <= 4095 and 16-byte aligned).
        lines = ["sub sp, sp, #4080"] * 8 + [
            "sub sp, sp, #176",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{BUF_OFF}",
            "add x1, x1, x19",
            f"mov x2, #{READ_LIM}",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            f"mov x9, #{READ_LIM}",
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lread_loop",
            ".Lread_done:",
            f"add x0, sp, #{TAG_OFF}",
            f"add x1, sp, #{BUF_OFF}",
            "mov x2, x19",
            f"bl {stream_sym}",
            "add x0, sp, #0",
            f"add x1, sp, #{TAG_OFF}",
            f"bl {fmt_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            f"cmp x19, #{OUT_LEN}",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #0",
            "add x1, x1, x19",
            f"mov x2, #{OUT_LEN}",
            "sub x2, x2, x19",
            "svc #0",
            f"cmp x0, #{OUT_LEN}",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwrite_loop",
            ".Lwrite_done:",
            "mov x8, #94",
            "mov x0, #0",
            "svc #0",
            ".Lio_err:",
            "mov x8, #94",
            "mov x0, #1",
            "svc #0",
        ]
        where = {}
        o_bytes = ep.arm64_asm.build_elf("_start", "_start", lines, [], [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = ep._reg_idx(True, "x19")
    else:
        raise ValueError(f"unsupported target `{target}`")

    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [ep.r_sub(ep.r_var(1), ep.r_var(2))],
            "stdin_pos": ep.r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -FRAME + BUF_OFF, ep.r_const(0), ep.r_var(2))],
            "decreases": ep.r_sub(ep.r_var(1), ep.r_var(2)),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": True,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2))],
            "stdin_pos": ep.r_var(1),
            "stdout_run": (OUT_SEXPR, OUT_LEN, ep.r_var(2)),
            "spans": [("specBytes", -FRAME, OUT_LEN, OUT_SEXPR)],
            "decreases": ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2)),
        },
    }
    return o_bytes, places_by_pc


def build_runner(target, orders_dir, carol_ocl_path, fmt_obj_bytes):
    """Build Bob's `runner.a` archive from Order A, Order B, and Bob's `bob_fmt.o`."""
    needs = ode_link.orders(orders_dir)
    order = Path(carol_ocl_path).read_bytes()
    stack, limit, rhs = ode_exec.parse_exec_contract_params(order)
    if rhs != "verdict_line(f0(stdin))":
        raise ValueError(f"unexpected executable contract rhs: {rhs}")
    if limit != MAX_STDIN:
        raise ValueError(f"expected stdin.len <= {MAX_STDIN}, got {limit}")
    stream_sym = ode_canon.accord_symbol(STREAM_CID)
    if set(needs) != {stream_sym}:
        raise ValueError(f"order mismatch: expected {stream_sym}, got {sorted(needs)}")
    fmt_order = ode_link._contract(ode_audit.parse_elf64(fmt_obj_bytes))
    fmt_sym = ode_canon.accord_symbol(ode_canon.blake3_b32(fmt_order))
    pairs = [*needs.items(), (fmt_sym, fmt_order)]
    callees = ep.parse_callee_contracts_from_ocl(target, pairs, order)
    defs = ep.parse_defs_from_ocl(order, pairs)
    start_o, places = build_arith_start(target, stream_sym, fmt_sym)
    evidence = ep.prove_start_elf(
        start_o, target, stack, limit, OUT_SEXPR, callees, places, defs=defs
    )
    start_o = ode_audit.append_elf_section(start_o, ".accord", order)
    start_o = ode_audit.append_elf_section(start_o, ode_audit.PROOF_SECTION, evidence.encode("utf-8"))
    return ode_link.archive([start_o, fmt_obj_bytes])


def main(argv=None):
    ap = argparse.ArgumentParser(description="Build Bob's independent arith-verify runner archive.")
    ap.add_argument("--target", required=True, choices=("x86-64", "arm64"))
    ap.add_argument("--orders", default=str(HERE / "orders"))
    ap.add_argument("--contract", default=str(HERE / "carol_arith_verify.acc"))
    ap.add_argument("--fmt-obj", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--verifier", default="both", choices=("odeverify", "verify2", "both"))
    args = ap.parse_args(argv)

    fmt_bytes = Path(args.fmt_obj).read_bytes()
    archive = build_runner(args.target, args.orders, args.contract, fmt_bytes)
    needs = ode_link.orders(args.orders)
    order = Path(args.contract).read_bytes()
    report = ode_link.audit(archive, needs, order, verifier=args.verifier)
    if report["errors"] or report["verdict"] is not None:
        print(f"REFUSED: {report['errors']}", file=sys.stderr)
        return 1
    ode_link.publish(args.out, archive)
    print(
        f"CONDITIONAL runner {args.out}: target={report['target']} "
        f"requires={report['requires']} entry_insns={report['entry_instructions']} "
        f"proof={report['entry_proof_bytes']} B verifiers={list(report['verifiers'])}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
