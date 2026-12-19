#!/usr/bin/env python3
"""Bob's independent `_start` runner builder for the standalone zero-libc `arm64-decode-check` binary.

Takes ONLY Carol's library order (`arm64_text_gate`) and Carol's executable contract
(`carol_arm64_decode.acc`). Never sees Alice's `.ode` sources or `.o` binaries.
"""
import argparse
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

MAX_STDIN = 1769472      # 1,728 KiB (covers real static AArch64 binaries incl. exec-gate-check-arm)
OUT_LEN = 2

OUT_OFF = 0
INP_OFF = 16
FRAME = 1769504          # 16 + 1769488 = 1769504 (covers READ_LIM = 1769473; arm64: 433 * 4080 + 2864)
READ_LIM = MAX_STDIN + 1 # 1769473 = 32 * 55296 + 1

TEXT_GATE_CID = "icx2i3dwlezu6zetmjw4vwrhlqip7hnfs2aafzshxiqvdeehj4pq"
REQUIRED_CIDS = (TEXT_GATE_CID,)
OUT_SEXPR = "(call f0 (name stdin))"


def build_decode_start(target, gate_sym):
    """Assemble Bob's zero-libc Linux `_start` for `arm64-decode-check` (`x86-64` or `arm64`)."""
    if target == "x86-64":
        lines = [
            f"sub rsp, {FRAME}",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {INP_OFF}]",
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
            f"cmp rbx, {READ_LIM}",
            "jae .Lio_err",
            "mov rdi, rsp",
            f"lea rsi, [rsp + {INP_OFF}]",
            "mov rdx, rbx",
            f"call {gate_sym}",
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
        loop_reg = ep._reg_idx(False, "rbx")
    elif target == "arm64":
        # 433 * 4080 + 2864 = 1769504; READ_LIM = 1769473 = 32 * 55296 + 1.
        load_lim = [
            "mov x9, #55296",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, #1",
        ]
        lines = ["sub sp, sp, #4080"] * 433 + [
            "sub sp, sp, #2864",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{INP_OFF}",
            "add x1, x1, x19",
            *load_lim,
            "sub x2, x9, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            *load_lim,
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lread_loop",
            ".Lread_done:",
            *load_lim,
            "cmp x19, x9",
            "b.hs .Lio_err",
            "add x0, sp, #0",
            f"add x1, sp, #{INP_OFF}",
            "mov x2, x19",
            f"bl {gate_sym}",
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
        loop_reg = ep._reg_idx(True, "x19")
    else:
        raise ValueError(f"bad target `{target}`")

    read_pc = where[".Lread_loop"]
    write_pc = where[".Lwrite_loop"]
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
            "spans": [("stdinSlice", -FRAME + INP_OFF, ep.r_const(0), ep.r_var(2))],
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
            "spans": [("specBytes", -FRAME + OUT_OFF, OUT_LEN, OUT_SEXPR)],
            "decreases": ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2)),
        },
    }
    return o_bytes, places_by_pc


def build_runner(target, orders_dir, carol_ocl_path):
    """Build Bob's `runner.a` archive from Carol's orders alone (zero Alice code)."""
    all_orders = ode_link.orders(orders_dir)
    gate_sym = ode_canon.accord_symbol(TEXT_GATE_CID)
    if gate_sym not in all_orders:
        raise ValueError(f"missing library order: {gate_sym}")
    needs = {gate_sym: all_orders[gate_sym]}

    order = Path(carol_ocl_path).read_bytes()
    stack, limit, rhs = ode_exec.parse_exec_contract_params(order)
    if rhs != "f0(stdin)":
        raise ValueError(f"bad executable contract rhs: {rhs}")
    if limit != MAX_STDIN:
        raise ValueError(f"expected stdin.len <= {MAX_STDIN}, got {limit}")

    pairs = list(needs.items())
    callees = ep.parse_callee_contracts_from_ocl(target, pairs, order)
    defs = ep.parse_defs_from_ocl(order, pairs)
    start_o, places = build_decode_start(target, gate_sym)
    evidence = ep.prove_start_elf(
        start_o, target, stack, limit, OUT_SEXPR, callees, places, defs=defs,
    )
    start_o = ode_audit.append_elf_section(start_o, ".accord", order)
    start_o = ode_audit.append_elf_section(start_o, ode_audit.PROOF_SECTION, evidence.encode("utf-8"))
    return ode_link.archive([start_o])


def main(argv=None):
    ap = argparse.ArgumentParser(description="Build Bob's independent arm64-decode-check runner archive.")
    ap.add_argument("--target", required=True, choices=("x86-64", "arm64"))
    ap.add_argument("--orders", default=str(HERE / "orders"))
    ap.add_argument("--contract", default=str(HERE / "carol_arm64_decode.acc"))
    ap.add_argument("--out", required=True)
    ap.add_argument("--verifier", default="both", choices=("odeverify", "verify2", "both"))
    args = ap.parse_args(argv)

    archive = build_runner(args.target, args.orders, args.contract)
    all_orders = ode_link.orders(args.orders)
    needs = {ode_canon.accord_symbol(TEXT_GATE_CID): all_orders[ode_canon.accord_symbol(TEXT_GATE_CID)]}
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
