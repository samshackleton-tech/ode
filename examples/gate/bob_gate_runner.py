#!/usr/bin/env python3
"""Bob's independent `_start` runner builder for the standalone zero-libc `gate-check` binary.

Takes ONLY Carol's three library orders (`elf_gate`, `b3_hdr`, `b32_verdict`), Carol's
executable contract (`carol_gate_check.acc`), and Bob's two small verified helpers
(`bob_copy_want.o` and `bob_short.o`). Never sees any of Alice's `.ode` sources or `.o`
binaries.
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

MAX_STDIN = 1048576
WANT_LEN = 52
OUT_LEN = 2

OUT_OFF = 0
HDR_OFF = 16
DIG_OFF = 48
COPY_OFF = 80
WANT_OFF = 144
ELF_OFF = 208
FRAME = 1048784          # 208 + 1048576 = 1048784 (16-byte aligned; arm64: 257 * 4080 + 224)
READ_LIM_ELF = MAX_STDIN - WANT_LEN + 1  # 1048525 = 16 * 65533 - 3

ELF_GATE_CID = "2cozvwl4kcg7dbadukz2ag3z2ldhyocmihxzxs2mkycyrb2pafpa"
B3_HDR_CID = "lu3rprvj77jrq5rbqbaogkm7dwxt4jzejq362urodivbx6nqyvdq"
B32_VERDICT_CID = "kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq"
REQUIRED_CIDS = (ELF_GATE_CID, B3_HDR_CID, B32_VERDICT_CID)

OUT_SEXPR = "(call gate_exec_verdict (name stdin))"
WANT_SLICE_SEXPR = "(slice (name stdin) (num 0) (num 52))"


def build_gate_start(target, eg_sym, b3_sym, bv_sym, copy_sym, short_sym):
    """Assemble Bob's zero-libc Linux `_start` for `gate-check` (`x86-64` or `arm64`)."""
    if target == "x86-64":
        lines = [
            f"sub rsp, {FRAME}",
            "mov rbx, 0",
            ".Lwant_loop:",
            f"cmp rbx, {WANT_LEN}",
            "je .Lwant_done",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {WANT_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {WANT_LEN}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lshort",
            f"cmp rax, {WANT_LEN}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwant_loop",
            ".Lshort:",
            "mov rdi, rsp",
            f"call {short_sym}",
            ".Lshort_fold:",
            "jmp .Lwrite_start",
            ".Lwant_done:",
            f"lea rdi, [rsp + {COPY_OFF}]",
            f"lea rsi, [rsp + {WANT_OFF}]",
            f"call {copy_sym}",
            "mov rbx, 0",
            ".Lelf_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {ELF_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {READ_LIM_ELF}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lelf_done",
            f"cmp rax, {READ_LIM_ELF}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lelf_loop",
            ".Lelf_done:",
            f"cmp rbx, {READ_LIM_ELF}",
            "jae .Lio_err",
            f"lea rdi, [rsp + {HDR_OFF}]",
            f"lea rsi, [rsp + {ELF_OFF}]",
            "mov rdx, rbx",
            f"lea rcx, [rsp + {COPY_OFF}]",
            f"call {eg_sym}",
            f"lea rdi, [rsp + {DIG_OFF}]",
            f"lea rsi, [rsp + {ELF_OFF}]",
            "mov rdx, rbx",
            f"lea rcx, [rsp + {HDR_OFF}]",
            f"call {b3_sym}",
            "mov rdi, rsp",
            f"lea rsi, [rsp + {HDR_OFF}]",
            f"lea rdx, [rsp + {DIG_OFF}]",
            f"lea rcx, [rsp + {COPY_OFF}]",
            f"call {bv_sym}",
            ".Lfull_fold:",
            "jmp .Lwrite_start",
            ".Lwrite_start:",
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
        # 257 * 4080 + 224 = 1048784 (each immediate <= 4095 and 16-byte aligned).
        # READ_LIM_ELF = 1048525 = 16 * 65533 - 3.
        lines = ["sub sp, sp, #4080"] * 257 + [
            "sub sp, sp, #224",
            "mov x19, #0",
            ".Lwant_loop:",
            f"cmp x19, #{WANT_LEN}",
            "b.eq .Lwant_done",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{WANT_OFF}",
            "add x1, x1, x19",
            f"mov x2, #{WANT_LEN}",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lshort",
            f"cmp x0, #{WANT_LEN}",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwant_loop",
            ".Lshort:",
            "add x0, sp, #0",
            f"bl {short_sym}",
            ".Lshort_fold:",
            "b .Lwrite_start",
            ".Lwant_done:",
            f"add x0, sp, #{COPY_OFF}",
            f"add x1, sp, #{WANT_OFF}",
            f"bl {copy_sym}",
            "mov x19, #0",
            ".Lelf_loop:",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{ELF_OFF}",
            "add x1, x1, x19",
            "mov x9, #65533",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "sub x9, x9, #3",
            "sub x2, x9, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lelf_done",
            "mov x9, #65533",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "sub x9, x9, #3",
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lelf_loop",
            ".Lelf_done:",
            "mov x9, #65533",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "sub x9, x9, #3",
            "cmp x19, x9",
            "b.hs .Lio_err",
            f"add x0, sp, #{HDR_OFF}",
            f"add x1, sp, #{ELF_OFF}",
            "mov x2, x19",
            f"add x3, sp, #{COPY_OFF}",
            f"bl {eg_sym}",
            f"add x0, sp, #{DIG_OFF}",
            f"add x1, sp, #{ELF_OFF}",
            "mov x2, x19",
            f"add x3, sp, #{HDR_OFF}",
            f"bl {b3_sym}",
            "add x0, sp, #0",
            f"add x1, sp, #{HDR_OFF}",
            f"add x2, sp, #{DIG_OFF}",
            f"add x3, sp, #{COPY_OFF}",
            f"bl {bv_sym}",
            ".Lfull_fold:",
            "b .Lwrite_start",
            ".Lwrite_start:",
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

    want_pc = where[".Lwant_loop"]
    elf_pc = where[".Lelf_loop"]
    write_pc = where[".Lwrite_loop"]
    short_fold_pc = where[".Lshort_fold"]
    full_fold_pc = where[".Lfull_fold"]

    places_by_pc = {
        want_pc: {
            "pc": want_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [
                ep.r_sub(ep.r_const(WANT_LEN), ep.r_var(2)),
                ep.r_sub(ep.r_var(1), ep.r_var(2)),
            ],
            "stdin_pos": ep.r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -FRAME + WANT_OFF, ep.r_const(0), ep.r_var(2))],
            "decreases": ep.r_sub(ep.r_const(WANT_LEN), ep.r_var(2)),
        },
        elf_pc: {
            "pc": elf_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [
                ep.r_sub(ep.r_var(1), ep.r_add(ep.r_const(WANT_LEN), ep.r_var(2))),
            ],
            "stdin_pos": ep.r_add(ep.r_const(WANT_LEN), ep.r_var(2)),
            "stdout_run": None,
            "spans": [
                ("specBytes", -FRAME + COPY_OFF, WANT_LEN, WANT_SLICE_SEXPR),
                ("stdinSlice", -FRAME + ELF_OFF, ep.r_const(WANT_LEN), ep.r_var(2)),
            ],
            "decreases": ep.r_sub(ep.r_var(1), ep.r_add(ep.r_const(WANT_LEN), ep.r_var(2))),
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
    directives_by_pc = {
        short_fold_pc: ("fold", -FRAME + OUT_OFF, "gate_exec_verdict", True, False, OUT_SEXPR, None),
        full_fold_pc: ("fold", -FRAME + OUT_OFF, "gate_exec_verdict", False, False, OUT_SEXPR, None),
    }
    return o_bytes, places_by_pc, directives_by_pc


def build_runner(target, orders_dir, carol_ocl_path, copy_obj_bytes, short_obj_bytes):
    """Build Bob's `runner.a` archive from Carol's orders and Bob's own helpers."""
    all_orders = ode_link.orders(orders_dir)
    eg_sym = ode_canon.accord_symbol(ELF_GATE_CID)
    b3_sym = ode_canon.accord_symbol(B3_HDR_CID)
    bv_sym = ode_canon.accord_symbol(B32_VERDICT_CID)
    required = {eg_sym, b3_sym, bv_sym}
    missing = required - set(all_orders)
    if missing:
        raise ValueError(f"missing library order(s): {sorted(missing)}")
    needs = {sym: all_orders[sym] for sym in (eg_sym, b3_sym, bv_sym)}

    order = Path(carol_ocl_path).read_bytes()
    stack, limit, rhs = ode_exec.parse_exec_contract_params(order)
    if rhs != "gate_exec_verdict(stdin)":
        raise ValueError(f"bad executable contract rhs: {rhs}")
    if limit != MAX_STDIN:
        raise ValueError(f"expected stdin.len <= {MAX_STDIN}, got {limit}")

    copy_order = ode_link._contract(ode_audit.parse_elf64(copy_obj_bytes))
    copy_sym = ode_canon.accord_symbol(ode_canon.blake3_b32(copy_order))
    short_order = ode_link._contract(ode_audit.parse_elf64(short_obj_bytes))
    short_sym = ode_canon.accord_symbol(ode_canon.blake3_b32(short_order))

    pairs = [*needs.items(), (copy_sym, copy_order), (short_sym, short_order)]
    callees = ep.parse_callee_contracts_from_ocl(target, pairs, order)
    defs = ep.parse_defs_from_ocl(order, pairs)
    start_o, places, directives = build_gate_start(target, eg_sym, b3_sym, bv_sym, copy_sym, short_sym)
    evidence = ep.prove_start_elf(
        start_o, target, stack, limit, OUT_SEXPR, callees, places,
        defs=defs, directives_by_pc=directives,
    )
    start_o = ode_audit.append_elf_section(start_o, ".accord", order)
    start_o = ode_audit.append_elf_section(start_o, ode_audit.PROOF_SECTION, evidence.encode("utf-8"))
    return ode_link.archive([start_o, copy_obj_bytes, short_obj_bytes])


def main(argv=None):
    ap = argparse.ArgumentParser(description="Build Bob's independent gate-check runner archive.")
    ap.add_argument("--target", required=True, choices=("x86-64", "arm64"))
    ap.add_argument("--orders", default=str(HERE / "orders"))
    ap.add_argument("--contract", default=str(HERE / "carol_gate_check.acc"))
    ap.add_argument("--copy-obj", required=True)
    ap.add_argument("--short-obj", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--verifier", default="both", choices=("odeverify", "verify2", "both"))
    args = ap.parse_args(argv)

    copy_bytes = Path(args.copy_obj).read_bytes()
    short_bytes = Path(args.short_obj).read_bytes()
    archive = build_runner(args.target, args.orders, args.contract, copy_bytes, short_bytes)
    all_orders = ode_link.orders(args.orders)
    needs = {ode_canon.accord_symbol(cid): all_orders[ode_canon.accord_symbol(cid)] for cid in REQUIRED_CIDS}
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
