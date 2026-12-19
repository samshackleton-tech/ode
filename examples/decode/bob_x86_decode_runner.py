#!/usr/bin/env python3
"""Bob's independent `_start` runner builder for the standalone zero-libc `x86-decode-check` binary.

Takes ONLY Carol's library order (`x86_text_gate`) and Carol's executable contract
(`carol_x86_decode.acc`). Never sees Alice's `.ode` sources or `.o` binaries.
Reuses `bob_decode_runner.build_decode_start` verbatim (identical 1,728 KiB streaming `_start`).
"""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice", HERE):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import bob_decode_runner as base_runner
import ode_audit
import ode_canon
import ode_exec
import ode_exec_prove as ep
import ode_link

MAX_STDIN = base_runner.MAX_STDIN
OUT_SEXPR = base_runner.OUT_SEXPR
TEXT_GATE_CID = "jrgdwggetseogptgho2tlmhuda2i4nelbxqs7s2tbrddbcqokdra"
REQUIRED_CIDS = (TEXT_GATE_CID,)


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
    start_o, places = base_runner.build_decode_start(target, gate_sym)
    evidence = ep.prove_start_elf(
        start_o, target, stack, limit, OUT_SEXPR, callees, places, defs=defs,
    )
    start_o = ode_audit.append_elf_section(start_o, ".accord", order)
    start_o = ode_audit.append_elf_section(start_o, ode_audit.PROOF_SECTION, evidence.encode("utf-8"))
    return ode_link.archive([start_o])


def main(argv=None):
    ap = argparse.ArgumentParser(description="Build Bob's independent x86-decode-check runner archive.")
    ap.add_argument("--target", required=True, choices=("x86-64", "arm64"))
    ap.add_argument("--orders", default=str(HERE / "orders"))
    ap.add_argument("--contract", default=str(HERE / "carol_x86_decode.acc"))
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
