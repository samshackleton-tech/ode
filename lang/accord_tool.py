#!/usr/bin/env python3
"""Accord: does this machine code satisfy your requirements?

    accord id FILE                       the ID of the contract in a file, and its canonical text
    accord verify FILE --contract ID     does the file keep the contract that you chose? Both verifiers answer.
    accord inspect FILE                  what is in a file; it verifies nothing
    accord link FILES --out FILE         joins functions with those that they call, and verifies the result
    accord eval FILE --call F --arg X    the value of a definition for sample arguments (a run, not a proof)

This program is a convenience. A reader relies on the verifiers, which read the file themselves:
`accord-verify-lean ID FILE` and `accord-verify-rust ID FILE`.
"""
import argparse
import json
import os
from pathlib import Path
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for d in (HERE, os.path.join(HERE, "..", "core"), os.path.join(HERE, "..", "proof-core")):
    if d not in sys.path:
        sys.path.insert(0, d)

import accord1
import delivered
import ode_audit
import ode_canon
import ode_link

VERIFIER = dict(choices=ode_audit.VALID_VERIFIERS, default="both", help="which verifiers to ask (default: both)")
STORE = dict(action="append", default=[], metavar="DIR", help="a folder that may have the texts of contracts, besides this one (repeatable)")


def norm_target(target, style="pack"):
    """The target's name as this tool writes it, from `x86-64`/`x86_64`/`amd64` or `arm64`/`aarch64`."""
    if target is None:
        return None
    t = target.strip().lower()
    if t in ("x86-64", "x86_64", "amd64", "x64"):
        return "x86-64" if style == "exec" else "x86_64"
    if t in ("arm64", "aarch64"):
        return "arm64"
    raise ValueError(f"unsupported target `{target}` (expected `x86-64` or `arm64`)")


def json_safe(obj):
    """`obj` with what JSON has no word for written as text."""
    if isinstance(obj, bytes):
        return obj.hex()
    if isinstance(obj, dict):
        return {str(k): json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [json_safe(v) for v in obj]
    return obj if obj is None or isinstance(obj, (str, int, float, bool)) else str(obj)


def report(args, result):
    """Prints what a verification found. The exit status: 0 if it found what was asked."""
    if args.json:
        print(json.dumps(json_safe(result), indent=2, sort_keys=True))
    else:
        print(ode_audit.format_audit_report(result, show_contract=getattr(args, "show_contract", False), glossary=glossary(args)))
    return 0 if ode_audit.holds(result) else 1


def report_archive(args, data, wanted, *, publish=False):
    """Verifies each member of an archive against the contract that was chosen for it."""
    receipt = ode_link.audit(data, wanted, verifier=args.verifier)
    ok = receipt["verdict"] == "shown"
    if ok and publish:
        delivered.publish(args.out, data)
    if args.json:
        print(json.dumps(receipt, indent=2, sort_keys=True))
        return 0 if ok else 1
    print(f"LIBRARY: {args.out if publish else args.file}")
    print(f"  BLAKE3(binary): {receipt['binary_b32']}")
    if "target" in receipt:
        print(f"  TARGET: {receipt['target']}")
    for member in receipt["members"]:
        print(f"  MEMBER: {member['contract_b32']} ({member['code']['bytes']} B of code)")
    print("  VERDICT: shown" if ok else "\n".join(receipt["errors"]), file=sys.stdout if ok else sys.stderr)
    return 0 if ok else 1


def glossary(args):
    """The author's names for those of the canonical text, from the file that `--glossary` gives."""
    if not getattr(args, "glossary", None):
        return None
    data = json.loads(Path(args.glossary).read_text(encoding="utf-8"))
    return data.get("glossary", data)


def said(why, names):
    """A verifier's reason in the names that the author gave (`names`: the glossary)."""
    return re.sub(r"\w+", lambda m: names.get(m[0], m[0]), re.sub(r"^(refused: )?(contract: )?", "", why))


def run_id(args):
    text = Path(args.file).read_text(encoding="utf-8")
    if accord1.is_accord1(text):
        try: canonical = accord1.canon(*accord1.read(text))
        except accord1.Bad as exc: raise ValueError(f"{args.file}: {exc}") from exc
        res = {"contract_id": accord1.digest(canonical), "canonical": canonical}
        print(json.dumps(res, indent=2, sort_keys=True) if args.json else f"{res['contract_id']}\n\n{canonical.rstrip()}")
        return 0
    res = ode_canon.canonicalize_file(args.file, contract_name=args.fn, target=norm_target(args.target), stores=args.store)
    if args.to_exec:
        res = ode_canon.exec_contract_from_lib(res["canonical"], max_stdin=args.max_stdin, stack=args.stack)
    for verifier, why in ode_audit.unread(res["canonical"]).items():
        raise ValueError(said(why, res["glossary"]))
    path = args.out or (os.path.join(args.out_dir, ode_canon.acc_filename(res["contract_id"])) if args.out_dir else None)
    if path:
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        Path(path).write_text(res["canonical"], encoding="utf-8")
    if args.glossary_out:
        names = {"contract_id": res["contract_id"], "glossary": res["glossary"]}
        Path(args.glossary_out).write_text(json.dumps(names, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.json:
        print(json.dumps({**res, **({"acc_path": path} if path else {})}, indent=2, sort_keys=True))
        return 0
    print(f"BLAKE3(contract): {res['contract_id']}")
    print(f"SYMBOL:           {res['symbol']}")
    if path:
        print(f"WROTE:            {path}")
    print("\n" + res["canonical"].rstrip())
    return 0


def run_verify(args):
    if args.glossary and not args.show_contract:
        raise ValueError("--glossary requires --show-contract")
    if args.steps or args.line is not None or args.fn or args.asm:
        if args.show_contract or args.requires or len(args.contract) != 1:
            raise ValueError("--steps, --line, --fn and --asm show the proof of one contract: give one ID with `--contract`, and neither --requires nor --show-contract")
        import ode_proof_view
        res = ode_proof_view.inspect(args.file, line=args.line, fn=args.fn, target=norm_target(args.target), expect=args.contract[0], asm=args.asm)
        print(json.dumps(res) if args.json else ode_proof_view.render(res))
        return 0 if res["verdict"] == "shown" else 1
    requires = ode_canon.contracts_by_id(args.requires, [".", os.path.dirname(args.file), *args.store])
    if os.path.isfile(args.file):
        data = Path(args.file).read_bytes()
        if data.startswith(ode_link.MAGIC):
            if args.show_contract or requires:
                raise ValueError("of an archive, give the IDs of all the contracts that its members have to keep, and neither --requires nor --show-contract")
            return report_archive(args, data, args.contract)
    if len(args.contract) != 1:
        raise ValueError("a file keeps one contract: give one ID with `--contract`")
    return report(args, ode_audit.audit_binary(args.file, contract=args.contract[0], verifier=args.verifier, requires=requires.values()))


def run_inspect(args):
    if args.glossary and not args.show_contract:
        raise ValueError("--glossary requires --show-contract")
    res = ode_audit.inspect_binary(args.file)
    print(json.dumps(json_safe(res), indent=2, sort_keys=True) if args.json else
          ode_audit.format_inspect_report(res, show_contract=args.show_contract, glossary=glossary(args)))
    return 0


def run_link(args):
    files = [part for f in args.files for data in [Path(f).read_bytes()]
             for part in (ode_link.members(data) if data.startswith(ode_link.MAGIC) else [data])]
    requires = ode_canon.contracts_by_id(args.requires, [".", *args.store])
    return report(args, ode_link.join(files, args.out, requires=requires, verifier=args.verifier))


def run_eval(args):
    print(json.dumps(ode_audit.run_spec_test(args.file, args.call, args.arg, glossary_path=args.glossary, stores=args.store)))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(prog="accord", description="Does this machine code satisfy your requirements?")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p = sub.add_parser("id", help="print the ID of the contract in a file, and its canonical text")
    p.set_defaults(run=run_id)
    p.add_argument("file", help="a contract (.acc), or Ode source (.ode)")
    p.add_argument("--fn", default=None, help="in Ode source: the function whose contract it is")
    p.add_argument("--target", default=None, help="in Ode source for several machines: x86-64 or arm64")
    p.add_argument("--store", "-S", **STORE)
    p.add_argument("--to-exec", action="store_true", help="the contract of the program that a filter function's contract describes")
    p.add_argument("--max-stdin", type=int, default=None, help="with --to-exec: its `requires stdin.len <= N`")
    p.add_argument("--stack", type=int, default=None, help="with --to-exec: its `stack(N)`")
    p.add_argument("--out", default=None, help="write the canonical text to this file")
    p.add_argument("--out-dir", default=None, help="write the canonical text to <ID>.acc in this folder")
    p.add_argument("--glossary-out", default=None, help="write the author's names for the canonical ones to this file (JSON)")

    p = sub.add_parser("verify", help="does the file keep the contract that you chose?")
    p.set_defaults(run=run_verify)
    p.add_argument("file", help="an object, an archive of objects, or a static Linux program")
    p.add_argument("--contract", nargs="+", required=True, metavar="ID", help="the contract that you chose, by its ID; of an archive, all of them")
    p.add_argument("--requires", nargs="+", default=[], metavar="ID", help="the contracts that the functions which it calls, and which are not in it, are assumed to keep")
    p.add_argument("--store", "-S", **STORE)
    p.add_argument("--verifier", **VERIFIER)
    p.add_argument("--show-contract", action="store_true", help="print the contract that it was verified against")
    p.add_argument("--glossary", default=None, help="with --show-contract: the author's names (JSON)")
    p.add_argument("--steps", action="store_true", help="show the steps of the proof")
    p.add_argument("--line", type=int, default=None, help="explain the step that has this line of the proof (from 1)")
    p.add_argument("--fn", default=None, help="show the steps for this function")
    p.add_argument("--asm", action="store_true", help="show the instructions beside the steps")
    p.add_argument("--target", default=None, help="with the steps: the machine that you expect")

    p = sub.add_parser("inspect", help="say what is in a file; it verifies nothing")
    p.set_defaults(run=run_inspect)
    p.add_argument("file", help="an object or a static Linux program")
    p.add_argument("--show-contract", action="store_true", help="print the contract that the file has with it")
    p.add_argument("--glossary", default=None, help="with --show-contract: the author's names (JSON)")

    p = sub.add_parser("link", help="join a function or a program with those that it calls, and verify the result")
    p.set_defaults(run=run_link)
    p.add_argument("files", nargs="+", help="the object whose contract the result keeps, then those that keep what it requires, or archives of them")
    p.add_argument("--out", required=True, help="the object, or the Linux program")
    p.add_argument("--requires", nargs="+", default=[], metavar="ID", help="the contracts that the result may still require")
    p.add_argument("--store", "-S", **STORE)
    p.add_argument("--verifier", **VERIFIER)

    p = sub.add_parser("eval", help="the value of a definition for sample arguments: a run, not a proof")
    p.set_defaults(run=run_eval)
    p.add_argument("file", help="a contract (.acc), or Ode source (.ode)")
    p.add_argument("--call", required=True, help="the definition's name: canonical, such as f0, or the author's with --glossary")
    p.add_argument("--arg", action="append", default=[], help="an argument, in JSON (one for each parameter)")
    p.add_argument("--store", "-S", **STORE)
    p.add_argument("--glossary", default=None, help="the author's names (JSON)")

    for name in ("id", "verify", "inspect", "link"):
        sub.choices[name].add_argument("--json", action="store_true", help="answer in JSON")
    args = ap.parse_args(argv)
    return args.run(args)


def cli():
    """`main`, with what the command line or a file got wrong said in one line (exit 2). Any other exception is a fault of the tool."""
    try:
        return main()
    except (ValueError, OSError, SystemExit) as exc:
        if isinstance(exc, SystemExit) and not isinstance(exc.code, str):
            raise
        print(f"accord: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(cli())
