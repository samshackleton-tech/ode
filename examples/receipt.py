"""What a recipient does with a delivery in these examples.

He chose a contract, by its ID. Two verifiers say whether the file keeps it. A Lean file of the example says what the contract means. It has a receipt: a
theorem about every file with this contract that `accord-verify-lean` accepts, and a way to see which files have it (`proof-core/Receipt.lean`). None of this
needs the supplier's source, a compiler of his, a search for a proof or a run of the code.

    python3 examples/receipt.py examples/arith/ArithExec.lean ID FILE ... [--controls]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
CORE = ROOT / "proof-core"
sys.path[:0] = [str(ROOT / "lang")]
import ode_audit
import ode_canon
from delivered import File

SHARED = ROOT / "examples" / "blake3"                         # any example may import the Lean files of this one
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}       # those of Lean itself


def _lean(*words, path=(), program="lean"):
    """Runs Lean, or another program that comes with it, which looks for modules in the folders `path`, and then among those of `proof-core/`."""
    lean = shutil.which(program) or str(Path.home() / ".elan/bin" / program)
    env = dict(os.environ, LEAN_PATH=":".join(map(str, [*path, CORE / ".lake/build/lib/lean"])))
    return subprocess.run([lean, *map(str, words)], cwd=CORE, env=env, capture_output=True, text=True)


def compiled(source):
    """Compiles a Lean file and what it imports from its own folder or from `SHARED`, and gives the folders in which Lean finds these. All that a file adds
    goes through the kernel twice: as it is compiled, and by `leanchecker`, which does not run what the file says. What is compiled is kept under the hash of
    all that it was made from, so nothing that is found there is out of date."""
    keys = {}

    def file(name):
        own = Path(source).parent / f"{name}.lean"
        return own if own.exists() else SHARED / f"{name}.lean"

    def imported(name):
        return re.findall(r"(?m)^import (\w+)", file(name).read_text(encoding="utf-8"))

    def key(name):
        if name not in keys:
            text = file(name).read_text(encoding="utf-8")
            parts = [name.encode(), (CORE / "lean-toolchain").read_bytes(), text.encode(), *((file(name).parent / f).read_bytes() for f in re.findall(r'include_str "(.*?)"', text))]
            for m in imported(name):
                trace = CORE / f".lake/build/lib/lean/{m}.trace"            # of `lake`: it has a hash of the module's text and of all that it imports
                parts.append(key(m).encode() if file(m).exists() else json.loads(trace.read_bytes())["depHash"].encode() if trace.exists() else m.encode())
            keys[name] = hashlib.sha256(b"".join(hashlib.sha256(p).digest() for p in parts)).hexdigest()[:32]
        return keys[name]

    kept = CORE / ".lake/receipts"
    key(Path(source).stem)
    path, jobs = [kept / keys[m] for m in keys], {}

    def compile_(name):
        for m in imported(name):
            if m in jobs: jobs[m].result()
        if (kept / keys[name] / f"{name}.olean").exists(): return
        with tempfile.TemporaryDirectory(dir=kept) as tmp:
            for program, words in (("lean", ("-R", file(name).parent, "-o", Path(tmp) / f"{name}.olean", file(name))), ("leanchecker", (name,))):
                r = _lean(*words, path=[tmp, *path], program=program)
                if r.returncode or "declaration uses `sorry`" in r.stdout:
                    raise RuntimeError(f"{name}.lean: {r.stdout}{r.stderr}")
            (kept / keys[name]).mkdir(exist_ok=True)
            os.replace(Path(tmp) / f"{name}.olean", kept / keys[name] / f"{name}.olean")

    kept.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for name in keys: jobs[name] = pool.submit(compile_, name)          # each after those that it imports
    for job in jobs.values(): job.result()
    return path


def meaning(source, files):
    """What each receipt in a Lean file says of each of these files: `this contract`, or why it has no theorem about it. The receipts, and all else of which
    the Lean file prints the axioms, rest on no axioms but Lean's own."""
    r = _lean("--run", source, *files, path=compiled(source))
    rests, said = {}, {str(f): {} for f in files}
    for line in r.stdout.splitlines():
        if m := re.fullmatch(r"'(\S+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line):
            rests[m[1]] = set((m[2] or "propext").split(", "))
        elif (m := re.fullmatch(r"(.*?): (\S+): (.*)", line)) and m[1] in said:
            said[m[1]][m[2]] = m[3]
    if r.returncode not in (0, 1) or any(not of or not set(of) <= set(rests) for of in said.values()):
        raise RuntimeError(f"{source}: {r.stdout[-2000:]}{r.stderr[-2000:]}")
    for theorem, axioms in rests.items():
        if not axioms <= AXIOMS:
            raise RuntimeError(f"{source}: {theorem} rests on {', '.join(sorted(axioms - AXIOMS))}")
    return list(said.values())


def receive(source, cid, *files):
    """The audit of each file, where both verifiers say that it keeps the contract with this ID and a receipt in the Lean file knows what this contract
    means. The names of the receipts that do are under `means`."""
    reports = [ode_audit.audit_binary(str(f), contract=cid, verifier="both") for f in files]
    for f, report in zip(files, reports):
        if report["verdict"] != "shown":
            raise ValueError(f"{f}: " + "; ".join(report["errors"]))
    for f, report, said in zip(files, reports, meaning(source, files)):
        report["means"] = [receipt for receipt, what in said.items() if what == "this contract"]
        if not report["means"]:
            raise ValueError(f"{f}: " + "; ".join(f"{receipt}: {what}" for receipt, what in said.items()))
    return reports


def other_contracts(text):
    """Contracts that say something else, each with what a receipt says of it: every definition with another value; and another promise: more stack, a wider
    limit, a feature of the processor, an input that the trace may no longer depend on."""
    found = list(re.finditer(r"(?ms)^spec fn (\w+)\([^\n]*\) -> (\S+)([^{]*)\{.*?^\}$", text))
    assert len(found) == text.count("spec fn ")
    for m in found:
        yield m[1], text[:m.end(3)] + ("{\n    [7]\n}" if m[2].startswith("[") else "{\n    7\n}") + text[m.end():], "other equations"
    end = found[-1].end() if found else 0
    head, promise = text[:end], text[end:]
    for what, pattern, new in (("stack", r"\bstack\((\d+)\)", lambda m: f"stack({int(m[1]) + 16})"),
                               ("limit", r"(?m)(^    requires .* <=? |in 0\.\.)(\d+)", lambda m: m[1] + str(int(m[2]) + (-1 if int(m[2]) > 1 else 1))),
                               ("needs", r"(?m)^    stack\(", lambda m: "    needs(sha)\n" + m[0] if "needs(" not in promise else None),
                               ("trace", r"([(,] ?\w+: (?:\[\d*\])?)vartime ", lambda m: m[1])):
        m = re.search(pattern, promise)
        if m and (new := new(m)):
            said = promise[:m.start()] + new + promise[m.end():]
            if what == "trace": said = said.replace(") -> vartime ", ") -> ", 1)       # (what depends on that input may not show either)
            yield what, head + said, "another order"


def with_contract(data, text):
    """The file with this text for a contract. Its code and its proof stay as they are, so a verifier refuses it; what a receipt says of it depends on the
    text alone."""
    file, text = File.of(data), text.encode()
    old, new = file.functions[-1].name, "_start" if file.functions[-1].name == "_start" else ode_canon.accord_symbol(ode_canon.blake3_b32(text))
    return replace(file, contract=text, functions=tuple(f.renamed({old: new}) for f in file.functions)).bytes()


def controls(source, data):
    """No receipt holds for a file with another contract: how many were tried, one for each definition and one for each limit."""
    text = File.of(data).contract.decode()
    others = [("file", text, "this contract"), *other_contracts(text)]
    with tempfile.TemporaryDirectory(prefix="ode_receipt_") as tmp:
        files = [Path(tmp) / f"{k}" for k in range(len(others))]
        for f, (_, text, _) in zip(files, others):
            f.write_bytes(with_contract(data, text))
        n = min(os.cpu_count(), len(files) // 8 + 1)
        with ThreadPoolExecutor(n) as pool:
            shares = list(pool.map(lambda k: meaning(source, files[k::n]), range(n)))
        said = [shares[k % n][k // n] for k in range(len(files))]
    held = [receipt for receipt, what in said[0].items() if what == "this contract"]
    for (other, _, want), of in zip(others, said):
        if not held or {of[r] for r in held} != {want} or [r for r, what in of.items() if what == "this contract" and r not in held]:
            raise RuntimeError(f"{source}: a contract with another {other}: {of}, and not {want}")
    return len(others) - 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path, help="the Lean file that says what the contract means")
    parser.add_argument("contract", metavar="ID", help="the contract that you chose")
    parser.add_argument("files", metavar="FILE", nargs="+", help="the objects or programs that you received")
    parser.add_argument("--controls", action="store_true", help="also try contracts that say something else, of which the Lean file must say so")
    args = parser.parse_args()
    for report in receive(args.source.resolve(), args.contract, *(str(Path(f).resolve()) for f in args.files)):
        print(ode_audit.format_audit_report(report))
        print(f"MEANING:           {', '.join(report['means'])} in {args.source}")
    if args.controls:
        print(f"CONTROLS:          {controls(args.source.resolve(), Path(args.files[0]).read_bytes())} other contracts, and no receipt holds for them")
