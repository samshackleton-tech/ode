"""Reproduce the registered case decisions and inspect the proofs (offline).

    python3 paper/EXPERIMENTS/proof_choice.py NEW_OUTPUT_DIRECTORY

This driver deals only with the three fixtures in the protocol. It is not
an extension of either verifier. In particular a split is a case distinction
in the proof, not a permission to branch in the program.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

from contract_evidence import HERE, ROOT, audit, check, compile_object, ode_canon, read, save, text
import prove
import session
import statement

EXPECTED = {
    "adjust": "3hijdakng7wwqpplkc2q75pkksnc3ttyb7cgtirtjbvu33tcjr3q",
    "either": "ipymcvgmsqbulssybhgojicqgrmazjcccb5kgrj4q654xr3bytfq",
    "changed": "2odwsvgzjoia3ehmrp7epdqvemkwsqbafj6cmqfcx7iqi3y7ctsq",
}


def sources():
    doc = read(HERE / "prereg-proof-choice.md").decode()
    a, b, c = re.findall(r"```ode\n(.*?)```", doc, re.S)
    return {"adjust": a, "either": a[:a.index("extern")] + b, "changed": c}


def divide(column):
    # Arguments are natural numbers: -v >= 0 versus -v < 0 is v=0 versus v>0.
    return ["t split", "k " + prove.row_text({column: -1}, 0)]


def direct(st, name, arity):
    """When a return comparison needs a decision, partition by each operand. The
    goal supplies the columns. All other decisions use local deductions."""
    q = session.Session(str(st), ["for " + name], name, only=True, with_pc=True)
    items, decisions = [], []
    head = None
    try:
        for asks in range(1, 101):
            r = prove.parse_reply(q.ask(items))
            if r.is_shown:
                return items, decisions, asks
            if not r.is_need():
                raise ValueError(r.raw[:220])
            facts = [prove.parse_row(f, r.sparse_rows) for f in r.raw_facts]
            goal = prove.parse_row(r.raw_goals[0], r.sparse_rows) if r.raw_goals else None
            if r.is_need("entail"):
                neg = prove.negation(goal)
                pf = prove.refutation(facts + [neg])
                assert pf is not None, goal
                items.extend(prove.proof_text(pf, [neg] + facts))
                # An arithmetic request follows each chosen case. It also
                # separates machine instructions from the return proof.
                head = None
                continue
            if r.is_need("branch"):
                pf = prove.refutation(facts, 0)
                items.extend(["t dead"] + prove.proof_text(pf, facts) if pf else ["t live"])
                continue
            if r.is_need("branch_neq"):
                items.append("t live")
                continue
            if head is None:
                head = len(items)
            if r.is_need("spec"):
                assert r.count == 1
                items.append(f"t carry {r.carry_ks[0]}" if r.carry_ks else "t open 0")
                continue
            if r.is_need("compare"):
                if (prove.refutation(facts + [prove.negation(goal)]) and
                        prove.refutation(facts + [prove.negation(-goal)])):
                    items.append("t eq")
                    continue
                if prove.refutation(facts + [goal]):
                    items.append("t lt")
                    continue
                if prove.refutation(facts + [-goal]):
                    items.append("t gt")
                    continue
            elif r.is_need("below"):
                if prove.refutation(facts + [goal]):
                    items.append("t lt")
                    continue
                if prove.refutation(facts + [prove.negation(goal)]):
                    items.append("t ge")
                    continue
            else:
                raise ValueError(r.need_kind)

            # The one strategic choice in this producer. Back up to the
            # beginning of this return case, before opening its definition.
            cols = [v for v, coeff in goal.c if abs(coeff) == 1]
            assert goal.k == 0 and len(cols) == len(goal.c) == arity
            pending = [v for v in cols if not any(dict(f.c) == {v: 1} and f.k == -1 for f in facts)]
            assert pending, goal
            decisions.append((head, r.need_kind, r.raw_goals[0], pending))
            items = items[:head]
            for col in pending:
                items.extend(divide(col))
            head = None
        raise AssertionError("100 requests exhausted")
    finally:
        q.close()


def certificate(name, items):
    return "\n".join(["for " + name] + items) + "\n"


def blocks(items):
    """Partition complete items, keeping each split row with its tag."""
    i = 0
    while i < len(items):
        j = i + 1
        if items[i].startswith(("r ", "p ")):
            j = items.index("q", i) + 1
        elif items[i] == "t split":
            j += 1
        yield i, j
        i = j


def inspect(st, name, lines, items):
    """Independent of the search trace: ask odeprove --locate about each
    truncated prefix. Do not infer an obligation from an instruction name."""
    code = {int(s.split()[1]): s.split(maxsplit=3)[3] for s in lines if s.startswith("i ")}
    partial = st.with_suffix(".prefix.proof")
    view = ["Decoded instructions (byte offsets)"]
    view.extend(f"{pc:3}  {ins}" for pc, ins in code.items())
    view.append("\nPrefix replay: PC, next request, certificate lines (header is line 1)")
    for i, j in blocks(items):
        if i and items[i-1] == "t dead":
            continue  # The branch tag and its refutation form one decision.
        if items[i] == "t dead":
            j = items.index("q", j) + 1
        save(partial, certificate(name, items[:i]))
        pc, fn, msg = prove.locate(str(st), str(partial), only_fn=name)
        assert fn == name and pc in code, (fn, pc, msg[:130])
        excerpt = [s for s in msg.splitlines() if s.startswith(("need ", "gs ", "m goal "))]
        if items[i] == "t split":
            assert code[pc] == ".ret"
            row = list(map(int, items[i+1].split()[1:]))
            assert row == [0] * (len(row)-1) + [-1]
            v = len(row)-2
            excerpt.append(f"proof cases: v{v} == 0 or v{v} > 0")
        view.append(f"{pc:3}  {'; '.join(excerpt) or msg.splitlines()[0]}  [{i+2}..{j+1}]")
        view.extend("     " + s for s in items[i:j])
    partial.unlink()
    save(st.with_suffix(".txt"), "\n".join(view) + "\n")


ARITH = {"odeverify": "a proof of arithmetic does not show", "verify2": "does not refute negated goal"}
ORDER = {"odeverify": "lt or ge is expected", "verify2": "expected `lt`/`ge`"}
SHORT = {"odeverify": "need spec", "verify2": "proof ended early"}


def reject(obj, cid, name, items, kind, failure):
    path = obj.with_suffix("." + kind.replace(" ", "-") + ".proof")
    save(path, certificate(name, items))
    a = check(obj, path, cid, failure)
    assert a["contract_b32"] == cid, a
    return a["verifiers"]["odeverify"]["output"].splitlines()[0]


def controls(fn, arch, obj, src, cid, name, items):
    splits = [i for i, line in enumerate(items) if line == "t split"]
    assert len(splits) == {"adjust": 1, "either": 2, "changed": 3}[fn]
    i = splits[0]
    changed = items.copy()
    if fn == "changed":
        assert items[i+1] != items[splits[1]+1]
        changed[splits[1]+1] = items[i+1]
    else:
        if fn == "either":
            assert items[i+1] != items[splits[1]+1]
        changed[i+1] = "k 0 -1"
        assert changed != items
    last = max(i for i, line in enumerate(items) if line == "t open 0")
    for kind, bad in [("delete split", items[:i] + items[i+2:]), ("wrong column", changed),
                      ("omit last case", items[:last])]:
        reason = SHORT if kind == "omit last case" else ARITH if fn == "changed" else ORDER
        print("  reject", kind, reject(obj, cid, name, bad, kind, reason))
    if fn == "adjust":
        wider = src.with_name("wider.ode")
        s = read(src).decode().replace("c: u64<0..2>", "c: u64<0..3>")
        save(wider, s)
        new = ode_canon.canonicalize_ode(s, fn, target=arch)
        other = compile_object(wider, arch, new["contract_id"], fn)
        assert text(obj) == text(other) and new["contract_id"] != cid
        print("  reject c=2 admitted", reject(other, new["contract_id"], new["symbol"], items, "wide", ARITH))


def metrics(items, path):
    return (items.count("q") + sum(s.startswith(("t ", "k ")) for s in items),
            sum(s.startswith("s ") for s in items), path.stat().st_size)


def compare(directory, fn, source, arch):
    directory.mkdir(parents=True)
    src = directory / (fn + ".ode")
    save(src, source)
    canon = ode_canon.canonicalize_ode(source, fn, target=arch)
    name, cid = canon["symbol"], canon["contract_id"]
    assert cid == EXPECTED[fn]
    obj = compile_object(src, arch, cid, fn)
    frozen = read(obj)
    spec = ode_canon.bind_symbol(canon["canonical"], name)
    lines = statement.statement(spec, [(str(obj), name)])
    st = src.with_suffix(".statement")
    save(st, "\n".join(lines) + "\n")
    items, choices, asks = direct(st, name, 2 if fn == "changed" else 1)
    proof = src.with_suffix(".proof")
    save(proof, certificate(name, items))
    result = check(obj, proof, cid)
    assert result["coverage"]["code_bytes"] == result["coverage"]["text_bytes"]
    print(arch, fn, "directed shown", asks, "requests; items/steps/bytes", metrics(items, proof))
    print("  choices (prefix length, request, goal, columns)", choices)
    inspect(st, name, lines, items)
    controls(fn, arch, obj, src, cid, name, items)

    # A fresh process for the automatic control so the two producers do not
    # share solver caches or a partial proof. The CLI calls pack_verified.
    auto_obj = src.with_suffix(".auto.o")
    auto_proof = src.with_suffix(".auto.proof")
    r = subprocess.run([sys.executable, str(ROOT / "lang/ode_tool.py"), "pack", str(src),
                        "--fn", fn, "--c-abi", "--target", arch, "--out", str(auto_obj),
                        "--proof", str(auto_proof), "--verifier", "both"], capture_output=True, text=True)
    save(src.with_suffix(".auto.log"), r.stdout + r.stderr)
    assert frozen == read(auto_obj) == read(obj)
    assert lines == statement.statement(spec, [(str(auto_obj), name)])
    if r.returncode == 0:
        check(auto_obj, auto_proof, cid)
        print("  auto shown", metrics(read(auto_proof).decode().splitlines()[1:], auto_proof),
              "same certificate", read(proof) == read(auto_proof))
    else:
        assert r.returncode == 1 and "need compare" in r.stdout + r.stderr, r.stdout + r.stderr
        print("  auto no proof found: need compare")


def positional(root):
    """Separate diagnostic: replace one arithmetic block at a time, never
    feeding the result back into proof discovery or the registered study."""
    from unittest.mock import patch
    from tempfile import TemporaryDirectory

    cid = EXPECTED["either"]
    name = "ode_" + cid
    for arch in ("x86_64", "arm64"):
        folder = root / "either" / arch
        obj = folder / "either.o"
        proof = folder / "either.proof"
        check(obj, proof, cid)
        base = read(proof).decode().splitlines()[1:]
        with patch.dict(os.environ, ODE_INDEX_PROOF="1"):
            idx, _, _ = direct(folder / "either.statement", name, 1)
        with TemporaryDirectory() as d:
            path = Path(d) / "mixed.proof"
            for (i, j), (x, y) in zip(blocks(base), blocks(idx), strict=True):
                if not idx[x].startswith("p "):
                    assert base[i:j] == idx[x:y]
                    continue
                assert base[i].startswith("r ")
                assert [s for s in base[i:j] if not s.startswith("r ")] == idx[x+1:y]
                save(path, certificate(name, base[:i] + idx[x:y] + base[j:]))
                a = audit.audit_binary(str(obj), str(path), expect_contract=cid, verifier="both")
                lean, rust = (a["verifiers"][k] for k in ("odeverify", "verify2"))
                assert lean["ok"] and (a["verdict"] == "shown") == rust["ok"], a
                if not rust["ok"]:
                    assert rust["returncode"] == 1 and "does not refute" in rust["output"], rust
                print(arch, i+2, idx[x], "agree" if rust["ok"] else "disagree")


if __name__ == "__main__":
    if sys.flags.optimize or any(k.startswith("ODE_PROVE_") or k == "ODE_INDEX_PROOF" for k in os.environ):
        raise SystemExit("Use standard search limits, proof encoding and Python assertions")
    os.environ["ODE_PROOF_CACHE"] = "0"
    assert all(((a+b) & 1) == int(a != b) for a in range(2) for b in range(2))
    if sys.argv[1] == "--positional":
        positional(Path(sys.argv[2]))
        sys.exit(0)
    out = Path(sys.argv[1])
    out.mkdir()
    for key, body in sources().items():
        for target in ("x86_64", "arm64"):
            compare(out / key / target, key, body, target)
