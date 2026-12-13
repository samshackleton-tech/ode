"""Reproduce the registered case decisions and inspect the proofs (offline).

    python3 paper/EXPERIMENTS/proof_choice.py NEW_OUTPUT_DIRECTORY

The driver is for the return shapes in these offline experiments, not
an extension of either verifier. In particular a split is a case distinction
in the proof, not a permission to branch in the program.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

from advance import local_decision
from contract_evidence import HERE, ROOT, audit, check, compile_object, issue, ode_canon, read, save, text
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


def divide(row):
    return ["t split", "k " + prove.row_text(dict(row.c), row.k)]


def zero_column(row):
    # For a natural number v, -v >= 0 versus -v < 0 is v=0 versus v>0.
    assert row.k == 0 and len(row.c) == 1 and row.c[0][1] == -1
    return row.c[0][0]


def direct(st, name, arity):
    """Original experiment: partition by all the operands of the question."""
    def operands(kind, goal, facts):
        cols = [v for v, coeff in goal.c if abs(coeff) == 1]
        assert goal.k == 0 and len(cols) == len(goal.c) == arity
        return [-prove.klin.sym(v) for v in cols
                if not any(dict(f.c) == {v: 1} and f.k == -1 for f in facts)]

    items, decisions, asks, reply = construct(st, name, operands)
    assert reply.is_shown, reply.raw[:180]
    return items, decisions, asks


def construct(st, name, choose):
    """The policy chooses rows to divide on. All other decisions use
    local deductions. Keep the actual stopping reply."""
    q = session.Session(str(st), ["for " + name], name, only=True, with_pc=True)
    items, decisions = [], []
    head = None
    try:
        for asks in range(1, 101):
            r = prove.parse_reply(q.ask(items))
            if r.is_shown:
                return items, decisions, asks, r
            if not r.is_need():
                raise ValueError(r.raw[:220])
            if r.is_need("entail"):
                answer = local_decision(r)
                assert answer, r.raw_goals
                items.extend(answer)
                # An arithmetic request separates code from the return
                # or finishes a case in these examples.
                head = None
                continue
            if r.is_need("branch"):
                facts = [prove.parse_row(f, r.sparse_rows) for f in r.raw_facts]
                pf = prove.refutation(facts, 0)
                items.extend(["t dead"] + prove.proof_text(pf) if pf else ["t live"])
                continue
            if r.is_need("branch_neq"):
                items.append("t live")
                continue
            if head is None:
                head = len(items)
            if r.is_need("spec"):
                assert r.count == 1 and len(r.carry_ks) <= 1
                items.append(f"t carry {r.carry_ks[0]}" if r.carry_ks else "t open 0")
                continue
            if r.need_kind not in ("compare", "below"):
                raise ValueError(r.need_kind)
            answer = local_decision(r)
            if answer:
                items.extend(answer)
                continue

            goal = prove.parse_row(r.raw_goals[0], r.sparse_rows)
            facts = [prove.parse_row(f, r.sparse_rows) for f in r.raw_facts]
            pending = choose(r.need_kind, goal, facts)
            if not pending:
                return items, decisions, asks, r
            # Back up to the start of this case before opening its definition.
            decisions.append((head, r.need_kind, r.raw_goals[0], pending))
            items = items[:head]
            for row in pending:
                items.extend(divide(row))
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
        if items[i].startswith("r "):
            j = items.index("q", i) + 1
        elif items[i] == "t split":
            j += 1
        yield i, j
        i = j


def inspect(st, name, lines, items, decisions, output=None):
    """Locate each prefix by replay. Check the actual split rows and their
    positions against the proposed decisions, not just the count."""
    code = {int(s.split()[1]): s.split(maxsplit=3)[3] for s in lines if s.startswith("i ")}
    partial = st.with_suffix(".prefix.proof")
    view = ["Decoded instructions (byte offsets)"]
    view.extend(f"{pc:3}  {ins}" for pc, ins in code.items())
    view.append("\nPrefix replay: PC, next request, certificate lines (header is line 1)")
    expected = [(head + 2*j, row) for head, _, _, rows in decisions for j, row in enumerate(rows)]
    probes, splits = 0, []
    for i, j in blocks(items):
        if i and items[i-1] == "t dead":
            continue  # The branch tag and its refutation form one decision.
        if items[i] == "t dead":
            j = items.index("q", j) + 1
        save(partial, certificate(name, items[:i]))
        pc, fn, msg = prove.locate(str(st), str(partial), only_fn=name)
        probes += 1
        assert fn == name and pc in code, (fn, pc, msg[:130])
        excerpt = [s for s in msg.splitlines() if s.startswith(("need ", "gs ", "m goal "))]
        if items[i] == "t split":
            assert code[pc] == ".ret"
            row = prove.parse_row(items[i+1].removeprefix('k '))
            assert expected[len(splits)] == (i, row)
            assert items[i:i+2] == divide(row)
            splits.append((pc, row))
            if row.k == 0 and len(row.c) == 1 and row.c[0][1] == -1:
                v = int(zero_column(row)[1:])
                excerpt.append(f"proof cases: v{v} == 0 or v{v} > 0")
            else:
                excerpt.append(f"proof cases: {row} >= 0 or {row} < 0")
        view.append(f"{pc:3}  {'; '.join(excerpt) or msg.splitlines()[0]}  [{i+2}..{j+1}]")
        view.extend("     " + s for s in items[i:j])
    assert len(splits) == len(expected)
    partial.unlink()
    save(output or st.with_suffix(".txt"), "\n".join(view) + "\n")
    return probes, splits


ARITH = {"odeverify": "a proof of arithmetic does not show", "verify2": "does not refute negated goal"}
ORDER = {"odeverify": "lt or ge is expected", "verify2": "expected `lt`/`ge`"}
SHORT = {"odeverify": "need spec", "verify2": "proof ended early"}


def reject(obj, cid, name, items, kind, failure):
    path = obj.with_suffix("." + kind.replace(" ", "-") + ".o")
    issue(obj, certificate(name, items).encode(), path)
    a = check(path, cid=cid, failure=failure)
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


def metrics(items, obj):
    return (items.count("q") + sum(s.startswith(("t ", "k ")) for s in items),
            sum(s.startswith("s ") for s in items), len(audit.read_proof(obj)))


def prepare(directory, fn, source, arch, expected):
    directory.mkdir(parents=True)
    src = directory / (fn + ".ode")
    save(src, source)
    canon = ode_canon.canonicalize_ode(source, fn, target=arch)
    name, cid = canon["symbol"], canon["contract_id"]
    assert cid == expected
    obj = compile_object(src, arch, cid, fn)
    spec = ode_canon.bind_symbol(canon["canonical"], name)
    lines = statement.statement(spec, [(str(obj), name)])
    st = src.with_suffix(".statement")
    save(st, "\n".join(lines) + "\n")
    return src, obj, st, canon


def compare(directory, fn, source, arch):
    src, obj, st, canon = prepare(directory, fn, source, arch, EXPECTED[fn])
    name, cid = canon["symbol"], canon["contract_id"]
    frozen = read(obj)
    lines = read(st).decode().splitlines()
    items, choices, asks = direct(st, name, 2 if fn == "changed" else 1)
    library = issue(obj, certificate(name, items).encode(), src.with_suffix('.direct.o'))
    result = check(library, cid=cid)
    assert result["coverage"]["code_bytes"] == result["coverage"]["text_bytes"]
    print(arch, fn, "directed shown", asks, "requests; items/steps/bytes",
          metrics(items, library))
    print("  choices (prefix length, request, goal, columns)",
          [(i, kind, goal, list(map(zero_column, rows))) for i, kind, goal, rows in choices])
    inspect(st, name, lines, items, choices)
    controls(fn, arch, obj, src, cid, name, items)

    assert frozen == read(obj)
    automatic(fn, arch, src, obj, st, canon)


def automatic(fn, arch, src, obj, st, canon):
    cid, name = canon["contract_id"], canon["symbol"]
    spec = ode_canon.bind_symbol(canon["canonical"], name)
    frozen = read(obj)
    lines = read(st).decode().splitlines()
    # A fresh process for the automatic control so the two producers do not
    # share solver caches or a partial proof. The CLI calls pack_verified.
    auto_obj = src.with_suffix(".auto.o")
    r = subprocess.run([sys.executable, str(ROOT / "lang/ode_tool.py"), "pack", str(src),
                        "--fn", fn, "--c-abi", "--target", arch, "--out", str(auto_obj),
                        "--verifier", "both"], capture_output=True, text=True)
    save(src.with_suffix(".auto.log"), r.stdout + r.stderr)
    assert frozen == read(obj)
    if r.returncode == 0:
        auto = audit.read_proof(auto_obj)
        assert audit.append_elf_section(frozen, '.ode.proof', auto) == read(auto_obj)
        assert lines == statement.statement(spec, [(str(auto_obj), name)])
        check(auto_obj, cid=cid)
        print("  auto shown", metrics(auto.decode().splitlines()[1:], auto_obj),
              "same certificate", audit.read_proof(src.with_suffix('.direct.o')) == auto)
        return True
    else:
        assert not auto_obj.exists()
        assert r.returncode == 1 and "need compare" in r.stdout + r.stderr, r.stdout + r.stderr
        print("  auto no proof found: need compare")
        return False


if __name__ == "__main__":
    if sys.flags.optimize or any(k.startswith("ODE_PROVE_") for k in os.environ):
        raise SystemExit("Use standard search limits, proof encoding and Python assertions")
    os.environ["ODE_PROOF_CACHE"] = "0"
    assert all(((a+b) & 1) == int(a != b) for a in range(2) for b in range(2))
    out = Path(sys.argv[1])
    out.mkdir()
    for key, body in sources().items():
        for target in ("x86_64", "arm64"):
            compare(out / key / target, key, body, target)
