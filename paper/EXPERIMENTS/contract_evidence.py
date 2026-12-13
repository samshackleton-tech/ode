"""Offline test of two uses of evidence. Run after building both verifiers.

    python3 paper/EXPERIMENTS/contract_evidence.py NEW_OUTPUT_DIRECTORY

The experiment is on Alice's side. Only the existing verifiers decide whether
her proposed steps are justified by this program at this point.
"""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORE = ROOT / "proof-core"
sys.path.insert(0, str(ROOT / "lang"))
import ode_audit as audit
import ode_canon
import ode_unified
import odec
import prove
import statement

B = 2**51
LIMIT = B + 133
EXPECTED = "yrfskvjaji22inzy6dno7pppw46xwgwyjjmyhn67buhidgzoqfsq"
SOURCE = """extern "C" fn limb(x: u64<0..2251799813685248>, c: u64<0..8>) -> u64<0..2251799813685381>
    ensures result == x + c * 19
    stack(0)
{{
    return {body}
}}
"""
# The author supplies the linear forms after each addition, as (multiple
# of x, multiple of c). Neither list is read from the automatic proof.
CASES = {
    "multiply": ("x + c * 19", [(0, 18), (0, 19), (1, 19)]),
    "shifts": ("x + c + (c << 1) + (c << 4)", [(1, 1), (1, 3), (1, 19)]),
}


def save(path, text):
    with path.open("w", encoding="utf-8") as f:
        f.write(text)


def read(path):
    with open(path, "rb") as f:
        return f.read()


def lean_replay(module, *args):
    """Keep the entry point out of imported lab proofs. Only the local module
    supplies Lean source. All file names and other inputs travel as arguments."""
    if not module.isidentifier():
        raise ValueError('expected a single Lean module name')
    source = read(HERE/(module+'.lean')).decode('utf-8')
    return subprocess.run(['lake', 'env', 'lean', '--stdin', '--run', '-', *map(str, args)],
                          input=source+f'\ndef main := {module}.replay\n', cwd=CORE,
                          capture_output=True, text=True)


def pure_piece():
    # Use the very rows and steps of the Lean theorem. No object file yet.
    text = subprocess.check_output(["lake", "env", "lean", "--run", str(HERE / "ContractEvidence.lean")],
                                   cwd=CORE, text=True)
    lines = text.splitlines()
    for name in ("project", "useScalar", "vacuity", "pureLimb", "separation"):
        assert f"'Evidence.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in lines
    rows = [list(map(int, s.split()[1:])) for s in lines if s.startswith("r ")]
    steps = [s for s in lines if s.startswith("s ")]
    assert rows == [[B - 1, -1], [7, 0, -1], [-LIMIT, 1, 19]]
    assert len(steps) == 2 and lines[-1] == "q"
    return rows, steps


def row(arch, constant, x, c=0):
    # x and c are the first two integer arguments in these C ABIs.
    i, j = {"x86_64": (7, 6), "arm64": (0, 1)}[arch]
    coeff = [0] * (max(i, j) + 1)
    coeff[i], coeff[j] = x, c
    while coeff and not coeff[-1]:
        coeff.pop()
    return "r " + " ".join(map(str, [constant] + coeff))


def instantiate(arch, rows, steps):
    return "\n".join([row(arch, *r) for r in rows] + steps + ["q", ""])


def range_proof(arch, x, c, upper, carry_max=7):
    # Bound a positive linear form by adding the corresponding input
    # inequalities. Negate the goal and combine to get a contradiction.
    k, sign = (upper, 1) if upper else (1, -1)
    rows = [[carry_max if upper else 0, 0, -sign], [-k, sign*x, sign*c]]
    steps = [f"s 0 {c} 1 1 1"]
    if x:
        rows.insert(0, [B - 1 if upper else 0, -sign])
        steps = [f"s 0 1 1 {c} 1", "s 2 1 3 1 1"]
    return instantiate(arch, rows, steps)


def machine_steps(arch, forms, cid, carry_max=7):
    return f"for ode_{cid}\n" + "".join(
        range_proof(arch, x, c, upper, carry_max) for x, c in forms for upper in (0, 2**64))


def compile_object(path, arch, cid, entry="limb"):
    # Compile and bind without running the prover. This also lets us test
    # the wrong implementation with the right contract and a valid ELF.
    src = read(path).decode()
    parsed = ode_unified.parse_unified(src, str(path), c_abi_fn=entry, target=arch)
    unit = odec.compile_info(str(path), entry, target=arch, parsed=parsed)
    spec, name = ode_unified.extract_spec(parsed, target_key=arch, fn_name=entry,
                                         include_calling=False, src=str(path))
    canon = ode_canon.canonicalize(spec, contract_name=name)
    assert canon["contract_id"] == cid
    raw = unit["elf"]
    obj = audit.merge_elf_objects([raw], audit.parse_elf64(raw)["target"],
                                  {unit["symbol"]: canon["symbol"]}, canon["symbol"],
                                  embedded_ocl_bytes=canon["canonical"].encode())
    result = path.with_suffix(".o")
    with result.open("wb") as f:
        f.write(obj)
    return result


def require_assertions():
    # Importing experiments also check the site or the object identity.
    if sys.flags.optimize:
        raise RuntimeError('Checking experimental evidence requires Python assertions')


def check_records(st, proof, site, expected, rust_reason):
    """Exercise both raw readers on a statement, not an object audit."""
    require_assertions()
    inputs = [statement.table_for(str(st)), str(st), str(proof)]
    answers = []
    for cmd in ([prove.EXE], audit._find_verify2()):
        run = subprocess.run(cmd + inputs, capture_output=True, text=True)
        msg = (run.stdout + run.stderr).strip()
        if expected == 'shown':
            assert run.returncode == 0 and msg.startswith('shown'), msg[:160]
        else:
            lean = cmd[0] == prove.EXE
            reason = expected if lean else rust_reason
            assert run.returncode == 1 and reason in msg, msg[:160]
            tail = msg.splitlines()[-1]
            assert (tail == 'in ' + site if lean else tail.endswith(f'(in `{site}`)')), tail
        answers.append(msg.splitlines()[0])
    return answers


def check(obj, *, cid=EXPECTED, failure=None):
    require_assertions()
    a = audit.audit_binary(str(obj), expect_contract=cid, verifier="both")
    assert a['binary_b32'] == ode_canon.blake3_b32(read(obj))
    answers = a.get("verifiers", {})
    assert set(answers) == {"odeverify", "verify2"}, a["errors"]
    assert (a["verdict"] == "shown") == (failure is None), a
    for name, v in answers.items():
        if failure is None:
            assert v["ok"] and v["returncode"] == 0, a["errors"]
        else:
            assert not v["ok"] and v["returncode"] == 1, (name, v)
            assert failure[name] in v["output"], (name, v["output"][:200])
    return a


BAD_ROW = {"odeverify": "proof of arithmetic does not show", "verify2": "arithmetic proof does not refute"}
SHORT = {"odeverify": "need entail", "verify2": "proof ended early"}


def text(obj):
    return audit.parse_elf64(read(obj))["by_name"][".text"][0]["body"]


def pinned_parts(library):
    """Compare the two original experiment pins using only a packed library.

    Recover the exact input to append_elf_section, including padding, for
    hashing. Require that the forward operation accounts for every byte.
    This is specific to the measured layout, not a rule of the audit.
    """
    require_assertions()
    elf = audit.parse_elf64(library)
    proof = audit.embedded_proof(elf)
    section = elf['sections'].pop()
    assert section['name'] == audit.PROOF_SECTION
    names = elf['sections'][elf['shstrndx']]
    offset = section['sh_name']
    assert names['body'][offset:] == audit.PROOF_SECTION.encode() + b'\0'
    names['body'] = names['body'][:offset]
    original = audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections'])
    assert audit.append_elf_section(original, audit.PROOF_SECTION, proof) == library
    return original, proof


def issue(obj, records, dest):
    """An author fixture: add freshly constructed evidence to a compiler input."""
    data = audit.append_elf_section(read(obj), '.ode.proof', records)
    with dest.open('wb') as f:
        f.write(data)
    return dest


def compare(directory, arch, name, body, forms, rows, steps):
    src = directory / f"{name}.ode"
    save(src, SOURCE.format(body=body))
    obj = compile_object(src, arch, EXPECTED)
    before = read(obj)
    prefix = machine_steps(arch, forms, EXPECTED)
    proof = (prefix + instantiate(arch, rows, steps)).encode()
    report = check(issue(obj, proof, src.with_suffix('.direct.o')))
    assert report["target"] == {"x86_64": "x86-64", "arm64": "arm64"}[arch]
    assert report["abi"].startswith({"x86_64": "SysV AMD64", "arm64": "AAPCS64"}[arch])

    # Eliminate x first, rather than first adding the two upper bounds.
    other = (prefix + instantiate(arch, rows, ["s 0 1 2 1 1", "s 1 19 3 1 1"])).encode()
    assert other != proof
    check(issue(obj, other, src.with_suffix('.second.o')))

    # Independent automatic control. No line from this file went into the
    # previous proofs. Count derivations separately from their encoding size.
    auto_obj = src.with_suffix(".auto.o")
    result = audit.pack_verified(str(src), str(auto_obj), fn_name="limb",
                                 target=arch, c_abi=True, verifier="both")
    assert result["verdict"] == "shown", result["errors"]
    check(auto_obj)
    auto = audit.read_proof(auto_obj)
    assert audit.append_elf_section(before, '.ode.proof', auto) == read(auto_obj)
    assert before == read(obj)
    cov = report["coverage"]
    assert cov["code_bytes"] == cov["text_bytes"] == len(text(obj))
    assert cov["functions"] == 1
    print(arch, name, cov["instructions"], "instructions,", len(text(obj)), "code bytes")
    for label, data in [('direct', proof), ('second', other), ('auto', auto)]:
        print("  ", label, len(data), "bytes,", data.count(b"\ns "), "steps")

    def reject(records, failure):
        check(issue(obj, records.encode(), src.with_suffix('.bad.o')), failure=failure)
    # The mathematical piece without instruction obligations cannot stand alone.
    reject(f"for ode_{EXPECTED}\n" + instantiate(arch, rows, steps), BAD_ROW)
    reject(prefix, SHORT)
    reject(prefix + instantiate(arch, rows, ["s 0 1 1 18 1", steps[1]]), BAD_ROW)
    # This arithmetic is valid in isolation, but c <= 6 was never given.
    reject(prefix + instantiate(arch, [rows[0], [6, 0, -1], rows[2]], steps), BAD_ROW)
    # The conclusion itself is true, but is not among the established rows.
    # Combining it with its negation would be a circular justification.
    reject(prefix + instantiate(arch, [[LIMIT - 1, -1, -19], rows[2]], ["s 0 1 1 1 1"]), BAD_ROW)
    return text(obj)


def boundaries(directory, arch, rows, steps):
    body, forms = CASES["shifts"]
    src = directory / "wrong.ode"
    save(src, SOURCE.format(body=body.replace("<< 4", "<< 3")))
    wrong = compile_object(src, arch, EXPECTED)
    assert text(wrong) != text(directory / "shifts.o")
    # First try the genuine proof for the right answer on the wrong code.
    good = audit.read_proof(directory / "shifts.direct.o")
    check(issue(wrong, good, directory/'wrong-code.o'), failure=BAD_ROW)
    # Even proving the wrong code's *true* range doesn't prove equality:
    # at x=0, c=1 the code computes 11, not 19. Prove 8*c >= 0, then
    # inspect the outstanding opposite inequality -8*c >= 0.
    prefix = machine_steps(arch, [(1, 1), (1, 3), (1, 11)], EXPECTED)
    bad = prefix + range_proof(arch, 1, 11, LIMIT) + range_proof(arch, 0, 8, 0)
    reason = check(issue(wrong, bad.encode(), directory/'wrong-range.o'), failure=SHORT)["verifiers"]["odeverify"]["output"]
    col = 6 if arch == "x86_64" else 1
    assert f"gs 0 {col}:-8" in reason.splitlines(), reason[-160:]

    # Admit c = 8, keeping the code and promised result. Prove the instruction
    # bounds for that wider domain. The old piece now lacks a premise.
    src = directory / "wider.ode"
    wider = SOURCE.format(body=body).replace("c: u64<0..8>", "c: u64<0..9>")
    save(src, wider)
    cid = ode_canon.canonicalize_ode(wider, "limb", target=arch)["contract_id"]
    assert cid != EXPECTED and B - 1 + 8*19 >= LIMIT
    obj = compile_object(src, arch, cid)
    assert text(obj) == text(directory / "shifts.o")
    prefix = machine_steps(arch, forms, cid, carry_max=8)
    bad = src.with_suffix('.bad.o')
    g = check(issue(obj, prefix.encode(), bad), cid=cid, failure=SHORT)["verifiers"]["odeverify"]["output"]
    assert f"gs {LIMIT - 1} " in g, g[-200:]
    check(issue(obj, (prefix + instantiate(arch, rows, steps)).encode(), bad), cid=cid, failure=BAD_ROW)

    # Only stack changes. Reuse the same mathematical steps after binding
    # them to the newly expected machine interface, not its previous ID.
    src = directory / "stack.ode"
    changed = SOURCE.format(body=body).replace("stack(0)", "stack(16)")
    save(src, changed)
    cid = ode_canon.canonicalize_ode(changed, "limb", target=arch)["contract_id"]
    assert cid != EXPECTED
    obj = compile_object(src, arch, cid)
    data = machine_steps(arch, forms, cid) + instantiate(arch, rows, steps)
    library = issue(obj, data.encode(), src.with_suffix('.direct.o'))
    check(library, cid=cid)
    mismatch = audit.audit_binary(str(library), expect_contract=EXPECTED, verifier="both")
    assert mismatch["verdict"] != "shown" and any("contract hash mismatch" in e for e in mismatch["errors"]), mismatch
    print(arch, "stack(16) ID", cid)

    src = directory / "math.ode"
    save(src, """spec fn law(x: nat) -> nat { x + x }
extern "C" fn limb(x: u64<0..8>) -> u64 ensures result == law(x) stack(0) { return law(x) }
""")
    try:
        audit.pack_verified(str(src), str(src.with_suffix(".o")),
                            fn_name="limb", target=arch, c_abi=True, verifier="both")
    except ode_unified.UnifiedErr as exc:
        assert "specification" in str(exc) and "calls only" in str(exc), exc
    else:
        raise AssertionError("a spec function supplied a machine call")


def run(out):
    if sys.flags.optimize:
        raise SystemExit("Run with Python assertions enabled")
    os.environ["ODE_PROOF_CACHE"] = "0"
    rows, steps = pure_piece()
    out.mkdir()
    print("Contract", EXPECTED)
    print("Proof piece in columns x, c:")
    for r in rows:
        print("r", *r)
    print(*steps, "q", sep="\n")
    for arch in ("x86_64", "arm64"):
        directory = out / arch
        directory.mkdir()
        codes = [compare(directory, arch, name, body, forms, rows, steps)
                 for name, (body, forms) in CASES.items()]
        assert codes[0] != codes[1]
        boundaries(directory, arch, rows, steps)
    print("All positive and negative controls matched.")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
