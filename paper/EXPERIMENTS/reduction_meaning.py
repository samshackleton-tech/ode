"""Apply the scalar theorem to the four jobs of reuse_arithmetic.py.

    python3 paper/EXPERIMENTS/reduction_meaning.py REUSE_DIRECTORY

Requires the normal Lean build and the Rust verifier. No proof discovery.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from contract_evidence import B, CORE, HERE, audit, check, ode_canon, read, save
from ladder_argument import lines
from reuse_arithmetic import CID, DONORS, OBJECTS, ORDER, SWAPPED, SYMBOL
import statement

W = 2**64
P = B**5 - 19


def replay(source, folder, arch, objects):
    obj, proof = folder/'x.o', folder/'red.proof'
    shutil.copyfile(source/obj.name, obj)
    shutil.copyfile(source/proof.name, proof)
    assert sha256(read(proof)).hexdigest() == DONORS[arch]
    report = check(obj, proof, CID)
    assert report['binary_b32'] == objects[arch]
    assert report['target'] == arch.replace('_', '-')
    assert report['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
    assert report['symbol'] == SYMBOL and report['contract_b32'] == CID
    assert report['obligations']['stack'] == '256' and report['obligations']['trace'] == 'nothing'
    c = report['coverage']
    assert c['functions'] == 3 and c['code_bytes'] == c['text_bytes']

    # Reconstruct the inputs to the two verifiers from these same bytes.
    order, helpers, raw = audit.split_proof_bundle(read(proof).decode())
    assert order == ORDER
    combined = ode_canon.bind_symbol(report['canonical_ocl'], SYMBOL) + '\n' + helpers
    records = statement.statement(combined, [(str(obj), name) for name in order])
    assert lines(records).encode() == read(source/'red.statement')
    st, pf = folder/'checked.statement', folder/'checked.proof'
    save(st, lines(records))
    save(pf, raw)
    print(source.name, 'both shown', report['binary_b32'], 'statement matches')
    return st, pf, records


def variants(records):
    """Alter the scalar application premises, not the objects or proofs."""
    def definition(fn):
        line, = [s for s in records if s.startswith(f'def {fn} ')]
        return line

    def alter(fn, before, after, count=1):
        line = definition(fn)
        assert line.count(before) == count
        return [s if s != line else line.replace(before, after) for s in records]

    defs = [s for s in records if s.startswith('def ')]
    others = [s for s in records if not s.startswith('def ')]
    yield 'reordered', others + defs[::-1], True, 0, B
    yield 'offset', alter('f2', '(num 19)', '(num 18)', 6), False, W-19, B
    yield 'weight', alter('f3', f'(num {B})', f'(num {B//2})'), False, 0, B//2
    # Neither low-word probe calls the last arm of pack_w.
    yield 'high-arm', alter('f3', '(num 4096)', '(num 2048)'), False, 0, B
    swap = alter('f2', 'def f2 a0 a1 ', 'def f2 a1 a0 ')
    yield 'parameters', swap, False, (P-18*(B-1)) % W, 1
    for fn in ('f2', 'f3', 'f4', 'f5'):
        missing = definition(fn)
        yield 'omit-' + fn, [s for s in records if s != missing], False, 'none', B if fn == 'f5' else 'none'


def exercise(source, folder, arch, objects):
    st, pf, records = replay(source, folder, arch, objects)
    command = ['lake', 'env', 'lean', '--run', str(HERE/'ReductionMeaning.lean'),
               statement.table_for(str(st)), str(st), str(pf)]
    expected = [('actual', True, 0, B)]
    for label, altered, *result in variants(records):
        assert altered != records
        path = folder/(label + '.statement')
        save(path, lines(altered))
        command.append(str(path))
        expected.append((label, *result))
    run = subprocess.run(command, cwd=CORE, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-2000:])
    answers = run.stdout.splitlines()
    for thm in ('red_value', 'meaning', 'wider'):
        assert f"'Reduction.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" in answers
    assert "'Reduction.domain_matters' does not depend on any axioms" in answers
    reports = [s for s in answers if s.startswith('scalar ')]
    for (label, applies, low_p, low_b), result in zip(expected, reports, strict=True):
        want = f'scalar {str(applies).lower()} low(p) {low_p} low(B) {low_b}'
        assert result == want, (label, result, want)
        print(' ', label, result)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Use Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    trials = Path(sys.argv[1]).resolve()
    for target in OBJECTS:
        for order, pins in [('original', OBJECTS), ('swapped', SWAPPED)]:
            with TemporaryDirectory() as td:
                exercise(trials/(target + '-' + order), Path(td), target, pins)
