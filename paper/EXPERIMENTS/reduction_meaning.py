"""Apply the scalar and final-memory results to the four jobs of reuse_arithmetic.py.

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
import prove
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
    """Alter the application premises, not the objects or proofs."""
    def definition(fn):
        line, = [s for s in records if s.startswith(f'def {fn} ')]
        return line

    def alter(fn, before, after, count=1):
        line = definition(fn)
        assert line.count(before) == count
        return [s if s != line else line.replace(before, after) for s in records]

    defs = [s for s in records if s.startswith('def ')]
    others = [s for s in records if not s.startswith('def ')]
    yield 'reordered', others + defs[::-1], True, True, 0, B
    yield 'offset', alter('f2', '(num 19)', '(num 18)', 6), False, False, W-19, B
    yield 'weight', alter('f3', f'(num {B})', f'(num {B//2})'), False, False, 0, B//2
    # Neither low-word probe calls the last arm of pack_w.
    yield 'high-arm', alter('f3', '(num 4096)', '(num 2048)'), False, False, 0, B
    swap = alter('f2', 'def f2 a0 a1 ', 'def f2 a1 a0 ')
    yield 'parameters', swap, False, False, (P-18*(B-1)) % W, 1
    for fn in ('f2', 'f3', 'f4', 'f5'):
        missing = definition(fn)
        yield 'omit-' + fn, [s for s in records if s != missing], False, False, 'none', B if fn == 'f5' else 'none'

    # Only the byte-facing definitions or the export contract change.
    def export(before, *after):
        assert records.count(before) == 1
        i = records.index(before)
        assert i > records.index('fn ' + SYMBOL)
        return records[:i] + list(after) + records[i+1:]

    args = 'arg a1 bytes 48'
    reversed_args = 'argregs x1 x0' if 'machine arm64' in records else 'argregs rsi rdi'
    for label, modified in [
            ('byte-weight', alter('f6', '(num 256)', '(num 255)')),
            ('limb-offset', alter('f1', '(num 32)', '(num 40)')),
            ('selector', alter('f0', '(name v0)', '(num 0)')),
            ('count', alter('f0', '(num 4)', '(num 3)')),
            ('width', alter('f0', '(num 8)', '(num 4)')),
            ('input-size', export(args, 'arg a1 bytes 56')),
            ('input-bound', export(f'rbelow a1 32 8 {B}', f'rbelow a1 32 8 {2*B}')),
            ('registers', export(args, args, reversed_args)),
            ('shadow', export(args, args, 'result a1')),
            ('output', export('ensures a0 (num 0) (num 32) (call f0 (name a1))'))]:
        yield label, modified, True, False, 0, B
    yield 'sixth', export('rbelow a1 40 8 8'), True, True, 0, B


def sixth(folder, proof, records, swapped):
    """Check the old evidence on a different statement, not a different ELF."""
    changed = folder/'sixth.statement'
    table = statement.table_for(str(changed))
    reason = 'a called function bounds a field in a read-only buffer'
    for cmd, end in [([prove.EXE], 'in ' + SYMBOL), (audit._find_verify2(), f'(in `{SYMBOL}`)')]:
        run = subprocess.run(cmd + [table, str(changed), str(proof)], capture_output=True, text=True)
        reply = (run.stdout + run.stderr).strip()
        assert run.returncode == 1 and reason in reply and reply.endswith(end), reply[:230]
    pc, fn, msg = prove.locate(str(changed), str(proof), only_fn=SYMBOL)
    start = records.index('fn ' + SYMBOL)
    first, second = [int(l.split()[1]) for l in records[start:] if l.startswith('i ')
                     and l.endswith(('.bl h1', '.call h1'))]
    assert fn == SYMBOL and pc == (first if swapped else second) and reason in msg
    print('  sixth: both rejected machine proof at call +' + str(pc))


def exercise(source, folder, arch, objects):
    st, pf, records = replay(source, folder, arch, objects)
    base = ['lake', 'env', 'lean', '--run', str(HERE/'ReductionMeaning.lean'),
            statement.table_for(str(st)), str(st), str(pf)]
    command = base + [SYMBOL]
    expected = [('actual', True, True, 0, B)]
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
    for thm in ('red_value', 'meaning', 'wider', 'serialized', 'stored', 'from_verdict'):
        assert f"'Reduction.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" in answers
    assert "'Reduction.domain_matters' does not depend on any axioms" in answers
    reports = [s for s in answers if s.startswith('scalar ')]
    for (label, scalar, covers, low_p, low_b), result in zip(expected, reports, strict=True):
        want = f'scalar {str(scalar).lower()} bytes {str(covers).lower()} low(p) {low_p} low(B) {low_b}'
        assert result == want, (label, result, want)
        print(' ', label, result)
    for name in ('h0', 'missing'):
        wrong = subprocess.run(base + [name], cwd=CORE, capture_output=True, text=True)
        assert wrong.returncode == 1, wrong.stdout[-400:]
        assert wrong.stdout.splitlines()[-1] == f'scalar true bytes false low(p) 0 low(B) {B}'
        print('  wrong name', name, 'rejected')
    sixth(folder, pf, records, objects == SWAPPED)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Use Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    trials = Path(sys.argv[1]).resolve()
    for target in OBJECTS:
        for order, pins in [('original', OBJECTS), ('swapped', SWAPPED)]:
            with TemporaryDirectory() as td:
                exercise(trials/(target + '-' + order), Path(td), target, pins)
