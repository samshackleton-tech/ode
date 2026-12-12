"""Check the numerical result, entry domain and model traces for the reduction component.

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

from contract_evidence import B, CORE, HERE, audit, check, check_records, ode_canon, read, require_assertions, save
from ladder_argument import lines
from reduction_component import CID, OBJECTS, PROOFS, SYMBOL
from reuse_arithmetic import SWAPPED
import prove
import statement

W = 2**64
P = B**5 - 19
NO_MATCH = 'entry original false wide false blocked false'


def replay(source, folder, arch, objects):
    obj, proof = folder/'x.o', folder/'red.proof'
    shutil.copyfile(source/obj.name, obj)
    shutil.copyfile(source/proof.name, proof)
    assert sha256(read(proof)).hexdigest() == PROOFS[arch]
    report = check(obj, proof, CID)
    assert report['binary_b32'] == objects[arch]
    assert report['target'] == arch.replace('_', '-')
    assert report['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
    assert report['symbol'] == SYMBOL and report['contract_b32'] == CID
    assert report['obligations']['stack'] == '256' and report['obligations']['trace'] == 'nothing'
    c = report['coverage']
    assert c['functions'] == 3 and c['code_bytes'] == c['text_bytes']

    st, pf, records = decode(obj, proof, report)
    assert lines(records).encode() == read(source/'red.statement')
    print(source.name, 'both shown', report['binary_b32'], 'statement matches')
    return st, pf, records


def decode(obj, proof, report, *, local=('h0', 'h1')):
    """Reconstruct the two verifier inputs for these private files."""
    require_assertions()
    symbol = report['symbol']
    order, helpers, raw = audit.split_proof_bundle(read(proof).decode())
    assert order == [*local, symbol]
    combined = ode_canon.bind_symbol(report['canonical_ocl'], symbol) + '\n' + helpers
    records = statement.statement(combined, [(str(obj), name) for name in order])
    st, pf = proof.with_suffix('.statement'), proof.with_suffix('.raw')
    save(st, lines(records))
    save(pf, raw)
    return st, pf, records


def variants(records, symbol, width):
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
        assert i > records.index('fn ' + symbol)
        return records[:i] + list(after) + records[i+1:]

    args = f'arg a1 bytes {width}'
    reversed_args = 'argregs x1 x0' if 'machine arm64' in records else 'argregs rsi rdi'
    for label, modified in [
            ('byte-weight', alter('f6', '(num 256)', '(num 255)')),
            ('limb-offset', alter('f1', '(num 32)', '(num 40)')),
            ('selector', alter('f0', '(name v0)', '(num 0)')),
            ('count', alter('f0', '(num 4)', '(num 3)')),
            ('width', alter('f0', '(num 8)', '(num 4)')),
            ('input-size', export(args, f'arg a1 bytes {width+8}')),
            ('input-bound', export(f'rbelow a1 32 8 {B}', f'rbelow a1 32 8 {2*B}')),
            ('registers', export(args, args, reversed_args)),
            ('shadow', export(args, args, 'result a1')),
            ('output', export('ensures a0 (num 0) (num 32) (call f0 (name a1))'))]:
        yield label, modified, True, False, 0, B
    if width == 48:
        yield 'sixth', export('rbelow a1 40 8 8'), True, True, 0, B


def check_call(changed, proof, records, symbol, swapped):
    reason = 'a called function bounds a field in a read-only buffer'
    check_records(changed, proof, symbol, reason, reason)
    pc, fn, msg = prove.locate(str(changed), str(proof), only_fn=symbol)
    start = records.index('fn ' + symbol)
    first, second = [int(l.split()[1]) for l in records[start:] if l.startswith('i ')
                     and l.endswith(('.bl h1', '.call h1'))]
    assert fn == symbol and pc == (first if swapped else second) and reason in msg
    print('  sixth: both rejected machine proof at call +' + str(pc))


def apply_theorem(st, pf, symbol, controls=(), *, width=48, mismatch=None, slots=()):
    """On a predicted width or name mismatch, also require the specified entry-test result."""
    require_assertions()
    assert not slots or (not controls and mismatch is None)
    args = ['--place', *(str(x) for row in slots for x in row)] if slots else controls
    cmd = ['lake', 'env', 'lean', '--run', str(HERE/'ReductionMeaning.lean'),
           statement.table_for(str(st)), str(st), str(pf), symbol, str(width), *args]
    run = subprocess.run(cmd, cwd=CORE, capture_output=True, text=True)
    if run.returncode != int(mismatch is not None):
        raise RuntimeError((run.stdout + run.stderr)[-2000:])
    answers = run.stdout.splitlines()
    for thm in ('red_value', 'meaning', 'wider', 'serialized', 'stored', 'from_verdict', 'fifth',
                'supply', 'exact_domain', 'no_entry', 'returns', 'Run.proof', 'sample', 'uniform', 'witness',
                'run_as', 'meets_at', 'placed_link', 'one_program', 'permissions', 'after_input',
                'above', 'can_enter', 'five_domain', 'changed', 'completes', 'uniform_at',
                'witness_at', 'same_number'):
        assert f"'Reduction.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]" in answers
    assert "'Reduction.domain_matters' does not depend on any axioms" in answers
    assert "'Reduction.numbered' depends on axioms: [propext]" in answers
    for thm in ('agreement_requires_input', 'binds_iff', 'longer'):
        assert f"'Reduction.{thm}' depends on axioms: [propext, Quot.sound]" in answers
    reports = [s for s in answers if s.startswith('scalar ')]
    entries = [s for s in answers if s.startswith('entry ')]
    assert len(reports) == len(entries) == len(controls) + 1
    assert reports[0] == f'scalar true bytes {str(mismatch is None).lower()} low(p) 0 low(B) {B}'
    tags = ('policy ', 'sample ', 'program ', 'position ', 'five ', 'boundary ')
    observations = [s for s in answers if s.startswith(tags)]
    if mismatch is not None:
        assert entries[0] == mismatch
        assert not observations
    return reports, entries[0], observations


def policy_line(permits_input):
    return 'policy false permits-input true' if permits_input else 'policy true permits-input false'


def trace(observations, wide, *, permits_input=False):
    """Compare five model samples. Only the original policy supports the trace argument."""
    require_assertions()
    policy, *samples = observations
    assert policy == policy_line(permits_input)
    top = W - 1
    cases = [(0, 0, 0), (1, 0, 0), (0, 0, top), (P, 0, top), (2**255-1, top if wide else 7, top)]
    previous = None
    for line, (x, z, choice) in zip(samples, cases, strict=True):
        _, n, last, u, answer, count, *events = line.split()
        assert (int(n), int(last), int(u), int(answer)) == (x, z, choice, x % P)
        current = [tuple(map(int, e.split(':'))) for e in events]
        assert sum(size == 0 for _, size in current) == int(count) > 0
        assert all(0 <= a < W and 0 <= size <= W-a for a, size in current)
        assert previous is None or previous == current
        previous = current
    return previous


def allow_input(records, symbol):
    depends = records.copy()
    assert depends.count('hidden a1') == 1 and depends.index('hidden a1') > records.index('fn ' + symbol)
    depends.remove('hidden a1')
    return depends


def check_entry(st, pf, records, symbol, wide):
    """Use the complete evidence in each job, even for the impossible precondition."""
    want = f'entry original {str(not wide).lower()} wide {str(wide).lower()} blocked false'
    _, actual, samples = apply_theorem(st, pf, symbol)
    assert actual == want, actual
    events = trace(samples, wide)
    for name in ('h0', 'missing'):
        apply_theorem(st, pf, name, mismatch=NO_MATCH)

    # Statement controls only. All keep the same numerical result
    # conditional on entry. One makes that condition impossible to meet.
    positions = [i for i, s in enumerate(records) if s.startswith('rbelow a1 ')]
    assert len(positions) == (5 if wide else 6) and positions[0] > records.index('fn ' + symbol)
    reverse = records.copy()
    for i, j in zip(positions, reversed(positions)):
        reverse[i] = records[j]
    depends = allow_input(records, symbol)
    with TemporaryDirectory() as td:
        for label, altered, expected in [
                ('reverse', reverse, want), ('true', records + ['linpre 0'], want),
                ('false', records + ['linpre -1'], 'entry original false wide false blocked true'),
                ('depends', depends, want)]:
            assert altered != records
            path = Path(td)/(label + '.statement')
            save(path, lines(altered))
            check_records(path, pf, symbol, 'shown', None)
            _, result, samples = apply_theorem(path, pf, symbol)
            assert result == expected, (label, result)
            if label == 'false':
                assert not samples
            else:
                observed = trace(samples, wide, permits_input=label == 'depends')
                assert observed == events
            print('  statement', label, 'both shown;', result)
    print('  actual', actual, '; helper and missing name rejected')
    return events


def applications(st, pf, records, symbol, width):
    require_assertions()
    controls = []
    expected = [('actual', True, True, 0, B)]
    for label, altered, *result in variants(records, symbol, width):
        assert altered != records
        path = st.parent/(label + '.statement')
        save(path, lines(altered))
        controls.append(str(path))
        expected.append((label, *result))
    reports, entry, samples = apply_theorem(st, pf, symbol, controls, width=width)
    for (label, scalar, covers, low_p, low_b), result in zip(expected, reports, strict=True):
        want = f'scalar {str(scalar).lower()} bytes {str(covers).lower()} low(p) {low_p} low(B) {low_b}'
        assert result == want, (label, result, want)
        print(' ', label, result)
    for name in ('h0', 'missing'):
        apply_theorem(st, pf, name, width=width, mismatch=NO_MATCH)
        print('  wrong name', name, 'rejected')
    return entry, samples


def exercise(source, folder, arch, objects):
    st, pf, records = replay(source, folder, arch, objects)
    entry, samples = applications(st, pf, records, SYMBOL, 48)
    assert entry == 'entry original true wide false blocked false'
    trace(samples, False)
    apply_theorem(st, pf, SYMBOL, width=40, mismatch=entry)
    check_call(folder/'sixth.statement', pf, records, SYMBOL, objects == SWAPPED)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Use Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    trials = Path(sys.argv[1]).resolve()
    for target in OBJECTS:
        for order, pins in [('original', OBJECTS), ('swapped', SWAPPED)]:
            with TemporaryDirectory() as td:
                exercise(trials/(target + '-' + order), Path(td), target, pins)
