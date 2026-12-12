"""Apply the numerical proof to the eight jobs from two_entries.py.

    python3 paper/EXPERIMENTS/five_words.py math TWO_ENTRIES_BUILD
    python3 paper/EXPERIMENTS/five_words.py place TWO_ENTRIES_BUILD
    python3 paper/EXPERIMENTS/five_words.py native TWO_ENTRIES_BUILD x86_64
    python3 paper/EXPERIMENTS/five_words.py native TWO_ENTRIES_BUILD arm64

Run the numerical comparison first. The hardware commands repeat the object
checks and test only the jobs for the selected machine.
"""
import argparse
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import audit, check_records, ode_canon, read, require_assertions, save
from frame_prefix import trial_build
from ladder_argument import lines
import prove
from reduction_component import OBJECTS, native
from reduction_meaning import NO_MATCH, applications, apply_theorem, decode
from reduction_span import SHORT
from reuse_arithmetic import no_search
from two_entries import EXPORT, LOCAL, ORDER, calls, compare, layout, roles

MATRIX = 'ef12fd3b2a71426a1b824a500b6c9571b9953f05411c212790a328d3589c6683'


def snapshot(build, out):
    """Bind all four inputs of each comparison before using any of them."""
    require_assertions()
    jobs = []
    rows = []
    for mode, layout, arch in product(('original', 'swapped'), ('separate', 'shared'), sorted(OBJECTS)):
        key = mode + '-' + layout + '/' + arch
        d = out/key
        d.mkdir(parents=True)
        obj, proof, st, raw = (read(build/key/f) for f in ('x.o', 'red.proof', 'red.statement', 'red.raw'))
        binary = ode_canon.blake3_b32(obj)
        evidence = sha256(proof).hexdigest()
        rows.append(' '.join((key, binary, evidence, sha256(st).hexdigest(), sha256(raw).hexdigest())))
        for name, data in [('x.o', obj), ('red.proof', proof)]:
            with (d/name).open('xb') as f:
                f.write(data)
        jobs.append((d, layout, arch, binary, evidence, st, raw))
    assert sha256(lines(rows).encode()).hexdigest() == MATRIX, 'different two-entry inputs'
    return jobs


def checked(build, out):
    require_assertions()
    assert not trial_build(), 'use the original verifiers'
    jobs = snapshot(build, out)
    ready = []
    for d, layout, arch, binary, evidence, statement, records in jobs:
        report = compare(d, arch, layout)
        assert report['binary_b32'] == binary and sha256(read(d/'red.proof')).hexdigest() == evidence
        st, raw, decoded = decode(d/'x.o', d/'red.proof', report, local=LOCAL)
        assert read(st) == statement and read(raw) == records
        ready.append((d, arch, binary, evidence, st, raw, decoded))
    return ready


def boundary(line, out, arch):
    """Check one model observation. A trace event does not identify a read or a write."""
    require_assertions()
    kind, *fields = line.split()
    same = out == 552
    assert kind == 'boundary' and out in (1024, 552)
    address, x, before, result, first, last, reads, writes, left = map(int, fields[:9])
    assert (address, x, before, result) == (out, 1, 0, 1)
    assert (first, last, reads, writes) == (0, int(same), 0, 8 if same else 0)
    events = [tuple(map(int, e.split(':'))) for e in fields[9:]]
    sp, count = {'x86_64': (2040, 141), 'arm64': (2048, 153)}[arch]
    assert sum(n == 0 for _, n in events) == count == 512-left
    spans = [(512, 552), (out, out+32), (sp-256, 2048)]
    for a, n in events:
        if n:
            assert n == 8 and any(lo <= a and a+n <= hi for lo, hi in spans)
    hits = [(a, n) for a, n in events if n and a < 560 and a+n > 552]
    assert hits == ([(552, 8)] if same else [])
    print('boundary', out, 'byte', first, 'to', last, 'readable bytes', reads,
          'writable bytes', writes, 'events there', len(hits))
    return events


def placement(d, st, raw, records):
    """Supply the exact symbol positions, then distinguish placement from lookup."""
    require_assertions()
    mode, kind = d.parent.name.split('-')
    data = read(d/'x.o')
    text, targets = layout(data, ORDER)
    slots = [(s['name'], s['value'], s['size']) for s in audit.parse_elf64(data)['symbols'][1:]]
    assert [s for s, _, _ in slots] == ORDER
    assert slots[0][1] == 0 and slots[-1][1] + slots[-1][2] == len(text)
    shared = kind == 'shared'
    assert (slots[1][1:] == slots[2][1:]) == shared
    names = roles(mode)
    pc = calls(records, names)
    y = names.index('pack_five')
    assert targets[y][0] == slots[-1][1] + pc + (1 if d.name == 'x86_64' else 0)

    expected = []
    registers = prove.REGISTERS_ARM if d.name == 'arm64' else prove.REGISTERS
    for name, offset, size in slots:
        _, code, _, _ = prove.fn_statement_info(st, name, registers)
        assert code and code[0][0] == 0 and code[-1][1] == size
        assert all(a[1] == b[0] for a, b in zip(code, code[1:]))
        expected.append(f'program {name} {4096+offset} {len(code)}')
    _, entry, output = apply_theorem(st, raw, EXPORT, width=40, slots=slots)
    assert entry == NO_MATCH
    # Geometry, Linked, equal code at equal bases, same packing base, full test.
    for label, bounds, link, same, pair, ok in [
            ('object', True, True, True, shared, True),
            ('omit', False, False, True, False, False),
            ('repeat', False, False, True, False, False),
            ('short', False, True, True, shared, False),
            ('gap', False, True, True, shared, False),
            ('overlap', False, True, True, False, False),
            ('moved', True, True, True, shared, True),
            ('coincide', True, True, True, True, True),
            ('different', True, True, False, True, False)]:
        flags = ' '.join(str(x).lower() for x in (bounds, link, same, pair, ok))
        expected.append(f'position {label} {flags}')
    shape = [s for s in output if not s.startswith(('five ', 'boundary '))]
    assert shape == expected, shape
    admitted, far, near = [s for s in output if s.startswith(('five ', 'boundary '))]
    assert admitted == 'five true blocked false'
    print(d.parent.name, d.name, 'original input at +' + str(pc))
    print(*shape, sep='\n')
    traces = [boundary(far, 1024, d.name), boundary(near, 552, d.name)]

    # A statement control only, with the original proof records. The same
    # numerical implication and placement, but no admitted state or sample.
    impossible = d/'impossible.statement'
    save(impossible, lines(records + ['linpre -1']))
    check_records(impossible, raw, EXPORT, 'shown', None)
    _, entry, output = apply_theorem(impossible, raw, EXPORT, width=40, slots=slots)
    assert entry == 'entry original false wide false blocked true'
    at = len(slots) + 1  # after the programs and the actual placement
    assert output == [*expected[:at], 'five false blocked true', *expected[at:]]
    print('impossible statement: both shown, no entry')
    return traces


def run(build, operation, machine=None):
    require_assertions()
    assert operation in ('math', 'place', 'native')
    assert machine in OBJECTS if operation == 'native' else machine is None
    with (TemporaryDirectory() as td, patch.object(prove, 'prove', no_search),
          patch.object(prove, 'refutation', no_search)):
        for d, arch, binary, evidence, st, raw, records in checked(build, Path(td)):
            if operation == 'place':
                placement(d, st, raw, records)
            elif operation == 'math':
                print(d.parent.name, arch, 'numerical proof')
                entry, samples = applications(st, raw, records, EXPORT, 40)
                # The older six-word entry and trace theorems do not apply here.
                assert entry == NO_MATCH and not samples
                apply_theorem(st, raw, EXPORT, width=48, mismatch=NO_MATCH)
                print('  exact extent 40, not 48')
            elif arch == machine:
                print(d.parent.name, arch, 'hardware test')
                native(d.parent, arch, cid=SHORT, objects={arch: binary}, proofs={arch: evidence},
                       sixth=None, functions=4)


if __name__ == '__main__':
    os.environ['ODE_PROOF_CACHE'] = '0'
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='command', required=True)
    for name in ('math', 'place'):
        sub.add_parser(name).add_argument('build', type=Path)
    test = sub.add_parser('native')
    test.add_argument('build', type=Path)
    test.add_argument('arch', choices=OBJECTS)
    opt = cli.parse_args()
    run(opt.build.resolve(), opt.command, opt.arch if opt.command == 'native' else None)
