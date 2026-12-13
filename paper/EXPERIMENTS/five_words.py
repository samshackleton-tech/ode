"""Apply the numerical proof to the eight jobs from two_entries.py.

    python3 paper/EXPERIMENTS/five_words.py math TWO_ENTRIES_BUILD
    python3 paper/EXPERIMENTS/five_words.py place TWO_ENTRIES_BUILD
    python3 paper/EXPERIMENTS/five_words.py native TWO_ENTRIES_BUILD x86_64
    python3 paper/EXPERIMENTS/five_words.py native TWO_ENTRIES_BUILD arm64

Run the numerical comparison first. The hardware commands repeat the object
checks and test only the jobs for the selected machine.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import audit, check_records, ode_canon, pinned_parts, read, require_assertions, save
from ladder_argument import lines
import prove
from reduction_component import OBJECTS, native
from reduction_meaning import NO_MATCH, P, W, allow_input, applications, apply_theorem, decode, policy_line
from reduction_span import SHORT
from reuse_arithmetic import no_search
from two_entries import EXPORT, LOCAL, ORDER, calls, compare, layout, require_full_run, roles

MATRIX = 'ef12fd3b2a71426a1b824a500b6c9571b9953f05411c212790a328d3589c6683'
OBSERVATIONS = 'c57b29b181517fe69d86b0db229ccb677563266a367df1678cc7faab7b0992a6'


def snapshot(build, out):
    """Bind all four inputs of each comparison before using any of them."""
    require_assertions()
    jobs = []
    rows = []
    for mode, layout, arch in product(('original', 'swapped'), ('separate', 'shared'), sorted(OBJECTS)):
        key = mode + '-' + layout + '/' + arch
        d = out/key
        d.mkdir(parents=True)
        obj, st, raw = (read(build/key/f) for f in ('x.o', 'red.statement', 'red.raw'))
        original, proof = pinned_parts(obj)
        binary = ode_canon.blake3_b32(original)
        evidence = sha256(proof).hexdigest()
        rows.append(' '.join((key, binary, evidence, sha256(st).hexdigest(), sha256(raw).hexdigest())))
        with (d/'x.o').open('xb') as f:
            f.write(obj)
        jobs.append((d, layout, arch, binary, evidence, st, raw))
    assert sha256(lines(rows).encode()).hexdigest() == MATRIX, 'different two-entry inputs'
    return jobs


def checked(build, out):
    require_assertions()
    require_full_run()
    jobs = snapshot(build, out)
    ready = []
    for d, layout, arch, binary, evidence, statement, records in jobs:
        report = compare(d, arch, layout)
        original, proof = pinned_parts(read(d/'x.o'))
        assert ode_canon.blake3_b32(original) == binary and sha256(proof).hexdigest() == evidence
        st, raw, decoded = decode(d/'x.o', report, local=LOCAL)
        assert read(st) == statement and read(raw) == records
        ready.append((d, arch, binary, evidence, st, raw, decoded))
    return ready


def boundary(line, out, arch, n, choice):
    """Check one model observation. A trace event does not identify a read or a write."""
    require_assertions()
    kind, *fields = line.split()
    same = out == 552
    assert kind == 'boundary' and out in (1024, 552)
    address, x, u, before, result, first, last, reads, writes, left = map(int, fields[:10])
    assert (address, x, u, before, result) == (out, n, choice, 0, n % P)
    assert (first, last, reads, writes) == (0, result % 256 if same else 0, 0, 8 if same else 0)
    events = [tuple(map(int, e.split(':'))) for e in fields[10:]]
    sp, count = {'x86_64': (2040, 141), 'arm64': (2048, 153)}[arch]
    assert sum(size == 0 for _, size in events) == count == 512-left
    spans = [(512, 552), (out, out+32), (sp-256, 2048)]
    for a, size in events:
        if size:
            assert size == 8 and any(lo <= a and a+size <= hi for lo, hi in spans)
    hits = [(a, size) for a, size in events if size and a < 560 and a+size > 552]
    assert hits == ([(552, 8)] if same else [])
    if (n, choice) == (1, 0):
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
    _, entry, actual = apply_theorem(st, raw, EXPORT, width=40, slots=slots)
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
    at = len(slots) + 1  # after the programs and the actual placement
    samples = [s for s in actual if s.startswith('boundary ')]
    assert actual == [*expected[:at], 'five true blocked false', policy_line(False), *samples, *expected[at:]]
    print(d.parent.name, d.name, 'original input at +' + str(pc))
    print(*expected, sep='\n')
    trials = [(1, 0), (1, W-1), (0, 0), (P, W-1), (2**255-1, W-1)]
    traces = {}
    for line, (out, (n, choice)) in zip(samples, product((1024, 552), trials), strict=True):
        events = boundary(line, out, d.name, n, choice)
        reference = traces.setdefault(out, events)
        assert events == reference

    # A statement control only, with the original proof records. The same
    # numerical implication and placement, but no admitted state or sample.
    impossible = d/'impossible.statement'
    save(impossible, lines(records + ['linpre -1']))
    check_records(impossible, raw, EXPORT, 'shown', None)
    _, entry, output = apply_theorem(impossible, raw, EXPORT, width=40, slots=slots)
    assert entry == 'entry original false wide false blocked true'
    assert output == [*expected[:at], 'five false blocked true', *expected[at:]]
    print('impossible statement: both shown, no entry')

    # The observations still agree. The policy now requires equality of
    # the input limbs before the trace theorem gives that conclusion.
    depends = d/'depends.statement'
    save(depends, lines(allow_input(records, EXPORT)))
    check_records(depends, raw, EXPORT, 'shown', None)
    _, entry, output = apply_theorem(depends, raw, EXPORT, width=40, slots=slots)
    assert entry == NO_MATCH
    assert output == [policy_line(True) if s == policy_line(False) else s for s in actual]
    print('input may show: both shown, same samples, no common-trace argument')
    return [traces[1024], traces[552]]


def matches(left, right, ranges, count):
    """Translate only instruction addresses, preserving every event's position."""
    projected = []
    moved = 0
    for addr, size in left:
        if size == 0:
            delta, = [d for lo, hi, d in ranges if lo <= addr < hi]
            addr -= delta
            moved += delta != 0
        projected.append((addr, size))
    return moved == count and projected == right


def compare_layouts(root, profiles):
    """The first program in each pair has two distinct packing bodies."""
    require_assertions()
    assert sha256((json.dumps(profiles)+'\n').encode()).hexdigest() == OBSERVATIONS
    for mode, arch in product(('original', 'swapped'), OBJECTS):
        first, second = (mode+'-'+kind+'/'+arch for kind in ('separate', 'shared'))
        for filename in ('red.statement', 'red.raw'):
            assert read(root/first/filename) == read(root/second/filename)
        assert audit.read_proof(root/first/'x.o') == audit.read_proof(root/second/'x.o')
        separate, shared = [audit.parse_elf64(read(root/key/'x.o'))['symbols'][1:] for key in (first, second)]
        count, shift = {'x86_64': (78, 128), 'arm64': (79, 144)}[arch]
        ranges = []
        for name, a, b in zip(ORDER, separate, shared, strict=True):
            assert a['name'] == b['name'] == name and a['size'] == b['size']
            delta = a['value'] - b['value']
            assert delta == (shift if name in ('h2', EXPORT) else 0)
            start = 4096 + a['value']
            ranges.append((start, start+a['size'], delta))
        for out, left, right in zip((1024, 552), profiles[first], profiles[second], strict=True):
            assert matches(left, right, ranges, count)
            # A histogram alone cannot distinguish this exchange.
            i, j = [i for i, (_, size) in enumerate(right) if size][:2]
            changed = right.copy()
            changed[i], changed[j] = changed[j], changed[i]
            assert Counter(changed) == Counter(right) and not matches(left, changed, ranges, count)
            print(mode, arch, out, count, 'fetches moved by', shift, 'all other events match')


def run(build, operation, machine=None):
    require_assertions()
    assert operation in ('math', 'place', 'native')
    assert machine in OBJECTS if operation == 'native' else machine is None
    with (TemporaryDirectory() as td, patch.object(prove, 'prove', no_search),
          patch.object(prove, 'refutation', no_search)):
        root = Path(td)
        profiles = {}
        for d, arch, binary, evidence, st, raw, records in checked(build, root):
            if operation == 'place':
                profiles[str(d.relative_to(root))] = placement(d, st, raw, records)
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
        if operation == 'place':
            compare_layouts(root, profiles)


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
