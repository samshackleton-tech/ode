"""Apply the numerical proof to the eight jobs from two_entries.py.

    python3 paper/EXPERIMENTS/five_words.py math TWO_ENTRIES_BUILD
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

from contract_evidence import ode_canon, read, require_assertions
from frame_prefix import trial_build
from ladder_argument import lines
import prove
from reduction_component import OBJECTS, native
from reduction_meaning import NO_MATCH, applications, apply_theorem, decode
from reduction_span import SHORT
from reuse_arithmetic import no_search
from two_entries import EXPORT, LOCAL, compare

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


def run(build, machine):
    require_assertions()
    assert machine is None or machine in OBJECTS
    with (TemporaryDirectory() as td, patch.object(prove, 'prove', no_search),
          patch.object(prove, 'refutation', no_search)):
        for d, arch, binary, evidence, st, raw, records in checked(build, Path(td)):
            if machine is None:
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
    sub.add_parser('math').add_argument('build', type=Path)
    test = sub.add_parser('native')
    test.add_argument('build', type=Path)
    test.add_argument('arch', choices=OBJECTS)
    opt = cli.parse_args()
    run(opt.build.resolve(), opt.arch if opt.command == 'native' else None)
