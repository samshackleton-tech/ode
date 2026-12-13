"""Replay the local deductions on the two fixed delay callers.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/delay_local.py REF INPUT

REF and INPUT are the one-shot reference directory and seven files of
prereg-delay-semantics.md. Build SoundTop and Reader first. Nothing runs
the caller or asks the prover for evidence.
"""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

import blake_stream as stream
from contract_evidence import CORE, HERE, audit, lean_replay, read, require_assertions
import contract_first as first
import delay_probe as probe
from delay_semantics import inputs


# Text offset, original byte and replacement. In order: 1025 to 1024,
# 64 to 65 and 1 to 2. The instructions have different encodings.
CHANGES = {
    'x86_64': [(32, 1, 0), (45, 64, 65), (18, 1, 2)],
    'arm64': [(40, 0x28, 8), (53, 1, 5), (29, 5, 9)],
}


def changes(work, arch):
    """Match the three immediate changes of DelayTrials to actual bytes."""
    obj = work/arch/'caller.o'
    original = read(obj)
    text, = audit.parse_elf64(original)['by_name']['.text']
    before = first.decode(obj, arch, probe.NAME, (probe.DEP,))
    edits = [('0x401', '0x400'), ('0x40', '0x41'), ('0x1', '0x2')]
    for (pos, a, b), (old, new) in zip(CHANGES[arch], edits, strict=True):
        data = bytearray(original)
        offset = text['offset'] + pos
        assert pos < text['size'] and data[offset] == a
        data[offset] = b
        with TemporaryDirectory() as tmp:
            variant = Path(tmp)/'control.o'
            with variant.open('xb') as f:
                f.write(data)
            after = first.decode(variant, arch, probe.NAME, (probe.DEP,))
        (left, right), = [(x, y) for x, y in zip(before, after, strict=True) if x != y]
        pc, end, ins, feature = left
        assert pc <= pos < end and ins.count(old) == 1
        assert right == (pc, end, ins.replace(old, new), feature)
        print(arch, 'text', pos, 'instruction', pc, old, new)


def run(reference, source):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    stream.checked(HERE/'prereg-trace-cover.md',
                   'cf9ff0f70dd53edfff70b71d98eba8c02cf6c19e53270f030fecd51b7f99cb1c')
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        inputs(source, work)
        probe.prepare(reference)
        for name in ('DelayCaller', 'CallRuns', 'DelayCode', 'TraceCover',
                     'DelayCover', 'DelayProofs', 'DelayLocal'):
            stream.build(CORE, name)
        pair = lean_replay('DelayLocal', work, probe.DEP, probe.NAME)
        assert pair.returncode == 0 and not pair.stderr, pair.stdout + pair.stderr
        assert pair.stdout.splitlines()[-2:] == [
            'x86_64 17 conditional service by cases', 'arm64 20 conditional service by cases']
        print(pair.stdout, end='')
        for arch in CHANGES:
            changes(work, arch)
        tests = lean_replay('DelayTrials', probe.DEP)
        assert tests.returncode == 0 and not tests.stderr, tests.stdout + tests.stderr
        assert tests.stdout.splitlines() == [
            f'{arch} {result}' for arch in CHANGES for result in (
                'low items 17 groups 8 rows 44 steps 36',
                'high items 18 groups 10 rows 56 steps 46')]
        print(tests.stdout, end='')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    run(Path(sys.argv[1]), Path(sys.argv[2]))
