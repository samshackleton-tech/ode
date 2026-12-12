"""Compare the executable trials and try handing Lean the wrong evidence.

    python3 paper/EXPERIMENTS/xor_controls.py RESULT_FILE

First build the two Lean modules and run the trial as in results-xor.md.
The theorem about all histories does not depend on this program.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import sys

CORE = Path(__file__).resolve().parents[2]/'proof-core'
FORMS = ('direct', 'inverted', 'rotated')


def observe(i, u, f):
    start = 255 if i == 'inverted' else 0

    def step(s, x):
        return s ^ (((x*2) % 256 + x//128) if u == 'rotated' else x)

    def ask(s):
        if f == 'rotated':
            return s//2 + (s % 2)*128
        return (255-s) if f == 'inverted' else s

    one = two = 0
    for a in range(256):
        s = step(start, a)
        one += ask(s) != a
        two += sum(ask(step(s, b)) != (a ^ b) for b in range(256))
    s = start
    answers = [ask(s)]
    for k in range(8, 0, -1):
        s = step(s, (answers[-1]+k) % 256)
        answers.append(ask(s))
    return [ask(start), ask(step(start, 1)), one, two, *answers]


def compare(lines):
    counts = Counter()
    correct = set()
    for keys, line in zip(product(FORMS, repeat=3), lines, strict=True):
        words = line.split()
        assert words[:3] == ['Checksum.Form.'+s for s in keys]
        got = list(map(int, words[3:]))
        assert got == observe(*keys), keys
        empty, first, one, two, *answers = got
        if empty:
            counts['empty'] += 1
        elif first != 1:
            counts['singleton'] += 1
        else:
            assert one == two == 0
            correct.add(tuple(answers))
            counts['passes'] += 1
        assert all(x == 0 for x in (empty, one, two)) == (empty == 0 and first == 1)
    assert len(correct) == 1 and counts == dict(passes=8, empty=12, singleton=7)
    print('Selections:', dict(counts), 'answers:', *correct.pop())


def evidence():
    # Change only the proof term. The first three submissions concern
    # the same correct operations. The fourth proves a different service.
    intro = '''import XorSuppliers
open Checksum Checksum.Form

theorem present (m : Ops Byte) (h : Correct m) : ∃ r, Laws m r := history_iff.mp h

example : ∃ r, Laws (mix direct inverted direct) r :=
  present (mix direct inverted direct) '''
    for term, expected in [('mixed', None), ('supplied direct', None),
                           ('parts direct inverted direct', 'Parts (mix direct inverted direct)'),
                           ('supplied inverted', 'Correct (service inverted)')]:
        job = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=CORE,
                             input=intro+'('+term+')\n', capture_output=True, text=True)
        log = job.stdout + job.stderr
        if expected is None:
            assert job.returncode == 0 and not log, log
        else:
            assert job.returncode == 1 and 'Application type mismatch' in log, log
            assert expected in log and 'Correct (mix direct inverted direct)' in log, log
        print('Evidence:', term, 'accepted' if expected is None else 'refused')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('Checking experimental evidence requires Python assertions')
    if len(sys.argv) != 2:
        raise SystemExit('usage: xor_controls.py RESULT_FILE')
    with open(sys.argv[1]) as f:
        compare(f)
    evidence()
