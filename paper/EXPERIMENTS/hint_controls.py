"""Finite cross-check of the UTF-8 handover bounds from the byte table.

    python3 paper/EXPERIMENTS/hint_controls.py UTF8_LOG HINT_LOG

The two transcripts come from Utf8Transfer.lean and Utf8Hints.lean.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import re
import sys

from utf8_controls import PHASES, read_table


def solvable(steps):
    # Can one session tell all members of a set apart? Start with trivial
    # decisions, then add only sets with a finite winning continuation.
    subsets = [frozenset(s) for n in range(10) for s in combinations(range(9), n)]
    won = {s for s in subsets if len(s) <= 1}
    before = 0
    while before != len(won):
        before = len(won)
        for s in subsets:
            if s in won:
                continue
            if 0 in s and s-{0} in won:  # ask: only phase zero says yes
                won.add(s)
                continue
            for col in steps:
                after = frozenset(col[i] for i in s)
                if len(after) == len(s) and after in won:
                    won.add(s)  # feed: no two candidates have merged
                    break
    return won


def partitions(labels=()):
    # Number each block at its first occurrence, counting it only once.
    if len(labels) == 9:
        yield labels
    else:
        for label in range(max(labels, default=-1)+2):
            yield from partitions((*labels, label))


def groups(labels):
    cells = defaultdict(set)
    for i, key in enumerate(labels):
        cells[key].add(i)
    return [frozenset(s) for s in cells.values()]


def enumerate_hints(steps, won):
    all_hints, ask, probe, online = Counter(), Counter(), Counter(), Counter()
    for labels in partitions():
        blocks = groups(labels)
        n = len(blocks)
        all_hints[n] += 1
        if len(set(labels[1:])) == 8:
            ask[n] += 1
        if all(s in won for s in blocks):
            probe[n] += 1
        if all(len({labels[c[i]] for i in s}) == 1 for c in steps for s in blocks):
            online[n] += 1
    assert sum(all_hints.values()) == 21147
    assert min(ask) == 8 and min(probe) == 3 and online == {1: 1, 9: 1}
    print('partitions', sum(all_hints.values()), 'query only', sorted(ask.items()),
          'one session', sorted(probe.items()), 'running', sorted(online.items()))


def compare(table, won, lines):
    with Path(__file__).with_name('Utf8Hints.lean').open(encoding='utf-8') as src:
        names = re.findall(r'^#print axioms (Utf8\.\w+)$', src.read(), re.M)
    assert len(names) == len(set(names)) == 17 and 'Utf8.failed_cost' in names
    for name in names:
        assert next(lines).strip() == f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    by_phase = defaultdict(set)
    tags = []
    for i, (name, line) in enumerate(zip(PHASES, lines, strict=True)):
        label, memo, group, triples = line.split()
        assert label == 'Utf8.Phase.'+name and int(memo) == max(1, i)
        assert group == ('000', '012', '000', '000', '000', '111', '222', '111', '222')[i]
        tags.append(group)
        assert len(triples) == 3*256
        for byte, after in enumerate(table[i]):
            mark = 1 if byte in (0xe0, 0xf0) else 2 if byte in (0xed, 0xf4) else 0
            retained, result, refreshed = map(int, triples[3*byte:3*byte+3])
            assert (retained, result, refreshed) == (mark, after, mark if i == 0 else 0)
            by_phase[after].add(mark)
    for policy in zip(*tags, strict=True):
        assert all(s in won for s in groups(policy))
    assert by_phase[1] == {0, 1, 2}
    assert all(labels == {int(tags[i][0])} for i, labels in by_phase.items() if i != 1)
    print('last byte and pre-feed query', len(table)*256, 'transitions')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('Checking experimental evidence requires Python assertions')
    if len(sys.argv) != 3:
        raise SystemExit('usage: hint_controls.py UTF8_LOG HINT_LOG')
    with open(sys.argv[1], encoding='utf-8') as source:
        table = read_table(source)
    steps = set(zip(*table, strict=True))
    won = solvable(steps)
    print('input classes', len(steps), 'winning sets', len(won))
    enumerate_hints(steps, won)
    with open(sys.argv[2], encoding='utf-8') as hints:
        compare(table, won, hints)
