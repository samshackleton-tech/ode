"""Compare service-call observations with the frozen transition table.

    python3 paper/EXPERIMENTS/action_controls.py UTF8_LOG ACTIONS_LOG
"""
from collections import Counter, defaultdict
from itertools import product
import sys

from utf8_controls import read_table


def compare(table, lines):
    for name in ('counts', 'equal_reply', 'kinds_only', 'exposed', 'visible_cost',
                 'keep_phase', 'prepare', 'constant_path'):
        group = 'propext' if name == 'equal_reply' else 'propext, Classical.choice, Quot.sound'
        assert next(lines).strip() == f"'Utf8.{name}' depends on axioms: [{group}]"
    low = 'Q,128,Q,128,Q,128,Q'
    short = '160,128,Q,128,Q'
    long = 'Q,160,Q,128,Q,128,Q'
    counts = Counter()
    observations = defaultdict(set)
    for (q, b), line in zip(product(range(9), range(256)), lines, strict=True):
        i, byte, m1, old, m2, padded, m3, fixed = line.split()
        assert (int(i), int(byte)) == (q, b)
        final = table[q][b]
        assert int(m1) == int(m2) == int(m3) == final
        upper = b in (0xe0, 0xf0)
        assert old == (short if upper else low)
        assert padded == (long if upper else low)
        assert fixed == low
        for variant, cmd in enumerate((old, padded, fixed)):
            observations[variant, final].add(cmd)
            counts[variant, len(cmd.split(','))] += 1
    # Does one and the same future ever give multiple interactions?
    split = [sorted(q for q in range(9) if len(observations[k, q]) > 1) for k in range(3)]
    assert split == [[1], [1], []]
    print('observations by method and length', sorted(counts.items()))
    print('distinct interactions at failure', [len(observations[k, 1]) for k in range(3)])
    # Check all possible first test bytes, not just the ones chosen above.
    failed, e0, ed = [table[0][b] for b in (0x80, 0xe0, 0xed)]
    works = [{b for b in range(256) if table[q][b] != table[failed][b]} for q in (e0, ed)]
    assert works == [set(range(0xa0, 0xc0)), set(range(0x80, 0xa0))]
    assert works[0].isdisjoint(works[1])
    print('first byte choices', *map(len, works))


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('Checking experimental evidence requires Python assertions')
    if len(sys.argv) != 3:
        raise SystemExit('usage: action_controls.py UTF8_LOG ACTIONS_LOG')
    with open(sys.argv[1], encoding='utf-8') as source:
        table = read_table(source)
    with open(sys.argv[2], encoding='utf-8') as actions:
        compare(table, actions)
