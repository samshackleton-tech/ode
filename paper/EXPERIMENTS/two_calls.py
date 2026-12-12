"""Finite controls for TwoCalls.lean. Use only the standard library."""
from collections import Counter
from itertools import product
import sys


def call(k, x, w):
    low = w - 1
    return (x + ((k*x) & low)) & low


def probes(bits):
    w = 1 << bits
    a, b = w//4, w//2
    answers, commission = {}, []
    doubled = list(range(0, w, 2))
    goal = [4*x for x in range(a)]
    for k in range(w):
        values = [call(k, x, w) for x in range(w)]
        if values[:b] == doubled:
            commission.append(k)
        # Include the second application even when the argument is too large.
        if [values[values[x]] for x in range(a)] == goal:
            answers[k] = [v < b for v in values[:a]]
    assert list(answers) == [k for k in range(w) if (k+1) % a in (2, a-2)]
    assert [k for k in answers if all(answers[k])] == commission == [1]
    pairs = Counter(sum(row[x] and row[y] for row in answers.values())
                    for x, y in product(range(a), repeat=2))
    replies = {tuple(row[1:4]) for row in answers.values()}
    assert sum(pairs.values()) == a*a
    if bits == 4:
        assert len(answers) == 4 and min(pairs) == 1
    else:
        assert len(answers) == 8 and min(pairs) > 1
        assert replies == set(product([False, True], repeat=3))
    print('bits', bits, 'arguments', w*a, 'answers', len(answers),
          'pairs by number still possible', sorted(pairs.items()))


def lift():
    """Extend candidates one bit at a time. Here the filter tests only input 1."""
    keys = list(range(16))
    for bits in range(4, 65):
        w = 1 << bits
        if bits > 4:
            keys = keys + [k+w//2 for k in keys]
        keys = [k for k in keys if call(k, call(k, 1, w), w) == 4]
        assert len(keys) == (4 if bits == 4 else 8)
    a, b = w//4, w//2
    assert keys == [1, a-3, a+1, b-3, b+1, 3*a-3, 3*a+1, w-3]
    seen = set()
    for k in keys:
        for x in (0, 1, 2, 3, a-1):
            assert call(k, call(k, x, w), w) == 4*x
        reply = ''.join('Y' if call(k, x, w) < b else 'N' for x in (1, 2, 3))
        assert (reply == 'YYY') == (k == 1)
        seen.add(reply)
        print('64-bit coefficient', k, reply)
    assert len(seen) == 8


def relations(w):
    """Each row gives all possible results on one argument. Assign rows in order."""
    a, b = w//4, w//2
    rows = [tuple(i for i in range(w) if mask & (1 << i)) for mask in range(1, 1 << w)]
    sufficient = set()
    failed = 0

    def search(part):
        nonlocal failed
        for x, first in enumerate(part[:a]):
            for y in first:
                if y >= b or (y < len(part) and part[y] != (4*x,)):
                    # The assigned rows alone exhibit a bad choice. Count all completions.
                    failed += len(rows)**(b-len(part))
                    return
        if len(part) == b:
            sufficient.add(part)
            return
        for row in rows:
            search(part+(row,))

    search(())
    assert len(sufficient)+failed == (2**w-1)**b
    containing = {r for r in sufficient if all(2*x in r[x] for x in range(b))}
    predicted = [((2*x,),) if x < a or x % 2 == 0 else [row for row in rows if 2*x in row]
                 for x in range(b)]
    assert containing == set(product(*predicted))

    def union(tables):
        return tuple(tuple(sorted({v for r in tables for v in r[x]})) for x in range(b))

    assert union(containing) in sufficient and union(sufficient) not in sufficient
    good, interchangeable, failures = 0, 0, Counter()
    for f in product(range(w), repeat=b):
        valid = all(f[x] < b and f[f[x]] == 4*x for x in range(a))
        assert valid == (tuple((v,) for v in f) in sufficient)
        first = all(f[x] < b and 2*f[x] == 4*x for x in range(a))
        second = all(f[2*x] == 4*x for x in range(a))
        assert (first and second) == all(f[x] == 2*x for x in range(b) if x < a or x % 2 == 0)
        if first and second:
            assert valid
            interchangeable += 1
        if valid:
            good += 1
            if any(f[2*x] != 4*x and 2*f[x] != 4*x for x in range(1, a)):
                failures[sum(f[x] != 2*x for x in range(b))] += 1
    if w == 8:
        assert min(failures) == 3 and ((0,), (3,), (0,), (4,)) in sufficient
    print('words', w, 'relations', (2**w-1)**b, 'sufficient', len(sufficient),
          'including doubling', len(containing), 'functions', w**b, 'sufficient', good,
          'fit either position', interchangeable, 'both replacements fail by distance', sorted(failures.items()))


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('These comparisons require Python assertions')
    for width in range(4, 11):
        probes(width)
    lift()
    relations(4)
    relations(8)
