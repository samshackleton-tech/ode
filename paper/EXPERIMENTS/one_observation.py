"""Enumerate deterministic partial operations on one input bit.

This independent calculation uses no representation relation as input.
Missing table cells contain None; a wrong bit is a different outcome.
"""
from collections import Counter
from itertools import product
import sys

BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))


def answer(start, feed, query, a, *more):
    state = start[a]
    for b in more:
        if state is None:
            return None
        state = feed[2*state+b]
    return None if state is None else query[state]


def agrees(start, feed, query):
    """Explore all reachable pairs of a storage value and a checksum."""
    pending, seen = list(zip(start, BITS)), set()
    while pending:
        s, x = pending.pop()
        if (s,x) in seen:
            continue
        if s is None or query[s] != x:
            return False
        seen.add((s,x))
        for b in BITS:
            pending.append((feed[2*s+b], x^b))
    return True


def endpoints(start, feed):
    """Propagate required replies through two feeds, keeping absent paths."""
    pairs = set(zip(start, BITS))
    for _ in range(2):
        pairs = {(None if s is None else feed[2*s+b], (x+b)%2)
                 for s,x in pairs for b in BITS}
    return pairs


def classify(n):
    states = tuple(range(n))
    kinds = Counter()
    joint = Counter()
    passed = Counter()
    gap = Counter()
    for entries in product((*states,None), repeat=2+2*n):
        start, feed = entries[:2], entries[2:]
        ends = endpoints(start, feed)
        for query in product((0,1,None), repeat=n):
            total = None not in entries and None not in query
            missing = wrong = False
            for a,b,c in TRIPLES:
                r = answer(start,feed,query,a,b,c)
                if r is None:
                    missing = True
                elif r != a^b^c:
                    wrong = True
            # A path with no reply and a path with the wrong bit may coexist.
            assert missing == any(s is None or query[s] is None for s,x in ends)
            assert wrong == any(s is not None and query[s] == 1-x for s,x in ends)
            kinds[total, missing, wrong] += 1
            works = agrees(start,feed,query)
            if works:
                joint[total] += 1
                assert not missing and not wrong
            if missing or wrong:
                continue
            k = answer(start,feed,query,0,0)
            passed[total,k,works] += 1
            # A shortest bad history need not revisit a (state,checksum) pair.
            witness = next((length for length in range(1, 2*n+2)
                            if any(answer(start,feed,query,*xs) != sum(xs)%2
                                   for xs in product(BITS,repeat=length))), None)
            assert works == (witness is None)
            if k == 0 and not works:
                gap[total,witness] += 1
            if n == 2:
                assert total and k in BITS and works == (k == 0)
                for x in BITS:
                    assert query[start[x]] == x and start[query[x]] == x
                    for b in BITS:
                        assert query[feed[2*x+b]] == query[x]^b^k
    assert sum(kinds.values()) == (n+1)**(2+2*n) * 3**n
    assert sum(v for (t,_,_),v in kinds.items() if t) == n**(2+2*n) * 2**n
    print('states', n, 'tables', sum(kinds.values()), 'joint', sum(joint.values()))
    rows = {2: ((4,252,0,0), (0,92,3389,2824)),
            3: ((408,52080,0,0), (384,46992,683040,986568))}
    for total, expected in zip((True,False), rows[n]):
        row = tuple(kinds[total,m,w] for m,w in product((False,True),repeat=2))
        assert row == expected, row
        print('  total' if total else '  partial', 'good, wrong, missing, both', *row)
        print('    joint', joint[total], 'yes/no by extra answer 0, 1, missing',
              *(f'{passed[total,k,True]}/{passed[total,k,False]}' for k in (0,1,None)))
    good = sum(passed.values())
    zeros = sum(v for (t,k,w),v in passed.items() if k == 0)
    print('  triples', good, 'answer zero', zeros, 'false positives', sum(gap.values()))
    assert (good, zeros, sum(joint.values())) == {2: (4,2,2), 3: (792,396,360)}[n]
    expected = {} if n == 2 else {(True,1): 24, (False,1): 12}
    assert dict(gap) == expected, gap


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('this experiment requires assertions')
    for n in (2,3):
        classify(n)
