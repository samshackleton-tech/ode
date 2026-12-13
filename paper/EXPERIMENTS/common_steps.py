"""Compare complete conversations with the intersection of operation tables.

For a one-bit checksum and n storage values each cell can also be absent.
A readout *during* the two feeds is not part of the conversation.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
import sys

from one_observation import BITS, TRIPLES, agrees, answer


def paths(start, feed, readout):
    log = []
    for a,b,c in TRIPLES:
        x = start[a]
        if x is None:
            return None
        y = feed[2*x+b]
        if y is None:
            return None
        z = feed[2*y+c]
        if z is None or readout[z] != (a+b+c)%2:
            return None
        log.append((x,y,z,readout[z]))
    return tuple(log)


def common(p, q):
    return tuple(tuple(a if a == b else None for a,b in zip(u,v,strict=True))
                 for u,v in zip(p,q,strict=True))


def covers(p):
    return all(answer(*p, a, b, c) == a^b^c for a,b,c in TRIPLES)


def check(n):
    valid = {}
    count = 0
    for rows in product((*range(n), None), repeat=2+2*n):
        for readout in product((*BITS, None), repeat=n):
            count += 1
            p = rows[:2], rows[2:], readout
            log = paths(*p)
            assert (log is not None) == covers(p)
            if log is not None:
                valid[p] = log
    assert count == (n+1)**(2+2*n) * 3**n
    assert len(valid) == {2: 4, 3: 792}[n]
    groups = Counter(valid.values())
    works = {p: agrees(*p) for p in valid}
    extra = {p: answer(*p, 0, 0) for p in valid}
    assert all(v in BITS for v in extra.values())
    pairs = matching = different_law = different_answer = 0
    for p,q in combinations_with_replacement(valid, 2):
        pairs += 1
        same = valid[p] == valid[q]
        assert covers(common(p,q)) == same
        if n == 2:
            assert same == (p == q)
        if same and p != q:
            matching += 1
            different_law += works[p] != works[q]
            different_answer += extra[p] != extra[q]
    assert matching == sum(size*(size-1)//2 for size in groups.values())
    assert pairs == len(valid)*(len(valid)+1)//2
    sizes = Counter(groups.values())
    assert sizes == ({1: 4} if n == 2 else {1: 144, 3: 24, 48: 12})
    assert different_answer == 0
    assert different_law == (0 if n == 2 else 24)
    print(n, 'states,', count, 'tables,', len(valid), 'pass,', len(groups), 'different logs')
    print(pairs, 'pairs including self,', matching, 'distinct pairs with same log')
    print('of those:', different_law, 'differ on law,', different_answer, 'on extra answer')
    print('group sizes', sorted(sizes.items()))


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('this experiment requires assertions')
    for n in (2,3):
        check(n)
