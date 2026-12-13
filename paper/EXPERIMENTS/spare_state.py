"""Test one-bit checksum agreements from final replies alone.

A table may leave any cell blank. Keep every table giving the right
answer on all triples. Check each proposed test set against all of them.
"""
from collections import Counter
from itertools import product
import sys

from one_observation import BITS, agrees, answer
from common_steps import covers

MESSAGES = [xs for n in range(1,6) for xs in product(BITS, repeat=n)]


def tables():
    for rows in product((0,1,2,None), repeat=8):
        for query in product((0,1,None), repeat=3):
            yield rows[:2], rows[2:], query


def classify():
    seen = 0
    alive = 0
    good = 0
    groups = Counter()
    masks = dict.fromkeys(MESSAGES, 0)
    for p in tables():
        seen += 1
        if not covers(p):
            continue
        i = 1 << alive
        alive += 1
        start, feed, readout = p
        works = agrees(*p)
        if works:
            good |= i
        k = answer(*p, 0, 0)
        assert k in BITS
        singles = [answer(*p, a) for a in BITS]
        misses = [y for x,y in enumerate(singles) if y != x]
        assert len(misses) <= 1
        first = 'good' if not misses else 'missing' if misses[0] is None else 'wrong'
        total = all(None not in part for part in p)
        groups[total, first, k] += 1
        if not misses:
            # Relabel each feed input by XOR with k and check every reachable pair.
            relabel = tuple(feed[j ^ k] for j in range(len(feed)))
            assert agrees(start, relabel, readout)
        for xs in MESSAGES:
            y = answer(*p, *xs)
            expected = sum(xs)%2
            if y == expected:
                masks[xs] |= i
            if len(xs) == 2 or not misses:
                assert y == (expected if len(xs)%2 else expected ^ k)
            if not len(xs)%2:
                assert (not misses and y == expected) == works
    assert seen == 4**8 * 3**3 and alive == 792 and good.bit_count() == 360
    print('tables', seen, 'pass triples', alive, 'all lengths', good.bit_count())
    for total in (True,False):
        expected = (180,0,24) if total else (180,12,0)
        for kind, count in zip(('good','missing','wrong'), expected, strict=True):
            row = tuple(groups[total,kind,k] for k in BITS)
            assert row == (count,count)
            print('total' if total else 'partial', 'immediate', kind, 'by offset', *row)
    return (1 << alive)-1, good, masks


def subsets(all_tables, good, masks):
    # Bits 0 and 1 record the two singleton tests. Bit 2 records the
    # presence of an even length. Group subsets by those bits and by the
    # actual tables they still admit, with and without the next test.
    counts = Counter({(0, all_tables): 1})
    for xs, passes in masks.items():
        flag = 1 << xs[0] if len(xs) == 1 else 0 if len(xs)%2 else 4
        add = Counter()
        for (flags, live), n in counts.items():
            add[flags | flag, live & passes] += n
        counts.update(add)
    enough = 0
    for (flags, live), n in counts.items():
        assert (flags == 7) == (live == good)
        if live == good:
            enough += n
    even = sum(len(xs)%2 == 0 for xs in masks)
    assert len(masks) == 62 and even == 20 and len(counts) == 38
    assert sum(counts.values()) == 2**len(masks)
    assert enough == (2**even-1)*2**(len(masks)-even-2)
    print('messages', len(masks), 'subsets', sum(counts.values()), 'groups', len(counts),
          'sufficient', enough)
    needed = [(0,), (1,), (0,0)]
    for omit in needed:
        live = all_tables
        for xs in needed:
            if xs != omit:
                live &= masks[xs]
        assert good & live == good
        assert live.bit_count() == good.bit_count() + (18 if len(omit) == 1 else 360)
        print('omitting', omit, 'admits', live.bit_count()-good.bit_count(), 'more')


def exceptions():
    revisit = ((2,1),(0,2,1,0,0,1),(0,1,1))
    assert covers(revisit) and not agrees(*revisit)
    assert answer(*revisit, 0) == 1 and answer(*revisit, 0,0,1,0) == 0
    assert all(answer(*revisit, a,b) == a^b for a,b in product(BITS, repeat=2))
    for a,b in product(BITS, repeat=2):
        # States 2 and 3 remember the selected prefix and the exact pair.
        start = tuple(2 if x == a else x for x in BITS)
        feed = (0,1,1,0) + tuple(3 if x == b else a^x for x in BITS) + (a^b,a^b^1)
        q = (start,feed,(0,1,a,a^b^1))
        assert covers(q) and not agrees(*q)
        assert [xs for xs in MESSAGES if answer(*q, *xs) != sum(xs)%2] == [(a,b)]
    print('revisit and four prescribed exceptions agree')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('this experiment requires assertions')
    subsets(*classify())
    exceptions()
