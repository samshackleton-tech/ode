"""Exhaust the partial one-bit tables, comparing the four equations
with actual reachability. Use None for no result, not a storage value.
"""
from collections import Counter
from itertools import product
import sys

from one_observation import BITS, agrees

A, B, C, D = 1, 2, 4, 8
ALL = A | B | C | D


def get(table, s):
    return None if s is None else table[s]


def checks(first, start, feed, read, g):
    keep = all(get(g, s) == s for s in start)
    update = closed = True
    for u in g:
        if u is None:
            continue  # Both sides have no value for this input.
        x = read[u]
        for b in BITS:
            v = feed[2*u+b]
            want = None if x is None else x ^ b
            update &= get(read, v) == want
            closed &= get(g, v) == v
    return ((A if first else 0) | (B if keep else 0) |
            (C if update else 0) | (D if closed else 0))


def reached(start, feed):
    pending = list(start)
    seen = set()
    while pending:
        s = pending.pop()
        if s not in seen:
            assert s is not None
            seen.add(s)
            pending.extend(feed[2*s:2*s+2])
    return seen


def name(mask):
    return ''.join(s for i,s in enumerate('ABCD') if mask & (1<<i)) or '-'


def choices(n):
    states = tuple(range(n))
    entries = (*states,None)
    maps = list(product(entries, repeat=n))
    idem = [g for g in maps if None not in g and all(g[u] == u for u in g)]
    shapes, pairs = Counter(), Counter()
    count = whole = skip = passed = 0
    # First and second flags: total library, total map. A witness count
    # records all successful maps and then just the total ones.
    hist, binding = Counter(), Counter()
    for row in product(entries, repeat=2+2*n):
        start, feed = row[:2], row[2:]
        for read in product((*BITS,None), repeat=n):
            total = None not in row and None not in read
            first = all(get(read,start[b]) == b for b in BITS)
            good = agrees(start, feed, read)
            count += 1
            whole += total
            skip += not first
            passed += good
            # After failure of A only the omission study needs maps.
            candidates = maps if first else (idem if total else ())
            valid = set()
            for g in candidates:
                mask = checks(first,start,feed,read,g)
                if total and g in idem:
                    pairs[mask,good] += 1
                if mask == ALL:
                    valid.add(g)
            assert bool(valid) == good
            if not good:
                continue
            live = reached(start,feed)
            least = tuple(s if s in live else None for s in states)
            reset = tuple(get(start,x) for x in read)
            assert least in valid
            assert (reset in valid) == (live == set(start))
            assert reset in valid or states in valid
            assert any(None not in g and all((g[s] == s) == (s in live) for s in states)
                       for g in valid)
            for g in valid:
                assert all(g[s] == s for s in live)
                assert all(u is None or g[u] == u for u in g)
            if n == 2:
                assert valid == {states}
            else:
                for g in maps:
                    if g != states:
                        fixes = all(g[s] == s for s in live)
                        into = all(u is None or u in live for u in g)
                        assert (g in valid) == (fixes and into)
            shapes[total,reset in valid,states in valid] += 1
            hist[len(valid),sum(None not in g for g in valid)] += 1
            for g in valid:
                binding[total,None not in g] += 1

    tables = (n+1)**(2+2*n)*3**n
    assert count == tables
    assert whole == n**(2+2*n)*2**n
    assert sum(pairs.values()) == whole*len(idem)
    assert passed == sum(shapes.values()) == sum(hist.values())

    if n == 2:
        assert skip == 6399 and passed == 2
        assert hist == {(1,1): 2} and binding == {(True,True): 2}
        assert shapes == {(True,True,True): 2}
    else:
        assert skip == 1695744 and passed == 360
        assert hist == {(1,1): 72, (3,2): 240, (4,3): 48}
        assert binding == {(False,False): 180, (False,True): 384,
                           (True,False): 108, (True,True): 312}
        assert shapes == {(False,True,False): 156, (False,True,True): 24,
                          (True,False,True): 72, (True,True,False): 84, (True,True,True): 24}
    # All sixteen subsets, indexed by A=1, B=2, C=4, D=8. Count pairs
    # of a total library and a total idempotent map that pass the subset.
    expected = {
        2: ([6,6,2,2,6,6,2,2,2,2,2,2,2,2,2,2],
            [762,90,382,30,66,12,22,0,382,46,286,30,6,0,6,0]),
        3: ([1800,1800,540,540,1296,1296,456,456,456,456,396,396,360,360,312,312],
            [523080,85680,209412,25704,37044,7224,8076,504,131736,21576,81684,11808,
             2016,168,984,0]),
    }
    print('states',n,'tables',tables,'total',whole,'failed A',skip,'correct',passed)
    print('maps',len(maps),'total idempotent',len(idem))
    for label,counts in [('choices',shapes), ('witness counts',hist), ('bindings',binding)]:
        print(label,sorted(counts.items()))
    print('request correct incorrect')
    enough = []
    assert [name(i) for i in (A,B,C,D)] == list('ABCD')
    for ask in range(ALL+1):
        hits = [sum(k for (mask,g),k in pairs.items() if g == ok and mask & ask == ask)
                for ok in (True,False)]
        assert hits == [column[ask] for column in expected[n]]
        print(name(ask),*hits)
        if hits[1] == 0:
            enough.append(name(ask))
    assert binding[True,True] == pairs[ALL,True]
    assert enough == (['ABC','ACD','ABCD'] if n == 2 else ['ABCD'])


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('run with assertions')
    for size in (2,3):
        choices(size)
