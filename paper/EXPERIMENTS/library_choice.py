"""Check the switching predictions independently with finite operation tables.

    python3 paper/EXPERIMENTS/library_choice.py

A state is an index. A row of the update table gives the next state for
each input. There is no conversion when the next call uses another table.
"""
from itertools import combinations, product
from math import comb
import sys
from typing import NamedTuple


class Library(NamedTuple):
    start: int
    update: tuple[tuple[int, ...], ...]
    query: tuple[int, ...]


def reachable(group):
    """Close the initial pairs under every update, checking all possible readers."""
    seen = {(p.start, 0) for p in group}
    work = list(seen)
    while work:
        s, x = work.pop()
        for p in group:
            if p.query[s] != x:
                return None
            for b, t in enumerate(p.update[s]):
                pair = (t, x ^ b)
                if pair not in seen:
                    seen.add(pair)
                    work.append(pair)
    return seen


def fits(p, relation):
    return ((p.start, 0) in relation and
            all(p.query[s] == x and all((t, x ^ b) in relation for b, t in enumerate(p.update[s]))
                for s, x in relation))


def probes(p, q):
    """Ask p about q's start, ask q about p's update, then ask p about q's update."""
    if p.query[q.start] != 0:
        return False
    for x, s in enumerate(p.update[p.start]):
        if q.query[s] != x:
            return False
        for b, t in enumerate(q.update[s]):
            if p.query[t] != x ^ b:
                return False
    return True


def bit(states):
    indices = range(states)
    rows = list(product(indices, repeat=2))
    tables = product(indices, product(rows, repeat=states), product(range(2), repeat=states))
    libraries = [Library(*t) for t in tables]
    assert len(libraries) == states * states**(2*states) * 2**states

    # Include even the relations that give a state two different meanings.
    pairs = list(product(indices, range(2)))
    classes = {}
    for n in range(len(pairs)+1):
        for subset in combinations(pairs, n):
            relation = frozenset(subset)
            members = tuple(p for p in libraries if fits(p, relation))
            if members:
                classes[relation] = members
    assert len(set(classes.values())) == len(classes)
    allowed = {p: {r for r, group in classes.items() if p in group} for p in libraries}
    good = [p for p in libraries if reachable((p,)) is not None]
    assert good == [p for p in libraries if allowed[p]]
    print('states', states, 'tables', len(libraries), 'correct', len(good), 'classes', len(classes))

    # Check every pair and triple of distinct correct operation tables.
    safe = set()
    for size in (2, 3):
        passed = total = 0
        for group in combinations(good, size):
            result = reachable(group) is not None
            assert result == bool(set.intersection(*(allowed[p] for p in group)))
            if size == 2 and result:
                safe.add(group)
            if size == 3:
                assert result == all(pair in safe for pair in combinations(group, 2))
            passed += result
            total += 1
        assert total == comb(len(good), size)
        print('  group size', size, 'pass', passed, 'of', total)

    # Try each admission against the complete class, not just one partner.
    refused = 0
    for r, group in classes.items():
        assert reachable(group) == r
        for q in libraries:
            member = q in group
            assert (reachable(group+(q,)) is not None) == member
            assert all(probes(p, q) for p in group) == member
            refused += not member
    print('  admissions', len(libraries)*len(classes), 'refused', refused)


def chain(width, spare):
    if spare == 0:
        step = tuple(tuple(s ^ b for b in range(width)) for s in range(width))
        return [Library(k, step, tuple(s ^ k for s in range(width))) for k in (0, width-1)]
    states = range(width+spare)
    result = []
    for i in range(spare+1):
        # All markers represent zero. Only the last reader makes a mistake.
        query = [s if s < width else 0 for s in states]
        table = [[x ^ b for b in range(width)] for x in query]
        if 0 < i < spare:
            table[width+i-1][0] = width+i
        if i == spare:
            query[-1] = 1
        result.append(Library(width if i == 0 else 0, tuple(map(tuple, table)), tuple(query)))
    return result


def markers(width):
    for spare in range(9):
        group = chain(width, spare)
        assert len(group) == max(2, spare+1) and reachable(group) is None
        for i in range(len(group)):
            assert reachable(group[:i]+group[i+1:]) is not None
        state = group[0].start
        for p in group[1:-1]:
            state = p.update[state][0]
        answer = group[-1].query[state]
        assert answer == (1 if spare else width-1)
        print('values', width, 'extra states', spare, 'single omissions pass', len(group),
              'full group expected 0 got', answer)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    for n in (2, 3):
        bit(n)
    for width in (2, 256):
        markers(width)
