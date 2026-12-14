"""Ask the Ode evaluator about every small partial table.

Parse the individual indicators, then build sums of products in the
same expression format. No verifier decisions or library calls.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'kcheck'))
import ode


def indicators(n):
    return [ode.Parser(f'((s + {n-i}) / {n}) - ((s + {n-1-i}) / {n})').expr()
            for i in range(n)]


def encode(table, basis):
    total = ('num', 0)
    for i in reversed(range(len(table))):
        coefficient = 0 if table[i] is None else table[i] + 1
        term = ('bin', '*', ('num', coefficient), basis[i])
        total = ('bin', '+', term, total)
    return ('bin', '-', total, ('num', 1))


def result(spec, numbers, expr, s):
    env = {'s': s}
    try:
        v = spec.eval(numbers, expr, env)
    except ode.Err as err:
        if str(err) != '0 - 1: a number below zero':
            raise
        # Only the outer subtraction may fail.
        assert spec.eval(numbers, expr[2], env) == 0
        return None
    assert type(v) is int and v >= 0
    return v


def check(n):
    spec, numbers = ode.Spec(''), ode.Numbers()
    basis = indicators(n)
    for i, expr in enumerate(basis):
        for s in range(n):
            assert result(spec, numbers, expr, s) == int(s == i)
    sets = Counter()
    projections = Counter()
    entries = Counter()
    total = 0
    for table in product((*range(n), None), repeat=n):
        expr = encode(table, basis)
        values = tuple(result(spec, numbers, expr, s) for s in range(n))
        assert values == table
        fixed = tuple(i for i, v in enumerate(values) if v == i)
        sets[fixed] += 1
        image = {v for v in values if v is not None}
        stable = all(table[v] == v for v in image)
        assert stable == image.issubset(fixed)
        if stable:
            projections[fixed] += 1
        entries.update(values)
        total += None not in values
    # For any prescribed set of fixed points, each other input can
    # be missing or map to any of the n-1 states other than itself.
    assert len(sets) == 2**n
    assert all(count == n**(n-len(fixed)) for fixed, count in sets.items())
    # Applying the map twice gives the same result exactly when
    # each defined result is a fixed point. Absence is still allowed.
    for fixed in sets:
        assert projections[fixed] == (1+len(fixed))**(n-len(fixed))
    assert sum(sets.values()) == (n+1)**n and total == n**n
    assert all(entries[v] == n*(n+1)**(n-1) for v in (*range(n), None))
    print(n, sum(sets.values()), total, len(sets), sum(entries.values()), entries[None],
          sum(projections.values()))


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('run with assertions')
    print('states tables total fixed-sets entries missing projections')
    for size in range(1, 7):
        check(size)
