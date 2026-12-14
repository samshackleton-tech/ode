"""Evaluate the addition and remainder chains on the same small tables."""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from state_term import ode, result


def chain(row):
    n = len(row)
    expr = ('bin', '+', ('name', 's'), ('num', n+1))
    for i in reversed(range(n)):
        t, r = n+1+i, row[i]
        for op, k in [('+', t-r), ('%', 2*t-r), ('+', r), ('%', t)]:
            expr = ('bin', op, expr, ('num', k))
    return expr


def shape(expr, n):
    ops = 0
    largest = 0
    while expr[0] == 'bin':
        _, op, expr, right = expr
        assert op in ('+', '%') and right[0] == 'num'
        k = right[1]
        assert 0 <= k <= 4*n and (op == '+' or k > 0)
        largest = max(largest, k)
        ops += 1
    assert expr == ('name','s') and ops == 4*n+1
    return largest


def check(n):
    spec, numbers = ode.Spec(''), ode.Numbers()
    count = total = missing = largest = 0
    for row in product(range(n+1), repeat=n):
        expr = chain(row)
        largest = max(largest, shape(expr, n))
        # First use the output directly. Rows avoiding the value n
        # cover all total maps of the state space to itself.
        direct = tuple(result(spec, numbers, expr, s) for s in range(n))
        assert direct == row
        total += n not in direct
        # With one final subtraction the same rows cover every partial
        # map, including the map without a value anywhere.
        extended = ('bin', '-', expr, ('num', 1))
        values = tuple(result(spec, numbers, extended, s) for s in range(n))
        assert values == tuple(r-1 if r else None for r in row)
        missing += values.count(None)
        count += 1
    assert count == (n+1)**n and total == n**n
    assert largest == 4*n and missing == n*(n+1)**(n-1)
    print(n, count, total, missing, largest)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('run with assertions')
    print('states rows total missing largest-literal')
    for size in range(1, 7):
        check(size)
