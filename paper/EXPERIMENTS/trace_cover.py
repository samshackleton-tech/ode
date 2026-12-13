"""Compare the inference in TraceCover.lean with finite truth tables."""
from itertools import product
import sys


def partitions(n, prefix=()):
    """Give each view a number when it first appears."""
    if len(prefix) == n:
        yield prefix
    else:
        for v in range(max(prefix, default=-1) + 2):
            yield from partitions(n, prefix + (v,))


def law(domain, view, ok, obs, *, require_run=True):
    for x in domain:
        if x not in ok or (require_run and not obs[x]):
            return False
        for y in domain:
            if view[x] == view[y]:
                for a in obs[x]:
                    for b in obs[y]:
                        if a != b:
                            return False
    return True


def truth_table(domains, view):
    # Bit j says that assignment j satisfies the law on this domain.
    table = dict.fromkeys(domains, 0)
    choices = ((), (0,), (1,), (0, 1))
    assignments = product(domains, product(choices, repeat=len(view)))
    for j, (ok, obs) in enumerate(assignments):
        for domain in domains:
            if law(domain, view, ok, obs):
                table[domain] |= 1 << j
    return table


def connected(cases, view):
    for start, v in enumerate(view):
        reached = set()
        todo = [start]
        while todo:
            x = todo.pop()
            for case in cases:
                if x in case:
                    for y in case:
                        if y not in reached and view[y] == v:
                            reached.add(y)
                            todo.append(y)
        if any(w == v and i not in reached for i, w in enumerate(view)):
            return False
    return True


def bridge(a, b, view):
    def views(domain):
        return {view[x] for x in domain}
    return len(a | b) == len(view) and views(a) & views(b) == views(a & b)


def controls():
    full = frozenset(range(3))
    low, high = full - {2}, full - {0}
    same = (0, 0, 0)
    trials = [
        ('missing', (low, low), same, low, ((0,), (0,), (0,))),
        ('disjoint', (low, full - low), same, full, ((0,), (0,), (1,))),
        ('placement', (low, high), (0, 1, 0), full, ((0,), (0,), (1,))),
        ('no run', (low, high), same, full, ((0,), (), (1,))),
    ]
    for name, cases, view, ok, obs in trials:
        missing_run = name == 'no run'
        assert connected(cases, view) == missing_run
        assert all(law(c, view, ok, obs, require_run=False) for c in cases)
        assert not law(full, view, ok, obs, require_run=False)
        assert all(law(c, view, ok, obs) for c in cases) != missing_run
        print(name, 'counterexample')


def subsets(n):
    return [frozenset(i for i in range(n) if mask >> i & 1)
            for mask in range(1 << n)]


def length_pairs(n):
    """Test LengthCases.criterion and the need for at least three lengths."""
    cases = subsets(n)
    allowed = [c for c in cases if 0 not in c or c <= {0, 1}]
    pairs = [(a, b) for a, b in product(allowed, repeat=2)
             if connected((a, b), [0] * n)]
    if n >= 3:
        low, high = frozenset({0, 1}), cases[-1] - {0}
        assert set(pairs) == {(low, high), (high, low)}
    else:
        assert n == 2 and len(pairs) == 7
    print(n, 'lengths', len(cases)**2, 'pairs', len(allowed)**2, 'allowed',
          len(pairs), 'connected among those allowed')


def trial(n):
    domains = subsets(n)
    full = domains[-1]
    total = valid = pairs = 0
    for view in partitions(n):
        table = truth_table(domains, view)
        for k in (1, 2, 3):
            for cases in product(domains, repeat=k):
                local = table[cases[0]]
                for case in cases[1:]:
                    local &= table[case]
                implies = local & ~table[full] == 0
                assert implies == connected(cases, view), (cases, view)
                if k == 2:
                    assert implies == bridge(*cases, view), (cases, view)
                    pairs += 1
                total += 1
                valid += implies
    print(n, 'starts', total, 'families', valid, 'valid', pairs, 'pairs',
          total * 8**n, 'assignments across families')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('This study requires assertions.')
    controls()
    for size in range(1, 5):
        trial(size)
    for size in range(2, 10):
        length_pairs(size)
