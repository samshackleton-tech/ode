"""Exhaustive finite controls for Partners.lean. No proof or machine inputs."""
from collections import Counter
from itertools import product
import sys


def subsets(items):
    values = tuple(items)
    for flags in product((False, True), repeat=len(values)):
        yield frozenset(v for v, keep in zip(values, flags, strict=True) if keep)


def graph(f):
    return tuple(frozenset([v]) for v in f)


def proposals(f, outputs):
    rows = tuple(subsets(outputs))
    return set(product(*([row for row in rows if v in row] for v in f)))


def within(small, large):
    return all(a <= b for a, b in zip(small, large, strict=True))


def extensions(table, outputs):
    """Adding one permitted pair. Any larger compatible table permits such a step."""
    for i, row in enumerate(table):
        for y in outputs:
            if y not in row:
                yield table[:i]+(row | {y},)+table[i+1:]


def minimum(valid, left, right, predicted):
    """Try every pair of local acceptance sets for a single witness, then unions."""
    rectangles = [frozenset(product(a, b)) for a in subsets(left) for b in subsets(right)]
    safe = {rect for rect in rectangles if rect <= valid}
    maximal = {r for r in safe if not any(r < other for other in safe)}
    assert maximal == set(predicted)
    print('local test pairs', len(rectangles), 'nonempty safe rectangles', len(safe)-1)
    covers = {frozenset()}
    for size in range(len(valid)+1):
        if valid in covers:
            return size
        covers = {part | rect for part in covers for rect in safe}
    raise AssertionError('even one witness per pair failed')


def experiment(f, g, outputs, *, demo=False):
    mids = range(len(g))
    goal = tuple(g[m] for m in f)
    left = proposals(f, mids)
    right = proposals(g, outputs)
    valid = frozenset((l, r) for l, r in product(left, right)
                      if all(z == goal[x] for x, row in enumerate(l) for m in row for z in r[m]))
    maxima = {(l, r) for l, r in valid
              if not any((a, r) in valid for a in extensions(l, mids))
              and not any((l, b) in valid for b in extensions(r, outputs))}
    solo_l = {l for l in left if (l, graph(g)) in valid}
    solo_r = {r for r in right if (graph(f), r) in valid}
    solo = set(product(solo_l, solo_r))
    assert valid <= solo
    image = frozenset(f)
    eligible = frozenset(m for m in mids if g[m] in goal)
    trivial = len(outputs) <= 1
    assert (valid == solo) == (image == eligible or trivial) == (len(maxima) == 1)

    # Check deterministic replacements directly, without including the old partners.
    a = [u for u in product(mids, repeat=len(f)) if tuple(g[m] for m in u) == goal]
    b = [v for v in product(outputs, repeat=len(g)) if tuple(v[m] for m in f) == goal]
    assert all(tuple(v[m] for m in u) == goal for u, v in product(a, b)) == (valid == solo)

    # Compute the predicted pairs independently. Check the whole space, not just the counts.
    choices, rectangles = {}, {}
    for extra in subsets(eligible-image):
        s = image | extra
        l = tuple(frozenset(m for m in s if g[m] == y) for y in goal)
        r = tuple(frozenset([g[m]]) if m in s else frozenset(outputs) for m in mids)
        choices[s] = l, r
        rectangles[s] = frozenset(product([a for a in left if within(a, l)],
                                          [b for b in right if within(b, r)]))
    assert frozenset().union(*rectangles.values()) == valid
    assert maxima == ({choices[eligible]} if trivial else set(choices.values()))
    for s, t in product(choices, repeat=2):
        assert ((choices[s][0], choices[t][1]) in valid) == (s <= t or trivial)
    for l, r in valid:
        used = frozenset().union(*l)
        available = frozenset(m for m in eligible if r[m] == {g[m]})
        assert within(r, choices[used][1]) and within(l, choices[available][0])
    if demo:
        assert len(solo_l) == len(solo_r) == 4
        size = minimum(valid, solo_l, solo_r, rectangles.values())
        assert size == len(choices)
        print('bit example: individual pairs', len(solo), 'compatible', len(valid),
              'maximal', len(maxima), 'minimum witnesses', size)
    return Counter(references=1, pairs=len(left)*len(right), separate=len(solo),
                   compatible=len(valid), maximal=len(maxima), gaps=int(solo != valid))


def run():
    if sys.flags.optimize:
        raise RuntimeError('These comparisons require Python assertions')
    f, g = (0, 2), (0, 0, 1, 1)
    for x in (0, 1):
        a = 2*x+1
        b = (0, 1, 1, 0)
        assert g[f[x]] == g[a] == b[f[x]] == x != b[a]
    experiment(f, g, range(2), demo=True)
    total = Counter()
    for n, m, y in product(range(3), range(5), range(3)):
        counts = Counter()
        for first in product(range(m), repeat=n):
            for second in product(range(y), repeat=m):
                counts.update(experiment(first, second, range(y)))
        if counts:
            assert counts['references'] == (m**n)*(y**m)
            assert counts['pairs'] == counts['references'] * (1 << (n*(m-1)+m*(y-1)))
            total.update(counts)
            print(n, m, y, dict(counts))
    print('all', dict(total))


if __name__ == '__main__':
    run()
