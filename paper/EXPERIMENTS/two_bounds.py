"""Compare two remainder promises with all reachable bit checksums.

This is an independent finite calculation. Every operation has a
result. A test question is a complete three-bit message; the only
observation is the final reply.
"""
from collections import Counter
from itertools import product
import sys

from one_observation import BITS, TRIPLES, agrees, answer


def begins(start, read, j):
    return all(read[s] == x and s % j == s for x, s in enumerate(start))


def updates(feed, read, k):
    for s in range(len(read)):
        u = s % k
        for b in BITS:
            t = feed[2*u+b]
            if read[t] != read[u] ^ b or t % k != t:
                return False
    return True


def count(n, j, k):
    """Count without visiting the transition tables. Each initial bit
    has a choice of states with that reading below j. Each state below
    k needs one successor of each reading below k, in the right order.
    Both feeds from any other state may choose any result.
    """
    ways = 0
    for read in product(BITS, repeat=n):
        a = sum(read[:j])
        b = sum(read[:k])
        ways += a*(j-a) * (b*(k-b))**k
    return ways * n**(2*(n-k))


def collect(n):
    limits = range(2, n+1)
    hist = {(j,k):Counter() for j,k in product(limits, repeat=2)}
    failed = visited = correct = 0
    for read in product(BITS, repeat=n):
        choices = []
        for start in product(range(n), repeat=2):
            js = [j for j in limits if begins(start,read,j)]
            if not js:
                # Even j = n failed. A rules out every transition table.
                assert read[start[0]] or not read[start[1]]
                failed += n**(2*n)
                continue
            assert js == list(range(max(start)+1,n+1))
            choices.append((start,js))
        for feed in product(range(n), repeat=2*n):
            ks = [k for k in limits if updates(feed,read,k)]
            for start, js in choices:
                good = agrees(start,feed,read)
                visited += 1
                correct += good
                if not ks:
                    continue
                # A bit in errors is one whole triple with a wrong reply.
                errors = sum(1 << i for i,(x,b,c) in enumerate(TRIPLES)
                             if answer(start,feed,read,x,b,c) != x ^ b ^ c)
                assert not (good and errors)
                for pair in product(js,ks):
                    hist[pair][good,errors] += 1
    assert visited == n*(n-1)*2**(n-2)*n**(2*n)
    assert visited+failed == 2**n*n**(2+2*n)
    assert correct == {2:2, 3:180, 4:26976}[n]
    print('states',n,'total',visited+failed,'failed A',failed,'visited',visited,'correct',correct)
    return hist


def hit(mask, a, b, c):
    return bool(mask & (1 << (4*a+2*b+c)))


def sufficient(n, j, k, row):
    """Test every subset of the eight triples against all the tables.
    A subset suffices if it detects each table with a wrong message
    of any length. The empty subset asks about the facts alone.
    """
    passing = []
    for mask in range(256):
        detects = all(good or mask & errors for good,errors in row)
        if detects:
            passing.append(mask)
        if j <= k:
            assert detects
        elif n > k+1:
            assert not detects
        else:
            # Additional finite question: which last bits can we choose?
            covers = all((hit(mask,x,0,0) or hit(mask,x,0,1)) and hit(mask,x,1,0) for x in BITS)
            assert detects == covers
    return passing


def classify(n):
    zeros = sum(1 << i for i,(_,_,c) in enumerate(TRIPLES) if c == 0)
    assert zeros == 85
    hist = collect(n)
    # Additional counts from the reverse calculation: delete states
    # with a bad update until the remaining region is closed. Count
    # eligible starts in that region, then with either triple test.
    outside = {(3,3,2): (44,44,44), (4,3,2): (2348,2392,2512),
               (4,4,2): (2712,2804,3056), (4,4,3): (3600,3600,3600)}
    print('j k given correct all-triples last-zero sets least')
    for (j,k), row in hist.items():
        total = sum(row.values())
        assert total == count(n,j,k) > 0
        good = row[True,0]
        triples = good+row[False,0]
        ending = sum(num for (_,errors),num in row.items() if not errors & zeros)
        tests = sufficient(n,j,k,row)
        least = min((t.bit_count() for t in tests), default=None)
        assert (good == total) == (0 in tests) == (j <= k)
        assert (good == triples) == (255 in tests) == (j <= k or n <= k+1)
        assert (good == ending) == (zeros in tests) == (good == triples)
        if j > k:
            assert (good,triples,ending) == outside[n,j,k]
        if j > k and n == k+1:
            assert least == 4 and len(tests) == 36
            assert all(any(hit(t,x,b,c) for c in BITS) for t in tests for x,b in product(BITS,repeat=2))
        print(j,k,total,good,triples,ending,len(tests),least)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('run with assertions')
    for size in (2,3,4):
        classify(size)
