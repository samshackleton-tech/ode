"""Private author stage for Toggle. The issuer has no caller file.

Keep the attempts using the old deductions for comparison. Only the
last two sets include the arithmetic proofs for these operations.
No partial object is a delivery.
"""
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from supply import OPS, ROOT, TARGETS, audit, issue, put, read, verify
from elf_fixture import changed


def row(constant, terms):
    """Write the coefficients in the verifier's variable order."""
    coeff = [terms.get(i,0) for i in range(max(terms)+1)]
    assert coeff[-1]
    return 'r '+' '.join(map(str,[constant,*coeff]))+'\n'


def group(rows, steps):
    return ''.join(rows)+''.join('s '+' '.join(map(str,s))+'\n' for s in steps)+'q\n'


def upper(q, low, limit):
    """Prove 256*q + low < 65536 by adding the two byte bounds.
    The high byte after start even has the bound q <= 1.
    """
    return group([row(limit,{q:-1}), row(255,{low:-1}), row(-65536,{q:256,low:1})],
                 [(0,256,1,1,1), (3,1,2,1,1)])


def keep_start(x, q):
    """B needs the remainder z to equal the starting word x + 256*q.

        256 - x   = 256*q + r
        x + 256*q = 257*p + z

    The first equation and r >= 0 bound the word by 256. It is also
    at least zero. Thus p is zero. In each direction the fourth sum
    uses the negated goal. Divide by 257 with the constant rounded
    down; the last step adds two contradictory bounds on p.
    """
    r, p, z = q+1, q+2, q+3
    positive = row(0,{x:1,q:256,p:-257,z:-1})
    negative = row(0,{x:-1,q:-256,p:257,z:1})

    def sums(m):
        return [(0,1,1,m,1), (6,1,2,1,1), (7,1,3,1,257), (4,1,5,1,257), (8,1,9,1,1)]

    left = group([row(256,{x:-1,q:-256,r:-1}), row(0,{r:1}), positive,
                  row(0,{z:1}), negative, row(-1,{x:1,q:256,z:-1})], sums(1))
    right = group([row(0,{x:1}), row(0,{q:1}), negative,
                   row(256,{z:-1}), positive, row(-1,{x:-1,q:-256,z:1})], sums(256))
    return 't carry 0\n'+left+right


def additions(arch, role, facts):
    # x is the first argument and q the quotient in its first division.
    # Feed's second XOR supplies the low byte in variable q + 3.
    x, q = (7,17) if arch == 'x86_64' else (0,33)
    if role == 'start':
        return (keep_start(x,q) if facts else '')+upper(q,x,1)
    assert role == 'feed'
    return upper(q,q+3,255)


def complete(arch, role, data, facts):
    if role not in ('start','feed'):
        return data
    old = audit.embedded_proof(audit.parse_elf64(data))
    last = b't open 0\n'
    assert old.startswith(f'for {role}\n'.encode()) and old.endswith(last)
    proof = old[:-len(last)]+additions(arch,role,facts).encode()+last
    result = changed(data, body=proof)
    assert changed(result, body=old) == data
    return result


def build():
    if sys.flags.optimize or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise RuntimeError('run with assertions and ODE_PROOF_CACHE=0')
    for arch in TARGETS:
        work = ROOT/'out'/arch
        issue(ROOT/'service.ode', arch, 257, 256, work)
        for src, label in [('base','bounds'), ('laws','complete')]:
            (work/label).mkdir()
            for role in (*OPS,'entry'):
                name = role+'.o'
                data = read(work/src/name)
                put(work/label/name, complete(arch, role, data, src == 'laws'))
            verify(work/label)
            print(arch, label, 'three operations: shown')


if __name__ == '__main__':
    build()
