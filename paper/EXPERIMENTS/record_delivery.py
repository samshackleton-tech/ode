"""Compare the readers on the doubling loop. Give them files, never decoded lines.

    python3 paper/EXPERIMENTS/advance.py NEW_DIRECTORY
    python3 paper/EXPERIMENTS/record_delivery.py NEW_DIRECTORY

Each file row lists Lean, Rust, location, outline and the incremental driver
starting from a complete file. For proof changes it also lists the two audit
answers and whether both received exactly the bytes supplied. The last ten
rows per target exercise the counted stream. Exit 1 on any discrepancy.
"""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from advance import SMALL_ID
from contract_evidence import audit, prove, read, require_assertions, statement
import session


def changes(st, pf):
    for name, sep in [('lf', b'\n'), ('crlf', b'\r\n'), ('cr', b'\r')]:
        yield name, st, pf.replace(b'\n', sep), name != 'cr'
        yield 's-'+name, st.replace(b'\n', sep), pf, name != 'cr'
    yield 'eof', st, pf[:-1], True
    yield 'trailing-cr', st, pf[:-1]+b'\r', False
    yield 'number-cr', st, pf.replace(b'open 3', b'open 0\r3', 1), False
    yield 'inside-cr', st, pf.replace(b't open', b't o\rpen', 1), False
    yield 'st-inside-cr', st.replace(b'fn ', b'f\rn ', 1), pf, False
    yield 'bad-math', st, pf.replace(b'r 100 ', b'r 99 ', 1), False
    letter = 'α'.encode()
    yield 'letters', st.replace(b'a0', letter), pf.replace(b'a0', letter), True
    for tag, char in [('ht', '\t'), ('vt', '\v'), ('form', '\f'), ('nbsp', '\xa0'),
                      ('line', '\u2028'), ('nul', '\0'), ('space', '  ')]:
        c, yes = char.encode(), tag == 'space'
        yield tag, st, pf.replace(b't open', b't'+c+b'open', 1), yes
        yield 'p-'+tag, st, c+pf, yes
        yield 's-'+tag, st.replace(b'fn ', b'fn'+c, 1), pf, yes
        yield 'expr-'+tag, st, pf.replace(b'(num 0)', b'(num'+c+b'0)', 1), yes
        yield 'stexpr-'+tag, st.replace(b'(name a0)', b'(name'+c+b'a0)', 1), pf, yes


def batches(body):
    n = body.count(b'\n')
    assert n == 7 and body.startswith(b't open 3\n')
    control = f'lines {n}\n'.encode()
    yield 'lf', control+body, True
    yield 'crlf', control+body.replace(b'\n', b'\r\n'), True
    yield 'bothcrlf', (control+body).replace(b'\n', b'\r\n'), True
    yield 'short', f'lines {n+1}\n'.encode()+body, False
    yield 'eof', control+body[:-1], True
    yield 'endcr', control+body[:-1]+b'\r', False
    yield 'wordcr', control+body.replace(b't open', b't o\rpen', 1), False
    yield 'nul', control+body[:-1]+b'\0xx\n', False
    yield 'wrongnum', b'lines 1x\n', False
    yield 'countcr', f'lines {n}\r\n'.encode()+body, True


def answer(cmd, data=b'', arithmetic=False):
    r = subprocess.run(cmd, input=data, capture_output=True)
    if r.returncode not in (0, 1, 2) or b'PANIC' in r.stderr:
        return '!'
    if arithmetic:
        assert b'arithmetic' in r.stdout, r.stdout[:150]
    out = r.stdout
    if data:
        first, marker, out = out.partition(b'.more\n')
        if not first or not marker or not out.endswith(b'.end\n'):
            return '!'
    # A refusal can itself contain the word “shown”.
    return '1' if not r.returncode and out.startswith((b'shown\n', b'shown (', b'items ')) else '0'


def delivery(obj, original, engines):
    invoke, received = subprocess.run, []

    def capture(cmd, *args, **kwargs):
        if cmd[0] in engines:
            received.append((cmd[0], read(Path(cmd[-1]))))
        return invoke(cmd, *args, **kwargs)

    with patch.object(subprocess, 'run', capture):
        result = audit.audit_binary(str(obj), expect_contract=SMALL_ID, verifier='both')
    bits = ''.join(str(int(result['verifiers'][k]['ok'])) for k in ('odeverify', 'verify2'))
    assert (result['verdict'] == 'shown') == (bits == '11')
    return bits, received == [(exe, original) for exe in engines]


def compare(src, tmp):
    from elf_fixture import changed
    st, head = (read(src/x) for x in ('twice.statement', 'head'))
    library = read(src/'directed.o')
    pf = audit.embedded_proof(audit.parse_elf64(library))
    name = 'ode_'+SMALL_ID
    assert pf.startswith(head) and pf.endswith(b'\n') and b'\r' not in st+pf
    table = statement.table_for(src/'twice.statement')
    sp, fp = tmp/'input.statement', tmp/'input.proof'
    engines = [[prove.EXE], audit._find_verify2()]
    cmds = engines + [[session.EXE, '--locate'], [session.EXE, '--outline', name, '-']]
    different = 0
    rows = list(changes(st, pf))
    assert len(rows) == 48 and len({(s, p) for _, s, p, _ in rows}) == 47  # LF twice
    for tag, s, p, good in rows:
        with sp.open('wb') as f:
            f.write(s)
        with fp.open('wb') as f:
            f.write(p)
        args = [table, str(sp), str(fp)]
        orders = [cmd+args for cmd in cmds] + [[session.EXE, '--only', *args, name]]
        bits = ''.join(answer(cmd, arithmetic=tag == 'bad-math') for cmd in orders)
        expected = str(int(good))
        if s == st:
            variant = tmp/'input.o'
            with variant.open('wb') as f:
                f.write(changed(library, body=p))
            both, exact = delivery(variant, p, [cmd[0] for cmd in engines])
        else:
            both, exact = '-', True
        different += bits != expected*5 or both not in ('-', expected*2) or not exact
        print(src.name, tag, bits, both, '-' if both == '-' else 'same' if exact else 'changed')
    cmd = [session.EXE, '--only', table, src/'twice.statement', src/'head', name]
    for tag, data, good in batches(pf[len(head):]):
        result = answer(cmd, data)
        print(src.name, 'batch-'+tag, result)
        different += result != str(int(good))
    return different


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    with TemporaryDirectory() as tmp:
        count = sum(compare(Path(sys.argv[1])/arch, Path(tmp)) for arch in ('x86_64', 'arm64'))
    print('rows differing from the record rule:', count)
    raise SystemExit(int(bool(count)))
