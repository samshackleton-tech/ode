"""Historical comparison of signatures at the registered revision.

    python3 paper/EXPERIMENTS/swap_carrier.py NEW_DIRECTORY

For a corrected reference build, add `reference TARGET ORIGINAL_OBJECT`.
For the saved example, add `ladder SOURCE OBJECT STATEMENT HEAD`.
No task file or earlier proof is overwritten.
"""
from hashlib import sha256
import os
from pathlib import Path
import sys

from contract_evidence import HERE, audit, check, ode_canon, read, save, text
from ladder_argument import HEAD, STMT, entry, first_phase, lines, observe, verify_prefix
import prove
import session
import statement

OLD_MODULE = 'zpkfeb45b2kfspo4mjqv2p7uu5aojcmzkfvg7agey7bagrvh4utq'
OLD_ID = 'o4n5hagpni5crat3xjqy4lnz5y3dkcafrxsvnwkjgth2bd7f2i6q'
ENTRY = 'x25519_scalarmult'
CORRECTED_ID = 'bprjuvl3lxzuqtvenldipgttwryihhwyq7njebabag36ppinmspq'
SCALAR = '''spec fn pick(kt: nat, a: nat, b: TYPE) -> nat {
    if kt == 1 { b } else { a }
}
extern "C" fn word(kt: u64<0..2>, a: u64, b: u64) -> u64
    ensures result == pick(kt, a, b) stack(0)
{
    return select(kt == 1, b, a)
}
'''


def crossed(obj, cid):
    result = audit.audit_binary(str(obj), expect_contract=cid, verifier='both')
    assert result['verdict'] != 'shown' and 'contract hash mismatch' in str(result['errors'])


def pack(src, fn, target):
    expected = ode_canon.canonicalize_file(str(src), fn, target)
    o = src.with_suffix('.o')
    r = audit.pack_verified(str(src), str(o), fn_name=fn, c_abi=True,
                            target=target, verifier='both')
    assert r['verdict'] == 'shown' and r['contract_b32'] == expected['contract_id']
    check(o, cid=expected['contract_id'])
    return expected, o


def small(folder, target):
    rows = []
    for label, ty in [('buffer', '&[u8; 32]'), ('number', 'nat')]:
        src = folder / f'{target}-{label}.ode'
        save(src, SCALAR.replace('TYPE', ty))
        spec, obj = pack(src, 'word', target)
        sym = spec['symbol']
        assert 'a2: ' + ty in spec['canonical']
        stm = lines(statement.statement(ode_canon.bind_symbol(spec['canonical'], sym), [(str(obj), sym)]))
        save(src.with_suffix('.statement'), stm)
        proof = audit.read_proof(obj).decode()
        assert stm.count(sym) == proof.count(sym) == 1
        assert 'fn ' + sym in stm.splitlines() and 'for ' + sym in proof.splitlines()
        rows.append((spec['contract_id'], obj, stm.replace(sym, 'ENTRY'),
                     proof.replace(sym, 'ENTRY')))
        print(target, label, spec['contract_id'], len(text(obj)), 'bytes, both shown')
    a, b = rows
    assert a[0] != b[0] and text(a[1]) == text(b[1])
    assert a[2:] == b[2:]
    crossed(a[1], b[0])
    crossed(b[1], a[0])


def corrected(folder, source):
    original = read(HERE/'tasks/x25519_spec.ode')
    assert ode_canon.blake3_b32(original) == OLD_MODULE
    decl = 'spec fn cswap_w(kt: nat, a: nat, b: &[u8; 32])'
    assert original.decode().count(decl) == 1
    fix = original.decode().replace(decl, 'spec fn cswap_w(kt: nat, a: nat, b: nat)')
    cid = ode_canon.blake3_b32(fix.encode())
    save(folder/'x25519_spec.ode', fix)
    assert source.count(OLD_MODULE) == 1
    print('corrected module', cid)
    return source.replace(OLD_MODULE, cid)


def reference(folder, target, frozen):
    src = folder/'reference.ode'
    save(src, corrected(folder, read(HERE/'tasks/x25519_reference.ode').decode()))
    expected = ode_canon.canonicalize_file(str(src), ENTRY, target)
    print(target, 'corrected reference ID', expected['contract_id'], flush=True)
    spec, obj = pack(src, ENTRY, target)
    assert spec['contract_id'] == CORRECTED_ID != OLD_ID
    assert ode_canon.blake3_b32(audit.parse_elf64(read(frozen))['by_name']['.ode.ocl'][0]['body']) == OLD_ID
    assert text(frozen) == text(obj)
    crossed(obj, OLD_ID)
    print(target, 'same code', len(text(obj)), 'bytes, both shown, earlier ID rejected')


def capture_statement(folder, label, body):
    """Keep the statement, object, combined contracts and places before
    discovery. This supplies no proof; the experiments verify separately."""
    from unittest.mock import patch
    src = folder/(label+'.ode')
    save(src, body)
    expected = ode_canon.canonicalize_file(str(src), ENTRY, 'arm64')
    assert expected['contract_id'] == CORRECTED_ID
    st = src.with_suffix('.statement')
    obj = src.with_suffix('.o')

    class Compiled(Exception):
        pass

    def stop(spec, items, statement_path, proof_path, **options):
        save(st, lines(options['stmt_lines']))
        with obj.open('xb') as f:
            f.write(read(Path(items[-1][0])))
        raise Compiled(spec, [(str(obj), name, notes) for _, name, notes in items])

    try:
        with patch.object(prove, 'prove', stop):
            audit.pack_verified(str(src), str(obj),
                                fn_name=ENTRY, target='arm64', c_abi=True, verifier='both')
    except Compiled as result:
        spec, items = result.args
        return st, obj, spec, items
    raise AssertionError('expected to stop at the beginning of discovery')


def phase_one(folder, st, head, start, shared):
    """Fixture schedule for the phase-one back-edge, not the author notation.
    Expose the eight helper results before taking the recursive step."""
    q = session.Session(str(st), head, 'h16', only=True)
    body = start.copy()
    try:
        for i in range(28, 36):
            body.append(f't open {i}')
            for _ in range(3):
                r = prove.parse_reply(q.ask(body))
                if not r.is_need('held'):
                    break
                body.append('t open')
            assert r.is_need('spec')
        dest = 'f33' if shared else 'chosen'
        assert sum(f == dest for _, f, *_ in r.spec_meta) == 8
        for word in range(8):
            left, right = prove._goal_operands(r)
            assert r.spec_meta[left][1] == 'start' and r.spec_meta[right][1] == 'ladder'
            assert r.spec_meta[20+word][1:3] == ('ladder', 1)
            body.extend([f't open {20+word}', f't open {right}', 't lt', 't gt', 't eq'])
            r = prove.parse_reply(q.ask(body))
            assert r.is_need('held') and r.count == 20
            if not shared:
                assert not r.held_matches
                for k in range(r.count):
                    assert 'the value held is of another use' in q.ask(body + [f't held {k}'])
                pc, msg = observe(st, head, body + ['t open'], folder/'local-compare.prefix')
                assert pc == 176 and msg.startswith('need compare') and 'gs -1 113:1' in msg
                return
            if word == 0:
                assert 'two uses of a definition with other things' in q.ask(body + ['t held 12'])
            for k in range(8, 16):
                assert r.is_need('held') and k in r.held_matches
                body.append(f't held {k}')
                r = prove.parse_reply(q.ask(body))
            assert r.is_need('spec')
            body.append(f't open {prove._goal_operands(r)[1]}')
            r = prove.parse_reply(q.ask(body))
            if word < 7:
                assert r.is_need('spec') and prove._goal_operands(r)[0] == left+2
        assert r.is_need('branch')
        pc, msg = observe(st, head, body, folder/'shared-end.prefix')
        assert pc == 244 and msg.startswith('need branch')
        save(folder/'shared.body', lines(body))
        verify_prefix(st, 'h17', head + body, folder/'shared-incomplete.prefix', 'need branch')
    finally:
        q.close()


def ladder(folder, source, frozen, st, head_path):
    assert sha256(read(st)).hexdigest() == STMT and sha256(read(head_path)).hexdigest() == HEAD
    assert ode_canon.blake3_b32(read(frozen)) == 'esvlnxdzjit7wjomkapec3gq35tlgufymlqc2rs2dhqjr6fvhqlq'
    assert ode_canon.blake3_b32(read(source)) == 'dmguq6ruta5ai44javessd4m533n5l3uvyb275ynziofp6tv7fpq'
    local = corrected(folder, read(source).decode())
    shared = local[:local.index('spec fn chosen(')] + local[local.index('fn choose('):]
    assert shared.count('chosen(') == shared.count('== chosen(') == 4
    shared = shared.replace('== chosen(', '== spec.cswap_w(')
    st_a, obj_a, _, _ = capture_statement(folder, 'local', local)
    st_b, obj_b, _, _ = capture_statement(folder, 'shared', shared)
    assert read(obj_a) == read(obj_b)
    assert text(frozen) == text(obj_a)
    expected = read(st).decode().replace(OLD_ID, CORRECTED_ID)
    assert read(st_a).decode() == expected
    intended = [l.replace('(call chosen ', '(call f33 ') for l in expected.splitlines()
                if not l.startswith('def chosen ')]
    assert read(st_b).decode() == lines(intended)
    print('same revised object', ode_canon.blake3_b32(read(obj_a)), 'code bytes', len(text(obj_a)))
    head = read(head_path).decode().splitlines()
    base = first_phase(st_a, head, entry(), folder)
    branch = ['t live', 't live', 't dead', 'r ' + prove.row_text({'v00115': 1}, -1),
              'r ' + prove.row_text({'v00115': -1}, 0), 's 0 1 1 1 1', 'q']
    assert head[-2] == 'marked_frame -16'
    head[-2] += ' -120 -128 -136 -144'
    for stmt in (st_a, st_b):
        label = stmt.stem
        verify_prefix(stmt, 'h16', head[:head.index('for h16')], folder/(label+'-prior.proof'), 'shown')
        pc, msg = observe(stmt, head, base, folder/(label+'-phase0.prefix'))
        assert pc == 236 and msg.startswith('need branch')
        phase_one(folder, stmt, head, base + branch, stmt == st_b)


def main():
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    folder = Path(sys.argv[1]).resolve()
    folder.mkdir()
    if len(sys.argv) == 2:
        for arch in ('x86_64', 'arm64'):
            small(folder, arch)
    elif sys.argv[2] == 'reference':
        reference(folder, sys.argv[3], Path(sys.argv[4]))
    elif sys.argv[2] == 'ladder':
        ladder(folder, *(Path(s).resolve() for s in sys.argv[3:]))
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
