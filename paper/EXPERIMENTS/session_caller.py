"""Freeze Bob's open caller before there are any operation definitions.

Run python3 session_caller.py NEW_DIRECTORY with ODE_PROOF_CACHE=0.
The two outputs for later assembly are client.o, one per target. The
lab exercises the actual decoder and reader, including changed objects.
An open unit is never a successful whole-library audit.
"""
from hashlib import sha256
from itertools import combinations
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from contract_evidence import (HERE, audit, lean_replay, ode_canon, odec, prove,
                               read, require_assertions, save, statement)
import contract_first as first
from elf_fixture import changed
from session_order import CID, LOCAL, SYMBOL, commission

CALLS = ('start', 'feed', 'feed', 'readout')
SOURCE = '9018bb868be8c0d670dc7ae1ef235dfcd553e28d17ee3626e445376e6ec0ec23'
SECTION = 'f2861a7baadf7367d648a7b4a4a0af076d00aa0e91b1d2e4863ce64e9811ec50'
# SHA-256 of the whole object, its text, and the decoded open statement.
FROZEN = {
    'x86_64': ('667a0552a88c69d22500c23460e0cc623629780bfe90ffcc1bf7617ea2f2b869',
               'c8a9fc4b24823aa029e0b1cbbb583d02d9e8af94396527f05a353f88db1fdd45',
               'e9838fe62440ab8c87d17f9f61e5dcecc5487d109134b287d4d709a2648a2ddf'),
    'arm64': ('5d1b0109f72749729fab629de9f7c9d624f1e5f6d8d31583e902408429a90516',
              '7ce863c4dd0517771ce4b8e60a2a087b03a3c238d7424c3b7f785f41db68b672',
              '7b7f827a6ca483376c188066ad1bcf13ff1db31ad70b351659c5fff8ba8e8f8b'),
}


def sha(data):
    return sha256(data).hexdigest()


def put(path, data):
    with path.open('xb') as f:
        f.write(data)


def frozen(obj, arch):
    """Supply an exact object to a later experiment without rebuilding it."""
    require_assertions()
    data = read(obj)
    assert sha(data) == FROZEN[arch][0]
    elf = audit.parse_elf64(data)
    text, = elf['by_name']['.text']
    assert sha(text['body']) == FROZEN[arch][1] and sha(audit.embedded_proof(elf)) == SECTION
    return data


def author(arch, chosen):
    source = HERE/'session_client.ode'
    assert sha(read(source)) == SOURCE
    assert ode_canon.canonicalize_file(str(source), 'client', arch)['canonical'] == chosen
    built = odec.compile_info(str(source), 'client', target=arch)
    assert built['places'] == {'client': ''}
    # The complete local proof has a header and no deductions. The
    # expression of the inner contract is not Carol's outer equation.
    bundle = audit.format_proof_bundle(['client'], LOCAL, 'for client\n').encode()
    return audit.append_elf_section(built['elf'], audit.PROOF_SECTION, bundle)


def stage(folder, arch, label, blob, targets):
    # The private reader job comes from this object alone, even in a control.
    obj = folder/(label+'.o')
    put(obj, blob)
    rows = first.decode(obj, arch, 'client', targets)
    order, local, records = audit.split_proof_bundle(audit.read_proof(obj))
    assert order == ['client'] and not statement.definitions(local)
    spec = statement.ode.Spec(local)
    st = folder/(label+'.statement')
    pf = folder/(label+'.proof')
    save(st, first.obligations(spec, rows, arch, list(spec.contracts)))
    put(pf, records)
    return st, pf


def incomplete(obj, contract, st, pf):
    # Try it both alone and with the independently chosen contract. In
    # the second case the auditor can see all three missing definitions.
    for path, reason in [(None, 'binary has no embedded `.ode.ocl`'),
                         (str(contract), 'binary has external ')]:
        result = audit.audit_binary(str(obj), expect_contract=CID, contract_path=path, verifier='both')
        assert result['verdict'] != 'shown' and not result.get('verifiers')
        error, = result['errors']
        assert error.startswith(reason), error
        if path:
            assert result['contract_b32'] == CID and all(n in error for n in CALLS)
    for cmd in ([prove.EXE], audit._find_verify2()):
        p = subprocess.run([*cmd, statement.table_for(str(st)), str(st), str(pf)],
                           capture_output=True, text=True)
        reason = (p.stdout + p.stderr).strip()
        assert p.returncode == 1 and reason == 'refused: no proof section `for start`', reason


def controls(arch, blob):
    elf = audit.parse_elf64(blob)
    text, = elf['by_name']['.text']
    rela, = elf['by_name']['.rela.text']
    order, local, records = audit.split_proof_bundle(audit.embedded_proof(elf))
    assert local == LOCAL

    # Change only the source registers of the two stores. The first
    # feed now consumes c, the second b. Check the exact decoded effect.
    edits = ((8, 0xe1, 0xe2), (12, 0xe2, 0xe1)) if arch == 'arm64' else (
        (6, 0x34, 0x14), (10, 0x54, 0x74))
    swap = bytearray(blob)
    for offset, old, new in edits:
        pos = text['offset'] + offset
        assert swap[pos] == old
        swap[pos] = new
    yield 'swap', bytes(swap), CALLS

    # Exchange two different targets without changing the instructions
    # or removing any name from the imports. Only symbol indices move.
    for i, j in combinations(range(4), 2):
        if CALLS[i] == CALLS[j]:
            continue
        a, b = (rela['offset'] + k*24 + 12 for k in (i,j))
        moved = bytearray(blob)
        moved[a:a+4], moved[b:b+4] = moved[b:b+4], moved[a:a+4]
        calls = list(CALLS)
        calls[i], calls[j] = calls[j], calls[i]
        yield f'route{i}{j}', bytes(moved), tuple(calls)

    def vary(helpers=local, raw=records):
        proof = audit.format_proof_bundle(order, helpers, raw.decode()).encode()
        return changed(blob, body=proof)

    ops = local.rstrip().split('\n\n')
    for i, name in enumerate(('start', 'feed', 'readout')):
        yield 'drop-'+name, vary('\n\n'.join(ops[:i]+ops[i+1:])), CALLS
    yield 'permute', vary('\n\n'.join([ops[1],ops[0],*ops[2:]])), CALLS
    yield 'budget', vary(local.replace('stack(0)', 'stack(1)', 1)), CALLS
    yield 'compose', vary(local.replace('initial(a), b), c', 'initial(a), c), b')), CALLS
    yield 'extra', vary(raw=records+b't open 0\n'), CALLS
    yield 'duplicate', vary(raw=records*2), CALLS
    yield 'missing', vary(raw=b''), CALLS
    yield 'wrong', vary(raw=b'for feed\n'), CALLS
    yield 'crlf', vary(raw=records.replace(b'\n', b'\r\n')), CALLS


def trial(root, folder, contract, arch):
    folder.mkdir()
    obj = root/arch/'client.o'
    obj.parent.mkdir()
    chosen = read(contract).decode()
    bound = ode_canon.bind_symbol(chosen, SYMBOL)
    outside = first.obligations(statement.ode.Spec(bound), [], arch, [SYMBOL])
    save(folder/'order.statement', outside+statement.record_text(statement.definitions(bound)))
    put(obj, author(arch, chosen))
    blob = frozen(obj, arch)
    st, pf = stage(folder, arch, 'client', blob, CALLS)
    assert sha(read(st)) == FROZEN[arch][2]
    incomplete(obj, contract, st, pf)
    elf = audit.parse_elf64(blob)
    print(arch, len(blob), sha(blob), 'section', len(audit.embedded_proof(elf)), SECTION)
    print('text', len(elf['by_name']['.text'][0]['body']), FROZEN[arch][1], first.relocations(elf))
    print('records', len(read(pf)), sha(read(pf)), 'statement', len(read(st)), sha(read(st)))
    print('order', sha(read(folder/'order.statement')), 'incomplete in both engines')
    seen = {sha(blob)}
    for name, data, calls in controls(arch, blob):
        assert sha(data) not in seen, name
        seen.add(sha(data))
        other, proof = stage(folder, arch, name, data, calls)
        assert (read(st), read(pf)) != (read(other), read(proof)), name
    assert len(seen) == 18 and frozen(obj, arch) == blob


def run(root):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    chosen = commission()
    assert ode_canon.is_canonical(chosen) and ode_canon.blake3_b32(chosen.encode()) == CID
    print('commission', CID, 'source', SOURCE, 'interfaces', sha(LOCAL.encode()))
    with TemporaryDirectory() as td:
        folder = Path(td)
        contract = folder/(CID+'.ocl')
        save(contract, chosen)
        for arch in FROZEN:
            trial(root, folder/arch, contract, arch)
        result = lean_replay('SessionCaller', folder, SYMBOL)
        if result.returncode:
            raise RuntimeError(result.stdout+result.stderr)
        assert not result.stderr
        print(result.stdout, end='')
    assert sorted(f.relative_to(root) for f in root.rglob('*') if f.is_file()) == sorted(
        Path(a)/'client.o' for a in FROZEN)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: session_caller.py NEW_DIRECTORY')
    out = Path(sys.argv[1]).resolve()
    out.mkdir()
    run(out)
