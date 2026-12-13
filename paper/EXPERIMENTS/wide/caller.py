"""Reuse both frozen caller objects, changing just the four storage bounds.

    ODE_PROOF_CACHE=0 python3 -IB caller.py BYTE_CALLERS NEW_DIRECTORY

This is a new conditional proof. There is no supplier, and no complete
application to audit yet. Keep the byte experiment's artifacts intact.
"""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE),str(HERE.parent)]
from commission import WIDE, widen
from contract_evidence import audit, lean_replay, ode_canon, read, require_assertions, save, statement
import contract_first as first
from elf_fixture import changed
from session_caller import CALLS, FROZEN, controls, frozen, incomplete, put, sha, stage
from session_order import CID, LOCAL, SYMBOL, commission

WIDER = {
    'x86_64': '98024068685c647c129fdbe72eac57b813a9f70202298182c250241b721728df',
    'arm64': 'b14f87e3dcd2a4c18387dbf96809c0b9387cba024c0f68f435b74198e04ba338',
}


def revise(blob):
    names, local, raw = audit.split_proof_bundle(audit.embedded_proof(audit.parse_elf64(blob)))
    assert names == ['client']
    body = audit.format_proof_bundle(names, widen(local), raw.decode()).encode()
    return changed(blob, body=body)


def variations(arch, old, blob):
    yield 'old', old, CALLS
    for name, other, calls in controls(arch, old):
        yield name, revise(other), calls
    proof = audit.embedded_proof(audit.parse_elf64(blob))
    parts = proof.split(b'65536')
    assert len(parts) == 5
    for i in range(4):
        body = b'65536'.join(parts[:i+1])+b'256'+b'65536'.join(parts[i+1:])
        yield f'limit{i}', changed(blob, body=body), CALLS


def confirm(source, arch, d, contract):
    old = frozen(source, arch)
    blob = revise(old)
    assert sha(blob) == WIDER[arch]
    proof = audit.embedded_proof(audit.parse_elf64(blob))
    _, local, raw = audit.split_proof_bundle(proof)
    assert local == WIDE and raw == b'for client\n'
    assert changed(blob, body=audit.read_proof(source)) == old
    assert WIDE.replace('65536','256') == LOCAL
    bound = ode_canon.bind_symbol(read(contract).decode(), SYMBOL)
    outside = first.obligations(statement.ode.Spec(bound), [], arch, [SYMBOL])
    save(d/'order.statement', outside+statement.record_text(statement.definitions(bound)))
    st, pf = stage(d, arch, 'client', blob, CALLS)
    assert read(pf) == raw
    incomplete(d/'client.o', contract, st, pf)
    print(arch, 'bytes', len(blob), sha(blob))
    print('section',len(proof),sha(proof),'raw',len(raw),sha(raw))
    print('statement',len(read(st)),sha(read(st)))
    seen = {sha(blob)}
    for label, other, calls in variations(arch, old, blob):
        assert sha(other) not in seen, label
        seen.add(sha(other))
        alt, records = stage(d, arch, label, other, calls)
        assert (read(alt),read(records)) != (read(st),raw), label
    assert len(seen) == 23 and frozen(source, arch) == old
    return blob


def run(callers, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        contract = work/(CID+'.ocl')
        chosen = commission()
        assert ode_canon.is_canonical(chosen) and ode_canon.blake3_b32(chosen.encode()) == CID
        save(contract, chosen)
        outputs = {}
        for arch in FROZEN:
            (work/arch).mkdir()
            outputs[arch] = confirm(callers/arch/'client.o', arch, work/arch, contract)
        proof = lean_replay('WideFreeze', work)
        assert not proof.returncode and not proof.stderr, proof
        print(proof.stdout,end='')
    out.mkdir()
    for arch, data in outputs.items():
        (out/arch).mkdir()
        put(out/arch/'client.o', data)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: caller.py BYTE_CALLERS NEW_DIRECTORY')
    run(*(Path(p).resolve() for p in sys.argv[1:]))
