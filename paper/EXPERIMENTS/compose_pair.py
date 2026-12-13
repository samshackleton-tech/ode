"""Bind a scalar caller to its suppliers, preserving their local helpers.

Run in the audit installation with numbered object/proof pairs in the
current directory. Give the target and independently chosen IDs in order:
suppliers first, caller last. No statements, receipts or source files.
This is a lab fixture, not a general linker or verification interface.
"""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd()/'lang'))
import ode_audit as audit
import ode_canon


def read(file):
    with open(file, 'rb') as f:
        return f.read()


def pair(base, target, cid):
    obj = read(base+'.o')
    proof = read(base+'.proof')
    elf = audit.parse_elf64(obj)
    section, = elf['by_name']['.ode.ocl']
    canonical = section['body']
    if elf['target'] != target or ode_canon.blake3_b32(canonical) != cid:
        raise ValueError('target or commission differs: ' + base)
    if not ode_canon.is_canonical(canonical.decode()):
        raise ValueError('contract is not canonical')
    if not proof.endswith(b'\n'):
        raise ValueError('expected an LF at the end of the producer sections: ' + base)
    return obj, canonical, proof


def compose(target, ids):
    name = ode_canon.ode_symbol(ids[-1])
    client, promised, right = pair(str(len(ids)-1), target, ids[-1])
    if not right.startswith(f'for {name}\n'.encode()):
        raise ValueError('expected caller section')
    units, names, helpers, proofs = [client], [], [], []
    for i, cid in enumerate(ids[:-1]):
        supplier, required, certificate = pair(str(i), target, cid)
        dep = ode_canon.ode_symbol(cid)
        order, local, left = audit.split_proof_bundle(certificate)
        order = order or [dep]
        if order[-1] != dep or not left.startswith(f'for {order[0]}\n'.encode()):
            raise ValueError('expected producer sections in verification order')
        units.append(supplier)
        names.extend(order)
        if local:
            helpers.append(local)
        helpers.append(ode_canon.bind_symbol(required.decode(), dep))
        proofs.append(left)
    names.append(name)
    if len(set(names)) != len(names):
        raise ValueError('supplier names do not fit this caller')
    obj = audit.merge_elf_objects(units, target, {n: n for n in names}, name, promised)
    raw = b''.join(proofs)+right
    proof = audit.format_proof_bundle(names, '\n'.join(helpers), raw.decode()).encode()
    if not proof.endswith(raw):
        raise ValueError('caller or supplier proof changed')
    with open('joined.o', 'xb') as f:
        f.write(obj)
    with open('joined.proof', 'xb') as f:
        f.write(proof)
    result = audit.audit_binary('joined.o', 'joined.proof', expect_contract=ids[-1], verifier='both')
    print(json.dumps(result))
    return result['verdict'] == 'shown' and result['target'] == target


if __name__ == '__main__':
    if len(sys.argv) < 4:
        raise SystemExit('usage: compose_pair.py TARGET IMPORT_ID ... EXPORT_ID')
    raise SystemExit(0 if compose(sys.argv[1], sys.argv[2:]) else 1)
