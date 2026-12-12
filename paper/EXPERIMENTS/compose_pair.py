"""Bind the scalar experiment's caller to one supplier, including its local helpers.

Run this file in the audit installation, with the two object/proof pairs
in the current directory. The names on the command line are independent
expectations. There are no input statements, receipts or source files.
This is a lab fixture, not a general linker or verification interface.
"""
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


def compose(target, need, offer):
    supplier, required, certificate = pair('x', target, need)
    client, promised, right = pair('caller', target, offer)
    dep, name = map(ode_canon.ode_symbol, (need, offer))
    order, local, left = audit.split_proof_bundle(certificate)
    order = order or [dep]
    if order[-1] != dep or name in order or len(set(order)) != len(order):
        raise ValueError('supplier names do not fit this caller')
    if not left.startswith(f'for {order[0]}\n'.encode()) or not right.startswith(f'for {name}\n'.encode()):
        raise ValueError('expected producer sections in verification order')
    names = order + [name]
    obj = audit.merge_elf_objects([client, supplier], target, {n: n for n in names}, name, promised)
    helper = local + ('\n' if local else '') + ode_canon.bind_symbol(required.decode(), dep)
    proof = audit.format_proof_bundle(names, helper, (left+right).decode()).encode()
    if not proof.endswith(left+right):
        raise ValueError('caller or supplier proof changed')
    with open('quad.o', 'xb') as f:
        f.write(obj)
    with open('quad.proof', 'xb') as f:
        f.write(proof)
    # This audit checks every function, including the former import. The
    # consumer later runs a separate audit of the delivered files.
    result = audit.audit_binary('quad.o', 'quad.proof', expect_contract=offer, verifier='both')
    if result['verdict'] != 'shown' or result['target'] != target:
        raise ValueError(result['errors'])


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('usage: compose_pair.py TARGET IMPORT_ID EXPORT_ID')
    compose(*sys.argv[1:])
