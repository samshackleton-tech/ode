"""Assemble the five input objects of one session experiment.

Run only in the lab's audit installation. This is a layout for these
fixtures, not a linker. Emit a private candidate, never a verdict. The
recipient gets a fresh directory with the candidate alone and checks
it against an independently chosen contract.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path.cwd()/'lang'))
import ode_audit as audit
import ode_canon


def compose(target, cid):
    export = ode_canon.ode_symbol(cid)
    order = ['start', 'feed', 'readout', 'client', export]
    units, records, helpers = {}, {}, {}
    for symbol in order:
        key = 'entry' if symbol == export else symbol
        with open(key+'.o', 'rb') as f:
            units[symbol] = f.read()
        elf = audit.parse_elf64(units[symbol])
        if elf['target'] != target:
            raise ValueError('target differs: '+key)
        ocl = elf['by_name'].get('.ode.ocl', [])
        if key == 'entry':
            contract, = ocl
            chosen = contract['body']
            if not ode_canon.is_canonical(chosen.decode()) or ode_canon.blake3_b32(chosen) != cid:
                raise ValueError('different contract')
        elif ocl:
            raise ValueError('only the entry carries the external contract')
        proof = audit.embedded_proof(elf)
        names, local, raw = audit.split_proof_bundle(proof)
        if not raw.startswith(f'for {symbol}\n'.encode()) or not raw.endswith(b'\n'):
            raise ValueError('expected a complete LF section from the producer')
        if key in ('client', 'entry'):
            if names != [symbol] or not local:
                raise ValueError('expected one name and its local material')
            helpers[symbol] = local
        elif names is not None:
            raise ValueError('expected just the records for '+key)
        if audit.format_proof_bundle([symbol], local, raw.decode()).encode() != proof:
            raise ValueError('the section would lose bytes')
        records[symbol] = raw

    # Physical order starts with the exported jump. Verification order
    # ends with it. Change only the envelope, not any proof records.
    inputs = [units[export], *(units[n] for n in order[:-1])]
    obj = audit.merge_elf_objects(inputs, target, {n: n for n in order}, export, chosen)
    local = helpers[export]+'\n'+helpers['client']
    raw = b''.join(records[n] for n in order)
    bundle = audit.format_proof_bundle(order, local, raw.decode()).encode()
    if audit.split_proof_bundle(bundle) != (order, local, raw):
        raise ValueError('combined contracts or records differ')
    return audit.append_elf_section(obj, audit.PROOF_SECTION, bundle)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: compose_session.py TARGET CONTRACT_ID')
    sys.stdout.buffer.write(compose(*sys.argv[1:]))
