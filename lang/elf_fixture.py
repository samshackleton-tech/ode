"""Test fixtures: vary the certificate in a packed object, never the code."""
from pathlib import Path

import ode_audit as audit


def changed(blob, **fields):
    elf = audit.parse_elf64(blob)
    proof, = elf['by_name']['.ode.proof']
    proof.update(fields)
    return audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections'])


def put_proof(obj, evidence):
    with Path(obj).open('rb') as f:
        data = changed(f.read(), body=evidence)
    with Path(obj).open('wb') as f:
        f.write(data)
