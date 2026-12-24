"""Test fixtures: vary the certificate in a packed object, never the code."""
from pathlib import Path

import ode_audit as audit


def changed(blob, **fields):
    elf = audit.parse_elf64(blob)
    proof, = elf['by_name']['.accord.proof']
    proof.update(fields)
    return audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections'])


def rebound(blob, symbol, order):
    """Change the stated contract, symbol and proof header, never the instructions."""
    new = order['symbol']
    elf = audit.parse_elf64(blob)
    elf['by_name'][audit.CONTRACT_SECTION][0]['body'] = order['canonical'].encode()
    proof, = elf['by_name'][audit.PROOF_SECTION]
    proof['body'] = proof['body'].replace(symbol.encode(), new.encode())
    blob = audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections'])
    return audit.as_packed(blob, audit.parse_elf64(blob), {symbol: new})


def put_proof(obj, evidence):
    with Path(obj).open('rb') as f:
        data = changed(f.read(), body=evidence)
    with Path(obj).open('wb') as f:
        f.write(data)
