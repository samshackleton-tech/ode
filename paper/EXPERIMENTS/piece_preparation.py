"""Check the frozen caller for every future choice of pieces, before receiving a supplier.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/piece_preparation.py CALLERS

CALLERS contains the original output of contract_first.py. Build the Lean imports
listed in Prepared.lean first. No source compilation or proof search for the caller.
"""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from contract_evidence import audit, lean_replay, ode_canon, require_assertions, statement
from contract_first import DEP, NAME, contracts, decode, files, frozen, obligations
from delivery import put


def snapshot(callers, out):
    """Reconstruct the conditional statement from the order and the original code."""
    require_assertions()
    need, offer = contracts()
    text = ode_canon.bind_symbol(need, DEP) + '\n' + ode_canon.bind_symbol(offer, NAME)
    spec = statement.ode.Spec(text)
    assert not statement.definitions(text)
    for arch, first in [('x86_64', 0x48), ('arm64', 0xff)]:
        directory = out/arch
        directory.mkdir(parents=True)
        original = frozen(callers/arch, arch)
        for path, content in zip(files(directory), original, strict=True):
            put(path, content)
        obj, st, pf = frozen(directory, arch)
        elf = audit.parse_elf64(obj)
        embedded, = elf['by_name']['.ode.ocl']
        code, = elf['by_name']['.text']
        assert embedded['body'] == offer.encode() and not elf['by_name'].get('.rodata')
        # A zero at the first code address cannot describe this physical image.
        assert code['body'][0] == first != 0
        rows = decode(files(directory)[0], arch)
        assert st == obligations(spec, rows, arch).encode()
        assert pf.startswith(('for '+NAME+'\n').encode())
        print(arch, 'first byte', hex(first), 'code', code['size'], 'proof', len(pf))


def run(callers):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    with TemporaryDirectory() as tmp:
        client = Path(tmp)/'client'
        snapshot(callers, client)
        run = lean_replay('Prepared', DEP, NAME, client)
        if run.returncode:
            print(run.stdout, run.stderr, file=sys.stderr)
            run.check_returncode()
        for a in ('x86_64', 'arm64'):
            frozen(client/a, a)
    expected = []
    for name in ('fits_iff', 'clear_iff', 'supply', 'exact_domain', 'answer', 'wrong', 'service_iff',
                 'shared', 'before', 'close', 'permission', 'one_byte', 'overlap_code'):
        extra = '' if name in ('fits_iff', 'permission') else 'Classical.choice, '
        expected.append(f"'Prepared.{name}' depends on axioms: [propext, {extra}Quot.sound]")
    for arch, n, slot in [('x86_64', 9, 8), ('arm64', 11, 0)]:
        expected.append(f'{arch} {n} instructions 3 items')
        frame = range(2048-slot-16, 2048)
        allowed = [a for a in range(2016, 2057) if a not in frame]
        expected.append(' '.join(map(str, allowed)))
    expected.append('common byte: [6]')
    assert run.stdout.splitlines() == expected, run.stdout
    print(run.stdout, end='')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    run(Path(sys.argv[1]).resolve())
