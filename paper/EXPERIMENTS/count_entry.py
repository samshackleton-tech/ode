"""Follow the first call in the eight saved BLAKE3 count deliveries.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_entry.py REF CALLERS SUPPLIERS PAIRS

Use the same REF as count_client.py and the three directories from the
count studies. This reads the original evidence; it never seeks a proof.
"""
from itertools import product
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from bit_client import manifest
import blake_stream
from contract_evidence import (BAD_ROW, CORE, audit, check, lean_replay, ode_canon, read,
                               require_assertions, statement)
import count_client as client
import count_delivery
import count_index as supplier
from delivery import TARGET, put

# Objects, original proof files, separate sections and decoded statements.
STAGE = 'd8277962e5bc85a3d23d746f668444d9d97f82a7cc772e76c92603b1ff4094c8'

# Instruction offset, byte offset in .text, original byte and replacement.
# Set the operand for zero to 0, subtract 2, or add 2 after the call.
EDITS = {
    'x86_64': {'zero': (11, 14, 1, 0), 'earlier': (22, 25, 1, 2), 'later': (40, 43, 1, 2)},
    'arm64': {'zero': (16, 16, 0x2c, 0x0c), 'earlier': (24, 25, 5, 9), 'later': (40, 41, 5, 9)},
}


def pin(folder):
    require_assertions()
    digest = manifest(folder, (p for p in folder.rglob('*') if p.is_file()))
    assert digest == STAGE, digest


def controls(folder, changes):
    """Audit copies with the original proof. Only the model runs these instructions."""
    pin(folder)
    texts = client.contracts()
    for arch, d, method in product(client.ARCHES, client.IDS, supplier.METHODS):
        rel = Path(arch)/str(d)/method
        source, dest = folder/'pairs'/rel, changes/rel
        dest.mkdir(parents=True)
        blob = read(source/'count.o')
        section, = audit.parse_elf64(blob)['by_name']['.text']
        original = statement.records(read(source/'count.statement'))
        dep, name = client.names(d)
        need, offer = texts[d]
        spec = ode_canon.bind_symbol(offer, name)+'\n'+ode_canon.bind_symbol(need, dep)
        for kind, (pc, offset, old, new) in EDITS[arch].items():
            path = dest/(kind+'.o')
            i = section['offset'] + offset
            assert blob[i] == old != new
            put(path, blob[:i]+bytes([new])+blob[i+1:])
            why = BAD_ROW if kind == 'later' else {
                'odeverify': 'a proof of arithmetic is expected', 'verify2': 'expected arithmetic proof'}
            report = check(path, source/'count.proof', client.IDS[d][1], why)
            assert report['target'] == TARGET[arch][0] and report['abi'].startswith(TARGET[arch][1])
            assert report['coverage']['functions'] == 2 and report['symbol'] == name
            assert all(name in v['output'] for v in report['verifiers'].values())
            rows = statement.statement(spec, [(str(path), s) for s in (dep, name)])
            pairs = enumerate(zip(original, rows, strict=True))
            (k, before, after), = [(i, a, b) for i, (a, b) in pairs if a != b]
            assert k > original.index('fn '+name) and before.startswith(f'i {pc} ')
            assert after == before.replace('0x1', '0x0' if kind == 'zero' else '0x2')
            statement.write_records(dest/(kind+'.statement'), rows)


def replay(folder):
    symbols = [s for d in client.IDS for s in client.names(d)]
    with TemporaryDirectory() as tmp:
        changes = Path(tmp)
        controls(folder, changes)
        result = lean_replay('CountVisit', folder, changes, *symbols)
    if result.returncode:
        print(result.stdout, result.stderr, file=sys.stderr)
        result.check_returncode()
    proofs = ('Visit.whole', 'via', 'first', 'asked', 'image', 'returns',
              'alternative', 'possible', 'candidates')
    expected = [f"'CountVisit.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in proofs]
    for arch, d, method in product(client.ARCHES, client.IDS, supplier.METHODS):
        lengths = 3*d + 1
        visits = lengths + (15 if arch == 'x86_64' else 0)
        label = f'{arch}/{d}/{method}'
        expected.append(f'{label}: {lengths} lengths, {visits} visits')
        zero = 2**64//d if method == 'direct' else 0
        expected.append(f'{label}: 4 control visits, zero gives {zero}')
    assert result.stdout.splitlines() == expected, result.stdout
    pin(folder)
    return result.stdout


def study(reference, callers, suppliers, pairs):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    supplier.prepare(reference)
    for name in ('CountIndex', 'CountDelivery', 'CountWrap', 'CountChoices', 'FirstCall', 'CountEntry'):
        blake_stream.build(CORE, name)
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)
        count_delivery.receive(callers, suppliers, pairs, stage)
        return replay(stage)


if __name__ == '__main__':
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    print(study(*(Path(p).resolve() for p in sys.argv[1:])), end='')
