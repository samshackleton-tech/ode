"""Connect the proved tree schedule to the decoded jobs from an audited rlib."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import receipt
sys.path.insert(0, str(receipt.CRATE/'kernels'))
import prepare
import ode_audit
import ode_canon
import ode_link
import statement


PROOF = Path(__file__).with_name('Schedule.lean').resolve()


def replay(directory, raw, name, tier):
    # This is the same snapshot that passed the two ordinary verifiers.
    # Recover both inputs to the Lean reader from it, not a nearby file.
    elf = ode_audit.parse_elf64(raw)
    section, = elf['by_name']['.ode.ocl']
    contract = ode_canon.bind_symbol(section['body'].decode(), name)
    order, local, evidence = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    if not order or order[-1] != name:
        raise ValueError('expected the hash entry after its helpers')
    obj, job, proof = (directory/f for f in ('snapshot.o', 'statement', 'records'))
    obj.write_bytes(raw)
    rows = statement.statement(contract+'\n'+local, [(str(obj), symbol) for symbol in order])
    cmd = ['lake', 'env', 'lean', '--run', PROOF, statement.table_of(rows), tier, name, job, proof]

    def trial(lines, items, code, message):
        statement.write_records(job, lines)
        proof.write_bytes(items)
        result = subprocess.run(cmd, cwd=receipt.CRATE.parent/'proof-core',
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode != code or not result.stdout.rstrip().endswith(message):
            raise ValueError(f'{tier}: expected {message}:\n{result.stdout}')

    trial(rows, evidence, 0, f'schedule {tier}: matches under Parts')
    # Keep instructions and names. Move the right child back one byte,
    # change only the root cutoff, then change only the stack allowance.
    for prefix, old, new, why in [
        ('def f1 ', '(bin + (name a1) (name v1))', '(bin + (name a1) (name v0))', 'schedule'),
        ('def f0 ', '(num 65536)', '(num 65535)', 'schedule'),
        ('stack ', 'stack 18432', 'stack 18431', 'entry'),
    ]:
        altered = [r.replace(old, new) if r.startswith(prefix) else r for r in rows]
        if sum(a != b for a, b in zip(rows, altered)) != 1:
            raise ValueError(f'expected one test change: {old}')
        trial(altered, evidence, 1, 'different ' + why)
    # A matching contract with no arithmetic evidence must also stop.
    trial(rows, ''.join(f'for {n}\n' for n in order).encode(), 1, 'different proof')
    print(f'{tier}: tree and entry match; four changes detected')


def check(path, arch):
    archive, report = receipt.inspect(path.read_bytes(), arch)
    roles = prepare.bindings_for(arch)
    expected = {'digest', 'digest16'} if arch == 'x86_64' else {'digest'}
    with TemporaryDirectory() as tmp:
        for raw, member in zip(ode_link.members(archive), report['members'], strict=True):
            cid = member['contract_b32']
            role, _ = roles[cid]
            if role not in expected:
                continue
            expected.remove(role)
            tier = 'arm64' if arch == 'arm64' else ('avx' if role == 'digest' else 'avx512')
            replay(Path(tmp), raw, ode_canon.ode_symbol(cid), tier)
    if expected:
        raise ValueError('missing digest entry')
    print('Both verifiers: shown against the selected contracts.')
    print('Schedule agreement assumes Parts: see Schedule.lean for the remaining equations.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--target', choices=('x86_64', 'arm64'), required=True)
    args = parser.parse_args()
    check(args.archive, args.target)
