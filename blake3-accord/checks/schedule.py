"""Prove the plain serial hash and check the parallel schedule on a delivery."""
from argparse import ArgumentParser
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import receipt
import ode_audit
import ode_canon
import statement


CORE = receipt.CRATE.parent/'proof-core'
RUN = ['lake', 'env', 'lean', '--run', HERE/'Replay.lean']

# The buyer selects these equations before opening the delivery. No
# producer bindings or filename in the library determine their roles.
ORDERS = {
    'arm64': {'daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa': 'arm64'},
    'x86_64': {
        'h4pjnulk2ahmvfeic2erniurqfgparkuj7ug5mymkhwe7iknnusq': 'avx',
        'b4rqx4zeyi7vn3xwg7yd4rvbgfmzyxglpcjzjpncgqo5ao6khiga': 'avx512',
    },
}


def build():
    """Elaborate the buyer's proofs against the same Lean project as the reader."""
    for module in ('AccordBlake', 'Schedule', 'AccordCompression', 'AccordSerial'):
        path = CORE/'.lake/build/lib/lean'/(module+'.olean')
        subprocess.run(['lake', 'env', 'lean', '-R', HERE, '-o', path, HERE/(module+'.lean')],
                       cwd=CORE, check=True)


def vectors():
    """Test the mathematical definition itself. These are not proof inputs."""
    path = receipt.CRATE.parent/'reference/blake3-servil/test_vectors/test_vectors.json'
    cases = json.loads(path.read_bytes())['cases']
    if not cases:
        raise ValueError('expected BLAKE3 test vectors')
    lines = subprocess.check_output([*RUN, 'vectors', *(str(c['input_len']) for c in cases)],
                                    cwd=CORE, text=True).splitlines()
    for case, line in zip(cases, lines, strict=True):
        if bytes(map(int, line.split())) != bytes.fromhex(case['hash'])[:32]:
            raise ValueError(f"different reference answer at {case['input_len']} bytes")
    print(f'Lean definition: {len(cases)} plain hash vectors run.')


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
    cmd = [*RUN, statement.table_of(rows), tier, name, job, proof]

    def trial(lines, items, code, message):
        statement.write_records(job, lines)
        proof.write_bytes(items)
        result = subprocess.run(cmd, cwd=CORE,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode != code or not result.stdout.rstrip().endswith(message):
            raise ValueError(f'{tier}: expected {message}:\n{result.stdout}')

    serial = tier != 'avx512'
    claim = 'plain hash matches' if serial else 'schedule matches under Parts'
    trial(rows, evidence, 0, claim)
    # Keep instructions and names. Move the right child back one byte,
    # change only the root cutoff, then change only the stack allowance.
    changes = [
        ('def f1 ', '(bin + (name a1) (name v1))', '(bin + (name a1) (name v0))', 'schedule'),
        ('def f0 ', '(num 65536)', '(num 65535)', 'schedule'),
        ('stack ', 'stack 18432', 'stack 18431', 'entry'),
    ]
    if serial:
        # Also challenge the smaller equations: rotation, word order,
        # counter, start bit, padding and the short-message root flag.
        changes += [
            ('def f7 ', '(num 12)', '(num 13)', 'equations'),
            ('def f8 ', '(num 6)', '(num 7)', 'equations'),
            ('def f5 ', '(call hi (name a2))', '(call lo (name a2))', 'equations'),
            ('def f9 ', '(num 1)', '(num 0)', 'equations'),
            ('def f12 ', '(num 0)', '(num 1)', 'equations'),
            ('def f13 ', '(num 11)', '(num 3)', 'equations'),
        ]
    for prefix, old, new, why in changes:
        altered = [r.replace(old, new, 1) if r.startswith(prefix) else r for r in rows]
        if sum(a != b for a, b in zip(rows, altered)) != 1:
            raise ValueError(f'expected one test change: {old}')
        trial(altered, evidence, 1, 'different ' + why)
    # A matching contract with no arithmetic evidence must also stop.
    trial(rows, ''.join(f'for {n}\n' for n in order).encode(), 1, 'different proof')
    print(f'{tier}: {claim}; {len(changes) + 1} changes detected')


def check(path, arch):
    snapshot = path.read_bytes()
    if snapshot.startswith(b'\x7fELF'):
        if arch != 'x86_64':
            raise ValueError('expected a Linux x86-64 executable')
        archive, report, _ = receipt.linked_delivery(snapshot)
    else:
        archive, report = receipt.inspect(snapshot, arch)
    build()
    with TemporaryDirectory() as tmp:
        for cid, tier in ORDERS[arch].items():
            raw = receipt.selected(archive, report, cid)
            replay(Path(tmp), raw, ode_canon.ode_symbol(cid), tier)
    print('Both verifiers: shown against the selected contracts.')
    print('Serial digest: all 32 output bytes shown against AccordBlake.digest in the machine model.')
    if arch == 'x86_64':
        print('AVX-512: schedule agreement still assumes Parts. See Schedule.lean.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path, help='Rust archive or Linux x86-64 program with symbols')
    parser.add_argument('--target', choices=('x86_64', 'arm64'), required=True)
    parser.add_argument('--vectors', action='store_true', help='also run the plain hash test vectors in Lean')
    args = parser.parse_args()
    check(args.file, args.target)
    if args.vectors:
        vectors()
