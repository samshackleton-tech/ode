"""Check the plain hash against its mathematical definition on a delivery."""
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
    for module in ('AccordBlake', 'Schedule', 'AccordCompression', 'AccordSerial',
                   'AccordLayout', 'AccordLanes', 'AccordGroups', 'AccordDouble', 'AccordPlain'):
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


def equation_changes(wide):
    """Change each decoded equation once, keeping the name and arguments."""
    # A bad byte split and a wrong first cutoff challenge the two
    # equations that select the order of the tree.
    yield 'def f1 ', '(bin + (name a1) (name v1))', '(bin + (name a1) (name v0))', 'schedule'
    yield 'def f0 ', '(num 65536)', '(num 65535)', 'schedule'
    yield 'def f3 ', '(call words ', '(call bytes_of ', 'equations'
    yield 'def f5 ', '(call hi (name a2))', '(call lo (name a2))', 'equations'
    # Shared compression, then start and end flags, padding and the
    # single-block root flag. The leaf follows the vector definitions.
    leaf = 29 if wide else 9
    for i, old, new in (
        (2, 0, 1), (4, 4294967296, 1), (6, 12, 11), (7, 12, 13), (8, 6, 7),
        (leaf, 1, 0), (leaf+1, 2, 0), (leaf+2, 64, 63), (leaf+3, 0, 1), (leaf+4, 11, 3),
    ):
        yield f'def f{i} ', f'(num {old})', f'(num {new})', 'equations'
    if wide:
        # Test the byte and word offsets, lane selectors, group sizes,
        # parent flag and choice of counter. Detect the exact definition.
        for i, old, new in (
            (9, 16384, 16383), (10, 128, 127), (11, 8, 4), (12, 192, 128),
            (13, 64, 63), (14, 16, 15), (15, 112, 96), (16, 256, 255),
            (17, 4, 5), (18, 128, 127), (19, 8, 4), (20, 8, 4),
            (22, 4, 12), (23, 2, 1), (24, 256, 128), (25, 128, 64),
            (26, 64, 65), (27, 128, 127), (28, 256, 255),
        ):
            yield f'def f{i} ', f'(num {old})', f'(num {new})', f'equations: f{i}'
        yield 'def f21 ', '(name a1)', '(num 0)', 'equations: f21'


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

    trial(rows, evidence, 0, 'plain hash matches')
    changes = list(equation_changes(tier == 'avx512'))
    names = {r.split()[1] for r in rows if r.startswith('def f') and r.split()[1][1:].isdigit()}
    if len(names) != len(changes) or names != {prefix.split()[1] for prefix, *_ in changes}:
        raise ValueError('expected a control for every equation')
    changes.append(('stack ', 'stack 18432', 'stack 18431', 'entry'))
    for prefix, old, new, why in changes:
        altered = [r.replace(old, new, 1) if r.startswith(prefix) else r for r in rows]
        if sum(a != b for a, b in zip(rows, altered)) != 1:
            raise ValueError(f'expected one test change: {old}')
        trial(altered, evidence, 1, 'different ' + why)
    # A matching contract with no arithmetic evidence must also stop.
    trial(rows, ''.join(f'for {n}\n' for n in order).encode(), 1, 'different proof')
    print(f'{tier}: plain hash matches; {len(changes) + 1} changes detected', flush=True)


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
    print('Plain hash: all 32 output bytes shown against AccordBlake.digest in the machine model.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path, help='Rust archive or Linux x86-64 program with symbols')
    parser.add_argument('--target', choices=('x86_64', 'arm64'), required=True)
    parser.add_argument('--vectors', action='store_true', help='also run the plain hash test vectors in Lean')
    args = parser.parse_args()
    check(args.file, args.target)
    if args.vectors:
        vectors()
