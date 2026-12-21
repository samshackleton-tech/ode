"""Verify a delivery for the arithmetic refutation verifier against its contract and Lean soundness receipt.

    python3 -I -B examples/arith/receive.py x86_64 library.o [--controls]

Build both verifiers (`odeverify`, `verify2`) and `SoundTop` first. The
recipient needs no producer source, proof discovery, or execution of the
submitted code.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORE = ROOT / 'proof-core'
sys.path[:0] = [str(ROOT / 'lang'), str(CORE)]
import ode_audit
import ode_canon
import statement

CONTRACT_ID = 'fkvsi4j7qoduyigvjwwcnx74qshsxwq7knobdj2tbvdareur4sca'
MODULES = (
    'RefuteArith',
    'RefuteParse',
    'RefuteModel',
    'RefuteLines',
    'RefuteScan',
    'RefuteVerify',
    'RefuteDefs',
    'RefuteBridge1',
    'RefuteBridge2',
    'RefuteBridge3',
)


def build(*, force=False):
    """Compile the standalone Lean proof modules needed by `Refute.lean`."""
    libdir = CORE / '.lake' / 'build' / 'lib' / 'lean'
    prev_mtime = max(
        (p.stat().st_mtime for p in libdir.glob('*.olean') if p.stem not in MODULES),
        default=0.0,
    )
    for mod in MODULES:
        src = HERE / f'{mod}.lean'
        target = libdir / f'{mod}.olean'
        src_mtime = src.stat().st_mtime
        need = force or not target.exists() or target.stat().st_mtime < max(src_mtime, prev_mtime)
        if need:
            subprocess.run(
                ['lake', 'env', 'lean', '-R', str(HERE), '-o', str(target), str(src)],
                cwd=CORE,
                check=True,
            )
        prev_mtime = max(prev_mtime, target.stat().st_mtime)


def decode(snapshot, arch, folder):
    """Audit with both verifiers, then decode that exact snapshot for the Lean receipt."""
    obj = folder / 'received.o'
    obj.write_bytes(snapshot)
    result = ode_audit.audit_binary(str(obj), expect_contract=CONTRACT_ID, verifier='both')
    if (result['verdict'] != 'shown' or result['target'] != arch.replace('_', '-') or
            not all(result['verifiers'][v]['ok'] for v in ('odeverify', 'verify2'))):
        raise ValueError(f"not the selected refute_check on {arch}: {result['errors']}")
    elf = ode_audit.parse_elf64(snapshot)
    claim, = elf['by_name']['.accord']
    entry = ode_canon.accord_symbol(CONTRACT_ID)
    contract = ode_canon.bind_symbol(claim['body'].decode(), entry)
    order, local, evidence = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    if order is None:
        order = [entry]
    if not order or order[-1] != entry:
        raise ValueError('expected the entry after its helpers')
    rows = statement.statement(contract + '\n' + local, [(str(obj), name) for name in order])
    return rows, order, evidence, result['binary_b32']


def controls(rows, order, evidence):
    """Vary every canonical equation f0..f45, the entry stack allowance, and the proof records."""
    for i, row in enumerate(rows):
        if row.startswith('def f') and row.split()[1][1:].isdigit():
            variant = rows.copy()
            variant[i] = row.split(' = ')[0] + ' = (num 0)'
            yield variant, evidence, 'different equations'
    variant = rows.copy()
    i = max(i for i, x in enumerate(rows) if x.startswith('stack '))
    variant[i] = 'stack ' + str(int(rows[i].split()[1]) + 1)
    yield variant, evidence, 'different contract'
    headers = ''.join(f'for {name}\n' for name in order).encode()
    bad = evidence + b't spurious\n' if headers == evidence else headers
    yield rows, bad, 'different proof'


def check_dependencies(lines):
    """Check the Lean kernel dependency report on every exported theorem."""
    expected = {
        x.split()[-1]
        for x in (HERE / 'Refute.lean').read_text().splitlines()
        if x.startswith('#print axioms ')
    }
    found = set()
    for line in lines:
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if hit:
            if set(hit[2].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError('additional assumption in ' + hit[1])
            found.add(hit[1])
    required = {
        'Refute.certify',
        'Refute.receive',
        'Refute.observed',
        'RefuteMath.refutesBytes_sound',
        'RefuteBridge.f0_gives',
        'Refute.readIntBytes_matches_reader',
    }
    if not required.issubset(expected) or found != expected:
        raise ValueError('incomplete Lean dependency report')


def receive(arch, obj_path, folder, *, test=False):
    rows, order, proof, digest = decode(Path(obj_path).read_bytes(), arch, folder)
    table = statement.table_of(rows)
    cases = [(rows, proof, 'refute_check matches')]
    if test:
        cases.extend(controls(rows, order, proof))
    base_items = folder / 'base.records'
    base_items.write_bytes(proof)
    jobs, expected = [], []
    for records, evidence, outcome in cases:
        stmt = folder / f'{len(jobs)}.statement'
        statement.write_records(stmt, records)
        if evidence == proof:
            items = base_items
        else:
            items = folder / f'{len(jobs)}.records'
            items.write_bytes(evidence)
        jobs.append('\t'.join(['refute_check', order[-1], str(stmt), str(items)]))
        expected.append(outcome)
    manifest = folder / 'jobs'
    manifest.write_text('\n'.join(jobs) + '\n')
    cmd = ['lake', 'env', 'lean', '--run', str(HERE / 'Refute.lean'), table, arch, str(manifest)]
    result = subprocess.run(cmd, cwd=CORE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = result.stdout.splitlines()
    if result.returncode != int(test) or lines[-len(expected):] != expected:
        raise ValueError(f'{arch}: expected receipt answers and controls:\n{result.stdout}')
    check_dependencies(lines[:-len(expected)])
    return digest, len(expected) - 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('arch', choices=['x86_64', 'arm64'])
    parser.add_argument('object', type=Path)
    parser.add_argument('--controls', action='store_true', help='run negative controls on equations, contract, and proof')
    parser.add_argument('--rebuild', action='store_true', help='force rebuild of Lean proof modules')
    args = parser.parse_args()
    build(force=args.rebuild)
    with TemporaryDirectory() as d:
        digest, stops = receive(args.arch, args.object, Path(d), test=args.controls)
        print(f'{args.arch} refute_check {digest}: shown')
        if stops:
            print(f'{stops} changes refused')


if __name__ == '__main__':
    main()
