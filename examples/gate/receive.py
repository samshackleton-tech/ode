"""Verify Carol's ELF64 delivery-gate binaries against their contracts and Lean soundness receipt.

    python3 -I -B examples/gate/receive.py x86_64 elf_gate.o b3_slice.o b32_verdict.o [--controls]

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

ELF_GATE_CID = '2cozvwl4kcg7dbadukz2ag3z2ldhyocmihxzxs2mkycyrb2pafpa'
B3_SLICE_CID = '4mnmvxteiy2neocnga5tor366bido5x2k4brifgfz566wyscqjkq'
B32_VERDICT_CID = 'kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq'

MODULES = (
    'GateEval',
    'B32Model',
    'B32Defs',
    'B32Bridge',
    'Blake3Model',
    'Blake3Defs',
    'Blake3Bridge',
    'ElfModel',
    'ElfGateDefs',
    'ElfGateBridge1',
    'ElfGateBridge2',
)


def build(*, force=False):
    """Compile the standalone Lean proof modules needed by `Gate.lean`."""
    libdir = CORE / '.lake' / 'build' / 'lib' / 'lean'
    prev_mtime = 0.0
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


def decode(snapshot, cid, arch, folder, label):
    """Audit with both verifiers, then decode that exact snapshot for the Lean receipt."""
    obj = folder / f'{label}.o'
    obj.write_bytes(snapshot)
    result = ode_audit.audit_binary(str(obj), expect_contract=cid, verifier='both')
    if (result['verdict'] != 'shown' or result['target'] != arch.replace('_', '-') or
            not all(result['verifiers'][v]['ok'] for v in ('odeverify', 'verify2'))):
        raise ValueError(f"not the selected {label} on {arch}: {result['errors']}")
    elf = ode_audit.parse_elf64(snapshot)
    claim, = elf['by_name']['.accord']
    entry = ode_canon.accord_symbol(cid)
    contract = ode_canon.bind_symbol(claim['body'].decode(), entry)
    order, local, evidence = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    if order is None:
        order = [entry]
    if not order or order[-1] != entry:
        raise ValueError(f'{label}: expected the entry after its helpers')
    rows = statement.statement(contract + '\n' + local, [(str(obj), name) for name in order])
    return rows, order, evidence, result['binary_b32']


def controls(task, rows, order, evidence):
    """Vary every canonical equation f0..fN, entry stack, disjoint, hidden, and proof records."""
    for i, row in enumerate(rows):
        if row.startswith('def f') and row.split()[1][1:].isdigit():
            lhs, rhs = row.split(' = ', 1)
            variant = rows.copy()
            variant[i] = lhs + (' = (num 1)' if rhs.strip() == '(num 0)' else ' = (num 0)')
            yield task, order[-1], variant, evidence, 'different equations'
    last_fn = max(i for i, x in enumerate(rows) if x.startswith('fn '))
    # Stack budget mutation
    variant = rows.copy()
    i = max(i for i, x in enumerate(rows) if x.startswith('stack '))
    variant[i] = 'stack ' + str(int(rows[i].split()[1]) + 1)
    yield task, order[-1], variant, evidence, 'different contract'
    # Disjointness clause omission on the entry contract
    disj = [i for i in range(last_fn, len(rows)) if rows[i].startswith('disjoint ')]
    if disj:
        variant = rows[:disj[0]] + rows[disj[0] + 1:]
        yield task, order[-1], variant, evidence, 'different contract'
    # Hidden-input omission on the entry contract (trace independence)
    for idx in [i for i in range(last_fn, len(rows)) if rows[i].startswith('hidden ')]:
        variant = rows[:idx] + rows[idx + 1:]
        yield task, order[-1], variant, evidence, 'different contract'
    # Proof bundle mutation
    headers = ''.join(f'for {name}\n' for name in order).encode()
    bad = evidence + b't spurious\n' if headers == evidence else headers
    yield task, order[-1], rows, bad, 'different proof'


def check_dependencies(lines):
    """Check the Lean kernel dependency report on every exported theorem."""
    expected = {
        x.split()[-1]
        for x in (HERE / 'Gate.lean').read_text().splitlines()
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
        'GateB32.vector_blake3_empty',
        'GateB32.vector_blake3_abc',
        'GateB32.verdictLine_sound',
        'GateB32Bridge.f0_gives',
        'GateBlake3.vector_blake3_empty',
        'GateBlake3.vector_blake3_abc',
        'GateBlake3.vector_blake3_seq65',
        'GateBlake3.vector_blake3_zeros1025',
        'GateBlake3.compressBytes_eq_compressW',
        'GateBlake3.b3SliceDigest_eq_blake3',
        'GateBlake3Bridge.f0_gives',
        'GateElf.elfGateOut_sound',
        'GateElfBridge.f0_gives',
        'Gate.elf_observed',
        'Gate.elf_certify',
        'Gate.elf_receive',
        'Gate.b3_observed',
        'Gate.b3_certify',
        'Gate.b3_receive',
        'Gate.b32_observed',
        'Gate.b32_certify',
        'Gate.b32_receive',
        'Gate.composed_gate_sound',
    }
    if not required.issubset(expected) or found != expected:
        raise ValueError(f'incomplete Lean dependency report: missing={expected - found}')


def receive(arch, elf_obj_path, b3_obj_path, b32_obj_path, folder, *, test=False):
    elf_rows, elf_order, elf_proof, elf_dig = decode(
        Path(elf_obj_path).read_bytes(), ELF_GATE_CID, arch, folder, 'elf_gate')
    b3_rows, b3_order, b3_proof, b3_dig = decode(
        Path(b3_obj_path).read_bytes(), B3_SLICE_CID, arch, folder, 'b3_slice')
    b32_rows, b32_order, b32_proof, b32_dig = decode(
        Path(b32_obj_path).read_bytes(), B32_VERDICT_CID, arch, folder, 'b32_verdict')
    table = statement.table_of(elf_rows)
    if statement.table_of(b3_rows) != table or statement.table_of(b32_rows) != table:
        raise ValueError('ISA table mismatch across gate components')

    cases = [
        ('elf_gate', elf_order[-1], elf_rows, elf_proof, 'elf_gate matches'),
        ('b3_slice', b3_order[-1], b3_rows, b3_proof, 'b3_slice matches'),
        ('b32_verdict', b32_order[-1], b32_rows, b32_proof, 'b32_verdict matches'),
    ]
    if test:
        cases.extend(controls('elf_gate', elf_rows, elf_order, elf_proof))
        cases.extend(controls('b3_slice', b3_rows, b3_order, b3_proof))
        cases.extend(controls('b32_verdict', b32_rows, b32_order, b32_proof))

    base_proofs = {
        'elf_gate': (elf_proof, folder / 'elf_base.records'),
        'b3_slice': (b3_proof, folder / 'b3_base.records'),
        'b32_verdict': (b32_proof, folder / 'b32_base.records'),
    }
    for raw_proof, path in base_proofs.values():
        path.write_bytes(raw_proof)

    jobs, expected = [], []
    for task, sym, records, evidence, outcome in cases:
        stmt = folder / f'{len(jobs)}.statement'
        statement.write_records(stmt, records)
        raw_base, base_path = base_proofs[task]
        if evidence == raw_base:
            items = base_path
        else:
            items = folder / f'{len(jobs)}.records'
            items.write_bytes(evidence)
        jobs.append('\t'.join([task, sym, str(stmt), str(items)]))
        expected.append(outcome)

    manifest = folder / 'jobs'
    manifest.write_text('\n'.join(jobs) + '\n')
    cmd = ['lake', 'env', 'lean', '--run', str(HERE / 'Gate.lean'), table, arch, str(manifest)]
    result = subprocess.run(cmd, cwd=CORE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    lines = result.stdout.splitlines()
    if result.returncode != int(test) or lines[-len(expected):] != expected:
        raise ValueError(f'{arch}: expected receipt answers and controls:\n{result.stdout}')
    check_dependencies(lines[:-len(expected)])
    return (elf_dig, b3_dig, b32_dig), len(expected) - 3


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('arch', choices=['x86_64', 'arm64'])
    p.add_argument('elf_gate_obj')
    p.add_argument('b3_slice_obj')
    p.add_argument('b32_verdict_obj')
    p.add_argument('--controls', action='store_true')
    p.add_argument('--rebuild', action='store_true')
    args = p.parse_args()
    build(force=args.rebuild)
    with TemporaryDirectory() as tmp:
        (elf_dig, b3_dig, b32_dig), n_controls = receive(
            args.arch, args.elf_gate_obj, args.b3_slice_obj, args.b32_verdict_obj,
            Path(tmp), test=args.controls)
    extra = f' ({n_controls} controls refused)' if args.controls else ''
    print(f'shown: elf_gate={elf_dig} b3_slice={b3_dig} b32_verdict={b32_dig} ({args.arch}){extra}')


if __name__ == '__main__':
    main()
