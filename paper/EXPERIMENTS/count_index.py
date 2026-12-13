"""Produce and compare two suppliers for each BLAKE3 index promise.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_index.py REFERENCE NEW_DIRECTORY

Use the same reference as count_client.py. No caller files are needed.
The input beyond the commissioned range goes to the model only.
"""
from collections import Counter
from itertools import product
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from bit_client import manifest
from bit_delivery import leaf, pair, store
import blake_stream
from contract_evidence import CORE, lean_replay, require_assertions
import count_client as client
from delivery import install, produce, recipient

SUPPLIERS = '0fc537429f3a4c21eae7865d49d03fc0c3749c1e6fab0bf19f95ac978bfa769f'
INDEX = '''extern "C" fn locate(i: u64<0..18446744073709551615>) -> u64
    ensures result == i >> {shift}
    stack(0)
{{
    {body}
}}
'''
METHODS = {
    'direct': 'return i >> {shift}',
    'end': '''let n: u64 = i + 1
    let full: u64 = n >> {shift}
    let edge: u64 = full << {shift}
    let one: u64 = 1
    let zero: u64 = 0
    let trim: u64 = select(n == edge, one, zero)
    return full - trim''',
}


def prepare(reference):
    client.prepare(reference)
    for name in ('BitDelivery', 'CountClient'):
        blake_stream.build(CORE, name)


def pin_pairs(folder, stem, expected, copy=None):
    """Pin exactly the object and proof per target, width and method, including on the copy."""
    require_assertions()
    roots = [folder/arch/str(d)/method/stem
             for arch, d, method in product(client.ARCHES, client.IDS, METHODS)]
    digest = manifest(folder, [p.with_suffix(ext) for p in roots for ext in ('.o', '.proof')])
    assert digest == expected, digest
    if copy is not None:
        for p in roots:
            store(copy/p.relative_to(folder), *pair(p))
        pin_pairs(copy, stem, expected)


def pin(folder, copy=None):
    pin_pairs(folder, 'leaf', SUPPLIERS, copy)


def supply(folder):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    folder.mkdir(parents=True)
    for d, (need, _) in client.contracts().items():
        shift = d.bit_length()-1
        for method, body in METHODS.items():
            src = INDEX.format(shift=shift, body=body.format(shift=shift))
            for arch in client.ARCHES:
                path = folder/arch/str(d)/method/'leaf'
                store(path, *produce(arch, client.IDS[d][0], need, 'locate', src))
    pin(folder)


def receive(folder, stage, work):
    """The assembler can reuse the decoded, independently audited stage."""
    texts = client.contracts()
    pin(folder, stage)
    counts = Counter()
    for arch, d in product(client.ARCHES, client.IDS):
        root = stage/arch/str(d)
        cid, other = client.IDS[d]
        dep, _ = client.names(d)
        for method in METHODS:
            counts.update(leaf(work, root/method/'leaf', arch, cid, texts[d][0], other))
        a, short = pair(root/'direct/leaf')
        b, long = pair(root/'end/leaf')
        assert short == f'for {dep}\n'.encode() and long.startswith(short) and short != long
        counts[recipient(work, arch, a, long, cid, (dep, 'proof says more', 'proof says more'))] += 1
        counts[recipient(work, arch, b, short, cid, (dep, 'need branch', 'proof ended early'))] += 1
    assert counts == dict(shown=8, usage=8, binding=8, proof=16), counts
    print('index audits', dict(counts))
    pin(stage)


def replay(stage):
    pin(stage)
    result = lean_replay('CountIndex', stage, *(client.names(d)[0] for d in client.IDS))
    if result.returncode:
        print(result.stdout, result.stderr, file=sys.stderr)
        result.check_returncode()
    expected = []
    for name in ('reply', 'ceiling', 'frontier', 'outside', 'pair'):
        axioms = 'propext, Quot.sound' if name == 'outside' else 'propext, Classical.choice, Quot.sound'
        expected.append(f"'CountIndex.{name}' depends on axioms: [{axioms}]")
    last = 2**64-1
    for d, left, right in product(client.IDS, ('false', 'true'), ('false', 'true')):
        expected.append(f'bound {d} {left} {right} {last//d} {last}')
    assert result.stdout.splitlines() == expected, result.stdout
    pin(stage)
    return result.stdout


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    prepare(Path(sys.argv[1]))
    out = Path(sys.argv[2]).resolve()
    supply(out)
    with TemporaryDirectory() as tmp:
        lab, tools = Path(tmp)/'models', Path(tmp)/'tools'
        install(tools)
        receive(out, lab, tools)
        print(replay(lab), end='')
    pin(out)
