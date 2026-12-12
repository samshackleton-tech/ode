"""Cross-check the case view with independent prefix requests on supplied files.

    python3 paper/EXPERIMENTS/proof_cases.py OBJECT PROOF EXPECTED_ID

Use the two verifiers first. Then ask odeprove --locate about the original
prefixes, rather than asking the outline code to confirm its own ranges.
"""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from contract_evidence import audit, ode_canon, read, save
import ode_proof_view
import prove
import statement


def leaves(node, path, lines):
    """Use the actual k record, not its rendering in the outline."""
    assert lines[node['line']-1].split()[:2] == ['t', 'split']
    tag, *tokens = lines[node['row_line']-1].split()
    assert tag == 'k'
    r = prove.parse_row(' '.join(tokens))
    for arm, fact in zip(node['arms'], (r, prove.negation(r)), strict=True):
        conditions = path + [fact]
        if 'split' in arm:
            yield from leaves(arm['split'], conditions, lines)
        else:
            yield node['pc'], arm['first'], arm['last'], conditions


def check(obj, proof, cid):
    report = ode_proof_view.inspect(obj, proof, expect=cid)
    assert report['verdict'] == 'shown', report
    with proof.open(encoding='utf-8') as f:
        bundle = f.read()
    lines = bundle.splitlines()
    order, helpers, raw = audit.split_proof_bundle(bundle)
    canonical = audit.audit_binary(str(obj), str(proof), expect_contract=cid, verifier='both')
    assert canonical['verdict'] == 'shown' and canonical['binary_b32'] == report['binary_b32']
    assert ode_canon.blake3_b32(read(proof)) == report['proof_b32']
    name = canonical['symbol']
    spec = ode_canon.bind_symbol(canonical['canonical_ocl'], name) + '\n' + helpers
    decoded = statement.statement(spec, [(str(obj), sym) for sym in (order or [name])])
    start = len(lines) - len(raw.splitlines())
    total = arms = probes = with_facts = 0
    gaps = []
    with TemporaryDirectory() as d:
        st, pf = Path(d)/'check.statement', Path(d)/'prefix.proof'
        save(st, '\n'.join(decoded) + '\n')
        for fn in report['functions']:
            assert not fn.get('other_splits'), fn['function']
            total += len(fn['split_lines'])
            for node in fn.get('cases', []):
                for pc, first, last, conditions in leaves(node, [], lines):
                    arms += 1
                    seen = 0
                    if first is not None:
                        for n in range(first, last+1):
                            tag = lines[n-1].split()[:1]
                            if tag != ['t'] and not (tag == ['r'] and lines[n-2].split()[:1] != ['r']):
                                continue
                            save(pf, '\n'.join(lines[start:n-1]) + '\n')
                            at, sym, message = prove.locate(str(st), str(pf), only_fn=fn['function'])
                            probes += 1
                            facts = {prove.parse_row(line[3:], True) for line in message.splitlines()
                                     if line.startswith('fs ')}
                            if not facts:
                                continue
                            assert (at, sym) == (pc, fn['function']), (n, pc, at, sym)
                            assert all(r in facts for r in conditions), (n, conditions)
                            with_facts += 1
                            seen += 1
                    if not seen:
                        gaps.append((fn['function'], first, last))
    assert total == sum(line.split()[:2] == ['t', 'split'] for line in lines[start:])
    print(f'{total} splits, {arms} leaves, {probes} prefix requests, {with_facts} with facts')
    print('Leaves without a fact-bearing request:', gaps)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    check(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
