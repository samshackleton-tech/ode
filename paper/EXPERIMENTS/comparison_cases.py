"""Offline experiment: split a return proof on the comparison that stalled.

    python3 paper/EXPERIMENTS/comparison_cases.py NEW_DIRECTORY

Only the test harness knows the examples. The producer takes the statement,
the export symbol, and the sign to try first. No entry environment lookup.
"""
import os
from pathlib import Path
import re
import sys

from proof_choice import (EXPECTED, HERE, ORDER, SHORT, audit, automatic, issue, certificate, check,
                          construct, divide, inspect, metrics, prepare, prove, read,
                          reject, save, sources)
import ode_proof_view


IDS = dict(EXPECTED,
           low='qv3pjiss2xhnjcn2cghv7hpyszpqgg2z5darkkmeisy753ghf6dq',
           distance='6fwehw75v6blgr6zxqwyl3clebd2u2ztuz6tppsitydtf6mogkia')
MISSING = {'odeverify': 'a proof of arithmetic is expected',
           'verify2': 'expected arithmetic proof for negated goal'}


def policy(reverse):
    def choose(kind, difference, facts):
        rows = [difference]
        if kind == 'compare':
            # The second sign separates equality from the remaining strict case.
            rows.append(-difference)
            if reverse:
                rows.reverse()
        for d in rows:
            if not prove.refutation(facts + [d]) and not prove.refutation(facts + [prove.negation(d)]):
                return [d]
        return []
    return choose


def leaves(node):
    return sum(leaves(a['split']) if 'split' in a else 1 for a in node['arms'])


def trial(fn, arch, obj, st, canon, reverse):
    name, cid = canon['symbol'], canon['contract_id']
    items, moves, asks, last = construct(st, name, policy(reverse))
    assert last.is_shown and asks <= 100, (asks, last.raw[:200])
    suffix = '.reverse' if reverse else ''
    proof = issue(obj, certificate(name, items).encode(), obj.with_suffix(suffix + '.direct.o'))
    report = check(proof, cid=cid)
    assert report['target'] == {'x86_64': 'x86-64', 'arm64': 'arm64'}[arch]
    assert report['coverage']['code_bytes'] == report['coverage']['text_bytes']
    probes, sites = inspect(st, name, read(st).decode().splitlines(), items, moves,
                           proof.with_suffix('.txt'))
    view = ode_proof_view.inspect(proof, expect=cid)
    part, = view['functions']
    assert view['verdict'] == 'shown' and not part['other_splits']
    assert len(part['split_lines']) == len(sites)
    trees = part['cases']
    sizes = [leaves(t) for t in trees]
    if fn in ('changed', 'low'):
        assert sizes == [3] and len(moves) == 2
        assert sites[0][1] == -sites[1][1]
        question = prove.parse_row(moves[0][2], sparse=True)
        assert sites[0][1] == (-question if reverse else question)
        assert [i for i in items if i in ('t eq', 't gt', 't lt')] == (
            ['t eq', 't lt', 't gt'] if reverse else ['t eq', 't gt', 't lt'])
    else:
        assert sizes == ([2, 2] if fn == 'either' else [2])
    print(fn, arch, 'reverse' if reverse else 'forward', 'shown', asks, 'requests',
          probes, 'prefixes, leaves per split tree', sizes,
          'items/steps/bytes', metrics(items, proof), 'code bytes', report['coverage']['code_bytes'])
    print('  sites', sites)

    # Negate the first row only, leaving the proof for the former order.
    first = items.index('t split')
    wrong = items[:first] + divide(-sites[0][1]) + items[first+2:]
    assert wrong != items
    expected = MISSING if moves[0][1] == 'compare' else ORDER
    reject(obj, cid, name, wrong, 'opposite'+suffix, expected)
    last_open = max(i for i, t in enumerate(items) if t == 't open 0')
    reject(obj, cid, name, items[:last_open], 'short'+suffix, SHORT)
    return audit.read_proof(proof)


def run(out):
    doc = read(HERE/'prereg-comparison-cases.md').decode()
    low, distance = re.findall(r'```ode\n(.*?)```', doc, re.S)
    for fn, source in dict(sources(), low=low, distance=distance).items():
        for arch in ('x86_64', 'arm64'):
            src, obj, st, canon = prepare(out/fn/arch, fn, source, arch, IDS[fn])
            frozen = read(obj), read(st)
            forward = trial(fn, arch, obj, st, canon, False)
            if fn in ('changed', 'low', 'distance'):
                other = trial(fn, arch, obj, st, canon, True)
                assert (other == forward) == (fn == 'distance')
            ordinary = automatic(fn, arch, src, obj, st, canon)
            assert ordinary == (fn in ('adjust', 'either'))
            assert (read(obj), read(st)) == frozen


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    directory = Path(sys.argv[1])
    directory.mkdir()
    run(directory)
