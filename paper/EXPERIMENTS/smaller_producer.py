"""Compare return proof producers, only in disposable trees.

    python3 paper/EXPERIMENTS/smaller_producer.py NEW_DIRECTORY

Build the usual verifiers first. Run the registered comparisons before
measuring the individual session messages in a separate replay.
"""
import ast
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

import case_start as cs
import comparison_placement as cp
from contract_evidence import CORE, ROOT, check, read, require_assertions, save
import ode_proof_view as view
import proof_choice as pc
import prove

FROZEN = '04db56c4564fc62fc194f20b8619acfbc55932212cfa7cbf9b0cf7a5e3ac92f9'
ENGINE = Path('proof-core/.lake/build/bin/odeprove')
ARCHES = ('x86_64', 'arm64')


def pin(root):
    rows = [str(p.relative_to(root)) + ' ' + sha256(read(p)).hexdigest() + '\n'
            for p in sorted(root.rglob('*')) if p.is_file()]
    assert len(rows) == 54 and sha256(''.join(rows).encode()).hexdigest() == FROZEN


def early():
    # Only the initial empty-proof attempt. Keep all retry logic.
    start = ('                    else:\n                        proof = p.solve([], allow_split=False)\n'
             '                    if proof is None and used_seed:')
    return cs.replace(cs.located(), start, start.replace('allow_split=False', 'allow_split=True'))


START = '''        while True:
            rep = next_rep if next_rep is not None else parse_reply(self.ask(proof))
            next_rep = None
            if rep.is_shown or self.finished(rep.raw):
                return proof
            what = rep.need_kind
            facts = [parse_row(x, rep.sparse_rows) for x in rep.raw_facts]
            goals = [parse_row(x, rep.sparse_rows) for x in rep.raw_goals]
            if what in ("entail", "same"):
                p = refutation(facts + [negation(goals[0])])
                if not p:
                    self.fail(proof, rep.raw)
                    return None
                proof = proof + proof_text(p)
                split_depth = 0
            elif what == "branch":
                p = refutation(facts, 0)
                proof = proof + (["t dead"] + proof_text(p) if p else ["t live"])
            elif what == "branch_neq":
                proof = proof + ["t live"]
            elif what == "spec" and rep.count == 1 and len(rep.carry_ks) <= 1:
                proof = proof + ([f"t carry {rep.carry_ks[0]}"] if rep.carry_ks else ["t open 0"])
'''

END = '''                    if cut is None or not allow_split or split_depth >= self.split_depth_cap or self.split_tries >= self.split_tries_cap:
                        self.fail(proof, rep.raw)
                        return None
                    proof = proof[:cut] + ["t split", "k " + row_text(dict(d.c), d.k)]
                    self.split_tries += 1
                    split_depth += 1
            else:
                self.fail(proof, rep.raw)
                return None
'''


def simple():
    # Keep the same comparison tests, sign choice and position calculation.
    text = early()
    a = text.index('\n', text.index('    def _solve_from(')) + 1
    b = text.index('\n\n_ORIG_PROVER_INIT', a)
    c = text.index('            elif what in ("below", "compare"):', a)
    d = text.index('                    if cut is not None:', c)
    assert a < c < d < b
    return text[:a] + START + text[c:d] + END + text[b:]


# Secondary diagnostic only. Session.read includes the initial reply. A
# Python request can return a previously received reply without any read.
METER = r'''
import json, sys
_read = Session.read
_ask = Session.ask


def measure_read(self):
    result = _read(self)
    print('adviser', file=sys.stderr)
    self.answers = getattr(self, 'answers', 0) + 1
    return result


def measure_ask(self, lines):
    n = self.answers
    reply = _ask(self, lines)
    note = [s for s in reply.splitlines() if s.startswith('case-start ')]
    row = [self.head, lines, reply.splitlines()[0], note, self.answers - n,
           1 + reply.count('\nfs ') + reply.count('\nf ')]
    print('asked', json.dumps(row), file=sys.stderr)
    return reply


Session.read = measure_read
Session.ask = measure_ask
'''


def builds(out):
    cs.build(out)
    trees = dict(P0=out/'ordinary', P1=out/'small', P2=out/'tools', Early=out/'early', Withheld=out/'absent')
    for key, folder in trees.items():
        if key != 'P2':
            cp.isolate(folder, 'original')
        if key in ('P1', 'Early'):
            shutil.copy2(trees['P2']/ENGINE, folder/ENGINE)
        path = folder/'proof-core/prove.py'
        if key in ('P1', 'Withheld', 'Early'):
            save(path, early() if key == 'Early' else simple())
        source = read(path).decode()
        loop, = [n for n in ast.walk(ast.parse(source))
                 if isinstance(n, ast.FunctionDef) and n.name == '_solve_from']
        print(key, 'lines', loop.end_lineno-loop.lineno+1, 'of', len(source.splitlines()),
              sha256(source.encode()).hexdigest())
    return trees


def intact(out, trees):
    cs.intact(out)
    pin(out/'inputs')
    for key, folder in trees.items():
        adviser = ROOT if key in ('P0', 'Withheld') else trees['P2']
        assert read(folder/ENGINE) == read(adviser/ENGINE)
        for file in ('Core.lean', 'session.py', '.lake/build/bin/odeverify',
                     'verify2-rs/target/release/ode-verify2'):
            assert read(folder/'proof-core'/file) == read(CORE/file)
    assert read(trees['P0']/'proof-core/prove.py') == read(CORE/'prove.py')
    for key in ('P1', 'Withheld', 'Early'):
        assert read(trees[key]/'proof-core/prove.py').decode() == (early() if key == 'Early' else simple())


def positions(rows, detail, obj):
    """Compare every proposed P1 split with its cut, complete prefix and case tree."""
    def tree(node):
        yield node['line']
        for arm in node['arms']:
            if 'split' in arm:
                yield from tree(arm['split'])

    final = cp.audit.read_proof(obj).decode().splitlines()
    proposed = []
    for i, (head, body, _, _, _, _) in enumerate(rows):
        if body[-2:-1] != ['t split']:
            continue
        prior, before, question, note, _, _ = rows[i-1]
        assert i > 0 and head == prior and before[:len(body)-2] == body[:-2]
        assert question in ('need compare', 'need below')
        (item, cols, depth, _), = cs.notes('\n'.join(note))
        assert prove._step_depth(body[:-2]) == item and depth > 0
        assert body[-1].startswith('k ') and len(body[-1].split()) - 2 <= cols
        line = len(head) + len(body) - 1
        assert final[:line+1] == head + body
        proposed.append(line)
    assert proposed == detail['split_lines'] == [i for top in detail['cases'] for i in tree(top)]


def omit(folder, fn, detail):
    cid = cp.EXPECTED[fn]
    first = min(detail['split_lines']) - 1
    from elf_fixture import changed
    obj = folder/'x.o'
    body = cp.audit.read_proof(obj).decode().splitlines()
    assert body[first] == 't split' and body[first+1].startswith('k ')
    bad = folder/'omit.o'
    with bad.open('xb') as f:
        f.write(changed(read(obj), body=('\n'.join(body[:first] + body[first+2:])+'\n').encode()))
    reason = pc.ORDER if fn in cp.SHOWN['original'] else pc.ARITH if fn == 'inline_change' else cp.MISSING
    result = check(bad, cid=cid, failure=reason)
    for name, end in [('odeverify', 'in ode_'+cid), ('verify2', f'(in `ode_{cid}`)')]:
        assert result['verifiers'][name]['output'].strip().endswith(end)
    save(folder/'rejection.json', json.dumps(result['verifiers']))


def test(out, group, key, tools, fn, arch):
    src = out/'inputs'/fn/arch/(fn+'.ode')
    d = out/group/key/fn/arch
    obj, result = cp.pack(tools, src, fn, arch, d)
    search, = result['search'].values()
    assert search['role'] == 'primary' and search['source'] == 'search'
    attempts = search['attempts']
    stats = cp.summary(result)
    stats['attempts'] = len(attempts)
    stats['facts'] = sum(a['fact_units'] for a in attempts)
    assert sum(e['units_after'] for a in attempts for e in a['events']) == stats['units']
    path = d/'stderr.log'
    log = read(path).decode().splitlines() if path.exists() else []
    marks = [s for s in log if s.startswith('case-start ')]
    stats['notes'] = len(marks)
    stats['leaves'] = sum(r[-1] for r in cs.notes('\n'.join(marks)))
    stats['shown'] = int(result['verdict'] == 'shown')
    # These are the observed outcomes, not a device for selecting a producer.
    wanted = cp.SHOWN['original'] if key == 'P0' else set() if key == 'Withheld' else cp.SHOWN['cursor']
    assert stats['shown'] == (fn in wanted), (key, fn, arch, result['verdict'])
    if stats['shown']:
        cid = cp.EXPECTED[fn]
        cp.same_build(obj, src.with_suffix('.o'))
        r = check(obj, cid=cid)
        assert r['symbol'] == 'ode_' + cid and r['target'] == arch.replace('_', '-')
        assert r['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
        assert r['coverage']['functions'] == 1 and r['coverage']['code_bytes'] == r['coverage']['text_bytes']
        stats['bytes'] = len(cp.audit.read_proof(obj))
        stats['divisions'] = cp.audit.read_proof(obj).count(b't split\n')
    else:
        failure = result['selected']
        assert failure['request'] == ('need below' if fn in cp.SHOWN['original'] else 'need compare')
        assert stats['splits'] == 0 and not obj.exists()
        if fn == 'before_return':
            assert not marks and failure['site']['phase'] == 'loop-entry'
        if fn == 'parity' and key not in ('P0', 'Withheld'):
            width = len(failure['arithmetic']['raw_goals'][0]) - 1
            assert marks and all(width > n for _, n, _, _ in cs.notes('\n'.join(marks)))
    if group == 'jobs':
        assert log == marks
        print(key, fn, arch, result['verdict'], stats)
        return stats

    # The added measurements must preserve every recorded search event.
    prior = out/'jobs'/key/fn/arch
    first = json.loads(read(prior/'pack.json'))
    assert result['search'] == first['search'] and result.get('selected') == first.get('selected')
    before = prior/'stderr.log'
    assert marks == (read(before).decode().splitlines() if before.exists() else [])
    if stats['shown']:
        assert read(obj) == read(prior/'x.o')
    rows = [json.loads(s[6:]) for s in log if s.startswith('asked ')]
    stats['answers'] = log.count('adviser')
    assert len(log) == len(marks) + stats['answers'] + len(rows)
    assert len(rows) == stats['discovery'] + stats['trim']
    starts = sum(a['queries'] > 0 for a in attempts)
    assert stats['answers'] == starts + sum(r[-2] for r in rows)
    assert sum(r[-1] for r in rows) == stats['facts']
    if key == 'P1' and stats['shown']:
        report = view.inspect(obj, expect=cp.EXPECTED[fn])
        detail, = report['functions']
        assert report['verdict'] == 'shown' and not detail['other_splits']
        positions(rows, detail, obj)
        omit(d, fn, detail)
    return stats, rows, [e for a in attempts for e in a['events']]


def repeats(rows):
    """Immediate repeated requests for precisely the same split prefix."""
    result = []
    for i, (a, b) in enumerate(zip(rows, rows[1:]), 1):
        if b[1][-2:-1] == ['t split'] and a[:2] == b[:2]:
            assert a[2:4] == b[2:4] and b[4] == 0
            result.append(i)
    return result


def attribute(data, fn):
    # Removing the extra requests leaves the small producer's entire
    # observed sequence, with the same positions and adviser reads.
    small, rows, events = data['P1']
    early_stats, more, steps = data['Early']
    extra = repeats(more)
    assert early_stats['answers'] == small['answers']
    assert [r for i, r in enumerate(more) if i not in extra] == rows
    assert len(extra) == small.get('divisions', 0)
    assert sum(more[i][-1] for i in extra) == early_stats['facts'] - small['facts']
    # The first of the two questions is a probe. Its successor makes
    # the actual choice and bears its arithmetic charge.
    rest = [e for i, e in enumerate(steps) if i+1 not in extra]
    assert all(steps[i-1]['units_after'] == 0 for i in extra)
    diff = [(a, b) for a, b in zip(events, rest, strict=True) if a != b]
    if fn == 'either':
        (a, b), = diff
        assert a['reply'] == 'need branch_neq' and a['units_after'] == 0 and b == dict(a, units_after=7)
    else:
        assert not diff


def compare(out, trees):
    functions = tuple(cp.programs())
    for key, folder in trees.items():
        for fn in functions:
            for arch in ARCHES:
                test(out, 'jobs', key, folder, fn, arch)

    # No metering code runs in the primary comparison. Add it to a new
    # copy of each producer, not to the adviser or either verifier.
    observed = {}
    for key, folder in trees.items():
        target = out/'instrument'/key
        cp.isolate(target, 'original')
        for file in (ENGINE, Path('proof-core/prove.py')):
            shutil.copy2(folder/file, target/file)
        save(target/'proof-core/session.py', read(CORE/'session.py').decode() + METER)
        observed[key] = target

    totals = {key: Counter() for key in trees}
    for fn in functions:
        for arch in ARCHES:
            data = {}
            primary = out/'jobs'/'P0'/fn/arch
            ordinary = json.loads(read(primary/'pack.json'))
            for key, folder in observed.items():
                data[key] = test(out, 'trace', key, folder, fn, arch)
                stats, rows, _ = data[key]
                if stats['shown']:
                    assert read(out/'jobs'/key/fn/arch/'x.o') == read(out/'jobs/P1'/fn/arch/'x.o')
                elif ordinary['verdict'] == 'no proof found':
                    assert json.loads(read(out/'jobs'/key/fn/arch/'pack.json'))['selected'] == ordinary['selected']
                totals[key].update(stats)
                totals[key]['repeat_split'] += len(repeats(rows))
            attribute(data, fn)
    for key, counts in totals.items():
        print('total', key, dict(counts))
    save(out/'summary.json', json.dumps(totals, indent=2) + '\n')


def run(out):
    require_assertions()
    if any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use the ordinary search limits')
    os.environ['ODE_PROOF_CACHE'] = '0'
    out.mkdir()
    cp.freeze(out/'inputs')
    pin(out/'inputs')
    trees = builds(out)
    intact(out, trees)
    compare(out, trees)
    intact(out, trees)


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve())
