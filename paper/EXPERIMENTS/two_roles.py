"""Compare one advancing formal with one agreed action on frozen loop entries.

    python3 paper/EXPERIMENTS/loop_roles.py build LAB
    python3 paper/EXPERIMENTS/two_roles.py LAB NEW_DIRECTORY

The synthetic controls do not use the adviser. The real trials all use
the same adviser and both ordinary verifiers.
"""
import json
import os
from pathlib import Path
import re
import sys

from advance import SMALL, SMALL_ID, loop_part
from contract_evidence import HERE, audit, check, ode_canon, read, save
from immediate_matches import Direct, Meter
from ladder_argument import lines
from loop_roles import Stop, advancing, adviser, agreed, ambiguity, choices, exit_values, step
import prove
import session


# Separate control for two early completions. Opening walk(i+1) exposes
# lower(0). Opening walk(i) then settles the equality without recursion.
# At the return, opening identity alone settles the result.
EARLY = '''spec fn lower(k: nat) -> nat decreases k {
    if k == 0 { 0 } else { lower(k - 1) }
}
spec fn walk(cursor: nat) -> nat { lower(0) }
spec fn seed(n: nat) -> nat { walk(0) }
spec fn identity(n: nat) -> nat { n }
extern "C" fn early(n: trace u64<0..101>) -> trace u64
    ensures result == identity(n)
    stack(0)
{
    for i in 0..n
        invariant seed(n) == walk(i)
    {
    }
    return n
}
'''

# At exit i == n. Two final cursors tie, but identity gives the
# requested number directly: no choice between final states is needed.
TIED = '''spec fn identity(n: nat) -> nat { n }
spec fn lower(n: nat, k: nat) -> nat decreases k {
    if k == 0 { identity(n) } else { lower(n, k - 1) }
}
spec fn walk(n: nat, cursor: nat, tag: nat) -> nat { lower(n, 0) }
extern "C" fn tied(n: trace u64<0..101>) -> trace u64
    ensures result == identity(n)
    stack(0)
{
    for i in 0..n
        invariant identity(n) == walk(n, i, 0), identity(n) == walk(n, n, 1)
    {
    }
    return n
}
'''

IDS = {'once': 'sldqe5k7fzlzegniz4lr5s4yynz76w3xmlgwovq2cyzbfrtu3evq',
       'offset': '6y57adb47n5mempon6uc6p52wm6ugwlu4q2mqlnsqcjzfvbwayka',
       'twice': SMALL_ID,
       'early': 'ncye5gdcq4khor6zes2mlrxzg3jjjiscnxhygcsueydehua43tya'}


class Reversed(Meter):
    """Change only the order in which the producer sees proposals."""
    def query(self, *records):
        r = super().query(*records)
        rows = list(r.lines)
        positions = [i for i, l in enumerate(rows) if l.startswith(('motion ', 'finish '))]
        if len(positions) < 2:
            return r
        for i, p in zip(positions, [rows[j] for j in reversed(positions)]):
            rows[i] = p
        self.local['reversals'] += 1
        return prove.parse_reply('\n'.join(rows))


class LoseOne(Meter):
    """Withhold advice from the first return question, not the call graph."""
    count = 1

    def query(self, *records):
        r = super().query(*records)
        if self.asks == 1:
            self.roles = choices(r, 'motion').keys()
            assert len(self.roles) == 2
        if not self.local['removed'] and choices(r, 'finish'):
            rows = list(r.lines)
            selected = [l for l in rows if l.startswith('finish ') and tuple(l.split()[1:3]) in self.roles]
            assert len(selected) == 2
            for row in selected[:self.count]:
                rows.remove(row)
                self.local['removed'] += 1
            return prove.parse_reply('\n'.join(rows))
        return r


class LoseBoth(LoseOne):
    count = 2


def synthetic():
    ambiguity()
    for reverse in (False, True):
        def reply(*rows):
            return prove.parse_reply(lines(['need spec', *(rows[::-1] if reverse else rows)]))
        m = 'motion walk i plan 1 3 2'
        f = 'finish walk i plan 4 5'
        r = reply(m, 'motion walk x plan 1 3 2')
        roles = advancing(r, None, False)
        assert roles == {('walk', 'i'), ('walk', 'x')}
        assert agreed(r, 'motion', roles, 'step') == 3
        assert agreed(reply(f, 'finish walk x plan 4 5'), 'finish', roles, 'step') == 5
        for kind, stage, rows, why in [
            ('motion', 'current', [m, 'motion walk x plan 9 3 2'], 'different plans'),
            ('motion', 'step', [m, 'motion walk x plan 1 6 2'], 'different plans'),
            ('motion', 'successor', [m, 'motion walk x plan 1 3 6'], 'different plans'),
            ('motion', 'step', [m], 'missing role'),
            ('motion', 'step', ['motion walk i plan 1 - 2', 'motion walk x plan 1 - 2'], 'missing step'),
            ('finish', 'current', [f, 'finish walk x plan 7 5'], 'different plans'),
            ('finish', 'step', [f, 'finish walk x plan 4 6'], 'different plans'),
            ('finish', 'step', [f], 'missing role'),
            ('finish', 'step', ['finish walk i'], 'incomplete'),
            ('finish', 'step', ['finish walk i plan 4'], 'malformed'),
            ('finish', 'step', [f, f], 'duplicate'),
        ]:
            try:
                agreed(reply(*rows), kind, roles, stage)
            except Stop as e:
                assert why in str(e), (why, e)
            else:
                raise AssertionError((kind, stage, rows))


def variants(glossary, fn):
    if fn in ('early', 'tied'):
        yield fn, None
        return
    yield 'single', None
    yield 'action', None
    wrapper, = [k for k, v in glossary.items() if v == 'remaining']
    for name in ('cursor', 'answer', 'bias'):
        if name != 'bias' or fn == 'offset':
            arg, = [k.split('.')[1] for k, v in glossary.items()
                    if v == name and k.startswith(wrapper + '.')]
            yield name, arg
    assert 'absent' not in glossary.values()
    yield 'absent', 'absent'


def direct(lab, st, head, mode, formal, meter):
    # The extra controls set up or inspect a question. Only the formal and
    # the choice of policy go to step; it never sees a reference continuation.
    with adviser(lab, st, head, [], 100, meter) as s:
        if mode == 'early':
            s.expand(prove._goal_operands(s.r)[1])
            assert s.r.opened == 1
        policy = Direct(None, False, False)
        policy.prepare(s)
        why = ''
        try:
            roles, _ = step(s, policy, formal, single=mode != 'action')
            if mode == 'tied':
                role, = roles
                assert choices(s.r, 'finish')[role] == ('stop', 'tied', 'final', 'applications')
            outputs = exit_values(s, roles)
            assert outputs == 1
        except Stop as exc:
            why = str(exc)
            assert not s.r.is_shown and s.r.is_need('spec')
    assert bool(why) != s.r.is_shown
    if isinstance(s, LoseOne):
        assert s.local['removed'] == meter.count and why == 'missing role at finish current', why
        assert s.asks == 5, 'opened another definition after the advice disappeared'
    return s.body, s.asks, why, s.local['reversals']


def run(lab, folder, arch, fn, source):
    folder.mkdir()
    src, obj, st = (folder/('test.' + ext) for ext in ('ode', 'o', 'statement'))
    save(src, source)
    canon = ode_canon.canonicalize_file(str(src), fn, arch)
    cid = IDS['early' if fn == 'tied' else fn]
    assert canon['contract_id'] == cid
    search = {}
    a = audit.pack_verified(str(src), str(obj), fn_name=fn, target=arch,
                            c_abi=True, verifier='both', search=search)
    assert a['verdict'] == 'shown' and a['contract_b32'] == cid
    check(obj, cid=cid)
    sym = a['symbol']
    auto = audit.read_proof(obj)
    order, helpers, raw = audit.split_proof_bundle(auto.decode())

    def candidate(path, records, failure):
        from elf_fixture import changed
        with path.open('xb') as f:
            f.write(changed(read(obj), body=records))
        return check(path, cid=cid, failure=failure)
    assert order in (None, [sym]) and bool(helpers) == (fn in ('early', 'tied'))
    spec = ode_canon.bind_symbol(a['canonical_ocl'], sym) + '\n' + helpers
    save(st, lines(prove.statement(spec, [(str(obj), sym)])))
    original = raw.splitlines()
    end = next(loop_part(st, original, sym, folder))
    head = original[:end]
    save(folder/'head', lines(head))
    save(folder/'search.json', json.dumps(search))
    attempts = search[sym]['attempts']
    print(arch, fn, cid, 'entry', end, 'auto', len(auto), 'bytes',
          sum(x['queries'] for x in attempts), 'requests including',
          sum(x['trim_queries'] for x in attempts), 'trim')
    fixed = [obj, st, folder/'head']
    before = list(map(read, fixed))
    ordinary = session.EXE
    answers, stops = {}, {}
    for mode, arg in variants(canon['glossary'], fn):
        first = None
        for meter in (Meter, Reversed):
            body, asks, why, reversals = direct(lab, st, head, mode, arg, meter)
            assert session.EXE == ordinary and 0 < asks <= 100
            if meter == Reversed and fn in ('once', 'offset'):
                assert reversals > 0
            suffix = '' if meter == Meter else '-reverse'
            proposal = folder/(mode + suffix + ('.partial.o' if why else '.o'))
            records = audit.format_proof_bundle(order or [sym], helpers, lines(head + body)).encode()
            failure = {'odeverify': 'need spec', 'verify2': 'proof ended early'} if why else None
            verdict = candidate(proposal, records, failure)
            assert verdict['target'] == {'x86_64': 'x86-64', 'arm64': 'arm64'}[arch]
            current = (audit.read_proof(proposal), asks, why)
            if meter == Meter:
                first = current
            else:
                assert current == first, (fn, mode, 'order changed outcome')
            if why:
                stops[mode] = why
            else:
                answers[mode] = current[0]
            print(mode + suffix, asks, 'requests', [int(l.split()[2]) for l in body if l.startswith('t open ')],
                  'reversed', reversals, why or f'shown {len(current[0])} bytes')
    if fn == 'once':
        for meter in (LoseOne, LoseBoth):
            body, asks, why, _ = direct(lab, st, head, 'action', None, meter)
            partial = folder/f'lost-{meter.count}.partial.o'
            candidate(partial, lines(head+body).encode(),
                      {'odeverify': 'need spec', 'verify2': 'proof ended early'})
            print('withheld', meter.count, why, 'after', asks, 'requests')
    assert list(map(read, fixed)) == before
    # Check the observed results only after all producers have finished.
    expected = {'once': {'action', 'cursor', 'answer'}, 'twice': {'single', 'action', 'cursor'},
                'offset': {'cursor'}, 'early': {'early'}, 'tied': {'tied'}}[fn]
    assert set(answers) == expected and len(set(answers.values())) == 1, (fn, list(answers))
    reasons = {'single': '2 choices for current', 'action': 'different plans at motion current',
               'bias': 'the same equality remains after the successor'}
    assert all(why == reasons.get(k, '0 choices for current') for k, why in stops.items()), stops
    directed, = set(answers.values())
    assert directed != auto
    if fn != 'tied':
        assert len(directed) == len(auto)
    def rows(proof):
        return [l for l in proof.splitlines() if not l.startswith(b't ')]
    assert rows(directed) == rows(auto)
    print('same directed files; only decisions differ from automatic')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    lab, out = map(Path, sys.argv[1:])
    out.mkdir()
    synthetic()
    once, offset = re.findall(r'```ode\n(.*?)```', read(HERE/'prereg-two-roles.md').decode(), re.S)
    for name, code in [('early', EARLY), ('once', once), ('offset', offset), ('twice', SMALL), ('tied', TIED)]:
        for target in ('x86_64', 'arm64'):
            run(lab, out/(name + '-' + target), target, name, code)
    for arch in ('x86_64', 'arm64'):
        from elf_fixture import changed
        early, tied = (read(out/(n+'-'+arch)/'test.o') for n in ('early','tied'))
        assert changed(early, body=b'') == changed(tied, body=b'')
