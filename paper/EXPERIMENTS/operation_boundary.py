"""A local experiment: project helper results onto mathematical calls.

    python3 paper/EXPERIMENTS/operation_boundary.py PREP CERTIFICATE OUT [NAMES ...]

NAMES are qualified names from the source glossary. Without them, keep the
first returned operation. No function of the policy takes a phase or word.
The fixed induction scaffold and the separate controls do use fixture data.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import sys

from contract_evidence import audit, check, ode_canon, read, save
from ladder_argument import lines, observe, verify_prefix
from ladder_continuation import LIMIT, Script, current_step, finish, inputs
from swap_carrier import CORRECTED_ID, ENTRY
import prove
import session


class Stop(Exception):
    """The policy has no decision. Not a counterexample."""


def resolve(canon, names):
    if not names:
        return None
    _, fns, _ = ode_canon._parse_ocl_ast(canon['canonical'])
    keys = set()
    for name in names:
        found = [k for k in fns if canon['glossary'].get(k) == name]
        if len(found) != 1:
            raise Stop(f'{name}: expected one definition, found {len(found)}')
        keys.add(found[0])
    return keys


def added(before, after, slot):
    """An opening adds an equality. Find its other end and the values the
    opening introduced. New calls can displace the last goal operand."""
    if not after.is_need('spec') or after.opened != before.opened + 1:
        raise Stop('expected a single opening')
    left, right = prove._goal_operands(before)
    lhs, rhs = prove._goal_operands(after)
    if left != lhs or before.spec_meta[right][1] != after.spec_meta[rhs][1]:
        raise Stop('opening changed the goal operands')
    old = {(i, f): (held, degree) for i, f, _, held, degree, _ in before.spec_meta}
    links, values = [], []
    for i, f, _, held, degree, _ in after.spec_meta:
        h, d = old.get((i, f), (0, 0))
        if held and not h:
            values.append(i)
        if degree > d:
            links.append(i)
    if len(links) != 2 or slot not in links:
        raise Stop('expected one new call equality')
    links.remove(slot)
    return after.spec_meta[links[0]][1], values


class Boundary:
    def __init__(self, names):
        self.names = names
        self.selected = Counter()
        self.stats = Counter()

    def prepare(self, s):
        """Keep the arguments symbolically to see which calls produced
        them. Use an initializer's actual value instead when it returns
        no further call. Repeat for any newly exposed helper results."""
        tried = set()
        while True:
            _, scalar = prove._spec_open_hints(s.r.lines)
            fringe = [i for i, _, goal, held, degree, rec in s.r.spec_meta
                      if held and not (goal or degree or rec) and i not in scalar and i not in tried]
            if not fringe:
                return
            i = fringe[0]
            tried.add(i)
            plan = [f't open {i}']
            preview = s.query(*plan)
            while preview.is_need('held') and preview.can_hold:
                plan.append('t hold')
                preview = s.query(*plan)
            op, values = added(s.r, preview, i)
            if self.names is not None and op not in self.names:
                self.stats['excluded'] += 1
                continue
            if len(values) != len(plan) - 1:
                raise Stop('expected one fresh value per hold')
            _, scalar = prove._spec_open_hints(preview.lines)
            if any(k in scalar for k in values):
                # Do not infer the order of a mixture from a list of calls.
                if not all(k in scalar for k in values):
                    raise Stop('mixed scalar and forwarding arguments')
                plan[1:] = ['t open'] * len(values)
                preview = s.query(*plan)
                if added(s.r, preview, i)[0] != op:
                    raise Stop('the returned operation changed')
                self.stats['initializer batches'] += 1
            self.selected[op] += 1
            s.take(plan, preview)

    def candidates(self, s):
        accepted = []
        for k in s.r.held_matches:
            self.stats['trials'] += 1
            answer = s.query(f't held {k}')
            if answer.is_need('same') or answer.is_held_mismatch:
                self.stats['set aside'] += 1
            elif answer.is_need('spec') or answer.is_need('held'):
                accepted.append((k, answer))
            else:
                raise Stop('new question after a candidate: ' + answer.raw[:80])
        return accepted

    def match(self, s):
        """Use only a unique immediate match. A mere candidate that asks
        for equality of two more numbers is not an immediate match."""
        while s.r.is_need('held'):
            accepted = self.candidates(s)
            if len(accepted) > 1:
                raise Stop('several immediate matches')
            if accepted:
                k, answer = accepted[0]
                s.take([f't held {k}'], answer)
            else:
                answer = s.query('t open')
                if not (answer.is_need('spec') or answer.is_need('held')):
                    raise Stop('after opening: ' + answer.raw.splitlines()[0] + ' ' + str(answer.raw_goals[:1]))
                # Preparation introduces values. Matching may expose an
                # equality but must not start another scalar calculation.
                values = answer.count if answer.is_need('held') else answer.held
                if values > s.r.count:
                    raise Stop(f'matching introduced a value ({s.r.count} to {values})')
                self.stats['openings'] += 1
                s.take(['t open'], answer)


def build(s, boundary, shift):
    phase = 'entry'
    try:
        s.ask()
        for phase in (10, 11, 12, 2, 3, 4, 5, 6, 7, 8, 9):
            first = s.asks
            s.branches()
            if shift and phase == 10:
                # Extra legal work on an input and on a different word.
                old = s.r
                s.expand(0)
                s.expand(7)
                assert (s.r.held, s.r.count) == (old.held + 1, old.count + 1)
            boundary.prepare(s)
            for word in range(8):
                interval = current_step(s, phase, word)
                boundary.match(s)
                assert s.r.is_need('spec')
                s.expand(prove._goal_operands(s.r)[1])
            print(interval, 'eight words', s.asks - first, 'requests', flush=True)
        finish(s)
    except Stop as e:
        raise Stop(f'phase {phase}: {e}') from e
    finally:
        print(s.asks, 'requests', dict(boundary.stats), 'exposed', dict(boundary.selected))
        s.q.close()
    return s.body


def rival(q, body, start):
    """Find a real missing equality after discovery, not just any refusal."""
    for i in range(start, len(body)):
        if body[i].startswith('t held '):
            r = prove.parse_reply(q.ask(body[:i]))
            assert r.is_need('held')
            for k in r.held_matches:
                tag = f't held {k}'
                if tag != body[i] and prove.parse_reply(q.ask(body[:i] + [tag])).is_need('same'):
                    return i, tag
    raise AssertionError('control needs a candidate requiring an argument equality')


def run(prep, certificate, out, names, shift):
    canon = ode_canon.canonicalize_file(str(prep/'shared.ode'), ENTRY, 'arm64')
    assert canon['contract_id'] == CORRECTED_ID
    boundary = Boundary(resolve(canon, names))
    st, head, start = inputs(prep)
    body = build(Script(st, 'h16', head, start, LIMIT), boundary, shift)
    replay(prep, certificate, out, st, head, start, body, shift)


def replay(prep, certificate, out, st, head, start, body, shift):
    verify_prefix(st, 'h17', head + body, out/'through16.proof', 'shown')

    # Only now read the hand certificate. Require the same entry declarations
    # and reuse the suffix starting at h17. The full audit checks every use.
    frozen = read(certificate)
    assert ode_canon.blake3_b32(frozen) == 'rxwmo4iw4otwchvfsh5dgpv7mav3mjghylfk6ar6u27komovoifa'
    order, helpers, raw = audit.split_proof_bundle(frozen.decode())
    rows = raw.splitlines()
    first, last = len(head) + len(start), rows.index('for h17')
    assert rows[:first] == head + start
    proof = out/'trial.proof'
    def emit(file, b):
        save(file, audit.format_proof_bundle(order, helpers, lines(head + b + rows[last:])))
    emit(proof, body)
    obj = prep/'shared.o'
    result = check(obj, proof, CORRECTED_ID)
    assert result['target'] == 'arm64' and result['abi'].startswith('AAPCS64')
    print('both shown, identical:', read(proof) == frozen, 'bytes', len(read(proof)),
          'BLAKE3', ode_canon.blake3_b32(read(proof)), flush=True)

    # Deliberately use a rival that the advice named as a possible match.
    q = session.Session(str(st), head, 'h16', only=True)
    try:
        i, tag = rival(q, body, len(start))
    finally:
        q.close()
    bad = out/'rival.proof'
    wrong = body.copy()
    wrong[i] = tag
    emit(bad, wrong)
    failure = check(obj, bad, CORRECTED_ID, {'odeverify': 'a proof of arithmetic is expected',
                                             'verify2': 'expected arithmetic proof for negated goal'})
    assert all('h16' in record['output'] for record in failure['verifiers'].values())
    print('both rejected rival', wrong[i], 'for', body[i])
    if shift:
        prior = next(l for l in rows[first:last] if l.startswith('t held '))
        j = next(i for i in range(len(start), len(body)) if body[i].startswith('t held '))
        assert body[j] != prior
        _, msg = observe(st, head, body[:j] + [prior], out/'stale.prefix')
        assert 'the value held is of another use' in msg, msg[:200]
        print('stale', prior, 'versus', body[j])


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    parser = argparse.ArgumentParser(description=__doc__)
    for path in ('prep', 'certificate', 'out'):
        parser.add_argument(path, type=Path)
    parser.add_argument('names', nargs='*')
    parser.add_argument('--shift', action='store_true')
    args = parser.parse_args()
    args.out.mkdir()
    try:
        run(**vars(args))
    except Stop as e:
        sys.exit(f'no proof found: {e}')
