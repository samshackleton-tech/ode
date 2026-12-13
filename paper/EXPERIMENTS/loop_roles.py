"""Offline experiment in selecting an induction step by mathematical role.

    python3 paper/EXPERIMENTS/loop_roles.py build NEW_ADVISER_DIR
    python3 paper/EXPERIMENTS/loop_roles.py ladder DIR PREP LIBRARY OUT [--formal i] [--early]
    python3 paper/EXPERIMENTS/loop_roles.py twice DIR ADVANCE_DIRECTORY OUT

DIR holds a disposable adviser. The ordinary verifiers never import it.
"""
import argparse
from collections import Counter
from contextlib import contextmanager
import os
from pathlib import Path
import sys

from advance import SMALL_ID
from contract_evidence import CORE, HERE, audit, check, ode_canon, read
from elf_fixture import changed
from immediate_matches import Direct, Meter, make
from ladder_argument import entry, lines, observe
from ladder_continuation import LIMIT, inputs
from operation_boundary import Stop, replay
import prove
import session


def compile_roles(directory):
    # Compile just the selector and its tests into the experimental advice
    # module. The session loop is the existing incremental driver.
    selector = read(HERE/'Advance.lean').decode()
    assert selector.count('namespace Advance\n') == selector.count('end Advance\n') == 1
    start = selector.index('namespace Advance\n')
    end = selector.index('end Advance\n', start) + len('end Advance\n')
    advice = read(CORE/'Advice.lean').decode()
    here = advice.index('/-- The advice `odeprove` gives')
    advice = advice[:here] + selector[start:end] + '\n' + advice[here:]
    assert advice.count('specMeta := specMetaFor ctx') == 1
    make(directory, advice=advice.replace('specMeta := specMetaFor ctx', 'specMeta := Advance.annotate ctx'))


STAGES = {'motion': ('current', 'step', 'successor'), 'finish': ('current', 'step')}


def choices(reply, kind):
    """All proposals, keyed by definition and formal. Keep refusals too."""
    result = {}
    for line in reply.lines:
        if not line.startswith(kind + ' '):
            continue
        fields = line.split()
        if len(fields) < 4:
            raise Stop(f'incomplete {kind} row')
        _, fn, arg, *plan = fields
        if (fn, arg) in result:
            raise Stop(f'duplicate {kind} row')
        if plan[0] != 'stop' and (plan[0] != 'plan' or len(plan) != 1 + len(STAGES[kind])):
            raise Stop(f'malformed {kind} plan')
        result[fn, arg] = tuple(plan)
    return result


def advancing(reply, formal, single):
    roles = frozenset((fn, arg) for fn, arg in choices(reply, 'motion')
                      if formal is None or formal == arg)
    if not roles or (single and len(roles) != 1):
        raise Stop(f'{len(roles)} choices for current')
    return roles


def agreed(reply, kind, roles, stage):
    options = choices(reply, kind)
    if not roles or not roles.issubset(options):
        raise Stop(f'missing role at {kind} {stage}')
    plans = {options[key] for key in roles}
    if len(plans) != 1:
        raise Stop(f'different plans at {kind} {stage}')
    plan, = plans
    if plan[0] == 'stop':
        raise Stop(' '.join(plan))
    slot = plan[1 + STAGES[kind].index(stage)]
    if not slot.isdecimal():
        raise Stop(f'missing {stage} occurrence')
    return int(slot)


def pending(reply):
    # specGoal counts openings for this goal only. Even at the same PC,
    # zero after an opening means a fresh question, not another stage.
    return reply.is_need('spec') and reply.opened > 0


def openings(s, kind, roles, policy=None):
    schedule = []
    for stage in STAGES[kind]:
        slot = agreed(s.r, kind, roles, stage)
        schedule.append(slot)
        s.expand(slot)
        s.arithmetic()
        if policy is not None and stage == 'step' and s.r.is_need('held'):
            policy.match(s)
        if not pending(s.r):
            break
    return tuple(schedule)


def step(s, policy, formal, *, single=True):
    """One equality. Each role must prescribe the same openings throughout."""
    roles = advancing(s.r, formal, single)
    schedule = openings(s, 'motion', roles, policy)
    if pending(s.r):
        raise Stop('the same equality remains after the successor')
    return roles, schedule


def exit_values(s, roles):
    """The argument now has a greatest value instead of a successor."""
    outputs = 0
    while s.r.is_need('spec'):
        operands = prove._goal_operands(s.r)
        if len(operands) != 1:
            raise Stop('expected a return value')
        outputs += 1
        # An isolated output needs exposing. A scalar result can answer
        # directly even if two states tie. For a connected wrapper we
        # require all the proposals; silence does not authorize an opening.
        result, = operands
        links = [degree for i, _, goal, _, degree, _ in s.r.spec_meta if goal and i == result]
        if len(links) != 1:
            raise Stop('expected one result application')
        _, scalar = prove._spec_open_hints(s.r.lines)
        if not links[0] or result in scalar:
            s.expand(result)
            s.arithmetic()
            if not pending(s.r):
                continue
        openings(s, 'finish', roles)
        if pending(s.r):
            if len(s.r.carry_ks) != 1:
                raise Stop('expected one value to carry at the return')
            s.give(f't carry {s.r.carry_ks[0]}')
            s.arithmetic()
    if not s.r.is_shown:
        raise Stop(s.r.raw[:90])
    return outputs


@contextmanager
def adviser(directory, st, head, start, budget, meter=Meter):
    """Use the lab tool for discovery in this single process only."""
    name = next(l[4:] for l in reversed(head) if l.startswith('for '))
    ordinary = session.EXE
    alternate = (directory/'.lake/build/bin/odeprove').resolve(strict=True)
    assert not alternate.samefile(ordinary)
    try:
        session.EXE = str(alternate)
        s = meter(st, name, head, start, budget)
        try:
            s.ask()
            yield s
        finally:
            s.q.close()
    finally:
        session.EXE = ordinary


def generate(directory, st, head, start, formal):
    policy = Direct(None, False, False)
    roles, schedules = Counter(), []
    with adviser(directory, st, head, start, LIMIT) as s:
        try:
            while True:
                s.branches()
                if not s.r.is_need('spec') or len(prove._goal_operands(s.r)) != 2:
                    break
                policy.prepare(s)
                keys, slots = step(s, policy, formal)
                roles[keys] += 1
                schedules.append(slots)
            if len(roles) != 1:
                raise Stop('expected one common role through the loop')
            print('return after', s.asks, 'requests:', s.r.raw.splitlines()[0], flush=True)
            print('return values', exit_values(s, next(iter(roles))))
        finally:
            print('roles', dict(roles), 'first openings', schedules[:1], 'requests', s.asks)
    return s.body, schedules


def ladder(args):
    st, head, _ = inputs(args.prep)
    initial = entry()
    start = initial
    if args.early:
        # The registered perturbation at entry, before the producer starts.
        start = initial[:5] + ['t open 5'] + [f't open {i}' for i in range(7, 20, 2)] + initial[12:]
    body, schedules = generate(args.directory, st, head, start, args.formal)
    # The reference enters only the controls, after generation.
    replay(args.prep, args.library, args.out, st, head, initial, body, False)
    if args.early:
        frozen = audit.split_proof_bundle(audit.read_proof(args.library).decode())[2].splitlines()
        i = len(head) + len(initial)
        assert f't open {schedules[0][0]}' != frozen[i]
        pc, msg = observe(st, head, start + frozen[i:i+5], args.out/'stale.prefix')
        assert pc is not None and msg.startswith('refused:'), msg[:200]
        print('stale', frozen[i], 'versus', schedules[0][0])


def twice(args):
    for arch in ('x86_64', 'arm64'):
        folder = args.advance/arch
        st, src, obj = (folder/('twice.' + ext) for ext in ('statement', 'ode', 'o'))
        canon = ode_canon.canonicalize_file(str(src), 'twice', arch)
        assert canon['contract_id'] == SMALL_ID
        glossary = canon['glossary']
        fn, = [k for k, name in glossary.items() if name == 'remaining']
        formal, = [k.split('.')[1] for k, name in glossary.items()
                   if name == 'cursor' and k.startswith(fn + '.')]
        head = read(folder/'head').decode().splitlines()
        for mode, arg in [('named', formal), ('inferred', None)]:
            body, _ = generate(args.directory, st, head, [], arg)
            trial = args.out/f'{arch}-{mode}.o'
            with trial.open('xb') as f:
                f.write(changed(read(obj), body=lines(head + body).encode()))
            report = check(trial, cid=SMALL_ID)
            print(arch, mode, 'both shown', report['proof_bytes'], 'bytes')


def ambiguity():
    # Even identical actions must stop the original, one-formal policy.
    rows = ['motion walk i plan 1 - 2', 'motion walk x plan 1 - 2']
    for order in (rows, rows[::-1]):
        r = prove.parse_reply(lines(['need spec'] + order))
        try:
            advancing(r, None, True)
        except Stop as e:
            assert '2 choices' in str(e)
        else:
            raise AssertionError('accepted two advancing formals')
        only = advancing(r, 'x', True)
        assert only == {('walk', 'x')} and agreed(r, 'motion', only, 'current') == 1


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    commands.add_parser('build').add_argument('directory', type=Path)
    loop = commands.add_parser('ladder')
    for path in ('directory', 'prep', 'library', 'out'):
        loop.add_argument(path, type=Path)
    loop.add_argument('--formal')
    loop.add_argument('--early', action='store_true')
    small = commands.add_parser('twice')
    for path in ('directory', 'advance', 'out'):
        small.add_argument(path, type=Path)
    args = parser.parse_args()
    ambiguity()
    if args.action == 'build':
        compile_roles(args.directory)
    else:
        args.out.mkdir()
        try:
            (ladder if args.action == 'ladder' else twice)(args)
        except Stop as e:
            sys.exit(f'no proof found: {e}')
