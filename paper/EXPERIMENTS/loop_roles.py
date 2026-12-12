"""Offline experiment in selecting an induction step by mathematical role.

    python3 paper/EXPERIMENTS/loop_roles.py build NEW_ADVISER_DIR
    python3 paper/EXPERIMENTS/loop_roles.py ladder DIR PREP CERTIFICATE OUT [--formal i] [--early]
    python3 paper/EXPERIMENTS/loop_roles.py twice DIR ADVANCE_DIRECTORY OUT

DIR holds a disposable adviser. The ordinary verifiers never import it.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import sys

from advance import SMALL_ID
from contract_evidence import CORE, HERE, audit, check, ode_canon, read, save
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
    start = selector.index('namespace Advance\n')
    end = selector.index('end Advance\n', start) + len('end Advance\n')
    advice = read(CORE/'Advice.lean').decode()
    here = advice.index('/-- The advice `odeprove` gives')
    advice = advice[:here] + selector[start:end] + '\n' + advice[here:]
    assert advice.count('specMeta := specMetaFor ctx') == 1
    make(directory, advice=advice.replace('specMeta := specMetaFor ctx', 'specMeta := Advance.annotate ctx'))


def choices(reply, kind, formal, function=None):
    result = []
    for line in reply.lines:
        if line.startswith(kind + ' '):
            _, fn, arg, *selection = line.split()
            if (formal is None or arg == formal) and (function is None or fn == function):
                result.append(((fn, arg), selection))
    return result


def unique(options, stage):
    if len(options) != 1:
        raise Stop(f'{len(options)} choices for {stage}')
    role, selection = options[0]
    if selection[0] != 'plan':
        raise Stop(' '.join(selection))
    slot = selection[{'current': 1, 'step': 2, 'successor': 3}[stage]]
    if not slot.isdecimal():
        raise Stop(f'missing {stage} occurrence')
    return role, int(slot)


def step(s, policy, formal):
    """The three openings for one equality. Only the middle one actually
    advances the recursion. The wrappers are bookkeeping."""
    role, current = unique(choices(s.r, 'motion', formal), 'current')
    fn, arg = role
    s.expand(current)
    _, target = unique(choices(s.r, 'motion', arg, fn), 'step')
    s.expand(target)
    s.arithmetic()
    policy.match(s)
    _, successor = unique(choices(s.r, 'motion', arg, fn), 'successor')
    s.expand(successor)
    return role, (current, target, successor)


def exit_values(s, role):
    """The argument now has a greatest value instead of a successor."""
    fn, arg = role
    outputs = 0
    while s.r.is_need('spec'):
        result, = prove._goal_operands(s.r)
        if not choices(s.r, 'finish', arg, fn):
            s.expand(result)
        _, current = unique(choices(s.r, 'finish', arg, fn), 'current')
        s.expand(current)
        _, target = unique(choices(s.r, 'finish', arg, fn), 'step')
        s.expand(target)
        s.arithmetic()
        # The result can already be the exact row the goal asked for.
        # Only a question still open on this value needs a carry item.
        if s.r.is_need('spec') and s.r.opened:
            if len(s.r.carry_ks) != 1:
                raise Stop('expected one value to carry at the return')
            s.give(f't carry {s.r.carry_ks[0]}')
            s.arithmetic()
        outputs += 1
    if not s.r.is_shown:
        raise Stop(s.r.raw[:90])
    return outputs


def generate(directory, st, head, start, formal):
    name = next(l[4:] for l in reversed(head) if l.startswith('for '))
    policy = Direct(None, False, False)
    roles, schedules = Counter(), []
    ordinary = session.EXE
    try:
        session.EXE = str((directory/'.lake/build/bin/odeprove').resolve(strict=True))
        s = Meter(st, name, head, start, LIMIT)
        try:
            s.ask()
            while True:
                s.branches()
                if not s.r.is_need('spec') or len(prove._goal_operands(s.r)) != 2:
                    break
                policy.prepare(s)
                role, slots = step(s, policy, formal)
                roles[role] += 1
                schedules.append(slots)
            if len(roles) != 1:
                raise Stop('expected one common role through the loop')
            print('return after', s.asks, 'requests:', s.r.raw.splitlines()[0], flush=True)
            n = exit_values(s, next(iter(roles)))
            print('return values', n)
        finally:
            s.q.close()
            print('roles', dict(roles), 'first openings', schedules[:1], 'requests', s.asks)
    finally:
        session.EXE = ordinary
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
    replay(args.prep, args.certificate, args.out, st, head, initial, body, False)
    if args.early:
        frozen = audit.split_proof_bundle(read(args.certificate).decode())[2].splitlines()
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
            pf = args.out/f'{arch}-{mode}.proof'
            save(pf, lines(head + body))
            check(obj, pf, SMALL_ID)
            print(arch, mode, 'both shown', len(read(pf)), 'bytes')


def ambiguity():
    # Advance.testTwoArguments exercises real applications on the Lean side.
    # Check that the Python consumer also requires uniqueness in both orders.
    rows = ['motion walk i plan 1 - 2', 'motion walk x plan 1 - 2']
    for order in (rows, rows[::-1]):
        r = prove.parse_reply(lines(['need spec'] + order))
        try:
            unique(choices(r, 'motion', None), 'current')
        except Stop as e:
            assert '2 choices' in str(e)
        else:
            raise AssertionError('accepted two advancing formals')
        assert unique(choices(r, 'motion', 'x'), 'current') == (('walk', 'x'), 1)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    commands.add_parser('build').add_argument('directory', type=Path)
    loop = commands.add_parser('ladder')
    for path in ('directory', 'prep', 'certificate', 'out'):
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
