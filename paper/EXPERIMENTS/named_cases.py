#!/usr/bin/env python3
"""Experimental return cases for the three programs in prereg-proof-choice.md.

    paper/EXPERIMENTS/named_cases.py try changed arm64 OUT a b
    paper/EXPERIMENTS/named_cases.py suite OUT

Use a new output directory. The names belong to the machine function at
entry, even if a register has a different value by the time it returns.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

from contract_evidence import CORE, HERE, check, issue, read, save
from proof_choice import (EXPECTED, automatic, certificate, construct, controls, inspect,
                          metrics, prepare, prove, sources, statement, zero_column)


class SelectionError(ValueError):
    """The proposed names do not identify distinct bit inputs."""


def bindings(st, canon):
    """Resolve only the entry environment, in declaration order."""
    cmd = ['lake', 'env', 'lean', '--run', str(HERE/'CaseInputs.lean'),
           statement.table_for(str(st)), str(st.resolve()), canon['symbol']]
    entries = subprocess.check_output(cmd, text=True, cwd=CORE)
    result, seen = {}, set()
    for record in entries.splitlines():
        key, bit, data = record.split(maxsplit=2)
        name = canon['glossary'].get(key)
        if name is None:
            raise SelectionError(f'no source name for entry argument {key}')
        row = prove.parse_row(data, sparse=True)
        assert row.k == 0 and len(row.c) == 1 and row.c[0][1] == 1
        assert bit in ('true', 'false')
        if name in result or row in seen:
            raise SelectionError(f'ambiguous entry binding for {name}')
        seen.add(row)
        result[name] = row if bit == 'true' else None
    return result


def select(env, names):
    if len(set(names)) != len(names):
        raise SelectionError('repeated entry argument')
    for name in names:
        if name not in env:
            raise SelectionError(f'{name} is not an entry number')
        if env[name] is None:
            raise SelectionError(f'the contract does not specify {name} < 2')
    return [env[name] for name in names]


def candidate(bit, goal, facts):
    # The case rows are -bit >= 0 and bit-1 >= 0. Never suggest another
    # split here if either is already impossible by local arithmetic.
    return (bit is not None and goal.get(bit.c[0][0]) != 0
            and not prove.refutation(facts + [-bit]) and not prove.refutation(facts + [bit - 1]))


def policy(allowed):
    def choose(kind, goal, facts):
        for bit in allowed:
            if candidate(bit, goal, facts):
                return [-bit]
        return []
    return choose


def attempt(obj, st, canon, env, names, label):
    name, cid = canon['symbol'], canon['contract_id']
    allowed = select(env, names)
    items, moves, asks, last = construct(st, name, policy(allowed))
    assert 0 < asks <= 100
    title = label.lstrip('.') or 'named'
    proof = obj.with_suffix(label + ('.direct.o' if last.is_shown else '.partial.o'))
    issue(obj, certificate(name, items).encode(), proof)
    if not last.is_shown:
        assert last.need_kind in ('below', 'compare')
        reason = 'need ' + last.need_kind
        check(proof, cid=cid, failure={'odeverify': reason, 'verify2': 'proof ended early'})
        goal = prove.parse_row(last.raw_goals[0], last.sparse_rows)
        facts = [prove.parse_row(line, last.sparse_rows) for line in last.raw_facts]
        unused = [k for k, v in env.items() if candidate(v, goal, facts)]
        assert set(unused).isdisjoint(names)
        print(title, 'no proof found:', reason, 'after', asks, 'requests')
        if unused:
            print('  Other inputs to consider at this comparison:', *unused)
        return None

    report = check(proof, cid=cid)
    assert report['coverage']['code_bytes'] == report['coverage']['text_bytes']
    probes, divisions = inspect(st, name, read(st).decode().splitlines(), items, moves,
                                proof.with_suffix('.txt'))
    lookup = {v.c[0][0]: k for k, v in env.items() if v is not None}
    assert all(len(rows) == 1 for _, _, _, rows in moves)
    sites = [(pc, lookup[zero_column(row)]) for pc, row in divisions]
    print(title, 'shown', asks, 'requests,', probes, 'inspection prefixes,',
          'items/steps/bytes', metrics(items, proof))
    print('  Splits in proof order (zero or positive):', ', '.join(f'{x} at return +{pc}' for pc, x in sites))
    return proof, items, sites


def bad_names(env, names, expected):
    try:
        select(env, names)
    except SelectionError as e:
        assert expected in str(e), e
        print('  rejected:', e)
        return
    raise AssertionError(names)


def respell(source, first, second):
    # Only the machine arguments and their uses. The mathematical formals
    # deliberately keep their old spelling. Substitute simultaneously.
    spec, machine = source.split('extern "C"')
    new = {'a': first, 'b': second}
    body, count = re.subn(r'\b[ab]\b', lambda m: new[m[0]], machine)
    assert count == 6
    return spec + 'extern "C"' + body


def compare(out, fn, arch, source, names):
    print(fn, arch)
    src, obj, st, canon = prepare(out, fn, source, arch, EXPECTED[fn])
    frozen = read(obj), read(st)
    env = bindings(st, canon)
    inferred = [k for k, v in env.items() if v is not None]
    assert attempt(obj, st, canon, env, [], '.none') is None
    successes = []
    for label, order in [('', names), ('.reversed', names[::-1]), ('.inferred', inferred)]:
        result = attempt(obj, st, canon, env, order, label)
        assert result is not None, (fn, arch, label)
        successes.append(result)
    (fwd, items, sites), (rev, _, other), (auto_names, _, _) = successes
    assert inferred == names and read(fwd) == read(auto_names)
    if fn == 'changed':
        assert [n for _, n in sites] == ['a', 'b', 'b']
        assert [n for _, n in other] == ['b', 'a', 'a']
        assert read(fwd) != read(rev)
        for x in names:
            assert attempt(obj, st, canon, env, [x], '.' + x) is None
        bad_names(env, ['a', 'a'], 'repeated')
        bad_names(env, ['absent'], 'not an entry')
        for variant, spelling in [('rename', ['left', 'right']), ('exchange', ['b', 'a'])]:
            _, o, s, c = prepare(out/variant, fn, respell(source, *spelling), arch, EXPECTED[fn])
            assert (read(o), read(s)) == frozen
            here = bindings(s, c)
            if variant == 'rename':
                assert c['glossary']['f0.a0'] == 'a'
                bad_names(here, names, 'not an entry')
            print(' ', variant)
            same, _, _ = attempt(o, s, c, here, spelling, '.corresponding')
            assert read(same) == read(fwd)
            if variant == 'exchange':
                literal, _, _ = attempt(o, s, c, here, names, '.literal')
                assert read(literal) == read(rev)
    else:
        assert sites == other and [n for _, n in sites] == names and read(fwd) == read(rev)
        bad_names(env, ['x'], 'does not specify')
    controls(fn, arch, obj, src, canon['contract_id'], canon['symbol'], items)
    ordinary = automatic(fn, arch, src, obj, st, canon)
    assert ordinary == (fn != 'changed') and (read(obj), read(st)) == frozen


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    examples = sources()
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    modes.add_parser('suite').add_argument('out', type=Path)
    one = modes.add_parser('try')
    one.add_argument('fn', choices=examples)
    one.add_argument('arch', choices=['arm64', 'x86_64'])
    one.add_argument('out', type=Path)
    one.add_argument('names', nargs='*')
    args = parser.parse_args()
    if args.mode == 'suite':
        args.out.mkdir()
        for fn, names in [('changed', ['a', 'b']), ('adjust', ['c']), ('either', ['c', 'd'])]:
            for target in ('x86_64', 'arm64'):
                compare(args.out/fn/target, fn, target, examples[fn], names)
    else:
        _, obj, st, canon = prepare(args.out, args.fn, examples[args.fn], args.arch, EXPECTED[args.fn])
        try:
            result = attempt(obj, st, canon, bindings(st, canon), args.names, '')
        except SelectionError as e:
            parser.error(str(e))
        if result is None:
            sys.exit(1)
        print('library:', result[0])
