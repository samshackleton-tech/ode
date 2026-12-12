"""Reproduce the first ladder back-edge from frozen experiment snapshots.

    python3 paper/EXPERIMENTS/ladder_argument.py STATEMENT HEAD NEW_DIRECTORY

The partial proofs below are *not* proofs of the function. The original
statement and the proof head include all earlier functions in the bundle.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from contract_evidence import audit, read, save
import prove
import session
import statement

STMT = '0b1099a47ffd643d11a3801f73c37c67efc52315ad1cac7b31aaaca0b9fd4679'
HEAD = 'c0babd7e16ecb0d900e63b27923beb7ac58db33c897da07aacf6dda1339927e4'
PREFIX = '484a943770b1b0bca3d9001f051dca76930830b3f108e450867da1e25a40a95b'


def lines(xs):
    return '\n'.join(xs) + '\n'


def entry():
    """Transcription of the common 21-line entry prefix, not a search."""
    prefix = ['t open 0'] + ['t open'] * 4 + [f't open {k}' for k in range(6, 20, 2)]
    prefix += ['t live'] * 4 + ['t dead']
    prefix += ['r ' + prove.row_text({'v00115': k}, c) for k, c in [(1, 0), (-1, -1)]]
    prefix += ['s 0 1 1 1 1', 'q']
    assert sha256(lines(prefix).encode()).hexdigest() == PREFIX
    return prefix


def observe(st, head, body, out):
    save(out, lines(head + body))
    pc, fn, msg = prove.locate(str(st), str(out), only_fn='h16')
    assert fn == 'h16', msg[:200]
    report = [s for s in msg.splitlines() if s.startswith(('need ', 'obligation ', 'vo ', 'gs '))]
    print(out.name, f'+{pc}', *report[:5])
    return pc, msg


def verify_prefix(st, stop, proof, out, expected, rust_reason='proof ended early'):
    """Take whole functions up to, but not including, stop. Keep all definitions."""
    code = read(st).decode().splitlines()
    i = code.index('fn ' + stop)
    expected_order = [s[3:] for s in code[:i] if s.startswith('fn ')]
    if not expected_order or [s[4:] for s in proof if s.startswith('for ')] != expected_order:
        raise ValueError('expected proof headers for a nonempty prefix in statement order')
    last = expected_order[-1]
    shortened = code[:i] + [s for s in code[i:] if s.startswith('def ')]
    partial = out.with_suffix('.statement')
    save(partial, lines(shortened))
    save(out, lines(proof))
    for cmd in ([prove.EXE], audit._find_verify2()):
        run = subprocess.run(cmd + [statement.table_for(str(st)), str(partial), str(out)],
                             capture_output=True, text=True)
        msg = (run.stdout + run.stderr).strip()
        if expected == 'shown':
            assert run.returncode == 0 and msg.startswith('shown'), msg[:160]
        else:
            lean = cmd[0] == prove.EXE
            reason = expected if lean else rust_reason
            assert run.returncode == 1 and reason in msg, msg[:160]
            tail = msg.splitlines()[-1]
            assert (tail == 'in ' + last if lean else tail.endswith(f'(in `{last}`)')), tail
        print(out.name, msg.splitlines()[0])


def automatic(st, head, prefix, folder):
    history = []
    p = prove.Prover(str(st), head, str(folder/'attempt'), budget=256,
                     max_solver_work=40000000, history=history)
    try:
        result = p.solve(prefix.copy())
    except prove.GaveUp:
        result = None
    finally:
        p.close()
    attempt, = history
    print('automatic:', attempt['queries'], attempt['limit'], attempt['solver_units'], 'arithmetic units')
    if result is not None:
        raise AssertionError('ordinary search now completes; compare at the registered revision')
    goals = Counter(e['goal'].split()[4] for e in attempt['events'] if e.get('goal', '').startswith('m goal same start '))
    print('initial-answer indices at spec requests:', dict(goals))
    pc, msg = observe(st, head, p.deepest_proof, folder/'automatic.prefix')
    assert pc == 176 and 'loop-back-edge maintains idx=2 ' in msg


def first_phase(st, head, prefix, folder):
    """The hand experiment deliberately uses the saved call indices. Never
    treat this schedule as a recipe for a different program or statement."""
    q = session.Session(str(st), head, 'h16', only=True, with_pc=True)
    body = prefix.copy()
    asks = 0

    def ask(kind):
        nonlocal asks
        assert asks < 256
        asks += 1
        reply = prove.parse_reply(q.ask(body))
        assert reply.is_need(kind), reply.raw[:200]
        return reply

    try:
        r = ask('spec')
        for word in range(8):
            left, right = prove._goal_operands(r)
            assert left == 4 + 2*word and r.spec_meta[right][1] == 'ladder'
            old = 20 + word
            assert r.spec_meta[old][1:3] == ('ladder', 1)
            body.append(f't open {old}')
            r = ask('spec')
            assert r.spec_meta[right][1] == 'f23' and r.spec_meta[right][5]
            body.append(f't open {right}')  # old f23 now occupies this column
            assert ask('below').raw_goals == ('-4080 87:1',)
            body.append('t lt')
            assert ask('compare').raw_goals == ('0 115:1',)
            body.append('t eq')
            r = ask('spec')
            body.append(f't open {prove._goal_operands(r)[1]}')
            r = ask('spec' if word < 7 else 'branch')
            print('word', word, 'through query', asks)
    finally:
        q.close()
    return body


def controls(st, head, prefix, folder):
    # Same initial state versus the state at an arbitrary loop head.
    pc, msg = observe(st, head, prefix + ['t open 5', 't open 29', 't held 0'], folder/'initial.prefix')
    assert pc == 176 and 'need same' in msg and 'gs 0 114:-1' in msg and 'vo 114 div 16 | 0 87:1' in msg
    # Remove the inductive step, retaining only the two wrappers.
    _, msg = observe(st, head, prefix + ['t open 20', 't open 30'], folder/'omit.prefix')
    assert 'need spec' in msg and 'maintains idx=2 ' in msg
    # Expanding the following iteration starts a different computation.
    _, msg = observe(st, head, prefix + ['t open 29', 't open 30'], folder/'new.prefix')
    assert 'need below' in msg
    # It is fine to expose the new wrapper first. Which recursive call
    # the proof opens matters more than which wrapper it sees first.
    alt = ['t open 29', 't open 20', 't open 31', 't lt', 't eq']
    _, msg = observe(st, head, prefix + alt, folder/'reordered.prefix')
    assert 'maintains idx=3 ' in msg


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    st, head_path, folder = map(Path, sys.argv[1:])
    assert sha256(read(st)).hexdigest() == STMT
    assert sha256(read(head_path)).hexdigest() == HEAD
    head = read(head_path).decode().splitlines()
    folder.mkdir()
    verify_prefix(st, 'h16', head[:head.index('for h16')], folder/'earlier.proof', 'shown')
    prefix = entry()
    pc, msg = observe(st, head, prefix, folder/'entry.prefix')
    assert pc == 176 and 'loop-back-edge maintains idx=2 ' in msg
    automatic(st, head, prefix, folder)
    body = first_phase(st, head, prefix, folder)
    save(folder/'phase0.body', lines(body))
    pc, msg = observe(st, head, body, folder/'phase0.prefix')
    assert pc == 236 and msg.startswith('need branch')
    controls(st, head, prefix, folder)
    verify_prefix(st, 'h17', head + prefix, folder/'before.prefix', 'need spec')
    verify_prefix(st, 'h17', head + body, folder/'after.prefix', 'need branch')
