"""Test the straight delay caller without a binary supplier.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/delay_probe.py REF NEW_DIRECTORY

Build both ordinary verifiers, the prover and SoundTop first. REF is the
selected c2sp/BLAKE3 directory. Every .proof here is a failed attempt,
not evidence for distribution. The general result is in DelayCaller.lean.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

import blake_stream as stream
from contract_evidence import (CORE, HERE, lean_replay, ode_canon, prove, read,
                               require_assertions, save, statement)
import contract_first as first

NEED = 'kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq'
OFFER = 'rangl57qigd4xmifw25yjdx5z4ocao7x3vji2yb7r4dphtx2iujq'
DEP, NAME = map(ode_canon.ode_symbol, (NEED, OFFER))
SOURCE = f'use chunks = "{NEED}"\n' + '''
extern "C" fn distance(n: u64) -> u64
    ensures result == (if n == 0 { 0 } else { if (n - 1) % 1024 < 64 { 0 } else { 1024 - ((n - 1) % 1024) } })
    stack(32)
{
    let count: u64 = chunks.entry(n)
    let previous: u64 = count - 1
    let base: u64 = previous << 10
    let current: u64 = n - base
    let end: u64 = 1025
    let left: u64 = end - current
    let zero: u64 = 0
    return select(current <= 64, zero, left)
}
'''

# The two subjects of the experiment: SHA-256 of object and statement.
SUBJECTS = {
    'x86_64': ('e8c84bb9caa92d42ee3ff79b2d229b69d0806a185018f346b8838ded138eff9a',
               '0b8a0d897adb68453376af5cc6637e81cf840ca034184eac8e30065c9230cccc'),
    'arm64': ('9cb7611b401d1a386519ac7767ac3bceea5516316325b8da832f3a13cd1cc37c',
              'fc48287a203c124eebd5b2a42376379c557c5790f7e108cafe57bf952235643f'),
}


def prepare(reference):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        stream.select(reference, work)
        stream.stage(HERE, work, 'prereg-blake-handover.md', stream.HANDOVER)
        assert read(work/'lean-toolchain') == read(CORE/'lean-toolchain')
        for name in ('Blake3', 'Theorems', 'BlakeClient', 'BlakeTree', 'BlakeFeed'):
            stream.build(CORE, name, work)
    for name in ('BlakeBlock', 'BlakeCompact', 'BlakeMove', 'BlakeRestore', 'DelayMath',
                 'Selected', 'ContractFirst', 'Substitution', 'ReductionMeaning',
                 'HelperDelivery', 'CallGuard', 'CallPath'):
        stream.build(CORE, name)


def attempts(arm):
    pc, first_pc, sp, arg, reg = (20, 4, 'sp', 'x0', 0) if arm else (7, 1, 'rsp', 'rdi', 7)
    col = f'v{reg:05d}'
    zero = 'k ' + prove.row_text({col: -1}, 0)
    keep = 'keep ' + sp + ' ' + arg
    check = [f'check {pc}', f'name actual {arg}']
    same = check + ['fact (bin == (name actual) (name a0))']
    place = [f'place {pc}', keep, 'decreases (num 1)']
    join = [f'join {pc}', keep]
    return {
        'caller': [], 'split': ['t split', zero], 'eq': ['t eq'], 'gt': ['t gt'],
        'lt': ['t lt'], 'next': ['t next'], 'zero': [zero],
        'k': ['k ' + prove.row_text({col: 1}, 0)], 'check': same,
        'false': check + ['fact (bin == (name actual) (num 0))'],
        'place': place, 'join': join, 'meet': join + same, 'loop': place + same,
        'free': [f'join {pc}', 'keep ' + sp],
        'both': [f'place {first_pc}', keep, 'decreases (num 1)'] + join + same,
        'before': [f'join {first_pc}', keep] + place + same,
        'same': ['check 0', 'fact (bin >= (name a0) (num 0))'] + join + same,
    }


def diagnose(arm, case, message):
    """Check the goal and two assignments to all the arithmetic premises."""
    r = prove.parse_reply(message)
    if case == 'split':
        assert r.kind == 'refused' and r.lines[0] == 'refused: lt, eq or gt is expected'
        return
    goals = {'eq': (0, -2), 'gt': (-1, 1), 'lt': (-1, -3), 'false': (0, -2), 'zero': (0, -2)}
    assert r.need_kind == ('entail' if case in goals else 'compare')
    facts = [prove.parse_row(row, r.sparse_rows) for row in r.raw_facts]
    goal, = [prove.parse_row(row, r.sparse_rows) for row in r.raw_goals]
    (sym, _), = goal.c
    arg = 'v00000' if arm else 'v00007'
    assert (sym != arg) == (case == 'free')
    assert facts
    for n, target in zip((0, 2), goals.get(case, (0, 2))):
        values = {arg: n, sym: n, 'v00004': 2048 if arm else 2040}

        def evaluate(row):
            return row.k + sum(c*values.get(k, 0) for k, c in row.c)

        assert all(evaluate(f) >= 0 for f in facts) and evaluate(goal) == target


def trial(out, arch, need, offer):
    require_assertions()
    arm = arch == 'arm64'
    path = out/arch
    path.mkdir()
    obj, st, pf = first.files(path)
    with obj.open('xb') as f:
        f.write(first.compile_caller(out/'distance.ode', arch, [need], offer))
    spec = statement.ode.Spec(ode_canon.bind_symbol(need, DEP) + '\n' + ode_canon.bind_symbol(offer, NAME))
    rows = first.decode(obj, arch, NAME, (DEP,))
    save(st, first.obligations(spec, rows, arch, (DEP, NAME)))
    assert tuple(sha256(read(p)).hexdigest() for p in (obj, st)) == SUBJECTS[arch]
    try:
        first.prove_caller(NAME, spec, arch, st, pf)
    except SystemExit as e:
        msg = str(e)
        assert msg.startswith('prove: no proof of ' + NAME) and '\nneed compare\n' in msg
        save(path/'search.log', msg + '\n')
    else:
        raise AssertionError('producer reports a proof')
    header = 'for ' + NAME
    assert read(pf) == (header + '\n').encode()
    first.incomplete(obj, st, pf, OFFER, DEP)
    print(arch, len(rows), 'instructions', rows[-1][1], 'bytes')
    expected = []
    for case, steps in attempts(arm).items():
        proof = path/(case + '.proof')
        if proof != pf:
            statement.write_records(proof, [header] + steps)
        pc, fn, why = prove.locate(str(st), str(proof), only_fn=NAME)
        assert fn == NAME and pc == (20 if arm else 7)
        diagnose(arm, case, why)
        save(path/(case + '.log'), why + '\n')
        places = sum(s.startswith(('place ', 'join ')) for s in steps)
        checks = sum(s.startswith('check ') for s in steps)
        items = sum(s.startswith(('k ', 't ')) for s in steps)
        expected.append(f'{arch} {len(rows)} {proof.name} {places} {checks} {items} {why.splitlines()[0]}')
    return expected


def run(reference, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    out.mkdir(parents=True)
    text = read(HERE/'prereg-delay.md').decode()
    need, offer = re.findall(r'```ocl\n(.*?)```', text, re.S)
    for cid, body in ((NEED, need), (OFFER, offer)):
        assert ode_canon.is_canonical(body) and ode_canon.blake3_b32(body.encode()) == cid
        save(out/(cid + '.ocl'), body)
    save(out/'distance.ode', SOURCE)
    expected = [line for arch in SUBJECTS for line in trial(out, arch, need, offer)]
    prepare(reference)
    assert attempts(False).keys() == attempts(True).keys()
    files = [case + '.proof' for case in attempts(False)]
    result = lean_replay('DelayCaller', out.resolve(), DEP, NAME, *files)
    assert result.returncode == 0 and not result.stderr, result.stdout + result.stderr
    reports = result.stdout.splitlines()
    assert reports[-len(expected):] == expected
    print(result.stdout, end='')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    run(Path(sys.argv[1]), Path(sys.argv[2]))
