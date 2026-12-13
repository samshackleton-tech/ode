"""Direct the saved x86-64 reduction proof without changing its statement.

    python3 paper/EXPERIMENTS/carry_link.py ORIGINAL_SOURCE NEW_DIRECTORY

The source identified in prereg-carry-link.md needs its original import
beside it. Only the statement through h5 is claimed, not the whole object.
"""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from advance import local_decision
from contract_evidence import ROOT, audit, ode_canon, read, save
from ladder_argument import lines, verify_prefix
from ladder_continuation import Script
from swap_carrier import ENTRY, OLD_ID, OLD_MODULE
import prove
import session


FROZEN = {
    'x.o': '16918167dffd29d359c30bdac801204b9df957549747424a132e570074e30d80',
    'red.statement': 'c8d92831732343ddea0369cb09244eb28051fa8bf5f4b4fe681d7c577df268b5',
    'header': 'e19f47385ee2a8b8c19b60c3b61ebedf5f07b6a60375534d88b0cb88ad268a9a',
    'prefix': '03341c75d8420ff113269ae57af7f78a5b012dc734b1db501f359c9f34568501',
}


def saved_pair(path):
    body, module = read(path), read(path.with_name('x25519_spec.ode'))
    if sha256(body).hexdigest() != '7861c9bbd9801003baef8351b485d938193f092e6bfb1a7d7743c40b497097b7':
        raise ValueError('source differs from the registered submission')
    if ode_canon.blake3_b32(module) != OLD_MODULE:
        raise ValueError('the imported module differs from the registered input')
    return body, module


@contextmanager
def snapshot(path):
    body, module = saved_pair(path)
    with TemporaryDirectory() as td:
        for name, data in [('x.ode', body), ('x25519_spec.ode', module)]:
            with (Path(td)/name).open('wb') as f:
                f.write(data)
        yield Path(td)/'x.ode'


def capture(src, out, *, entry=ENTRY, arch='x86_64', symbol='h5', expected=OLD_ID):
    """Observe the bundle and the first actual comparison. Both observers
    pass every argument, proof request and reply through as received."""
    assert ode_canon.canonicalize_file(str(src), entry, arch)['contract_id'] == expected
    observed = 0
    ask = session.Session.ask
    generate = prove.prove

    def record_inputs(spec, items, *args, **kwargs):
        assert items[-1][1] == 'ode_' + expected and not (out/'combined').exists()
        save(out/'combined', spec)
        # Capture the compiler input for this failed-search experiment only.
        with (out/'x.o').open('xb') as f:
            f.write(read(Path(items[-1][0])))
        return generate(spec, items, *args, **kwargs)

    def record(q, body):
        nonlocal observed
        answer = ask(q, body)
        if q.name == symbol:
            observed += 1
            if answer.startswith('need compare\n') and not (out/'prefix').exists():
                save(out/'red.statement', read(Path(q.statement)).decode())
                save(out/'header', lines(q.head))
                save(out/'prefix', lines(body))
        return answer

    history = {}
    with patch.object(session.Session, 'ask', record), patch.object(prove, 'prove', record_inputs):
        try:
            audit.pack_verified(str(src), str(out/'release.o'), fn_name=entry,
                                target=arch, c_abi=True, verifier='both', search=history)
        except audit.PackProofError as e:
            assert f'no proof of {symbol} found' in str(e) and e.reason.startswith('need compare')
        else:
            raise AssertionError('the automatic outcome changed')
    attempts = history[symbol]['attempts']
    assert observed == sum(a['queries'] for a in attempts)
    print('automatic red', [(a['effort'], a['queries'], a['solver_units']) for a in attempts])
    return history


def inputs(folder):
    for key, digest in FROZEN.items():
        assert sha256(read(folder/key)).hexdigest() == digest, key
    section, = audit.parse_elf64(read(folder/'x.o'))['by_name']['.ode.ocl']
    assert ode_canon.blake3_b32(section['body']) == OLD_ID
    head = read(folder/'header').decode().splitlines()
    assert head[-1] == 'for h5'
    return folder/'red.statement', head


@contextmanager
def attempt(st, head, label):
    assert head[-1].startswith('for ')
    script = Script(st, head[-1][4:], head, [], 2048)
    try:
        yield script
    finally:
        script.q.close()
        print(label, script.asks, 'requests,', len(script.body), 'lines retained')


def begin(s):
    s.ask()
    s.arithmetic()
    assert s.r.is_need('branch')
    s.give('t live')
    assert s.r.is_need('branch_neq') and len(s.r.raw_goals) == 1
    guard = s.r.raw_goals
    s.give('t neq 0')
    return guard


def expose(s, slot):
    s.expand(slot)
    while s.r.is_need('held'):
        s.give('t open')
    assert s.r.is_need('spec')


def carry(s):
    # The two packs account for eight of the nine values at return. The
    # sole other definition supplies the carry. Keep the creation order;
    # a held-value index counts from the newest end of a growing list.
    near, _ = prove._spec_open_hints(s.r.lines)
    pack, = near
    packing = s.r.spec_meta[pack][1]
    values = [(i, f) for i, f, _, held, deg, _ in s.r.spec_meta if held and not deg]
    assert len(values) == s.r.held == 9
    rank = {i: j for j, (i, _) in enumerate(values)}
    (index, folding), = [(i, f) for i, f in values if f != packing]
    expose(s, index)
    # Four inner quotients; keep the final division as an application.
    assert s.r.held == len(values) + 4 and s.r.spec_meta[index][4] == 1
    return rank, rank[index], folding, packing


def reduction(s):
    target, = prove._goal_operands(s.r)
    expose(s, target)
    # The goal slot can move when its arguments become known.
    result, = prove._goal_operands(s.r)
    operation, = [i for i, _, goal, *_ in s.r.spec_meta if goal and i != result]
    s.expand(operation)
    assert s.r.is_need('held')


def guard_control(st, head, out, mode):
    """Same first guard, before exposing either packed result."""
    with attempt(st, head, mode) as s:
        begin(s)
        if mode != 'omit':
            _, position, _, _ = carry(s)
        reduction(s)
        if mode == 'reuse':
            s.link(s.r.count - 1 - position)
        else:
            while s.r.is_need('held'):
                s.give('t open')
        assert s.r.is_need('compare')
        save(out/(mode + '.reply'), s.r.raw)
        return s.r, s.body


def link_words(s):
    """One recipe for a four-word reduction from five limbs. No target,
    generated names, column numbers or call positions supplied by the user."""
    test = begin(s)
    print('machine guard', test)
    for folded in (True, False):
        rank, final, folding, packing = carry(s)
        for word in range(4):
            near, _ = prove._spec_open_hints(s.r.lines)
            pack, = near
            assert s.r.spec_meta[pack][1] == packing
            if folded and word == 0:
                # Hold one word per limb, in order of evaluation. The two
                # calls of the packing operation need the same order.
                s.expand(pack)
                ranks = []
                while s.r.is_need('held'):
                    assert s.r.can_hold
                    ranks.append(s.r.count)
                    s.give('t hold')
                limbs = [i for i, f, _, held, deg, _ in s.r.spec_meta if f == folding and held and not deg]
                assert len(limbs) == len(ranks) == 5
                for i in limbs:
                    s.expand(i)
            else:
                expose(s, pack)
            reduction(s)
            s.link(s.r.count - 1 - final)
            if folded:
                assert s.r.is_need('compare') and s.r.raw_goals == test
                s.arithmetic()
                if word == 0:
                    first_match = len(s.body)
                for j in ranks:
                    s.link(s.r.count - 1 - j)
            # Transfer the selected word, proving its equality to the
            # actual bytes in the output. A match hint alone is not enough.
            assert s.r.is_need('spec') and s.r.spec_meta[pack][2] == 1
            value = s.r.held - 1 - rank[pack]
            assert value in s.r.carry_ks
            s.give(f't carry {value}')
            s.arithmetic()
        print('folded' if folded else 'original', 'through four words at request', s.asks)
    assert s.r.is_shown and s.counts['carry'] == 8 and not s.counts['split']
    print('items', prove._step_depth(s.body), dict(s.counts))
    return first_match


def evidence(st, head, out):
    with attempt(st, head, 'directed') as s:
        first_match = link_words(s)
    assert sha256(lines(s.body).encode()).hexdigest() == 'bad85b072b1fa17d5d1a9253698aec2703ff491cbe37fbe93fb015cf4d62eae4'
    save(out/'red.body', lines(s.body))
    verify_prefix(st, 'h6', head + s.body, out/'through-red.proof', 'shown')
    # Confirm the shared symbolic column independently of the advice
    # used during construction. These two replays are not discovery.
    for tag, pc, request in [('t neq 0', 111, 'branch_neq'), ('t eq', 198, 'compare')]:
        prefix = out/(request + '.prefix')
        save(prefix, lines(head + s.body[:s.body.index(tag)]))
        site, fn, msg = prove.locate(str(st), str(prefix), only_fn='h5')
        assert (site, fn) == (pc, 'h5') and msg.startswith('need ' + request + '\n')
        assert {'gs -1 133:1', 'vo 133 call f10'} <= set(msg.splitlines())
    return s.body, first_match


def run(folder, out):
    st, head = inputs(folder)
    with attempt(st, head, 'original stop') as s:
        earlier = s.query(*read(folder/'prefix').decode().splitlines())
        assert earlier.is_need('compare') and earlier.raw_goals == ('-1 223:1',)
    verify_prefix(st, 'h5', head[:-1], out/'prior.proof', 'shown')
    body, i = evidence(st, head, out)

    # The two arithmetic contexts differ by exactly the carry equality.
    without, short = guard_control(st, head, out, 'omit')
    opened, _ = guard_control(st, head, out, 'compute')
    reused, _ = guard_control(st, head, out, 'reuse')
    assert without.raw_goals == opened.raw_goals == ('-1 206:1',)
    assert opened.raw_facts[:2] == ('0 133:1 206:-1', '0 133:-1 206:1')
    assert opened.raw_facts[2:] == without.raw_facts
    assert reused.raw_goals == ('-1 133:1',) and reused.raw_facts == without.raw_facts[4:]
    assert not local_decision(without)
    assert local_decision(opened) == local_decision(reused) == ['t eq']
    verify_prefix(st, 'h6', head + short, out/'no-link.proof', 'need compare')

    # Substitute the adjacent limb at the first remainder match. A
    # different argument now needs a proof of equality that is not here.
    assert body[i:i+5] == [f't held {k}' for k in range(9, 4, -1)]
    wrong = body.copy()
    wrong[i] = 't held 8'
    with attempt(st, head, 'rival') as s:
        assert s.query(*wrong[:i+1]).is_need('same')
    verify_prefix(st, 'h6', head + wrong, out/'wrong-limb.proof',
                  'a proof of arithmetic is expected', 'expected arithmetic proof for negated goal')


def transfer(src, out):
    # Only after the prefix passed both verifiers. Check the exact
    # compilation failure before claiming a transfer was possible.
    for entry in (ENTRY, 'red'):
        obj = out/(entry + '.o')
        with snapshot(src) as frozen:
            cmd = [sys.executable, str(ROOT/'lang/ode_tool.py'), 'pack', str(frozen),
                   '--fn', entry, '--target', 'arm64', '--c-abi', '--verifier', 'both',
                   '--out', str(obj)]
            r = subprocess.run(cmd, capture_output=True, text=True)
        msg = r.stdout + r.stderr
        assert r.returncode == 2 and not obj.exists(), msg[:230]
        assert 'line 230' in msg and '`var q0: u64` has no free register in fn `multiply`' in msg
        print(entry, 'AArch64 compilation stopped at multiply, line 230')


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    source, dest = [Path(x).resolve() for x in sys.argv[1:]]
    dest.mkdir()
    with snapshot(source) as frozen:
        capture(frozen, dest)
    run(dest, dest)
    transfer(source, dest)
