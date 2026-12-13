"""Offline role selection; replay the resulting ordinary evidence independently.

    python3 paper/EXPERIMENTS/advance.py NEW_DIRECTORY [STATEMENT HEAD]

Requires built production tools. Without snapshots run just the portable loop.
"""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

from contract_evidence import CORE, HERE, audit, check, ode_canon, read, save
from ladder_argument import HEAD, STMT, entry, lines, observe, verify_prefix
import prove
import session
import statement

SMALL = '''spec fn iterate(n: nat, pos: nat, acc: nat) -> nat
    decreases n - pos
{
    if pos >= n { acc } else { iterate(n, pos + 1, acc + 2) }
}
spec fn remaining(n: nat, cursor: nat, answer: nat) -> nat {
    iterate(n, cursor, answer)
}
spec fn whole(n: nat) -> nat { remaining(n, 0, 0) }
extern "C" fn twice(n: trace u64<0..101>) -> trace u64
    ensures result == whole(n)
    stack(0)
{
    var x: trace u64 := 0
    for i in 0..n
        invariant x <= 2*i, whole(n) == remaining(n, i, x)
    {
        x := x + 2
    }
    return x
}
'''
SMALL_ID = 'bfvrdkg63xr7m3jwotwpqnraljjxofuqrqpwehnksjvr5h2p2q5a'


def local_decision(reply):
    """Decide only the arithmetic questions that the additional step raises."""
    if reply.need_kind not in ('below', 'compare', 'entail', 'same'):
        return []
    facts = [prove.parse_row(x, reply.sparse_rows) for x in reply.raw_facts]
    g = prove.parse_row(reply.raw_goals[0], reply.sparse_rows)
    show = lambda row: prove.refutation(facts + [prove.negation(row)])
    if reply.need_kind in ('entail', 'same'):
        proof = show(g)
        return prove.proof_text(proof) if proof else []
    if reply.is_need('compare') and show(g) and show(-g):
        return ['t eq']
    if prove.refutation(facts + [g]):
        return ['t lt']
    if reply.is_need('below') and show(g):
        return ['t ge']
    if reply.is_need('compare') and prove.refutation(facts + [-g]):
        return ['t gt']
    return []


def advice_command(st, header, name, formal):
    return ['lake', 'env', 'lean', '--run', str(HERE/'Advance.lean'),
            statement.table_for(str(st)), str(st), str(header), name, formal]


def advance(st, header, name, formal):
    """Propose one step per equality; do not try alternate call numbers."""
    cmd = advice_command(st, header, name, formal)
    body, actions = [], []
    roles = ('current', 'step', 'successor')
    site = None
    send = []
    with subprocess.Popen(cmd, cwd=CORE, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        for asks in range(1, 257):
            p.stdin.write((statement.record_text(send) + '\n').encode('utf-8'))
            p.stdin.flush()
            buf, pc = [], None
            while True:
                line = p.stdout.readline().decode('utf-8')
                if not line:
                    raise ValueError('advice ended: ' + ''.join(buf)[:240])
                if line.strip() == '.end':
                    break
                if line.startswith('at +'):
                    pc = int(line[4:])
                else:
                    buf.append(line)
            reply = prove.parse_reply(''.join(buf))
            choice = next((l[7:].strip() for l in buf if l.startswith('choice ')), '')
            if asks == 1:
                site = pc
            if pc is None or pc != site:
                break
            if choice.startswith('plan '):
                # The producer knows which step it requested. Never infer
                # that history from an equality of two application values.
                slots = choice.split()[1:]
                stage = len(actions) % len(roles)
                if len(slots) != len(roles) or not slots[stage].isdecimal():
                    choice = 'stop missing exact occurrence for ' + roles[stage]
                    break
                send = ['t open ' + slots[stage]]
                actions.append(roles[stage])
            else:
                send = local_decision(reply)
            if not send:
                break
            body.extend(send)
        else:
            raise ValueError('256 requests exhausted')
    assert p.returncode == 0
    print(formal, asks, 'requests', dict(Counter(actions)), choice or reply.raw.splitlines()[0])
    return body, choice


def loop_part(st, proof, sym, folder):
    """Yield the entry boundary, then the return. A producer that proves
    the return as well can stop at entry without reading the continuation."""
    start = None
    pf = folder/'locate.prefix'
    for i, line in enumerate(proof):
        # Replay before every complete item, including the first row of
        # a refutation. A return can need arithmetic and no decision tag.
        if not line.startswith(('t ', 'k ', 'clear ', 'r ')):
            continue
        if i and line.startswith('r ') and proof[i-1].startswith('r '):
            continue
        save(pf, lines(proof[:i]))
        _, fn, msg = prove.locate(str(st), str(pf), only_fn=sym)
        assert fn == sym
        if 'obligation loop-back-edge maintains ' in msg and msg.startswith('need spec'):
            if start is None:
                start = i
                yield i
        if start is not None and 'obligation returns' in msg:
            yield i
            return
    raise ValueError('expected a loop and a return')


def small(folder, arch, arithmetic=False):
    folder.mkdir()
    src, obj, st = (folder/('twice.' + ext) for ext in ('ode', 'o', 'statement'))
    source = SMALL
    if arithmetic:
        assert SMALL.count('result == whole(n)') == SMALL.count('x <= 2*i') == 1
        source = SMALL.replace('result == whole(n)', 'result == 2*n').replace('x <= 2*i', 'x == 2*i')
    save(src, source)
    r = audit.pack_verified(str(src), str(obj), c_abi=True, target=arch, verifier='both')
    cid = 'k35lus6gz3xzropdw7gqm5sk3d57qhno65ffwurbspd6rffgrwwq' if arithmetic else SMALL_ID
    assert r['verdict'] == 'shown' and r['contract_b32'] == cid
    before = read(obj)
    order, helpers, raw = audit.split_proof_bundle(audit.read_proof(obj))
    original = statement.records(raw)
    sym = r['symbol']
    spec = ode_canon.bind_symbol(r['canonical_ocl'], sym) + '\n' + helpers
    save(st, lines(statement.statement(spec, [(str(obj), sym)])))
    lo, hi = loop_part(st, original, sym, folder)
    header = folder/'head'
    save(header, lines(original[:lo]))
    # The object carries canonical names. Resolve the author's formal
    # using the same glossary as the mathematical definition.
    if arithmetic:
        assert original[hi].startswith('r ')
        formal = 'cursor'  # remaining is local to the proof in this variant.
    else:
        glossary = r['glossary']
        fn, = [key for key, value in glossary.items() if value == 'remaining']
        formal, = [k.split('.')[1] for k, value in glossary.items()
                   if k.startswith(fn + '.') and value == 'cursor']
    new, _ = advance(st, header, sym, formal)
    if not arithmetic:
        cmd = advice_command(st, header, sym, formal)
        step = new[0].encode()

        def ask(data):
            return subprocess.run(cmd, cwd=CORE, input=data, capture_output=True)

        lf = ask(step+b'\n\n')
        assert lf.returncode == 0 and b'choice plan ' in lf.stdout
        for end in (b'\n', b'\r\n'):
            cr = ask(step+end+end)
            assert cr.returncode == 0 and cr.stdout == lf.stdout
            blank = ask(step+end+b'   '+end)
            assert blank.returncode == 0 and not blank.stdout
        # No request, including EOF, may cut an arithmetic item in two.
        for suffix in (b'', b'\n\n', b'\r\n\r\n'):
            short = ask(step+b'\nr -1'+suffix)
            assert short.returncode != 0 and b'arithmetic proof group left open' in short.stderr
        for bad in (step+b'\r', step+b'\r\r\n\n', step+b'\xff\n\n'):
            stopped = ask(bad)
            assert stopped.returncode != 0 and not stopped.stdout
        damaged = folder/'damaged.head'
        save(damaged, read(header).decode().replace('for ', 'f\ror ', 1))
        result = subprocess.run(advice_command(st, damaged, sym, formal), cwd=CORE, input=b'\n', capture_output=True)
        assert result.returncode != 0 and b'ASCII space' in result.stderr
    from elf_fixture import changed
    alt = folder/'directed.o'
    proof = audit.format_proof_bundle(order or [sym], helpers, lines(original[:lo] + new + original[hi:]))
    with alt.open('xb') as f:
        f.write(changed(before, body=proof.encode()))
    check(alt, cid=cid)
    assert read(obj) == before
    print(arch, 'old', original[lo:hi], 'new', new, 'both shown')


def swap_probe(folder, st, head, completed):
    """Exploration only: on this snapshot, follow the next phase and ask
    about the first conditional swap. These probes are not part of the
    index-free producer or a proof of the swap."""
    branch = ['t live', 't live', 't dead', 'r ' + prove.row_text({'v00115': 1}, -1),
              'r ' + prove.row_text({'v00115': -1}, 0), 's 0 1 1 1 1', 'q']
    start = completed + branch
    q = session.Session(str(st), head, 'h16', only=True)
    try:
        reason = q.ask(start)
    finally:
        q.close()
    marks, = [s.split()[1:] for s in reason.splitlines() if s.startswith('all-marked-frame ')]
    assert marks == ['-120', '-128', '-136', '-144']
    revised = head.copy()
    assert revised[-2] == 'marked_frame -16'
    revised[-2] += ' ' + ' '.join(marks)
    print('additional frame marks:', *marks)
    pf = folder/'swap.prefix'
    save(pf, lines(revised + start))
    proposal, _ = advance(st, pf, 'h16', 'i')
    pc, msg = observe(st, revised, start + proposal, folder/'swap-held.prefix')
    assert pc == 176 and msg.startswith('need held')
    # Expose the eight result wrappers at this new obligation before
    # trying the step again. The call indices here are fixture controls.
    q = session.Session(str(st), revised, 'h16', only=True)
    try:
        for i in range(28, 36):
            start.append(f't open {i}')
            for _ in range(3):
                rep = prove.parse_reply(q.ask(start))
                if not rep.is_need('held'):
                    break
                start.append('t open')
            assert rep.is_need('spec')
        assert sum(f == 'chosen' for _, f, *_ in rep.spec_meta) == 8
        save(pf, lines(revised + start))
        proposal, _ = advance(st, pf, 'h16', 'i')
        stop = start + proposal
        held = prove.parse_reply(q.ask(stop))
        assert held.is_need('held') and held.count == 20
        for k in range(held.count):
            answer = q.ask(stop + [f't held {k}'])
            assert 'the value held is of another use' in answer, answer[:140]
        pc, msg = observe(st, revised, stop + ['t open'], folder/'swap-compare.prefix')
        assert pc == 176 and msg.startswith('need compare') and 'gs -1 113:1' in msg
    finally:
        q.close()


def ladder(folder, st, head_path):
    assert sha256(read(st)).hexdigest() == STMT and sha256(read(head_path)).hexdigest() == HEAD
    head = read(head_path).decode().splitlines()
    prefix = entry()
    header = folder/'common.prefix'
    save(header, lines(head + prefix))
    body, _ = advance(st, header, 'h16', 'i')
    pc, msg = observe(st, head, prefix + body, folder/'directed.prefix')
    assert pc == 236 and msg.startswith('need branch')
    save(folder/'directed.body', lines(prefix + body))
    # Compare only after generation with the registered hand result.
    assert sha256(lines(prefix + body).encode()).hexdigest() == (
        '715a0fb79b80eac474f615a4f4c1415cb987a9a6ad6280f059ad4661e1cfbc94')
    for key, reason in [('absent', 'stop expected one matching formal'), ('w', 'stop 0 predecessors')]:
        answer, why = advance(st, header, 'h16', key)
        assert not answer and why == reason

    # Control only: before starting, expose the wrapper for another word.
    # The decision procedure is not told how that changed the call indices.
    more = prefix + ['t open 7']
    # Also expose an initial call during the entry proof. This moves
    # the current occurrence itself, not just the later decisions.
    early = prefix[:5] + ['t open 5'] + [f't open {i}' for i in range(7, 20, 2)] + prefix[12:]
    for label, variant in [('later', more), ('earlier', early)]:
        header = folder/(label + '.head')
        _, msg = observe(st, head, variant, header)
        assert 'loop-back-edge maintains idx=2 ' in msg
        _, msg = observe(st, head, variant + body, folder/(label + '.stale'))
        assert msg.startswith('refused:'), msg[:180]
        shifted, _ = advance(st, header, 'h16', 'i')
        assert shifted != body
        if label == 'earlier':
            assert shifted[0] != body[0]
        pc, msg = observe(st, head, variant + shifted, folder/(label + '.prefix'))
        assert pc == 236 and msg.startswith('need branch')
        print('first word', body[:5], label, shifted[:5])
        verify_prefix(st, 'h17', head + variant + shifted, folder/(label + '.partial'), 'need branch')
    swap_probe(folder, st, head, prefix + body)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    root = Path(sys.argv[1]).resolve()
    root.mkdir()
    for target in ('x86_64', 'arm64'):
        small(root/target, target)
        small(root/(target+'-arithmetic'), target, arithmetic=True)
    if len(sys.argv) > 2:
        ladder(root, *(Path(x).resolve() for x in sys.argv[2:]))
