"""Prepare two calls with no implementations for the imported contracts.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/bit_client.py NEW_DIRECTORY

Build odeprove, both verifiers and the Lean dependencies of BitClient first.
The ordinary audit must reject every intermediate object. Only a complete
composition can discharge the premises of a successful caller proof.
"""
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import re
import sys

from contract_evidence import HERE, audit, lean_replay, ode_canon, prove, read, require_assertions, save, statement
from contract_first import compile_caller, decode, files, obligations, relocations
from delivery import put

IDS = {
    'id': 'sfauxklriozjpylx7bpyepyrqqfmtc72sujjmtl4v4zjsf3lju3q',
    's0': '7iuvbzlprrlcd25bcdwkij4suwkzmlegwjhym7mz7rx473szbivq',
    's1': 'dxnklu2vemeccwx3vm3u4sbli4u4mc65opp4cqxz2q5vgwtyagea',
    's2': '3fckh7j7ee3c6oy3yj7itqfwammq6y7qjiin3esaa4flokrmsbda',
    's3': 'rl2bpiglgzswm3klmut5jkmsmgyz4aa7xixg5z7c4mi6ltrwugja',
    'r0': '35d2izjfywhmw3rteo5jynbrf74hpkboz62n5qodhirh3izdn3sa',
    'r1': 'ioa4flqgshy7ckzv7wpptomjchbchqnys2a5vf3dhwdze47l4mha',
    'r2': '3byxjmrlbtfxnekfcwuqxgvx5dthnwaokbnhgxca7ccyblut4c7a',
    'r3': 'io6hfg7ya7arxiaxfhoq5ut6yl4qxpcuv77pqar5iz62yrjsrcpa',
}
NAMES = {label: ode_canon.ode_symbol(cid) for label, cid in IDS.items()}
ENTRY = NAMES['id']
PAIRS = tuple(product(range(4), repeat=2))
PLAN = '25745e45a113f9568f41cb231866810bbad856eec101722c0bdcec775563c85a'
FROZEN = {
    'x86_64': '666c95a0b40866c39283d7918738c41e0b32a91892998063de34f3fdbe143805',
    'arm64': '33766422b1e72db5a092a9b67c79fe9aeb8979daa69af2928cd3b06f1ca9c556',
}
ALL = '75462dd3121897dcd11de6f9273c32dbbf81e7a14cb34a56d7555eb3361e677a'
SOURCE = '''use send = "{left}"
use take = "{right}"

extern "C" fn echo(x: u64<0..2>) -> u64
    ensures result == x
    stack(16)
{{
    let m: u64 = send.entry(x)
    let y: u64 = take.entry(m)
    return y
}}
'''


def contracts():
    """Read the registered equations, not a specification extracted from code."""
    require_assertions()
    data = read(HERE/'prereg-bit-link.md')
    assert sha256(data).hexdigest() == PLAN
    rows = re.findall(r'^\| ([0-3]) \| [^|]+ \| `([^`]+)` \| `([^`]+)` \|$', data.decode(), re.M)
    assert [k for k, _, _ in rows] == list('0123')

    def promise(limit, rhs, frame):
        text = (f'contract (a0: u64<0..{limit}>) -> u64 {{\n'
                f'    ensures result == {rhs}\n    stack({frame})\n}}\n')
        return ode_canon.canonicalize(text)['canonical']

    texts = {'id': promise(2, 'a0', 16)}
    for k, left, right in rows:
        texts['s'+k] = promise(2, left.replace('x', 'a0'), 0)
        texts['r'+k] = promise(4, right.replace('m', 'a0'), 0)
    assert {k: ode_canon.blake3_b32(v.encode()) for k, v in texts.items()} == IDS
    return texts


def wrong(s, r):
    return [x for x in (0, 1) if (s & ~r) & (1 << x)]


def roles(s, r):
    return 's'+str(s), 'r'+str(r), 'id'


def manifest(folder, paths):
    sums = {str(p.relative_to(folder)): sha256(read(p)).hexdigest() for p in paths}
    return sha256(json.dumps(sums, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def pin(folder):
    """Only the open objects, decoded obligations and admissible proofs are needed at receipt."""
    require_assertions()
    paths = []
    for arch, expected in FROZEN.items():
        part = []
        for s, r in PAIRS:
            obj, st, pf = files(folder/arch/f'{s}{r}')
            part.extend([obj, st])
            if wrong(s, r):
                assert not pf.exists()
            else:
                part.append(pf)
        actual = manifest(folder, part)
        assert actual == expected, (arch, actual)
        paths.extend(part)
    return paths


def snapshot(folder, copy):
    for p in pin(folder):
        dest = copy/p.relative_to(folder)
        dest.parent.mkdir(parents=True, exist_ok=True)
        put(dest, read(p))
    pin(copy)


def proof_file(folder, arch, s, r):
    """For a bad pair supply a complete control with the same sender and receiver 3."""
    return files(folder/arch/f'{s}{3 if wrong(s, r) else r}')[2]


def argument(st, bound, split):
    """Give one range proof for the second call and prove equality at the return."""
    from advance import local_decision
    from proof_choice import divide
    import session

    head = ['for '+ENTRY]
    query = session.Session(str(st), head, ENTRY, only=True, with_pc=True)
    items = []

    def show(pc):
        reply = prove.parse_reply(query.ask(items))
        assert reply.is_need('entail') and reply.at_pc == pc, reply.raw[:200]
        step = local_decision(reply)
        assert step, reply.raw_goals
        items.extend(step)

    try:
        if bound is None:
            show(15)
            bound = items.copy()
        else:
            items.extend(bound)
        if split:
            # Split on -x >= 0, where x was the first argument in rdi.
            items.extend(divide(-prove.klin.sym('v00007')))
        for _ in range(4 if split else 2):
            show(30)
        assert prove.parse_reply(query.ask(items)).is_shown
        return head+items, bound
    finally:
        query.close()


def on_arm(lines):
    """Name the same seven possible columns on AArch64. Keep all combinations."""
    # Entry argument; results of the two calls; two quotient/remainder pairs.
    columns = {7: 0, 17: 33, 33: 65, 49: 97, 50: 98, 51: 99, 52: 100}
    for line in lines:
        if line.startswith(('r ', 'k ')):
            tag, constant, *coeff = line.split()
            terms = {f'v{columns[i]:05d}': int(c) for i, c in enumerate(coeff) if int(c)}
            line = tag+' '+prove.row_text(terms, int(constant))
        yield line


def declarations(obj, arch, s, r, texts):
    keys = roles(s, r)
    order = [NAMES[k] for k in keys]
    bound = '\n'.join(ode_canon.bind_symbol(texts[k], NAMES[k]) for k in keys)
    assert not statement.definitions(bound)
    rows = decode(obj, arch, ENTRY, order[:2])
    return obligations(statement.ode.Spec(bound), rows, arch, order)


def inspect(folder, texts):
    """Account for every byte that varies between open callers."""
    pin(folder)
    for arch in FROZEN:
        arm = arch == 'arm64'
        base = read(files(folder/arch/'00')[0])
        for s, r in PAIRS:
            obj, st, _ = files(folder/arch/f'{s}{r}')
            data = read(obj)
            elf = audit.parse_elf64(data)
            code, = elf['by_name']['.text']
            spec, = elf['by_name']['.ode.ocl']
            assert code['size'] == (44 if arm else 31) and spec['body'] == texts['id'].encode()
            assert not elf['by_name'].get('.rodata')
            template = base
            for role in roles(s, r)[:2]:
                orig = NAMES[role[0]+'0'].encode()
                assert template.count(orig) == 1
                template = template.replace(orig, NAMES[role].encode())
            assert data == template
            names = [NAMES[k] for k in roles(s, r)[:2]]
            assert [sym['name'] for sym in elf['symbols'][2:]] == names
            sites = (8, 20) if arm else (5, 16)
            assert relocations(elf) == [(pc, 283 if arm else 4, 0 if arm else -4, n)
                                        for pc, n in zip(sites, names, strict=True)]
            assert read(st) == declarations(obj, arch, s, r, texts).encode()
            pf = proof_file(folder, arch, s, r)
            report = audit.audit_binary(str(obj), str(pf), expect_contract=IDS['id'], verifier='both')
            error, = report['errors']
            assert report['verdict'] != 'shown' and not report.get('verifiers')
            assert report['contract_b32'] == IDS['id'] and report['symbol'] == ENTRY
            assert error.startswith('binary has external ') and error.endswith(str(names)), error


def replay(folder):
    """Check the proof for each case, then cross all good proofs against all cases."""
    pin(folder)
    p = lean_replay('BitClient', folder, *NAMES.values())
    if p.returncode:
        print(p.stdout, p.stderr, file=sys.stderr)
        p.check_returncode()
    expected = []
    for thm in ('sender', 'receiver', 'mismatch', 'agreement', 'emitted', 'received', 'echo_value',
                'contrary', 'domain', 'answer', 'wrong', 'returns', 'common', 'conditional', 'tested'):
        title = f"'BitClient.{thm}' "
        if thm == 'mismatch':
            expected.append(title+'does not depend on any axioms')
        else:
            small = thm in ('sender', 'receiver', 'emitted', 'received')
            axioms = 'propext' if small else 'propext, Classical.choice, Quot.sound'
            expected.append(title+'depends on axioms: ['+axioms+']')
    for arch, n in [('x86_64', 9), ('arm64', 11)]:
        for s, r in PAIRS:
            errors = wrong(s, r)
            note = 'wrong '+','.join(map(str, errors))+' []' if errors else f'pass [{s}{r}]'
            expected.append(f'{arch} {s}{r} {n} {note}')
    assert p.stdout.splitlines() == expected, p.stdout
    pin(folder)
    return p.stdout


def build(folder):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    texts = contracts()
    folder.mkdir(parents=True)
    for key, cid in IDS.items():
        save(folder/(cid+'.ocl'), texts[key])
    bounds = {}
    for s, r in PAIRS:
        tag = f'{s}{r}'
        left, right, _ = roles(s, r)
        src = folder/(tag+'.ode')
        save(src, SOURCE.format(left=IDS[left], right=IDS[right]))
        for arch in FROZEN:
            d = folder/arch/tag
            d.mkdir(parents=True)
            obj, st, _ = files(d)
            put(obj, compile_caller(src, arch, [texts[left], texts[right]], texts['id']))
            save(st, declarations(obj, arch, s, r, texts))
        if not wrong(s, r):
            _, st, pf = files(folder/'x86_64'/tag)
            steps, bounds[s] = argument(st, bounds.get(s), r == 1)
            statement.write_records(pf, steps)
            statement.write_records(folder/'arm64'/tag/'caller.proof', list(on_arm(steps)))
    inspect(folder, texts)
    report = replay(folder)
    inputs = [p for p in folder.rglob('*') if p.is_file()]
    digest = manifest(folder, inputs)
    assert digest == ALL, digest
    print('frozen', len(inputs), digest)
    print(report, end='')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    build(Path(sys.argv[1]).resolve())
