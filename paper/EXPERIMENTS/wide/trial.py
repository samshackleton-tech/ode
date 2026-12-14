"""Compare complete deliveries with and without the four facts.

    ODE_PROOF_CACHE=0 python3 -IB trial.py WIDE_CALLERS NEW_DIRECTORY

Only the experiment sees every stage. Each author gets the order and
one source. The assembler gets objects, the recipient one object.
Keep only complete deliveries with both guarantees. No library runs.
"""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from caller import WIDER
from contract_evidence import CORE, ROOT, audit, ode_canon, read, require_assertions
from contract_first import relocations
from delivery import install, put
from elf_fixture import changed
from session_link import ROLES, assemble, inventory, stage_job
from session_order import CID, SYMBOL, commission
from session_supply import OPS, TARGETS
from supply import laws

LAB = 'paper/EXPERIMENTS/'
AUTHOR = LAB+'wide/supply.py'
READER = LAB+'wide/accept.py'
COMMON = [LAB+'session_order.py', LAB+'wide/commission.py']
BUILD = [*COMMON, AUTHOR, LAB+'prereg-session-caller.md', LAB+'session_supply.py',
         'core/asm.py', 'arm64/asm.py', *('lang/'+n+'.py' for n in
         ('odec','ode_unified','ode2_lower','ode_hl','ode_lib','hl_ast','hl_place','hl_alloc'))]
RECEIVE = [*COMMON, READER, LAB+'receipt/receive.py', LAB+'wide/.lake/build/bin/wide-law']
CASES = [('low',256,257), ('stamp',512,511)]  # name, divisor, alternate at start


def stage(work, tools):
    install(work)
    for item in tools:
        (work/item).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT/item, work/item)
    inventory(work, tools)


def produce(work, name, first, step):
    stage(work, BUILD)
    shutil.copy2(HERE/(name+'.ode'), work/'service.ode')
    files = [*BUILD, 'service.ode']
    inventory(work, files)
    (work/'out').mkdir()
    p = subprocess.run([sys.executable, '-IB', AUTHOR, str(first), str(step)],
                       cwd=work, text=True, capture_output=True)
    assert not p.returncode and not p.stderr, p
    pairs = [(a,t) for a in TARGETS for t in ('base','laws')]
    assert p.stdout.splitlines() == [f'{a} {t} three operations: shown' for a,t in pairs]
    inventory(work, files+[f'out/{a}/{t}/{n}.o' for a,t in pairs for n in (*OPS,'entry')])
    return work/'out'


def proof(data):
    return audit.embedded_proof(audit.parse_elf64(data))


def account(before, after, k, roles):
    """Require the exact additions. Rebuild in both directions so an
    incidental change of padding or placement cannot escape comparison.
    """
    old = proof(before)
    expected = old
    checks = laws(k)
    for role in roles:
        header = f'for {role}\n'.encode()
        assert expected.count(header) == 1
        keys = {'start':'AB', 'feed':'CD'}[role]
        block = ''.join(checks[i] for i in keys).encode()
        expected = expected.replace(header, header+block)
    assert expected == proof(after) and changed(before, body=expected) == after
    assert changed(after, body=old) == before
    return len(expected)-len(old)


def combine(work, arch, path, client):
    parts = {key:read(path/(key+'.o')) for key in OPS}
    parts.update({'client':client, SYMBOL:read(path/'entry.o')})
    data = assemble(work, arch, parts)
    merged = audit.parse_elf64(data)
    whole = merged['by_name']['.text'][0]['body']
    code, refs, records = 0, [], []
    for name in ROLES:
        unit = audit.parse_elf64(parts[name])
        sym, = [x for x in merged['symbols'] if x['name'] == name]
        offset, length = sym['value'], sym['size']
        assert whole[offset:offset+length] == unit['by_name']['.text'][0]['body']
        code += length
        if '.rela.text' in unit['by_name']:
            refs.extend((offset+pc, *tail) for pc,*tail in relocations(unit))
        records.append(audit.split_proof_bundle(audit.embedded_proof(unit)))
    assert sorted(refs) == sorted(relocations(merged))
    assert merged['by_name']['.ode.ocl'][0]['body'] == commission().encode()
    order, local, raw = audit.split_proof_bundle(proof(data))
    assert order == list(ROLES) and raw == b''.join(row[2] for row in records)
    assert local == records[-1][1]+'\n'+records[-2][1]
    return data, code


def variations(arch, data, k):
    """Change one claim, binding, assumption or direction at a time."""
    elf = audit.parse_elf64(data)
    cert = audit.embedded_proof(elf)
    blocks = {name: value.encode() for name, value in laws(k).items()}

    def vary(old, new):
        assert old != new and cert.count(old) == 1
        return changed(data, body=cert.replace(old, new))

    for key, block in blocks.items():
        yield 'omit-'+key, vary(block, b'')
        check, fact, *steps = block.splitlines(keepends=True)
        for i in range(len(steps)):
            rest = steps[:i]+steps[i+1:]
            yield key+'-step-'+str(i+1), vary(block, check+fact+b''.join(rest))

    a, b, c, d = (blocks[name] for name in 'ABCD')
    yield 'index', vary(c, c.replace(b't open 2', b't open 0'))
    yield 'extra', vary(b, laws(k+1)['B'].encode()+b)
    yield 'small', vary(b, laws(128)['B'].encode())
    yield 'other', vary(a, a.replace(b' (name x))\n', b' (bin ^ (name x) (num 0)))\n'))
    arm = arch == 'arm64'
    reg = b'x1' if arm else b'rsi'
    yield 'shadow', vary(c, c.replace(b'check 0\n', b'check 0\nname s '+reg+b'\n'))
    yield 'slot', vary(c, c.replace(b'check 0\n', b'check 0\nslot s 0\n'))
    check, fact, *_ = d.splitlines(keepends=True)
    end = elf['symbols'][2]['size']
    yield 'at-return', vary(d, d.replace(check, b'check %d\n'%(end-(4 if arm else 1))))
    yield 'past-return', vary(d, b'check %d\n'%end+fact)
    yield 'signature', vary(b'fn initial(x: nat)', b'fn initial(x: u64)')
    yield 'range', vary(b'contract start(x: u64<0..256>) -> u64<0..65536>',
                        b'contract start(x: u64<0..256>) -> u64<0..512>')
    yield 'stack', changed(data, body=cert.replace(b'stack(0)', b'stack(8)', 1))
    if k == 512:
        for j in (256, 1024):
            yield 'feed-'+str(j), vary(c+d, (laws(j)['C']+laws(j)['D']).encode())

    # Point the first feed at readout. Keep every instruction byte.
    before = relocations(elf)
    assert before[2][3] == 'feed' and elf['symbols'][3]['name'] == 'readout'
    rela, = elf['by_name']['.rela.text']
    moved = bytearray(data)
    struct.pack_into('<I', moved, rela['offset']+2*24+12, 3)
    after = relocations(audit.parse_elf64(moved))
    assert after == before[:2]+[(*before[2][:3], 'readout')]+before[3:]
    assert sum(x != y for x, y in zip(data, moved, strict=True)) == 1
    yield 'binding', bytes(moved)


def stopped(p, label, cid):
    assert not p.stdout and p.returncode == 3, p
    why = p.stderr.strip()
    if label in ('range','signature','target','id'):
        message = {'range':'different local contracts', 'signature':'different signature for initial',
                   'target':'different target or ABI',
                   'id':f'application audit: contract hash mismatch: expected {cid}, binary carries {CID}'}
        assert why == 'stopped: '+message[label], p
        return
    role = 'start' if label == 'small' or label.startswith(('A-step','B-step')) else 'feed'
    where, left, right = {
        'binding': ('client','need held','proof ended early'),
        'stack': ('client','needs more stack','exceeds stack budget'),
        'slot': ('feed','slot is out of range','stack slot 0'),
    }.get(label, (role,'need spec','proof ended early'))
    assert 'odeverify refused (rc=1)' in why and 'verify2 refused (rc=1)' in why, p
    assert 'in '+where+';' in why and 'in `'+where+'`' in why, p
    assert left in why and right in why, p


def ask(work, arch, data, label):
    cid = CID
    if label == 'id':
        other = commission().replace('stack(32)', 'stack(48)')
        assert ode_canon.is_canonical(other)
        cid = ode_canon.blake3_b32(other.encode())
    if label == 'target':
        arch, = set(TARGETS)-{arch}
    obj = work/'input.o'
    put(obj, data)
    inventory(work, [*RECEIVE, obj.name])
    p = subprocess.run([sys.executable, '-IB', READER, arch, cid, obj.name],
                       cwd=work, capture_output=True, text=True)
    assert read(obj) == data
    obj.unlink()
    inventory(work, RECEIVE)
    if label in ('laws','extra'):
        rc = 0
    elif label.startswith('omit-') or label in ('base','diff','other','shadow','at-return','past-return'):
        rc = 2
    else:
        stopped(p, label, cid)
        return 3, None
    assert p.returncode == rc and not p.stderr, p
    app, law = p.stdout.splitlines()
    prefix = f'application: shown {arch} {CID} {ode_canon.blake3_b32(data)} '
    assert app.startswith(prefix) and app.endswith(' instructions')
    assert law == 'running checksum: '+('shown' if rc == 0 else 'no proof found')
    return rc, int(app.split()[-2])


def exercise(work, arch, data, k):
    counts, distinct = Counter(), set()
    for label, variant in variations(arch, data, k):
        assert variant != data
        distinct.add(variant)
        rc, _ = ask(work, arch, variant, label)
        counts[rc] += 1
    assert counts == {0:1, 2:8, 3:16 if k == 512 else 14}
    # C has two consecutive identical deductions.
    assert len(distinct) == sum(counts.values())-1
    ask(work, arch, data, 'id')
    ask(work, arch, data, 'target')
    return counts


def trial(work, jobs, caller, arch, name, k, other, regular, alternate):
    client = read(caller)
    assert sha256(client).hexdigest() == WIDER[arch]
    paths = [regular/'base', regular/'laws', alternate/'laws']
    for role in (*OPS, 'entry'):
        unit = role+'.o'
        old, new, alt = (read(path/unit) for path in paths)
        assert read(alternate/'base'/unit) == old
        if role in ('start','feed'):
            account(old, new, k, [role])
        else:
            assert new == old
        if role == 'start':
            account(old, alt, other, [role])
        else:
            assert alt == new
    packages = [combine(work/'assembly', arch, path, client) for path in paths]
    (base, code), (after, size), (diff, n) = packages
    assert code == size == n and read(caller) == client
    delta = account(base, after, k, ['start','feed'])
    assert sum(x != y for x, y in zip(after, diff, strict=True)) == 1
    before_b, after_b = (laws(j)['B'].encode() for j in (k,other))
    assert proof(after).count(before_b) == 1
    assert diff == changed(after, body=proof(after).replace(before_b, after_b))

    reader = work/'recipient'
    totals = set()
    for label, data in [('base',base), ('laws',after), ('diff',diff)]:
        _, count = ask(reader, arch, data, label)
        totals.add(count)
        if name == 'stamp' or label == 'laws':
            key = arch+'-'+(label if name == 'stamp' else 'low')
            assert stage_job(jobs, key, data) == count
    steps, = totals
    print(name, arch, 'instructions', steps, 'code bytes', code, 'objects', len(base), len(after),
          'evidence added', delta, 'padding change', len(after)-len(base)-delta, flush=True)
    counts = exercise(reader, arch, after, k)
    assert ask(reader, arch, after, 'laws') == (0, steps)
    return counts, after


def apply_stamp(jobs):
    # The input jobs come only from the objects in this trial. A fixed
    # Lean command runs the supplier-specific proof outside the reader.
    driver = jobs/'Apply.lean'
    put(driver, '''import Stamp
open Lean Elab Command
run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing directory"
  Stamp.replay dir.toString
'''.encode())
    p = subprocess.run(['lake','-d','../paper/EXPERIMENTS/wide','env','lean','-R',jobs,driver],
                       cwd=CORE, capture_output=True, text=True)
    assert not p.returncode and not p.stderr, p
    expected = []
    for arch in TARGETS:
        for label in ('base','laws','diff'):
            expected.append(f'{arch}-{label}: Stamp, running agreement and exact operations')
        expected.append(arch+'-low: different definitions')
    assert p.stdout.splitlines() == expected, p
    print(p.stdout, end='')


def run(callers, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    results, changes = {}, Counter()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        jobs = work/'jobs'
        jobs.mkdir()
        install(work/'assembly')
        shutil.copy2(HERE.parent/'compose_session.py', work/'assembly/compose_session.py')
        stage(work/'recipient', RECEIVE)
        for name, k, other in CASES:
            regular = produce(work/name, name, k, k)
            alt = produce(work/(name+'-diff'), name, other, k)
            for arch in TARGETS:
                counts, obj = trial(work, jobs, callers/arch/'client.o', arch, name, k, other,
                                    regular/arch, alt/arch)
                changes.update(counts)
                results[arch,name] = obj
        apply_stamp(jobs)
    print('changes: shown', changes[0], 'no proof found', changes[2], 'stopped', changes[3])
    out.mkdir()
    for arch in TARGETS:
        (out/arch).mkdir()
        for name, _, _ in CASES:
            put(out/arch/(name+'.o'), results[arch,name])


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: trial.py WIDE_CALLERS NEW_DIRECTORY')
    run(*(Path(p).resolve() for p in sys.argv[1:]))
