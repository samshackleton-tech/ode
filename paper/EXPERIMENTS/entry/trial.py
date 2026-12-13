"""Give the suppliers their original units, not Bob's caller.

    ODE_PROOF_CACHE=0 python3 -IB trial.py CALLERS OFFERS NEW_DIRECTORY

The coordinator can compare all the artifacts. Each supplier works in a
separate directory. The assembler gets objects, each recipient gets one
object. Keep only the complete positive examples. No library runs.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from contract_evidence import ROOT, audit, ode_canon, read, require_assertions
from delivery import install, put
from elf_fixture import changed
from session_caller import frozen
from session_link import assemble, inventory, ledger
from session_order import CID, SYMBOL
from session_supply import OPS, TARGETS
from supply import ADD

VARIANTS = ('direct', 'flip', 'mask', 'drift')
ORIGINAL = '4a27fbe2c746b179c013c3de7b1963cc778f7081ee8c99a5c294bb389edf9999'
LAB = 'paper/EXPERIMENTS/'
SUPPLY = LAB+'entry/supply.py'
TOOLS = [SUPPLY, LAB+'session_order.py', LAB+'session_supply.py',
         LAB+'prereg-session-caller.md', 'lang/elf_fixture.py']
# The two experiments ask different questions of a complete application.
OLD = LAB+'receipt/receive.py'
NEW = LAB+'entry/accept.py'
COMMON = [OLD, LAB+'session_order.py']
READER = {OLD: COMMON+[LAB+'receipt/.lake/build/bin/session-law'],
          NEW: COMMON+[NEW, LAB+'entry/.lake/build/bin/entry-law']}


def originals(offers):
    pins = {p.relative_to(offers).as_posix(): sha256(read(p)).hexdigest()
            for p in offers.rglob('*') if p.is_file()}
    digest = sha256(json.dumps(pins, sort_keys=True, separators=(',',':')).encode()).hexdigest()
    assert digest == ORIGINAL, digest


def stage(work, extra):
    install(work)
    for name in extra:
        (work/name).parent.mkdir(exist_ok=True, parents=True)
        shutil.copy2(ROOT/name, work/name)
    inventory(work, extra)


def supply(work, offer, drift):
    stage(work, TOOLS)
    shutil.copytree(offer, work/'units')
    paths = [f'{t}/{role}.o' for t in TARGETS for role in (*OPS,'entry')]
    before = TOOLS+['units/'+p for p in paths]
    inventory(work, before)
    proc = subprocess.run([sys.executable,'-IB',SUPPLY], cwd=work, text=True, capture_output=True)
    inventory(work, before+['new/'+p for p in paths])
    status = 'no proof found at feed' if drift else 'shown'
    assert proc.returncode == (2 if drift else 0) and not proc.stderr, proc
    assert proc.stdout.splitlines() == [t+' '+status for t in TARGETS]
    for p in paths:
        assert read(work/'units'/p) == read(offer/p)
    return work/'new'


def separate(blob):
    """Set aside just the table offset, evidence, gap and evidence size."""
    elf = audit.parse_elf64(blob)
    last = elf['sections'][-1]
    proof = audit.embedded_proof(elf)
    assert last['name'] == '.ode.proof' and last['size'] == len(proof)
    off, = struct.unpack_from('<Q', blob, 40)
    start = last['offset']
    end = start+len(proof)
    assert 64 <= start <= end <= off and off % 8 == 0 and off-end < 8
    assert blob[end:off] == bytes(off-end) and off+64*len(elf['sections']) == len(blob)
    # e_shoff occupies bytes 40..47. sh_size starts 32 bytes into
    # the last 64-byte section header.
    fixed = blob[:40], blob[48:start], blob[off:-32], blob[-24:]
    return fixed, proof, off-end


def account(original, attempt, roles):
    before, expected, old_gap = separate(original)
    after, actual, new_gap = separate(attempt)
    assert before == after
    for name in roles:
        header = b'for '+name.encode()+b'\n'
        assert expected.count(header) == 1
        expected = expected.replace(header, header+ADD[name])
    assert actual == expected
    assert len(attempt)-len(original) == sum(len(ADD[r]) for r in roles)+new_gap-old_gap
    return new_gap-old_gap


def ask(root, program, arch, data, code, reason=None):
    """The two installations are separate. Both include the ordinary pair."""
    work = root/Path(program).parent.name
    obj = work/'input.o'
    put(obj, data)
    inventory(work, [*READER[program],obj.name])
    r = subprocess.run([sys.executable,'-IB',program,arch,CID,obj.name],
                       cwd=work, capture_output=True, text=True)
    assert read(obj) == data
    obj.unlink()
    inventory(work, READER[program])
    assert r.returncode == code, (r,reason)
    if code == 3:
        assert program == NEW and not r.stdout and reason, r
        if reason == 'signature':
            assert r.stderr.strip() == 'stopped: different signature for initial'
        else:
            where, first, second = {
                'slot': ('feed','slot is out of range','stack slot 0'),
                'stack': ('client','needs more stack','exceeds stack budget'),
            }.get(reason, (reason,'need spec','proof ended early'))
            assert 'odeverify refused' in r.stderr and 'verify2 refused' in r.stderr, r
            assert 'in '+where+';' in r.stderr and 'in `'+where+'`' in r.stderr, r
            assert first in r.stderr and second in r.stderr, r
        return
    assert not r.stderr and not reason, r
    app, law = r.stdout.splitlines()
    assert app.startswith(f'application: shown {arch} {CID} {ode_canon.blake3_b32(data)} ')
    expect = {(NEW,0): 'entry laws: shown', (NEW,2): 'entry laws: no proof found',
              (OLD,0): 'session law: shown (answer 0)',
              (OLD,1): 'session law: refused with a proof (answer 1)'}
    assert law == expect[program,code]
    return app


def variations(arch, obj):
    """Change just one obligation, binding, assumption or proof step."""
    elf = audit.parse_elf64(obj)
    cert = audit.embedded_proof(elf)

    def vary(old, new):
        assert cert.count(old) == 1 and old != new
        return changed(obj, body=cert.replace(old, new))

    a, b = ADD['start'], ADD['feed']
    yield 'without-start', vary(a, b'')
    yield 'without-feed', vary(b, b'')
    feed = elf['symbols'][2]
    assert feed['name'] == 'feed'
    arm = arch == 'arm64'
    last = feed['size'] - (4 if arm else 1)
    assert last > 0
    check, fact, *steps = b.splitlines(keepends=True)
    yield 'at-return', vary(b, b'check %d\n'%last+fact+b''.join(steps))
    yield 'past-return', vary(b, b'check %d\n'%feed['size']+fact)
    reg = b'x0' if arm else b'rdi'
    yield 'shadow', vary(b, b.replace(check, check+b'name b '+reg+b'\n'))
    yield 'slot', vary(b, b.replace(check, check+b'slot b 0\n'))
    yield 'other-fact', vary(a, a.replace(b' (name x))\n', b' (bin ^ (name x) (num 0)))\n'))
    yield 'extra', vary(a, a.replace(check, check+b'fact (bin == (name x) (name x))\n'))
    yield 'stack', changed(obj, body=cert.replace(b'stack(0)', b'stack(8)', 1))
    yield 'signature', vary(b'fn initial(x: nat)', b'fn initial(x: u64)')
    yield 'index', vary(b, b.replace(b't open 2', b't open 0'))
    for role, delta in ADD.items():
        lines = delta.splitlines(keepends=True)
        for i in range(2,len(lines)):
            yield role+'-step-'+str(i-1), vary(delta, b''.join(lines[:i]+lines[i+1:]))


def controls(work, arch, attempt, drift):
    cases = Counter()
    distinct = set()
    for label, obj in variations(arch, attempt):
        if drift and label not in ('without-feed', 'at-return', 'past-return'):
            continue
        assert obj != attempt
        distinct.add(obj)
        if drift and label == 'at-return':
            ask(work, NEW, arch, obj, 3, 'feed')
            cases['stop'] += 1
        elif label in ('without-start','without-feed','at-return','past-return','shadow','other-fact'):
            ask(work, NEW, arch, obj, 2)
            if drift:
                ask(work, OLD, arch, obj, 1)
            cases['absent'] += 1
        elif label == 'extra':
            ask(work, NEW, arch, obj, 0)
            cases['shown'] += 1
        else:
            reason = 'feed' if label == 'index' else label.split('-')[0]
            ask(work, NEW, arch, obj, 3, reason)
            cases['stop'] += 1
    assert cases == ({'stop':1,'absent':2} if drift else {'stop':9,'absent':6,'shown':1})
    # Removing either of two consecutive bare opens gives the same file.
    assert len(distinct) == (3 if drift else 15)
    return cases


def combine(work, arch, caller, path):
    parts = {op:read(path/(op+'.o')) for op in OPS}
    parts.update({'client':caller, SYMBOL:read(path/'entry.o')})
    data = assemble(work/'assembly', arch, parts)
    sizes = ledger(arch, parts, data)
    return data, sum(sizes.values())


def trial(work, arch, caller, old, new, drift):
    for role in (*OPS,'entry'):
        source, candidate = (read(d/(role+'.o')) for d in (old,new))
        if role in ADD:
            gap = account(source, candidate, [role])
            print('unit',role,'proof',len(ADD[role]),'padding change',gap)
        else:
            assert source == candidate
    client = frozen(caller, arch)
    before, code = combine(work, arch, client, old)
    after, same = combine(work, arch, client, new)
    assert frozen(caller, arch) == client and code == same
    assert account(before, after, ADD) == 0
    left, right = (separate(b)[1] for b in (before,after))
    print('bytes',len(before),len(after),'instructions in bytes',code,'proof',len(left),len(right))
    # The separate mathematical verdict uses the original, accepted file.
    assert ask(work, OLD, arch, before, int(drift)) == ask(work, NEW, arch, before, 2)
    cases = controls(work, arch, after, drift)
    if drift:
        ask(work, NEW, arch, after, 3, 'feed')
        print('no proof found at feed; original session law: refused with a proof')
    else:
        app = ask(work, NEW, arch, after, 0)
        assert app == ask(work, OLD, arch, after, 0)
        print(app)
        print('entry laws: shown')
    return cases, after, audit.split_proof_bundle(right)[2]


def run(callers, offers, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    originals(offers)
    saved, records, changes = {}, set(), Counter()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        stage(work/'assembly', [])
        shutil.copy2(HERE.parent/'compose_session.py', work/'assembly/compose_session.py')
        for script, files in READER.items():
            stage(work/Path(script).parent.name, files)
        for name in VARIANTS:
            drift = name == 'drift'
            updated = supply(work/name, offers/name, drift)
            for arch in TARGETS:
                print(name, arch, flush=True)
                cases, data, raw = trial(work, arch, callers/arch/'client.o',
                                         offers/name/arch, updated/arch, drift)
                records.add(raw)
                changes.update(cases)
                if not drift:
                    saved[arch,name] = data
    originals(offers)
    raw, = records
    print('common records',len(raw),sha256(raw).hexdigest())
    print('controls',dict(changes))
    out.mkdir()
    for arch in TARGETS:
        (out/arch).mkdir()
    for (arch,name), data in saved.items():
        put(out/arch/(name+'.o'),data)


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('usage: trial.py CALLERS OFFERS NEW_DIRECTORY')
    run(*(Path(p).resolve() for p in sys.argv[1:]))
