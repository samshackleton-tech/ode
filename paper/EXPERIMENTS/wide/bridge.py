"""Can a supplier prove the checksum across a gap in the stored words?

    ODE_PROOF_CACHE=0 python3 -IB bridge.py WIDE_CALLERS

Only this experiment sees all stages. The author gets one source, the
assembler gets objects and the reader gets one complete object at a time.
No library code runs. Keep no applications for distribution.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from trial import (BUILD, CID, CORE, OPS, READER, RECEIVE, SYMBOL, TARGETS, WIDER,
                   ask, audit, changed, combine, install, inventory, proof, put,
                   read, require_assertions, stage, stage_job)
from gap import MAPS, laws, project

AUTHOR = 'paper/EXPERIMENTS/wide/gap.py'
TAGS = ('base', *MAPS)
SHOWN, ABSENT = 'shown', 'no proof found'
# Hash the distinct SHA256 digests of the objects in byte order.
ORIGINAL = '9782227993356127d3f35282906153287d8e7faeae14612ee623681abe30f283'
ALL = 'c080cba593f72f16a01e8b872e7c6dc824a328d1391276ca8d43a43d72b140e7'


def issue(work):
    stage(work, [*BUILD, AUTHOR])
    shutil.copy2(HERE/'gap.ode', work/'service.ode')
    files = [*BUILD, AUTHOR, 'service.ode']
    inventory(work, files)
    (work/'out').mkdir()
    p = subprocess.run([sys.executable, '-IB', AUTHOR], cwd=work, text=True, capture_output=True)
    assert not p.returncode and not p.stderr, p
    pairs = [(a,t) for a in TARGETS for t in TAGS]
    assert p.stdout.splitlines() == [f'{a} {t} three operations: shown' for a,t in pairs]
    inventory(work, files+[f'out/{a}/{t}/{n}.o' for a,t in pairs for n in (*OPS,'entry')])
    return work/'out'


def revise(obj, body):
    result = changed(obj, body=body)
    assert proof(result) == body and changed(result, body=proof(obj)) == obj
    return result


def add(base, start, feed):
    body = proof(base)
    for name, facts in [('start',start), ('feed',feed)]:
        marker = f'for {name}\n'.encode()
        assert body.count(marker) == 1
        body = body.replace(marker, marker+facts.encode())
    return revise(base, body)


def assemble(work, arch, client, units):
    assert sha256(client).hexdigest() == WIDER[arch]
    packages = [combine(work, arch, units/tag, client) for tag in TAGS]
    code, = {n for _,n in packages}
    base, future, reached = [data for data,_ in packages]
    for kind, obj in zip(MAPS, (future,reached), strict=True):
        a,b,c,d = laws(kind).values()
        assert add(base, a+b, c+d) == obj
        for role in (*OPS,'entry'):
            old, new = [read(units/t/(role+'.o')) for t in ('base',kind)]
            if role in ('start','feed'):
                marker = f'for {role}\n'.encode()
                block = a+b if role == 'start' else c+d
                assert revise(old, proof(old).replace(marker,marker+block.encode())) == new
            else:
                assert old == new
    return code, (base, future, reached)


def mixtures(base):
    """Choose a projection at each of seven places: B, twice in C,
    then the outer one and the three inner ones in D, from left to right.
    """
    sets = [laws(k) for k in MAPS]
    inner = [project('(name s)', k) for k in MAPS]

    def fill(letter, outer, choices):
        parts = sets[outer][letter].split(inner[outer])
        return parts[0]+''.join(inner[i]+s for i,s in zip(choices,parts[1:],strict=True))

    for n in range(128):
        bits = list(map(int, f'{n:07b}'))
        start = sets[0]['A']+sets[bits[0]]['B']
        feed = fill('C',0,bits[1:3])+fill('D',bits[3],bits[4:])
        short = add(base, start, feed)
        step = ''
        if bits[4] != bits[5]:
            step = 't open\n'
        elif bits[4] != bits[6]:
            step = 't open 1\n'
        full = add(base, start, feed+step) if step else short
        yield short, full, step, SHOWN if n in (0,127) else ABSENT


def contrasts(base):
    a,b,c,d = laws('future').values()
    _,x,y,z = laws('reached').values()
    return (add(base, a+b+x, c+d+y+z), add(base, b+x, c+d+y+z), add(base, x+a, z+y))


def edits(arch, kind, obj):
    """For each change, expect an expression decision or a specific stop."""
    cert = proof(obj)
    elf = audit.parse_elf64(obj)
    arm = arch == 'arm64'

    def vary(old, new):
        assert old != new and cert.count(old) == 1
        return revise(obj, cert.replace(old,new))

    blocks = {k:v.encode() for k,v in laws(kind).items()}
    a,b,c,d = blocks.values()
    other, = set(MAPS)-{kind}
    for name, block in blocks.items():
        yield vary(block, b''), ABSENT
        check, fact, *steps = block.splitlines(True)
        for i in range(len(steps)):
            shorter = check+fact+b''.join(steps[:i]+steps[i+1:])
            yield vary(block, shorter), 'start' if name in 'AB' else 'feed'
        if name != 'A':
            yield vary(block, laws(other)[name].encode()+block), SHOWN

    for bit, want in [(0,ABSENT), (1,'start')]:
        yield vary(a, a.replace(b' (name x))\n', b' (bin ^ (name x) (num %d)))\n'%bit)), want
    yield vary(b, b.replace(b'(num 256)', b'(num 128)', 1)), 'start'
    yield vary(c, c.replace(b' (name b)))\n', b' (num 0)))\n')), 'feed'
    outer = b'(bin * (num 512) '+(b'(bin % ' if kind == 'reached' else b'')+b'(bin / (call absorb'
    yield vary(outer, outer.replace(b'512', b'256')), 'feed'
    yield vary(c, c.replace(b't open 2', b't open 0')), 'feed'
    reg = b'x1' if arm else b'rsi'
    yield vary(c, c.replace(b'check 0\n', b'check 0\nname s '+reg+b'\n')), ABSENT
    yield vary(c, c.replace(b'check 0\n', b'check 0\nslot s 0\n')), 'slot'
    check, fact, *_ = d.splitlines(True)
    end = elf['symbols'][2]['size']
    yield vary(d, d.replace(check, b'check %d\n'%(end-(4 if arm else 1)))), ABSENT
    yield vary(d, b'check %d\n'%end+fact), ABSENT
    yield vary(b'fn initial(x: nat)', b'fn initial(x: u64)'), 'signature'
    result = b'contract start(x: u64<0..256>) -> u64<0..65536>'
    yield vary(result, result.replace(b'65536',b'512')), 'range'
    stack = b'    ensures result == initial(x)\n    stack(0)'
    yield vary(stack, stack.replace(b'stack(0)',b'stack(8)')), 'stack'
    for role, group in [('start',a+b), ('feed',c+d), ('readout',b'')]:
        before = f'for {role}\n'.encode()+group
        yield vary(before+b't open 0\n', before), role
    yield vary(b't carry 0\n', b't carry 1\n'), SYMBOL

    # Point the first feed at readout, then separately change the tag
    # and readout mask, first in the instructions and then in the claims.
    def byte(offset, old, new):
        assert obj[offset] == old
        return obj[:offset]+bytes([new])+obj[offset+1:]

    text = elf['by_name']['.text'][0]['offset']
    feed, out = [text+s['value'] for s in elf['symbols'][2:4]]
    yield byte(elf['by_name']['.rela.text'][0]['offset']+2*24+12, 2, 3), 'binding'
    yield (byte(feed+14,8,4) if arm else byte(feed+10,2,1)), 'feed'
    yield (byte(out+4,34,2) if arm else byte(out+11,1,0)), 'readout'
    yield vary(b'(s % 256 ^ b) + 512', b'(s % 256 ^ b) + 256'), 'feed'
    yield vary(b's % 256 ^ s / 256 % 2', b's % 256 ^ s / 256 % 1'), 'readout'
    yield obj, 'target'
    yield obj, 'id'


def stop(reader, arch, obj, where):
    if where in ('id','target','signature','range','binding','stack','slot'):
        assert ask(reader, arch, obj, where) == (3,None)
        return
    assert where in (*OPS,SYMBOL)
    path = reader/'input.o'
    put(path, obj)
    inventory(reader, [*RECEIVE, path.name])
    p = subprocess.run([sys.executable, '-IB', READER, arch, CID, path.name],
                       cwd=reader, capture_output=True, text=True)
    assert read(path) == obj
    path.unlink()
    inventory(reader, RECEIVE)
    assert p.returncode == 3 and not p.stdout, p
    left, right = ('value held is of another use','mismatched call') if where == SYMBOL else (
        'need spec','proof ended early')
    for part in ('odeverify refused (rc=1)', 'verify2 refused (rc=1)', left, right,
                 'in '+where+';', 'in `'+where+'`'):
        assert part in p.stderr, p


def compare(root, arch, code, objects, seen):
    reader = root/'reader'
    answers = {}
    steps = set()

    def test(tag, obj, expect):
        seen.add(sha256(obj).digest())
        if expect not in (SHOWN,ABSENT):
            stop(reader, arch, obj, expect)
            return
        # Every successful receipt has the same two original answers:
        # application shown, no proof found by the remainder test.
        rc, count = ask(reader, arch, obj, 'base')
        assert rc == 2
        steps.add(count)
        label = arch+'-'+tag
        assert tag not in answers and stage_job(root/'jobs', label, obj) == count
        answers[tag] = f'{label}: remainder no proof found; expression {expect}'

    base, future, reached = objects
    for tag, obj in zip(TAGS,objects,strict=True):
        test(tag, obj, ABSENT if tag == 'base' else SHOWN)
        cert = proof(obj)
        raw = audit.split_proof_bundle(cert)[2]
        n, = steps
        print(arch, tag, 'instructions', n, 'code', code, 'records', len(raw),
              'section', len(cert), 'file', len(obj), flush=True)

    counts = Counter()
    for i,(short,full,step,want) in enumerate(mixtures(base)):
        if i == 0:
            assert short == full == future
        if i == 127:
            assert short == full == reached
        if step:
            assert len(proof(full)) == len(proof(short))+len(step)
            test(f'short-{i:07b}', short, 'feed')
        test(f'mix-{i:07b}', full, want)
        counts[step.strip()] += 1
    assert counts == {'':32,'t open':64,'t open 1':32}
    print(arch, 'mixtures', sum(counts.values()), 'extra openings',
          counts['t open']+counts['t open 1'])

    tally = Counter()
    for kind, obj in zip(MAPS,objects[1:],strict=True):
        for i,(variant,expect) in enumerate(edits(arch, kind, obj)):
            assert (variant == obj) == (expect in ('id','target'))
            test(f'{kind}-change-{i}', variant, expect)
            tally[expect] += 1
        # A different mathematical definition, the same instructions.
        new = revise(obj, proof(obj).replace(b'\n    x\n',b'\n    x + 0\n'))
        test(kind+'-definition', new, SHOWN)
    front = sum(tally[k] for k in ('id','target','signature','range'))
    both = sum(tally.values())-front-tally[SHOWN]-tally[ABSENT]
    assert (both,front,tally[SHOWN],tally[ABSENT]) == (46,8,6,16)
    print(arch, 'changes', sum(tally.values()), 'stopped at both engines', both,
          'other stops', front, 'expression shown', tally[SHOWN], 'no proof found', tally[ABSENT])

    for group, batch, outcomes in [
            ('original', objects, (ABSENT,SHOWN,SHOWN)),
            ('rotated', (future,reached,base), (SHOWN,SHOWN,ABSENT)),
            ('together', contrasts(base), (SHOWN,ABSENT,SHOWN)),
            ('restored', objects, (ABSENT,SHOWN,SHOWN))]:
        folder = root/group
        folder.mkdir(exist_ok=True)
        for tag, obj, want in zip(TAGS,batch,outcomes,strict=True):
            if group != 'original':
                test(group+'-'+tag, obj, want)
            count, = steps
            assert stage_job(folder, arch+'-'+tag, obj) == count
    return answers


# Give the Lean arguments the jobs from the objects. Compare the answers
# only after the arguments have run. No expectations go into the jobs.
def replay(root, answers):
    tags = list(answers[0])
    assert all(list(a) == tags for a in answers)
    driver = root/'Compare.lean'
    put(driver, ('''import GapReceipt
open Lean Elab Command
run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing directory"
  for (arm,arch,path,a,b,c) in
      [(false,"x86_64","../core/x86.tab",4,14,16),(true,"arm64","../arm64/arm64.tab",4,20,28)] do
    let t ← IO.ofExcept (Ode.readTable (← IO.FS.readFile path))
    for tag in '''+json.dumps(tags)+''' do
      StateReceipt.observe (dir / "jobs").toString (arch ++ "-" ++ tag) t arm
        (WideReceipt.positions arm a b c)
  for group in ["original","rotated","together","restored"] do
    GapReceipt.replay (dir / group).toString
''').encode())
    p = subprocess.run(['lake','-d','../paper/EXPERIMENTS/wide','env','lean','-R',root,driver],
                       cwd=CORE, text=True, capture_output=True)
    assert not p.returncode and not p.stderr, p
    expected = [line for rows in answers for line in rows.values()]
    first = ('neither','future','reached')
    for names in (first, ('future','reached','neither'), ('both','neither','reached'), first):
        for arch in TARGETS:
            for tag, name in zip(TAGS,names,strict=True):
                expected.append(f'{arch}-{tag}: no remainder possible; '
                                f'extreme sets supplied: {name}')
    lines = p.stdout.splitlines()
    for got, want in zip(lines,expected,strict=True):
        assert got == want, (got,want)
    for start in range(0, len(answers)*len(tags), len(tags)):
        print(*lines[start:start+len(TAGS)], sep='\n')
    print(*lines[-len(TAGS)*len(TARGETS):], sep='\n')


def run(callers):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        units = issue(root/'author')
        assembly = root/'assembly'
        install(assembly)
        shutil.copy2(HERE.parent/'compose_session.py', assembly/'compose_session.py')
        stage(root/'reader', RECEIVE)
        (root/'jobs').mkdir()
        first, seen, answers = set(), set(), []
        for arch in TARGETS:
            client = callers/arch/'client.o'
            size, objects = assemble(assembly, arch, read(client), units/arch)
            first.update(sha256(obj).digest() for obj in objects)
            answers.append(compare(root, arch, size, objects, seen))
            assert sha256(read(client)).hexdigest() == WIDER[arch]
        assert len(first) == 6 and sha256(b''.join(sorted(first))).hexdigest() == ORIGINAL
        assert len(seen) == 600 and sha256(b''.join(sorted(seen))).hexdigest() == ALL
        replay(root, answers)
        print('distinct objects', len(seen), 'including the six originals')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: bridge.py WIDE_CALLERS')
    run(Path(sys.argv[1]).resolve())
