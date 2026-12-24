"""One workload for practice, another for the hardware comparison.

Only the first is shown to the author. A forecast is never a proof, a
hardware timing or a reason to select a delivery on the author's behalf.
"""
from collections import Counter
from hashlib import sha256, shake_256
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/d) for d in ('lang', 'advice', 'core', 'arm64', 'kcheck', 'proof-core')]
import estimate
import delivered
import ode_audit
import ode_canon
import ode2_parse

TARGET = {'x86_64': 'zen5', 'arm64': 'ampere1'}
INVALID = 1 << 32
LIMIT = 32768


def samples(task, *, practice):
    """Eight equally weighted calls. Construct bytes, not model prompts."""
    seed = (task + (':practice' if practice else ':evaluation')).encode('ascii')
    def data(i, n):
        return shake_256(seed + bytes([i])).digest(n)
    if task == 'line_end':
        # (size of the buffer, position of LF; n means no LF)
        sizes = ([(1,0),(4,3),(24,8),(61,60),(63,63),(82,10),(159,129),(321,321)] if practice else
                 [(3,0),(7,5),(22,9),(62,60),(65,65),(97,12),(152,123),(300,300)])
        def line(i, n, end):
            b = bytearray(32 + v % 95 for v in data(i,n))
            if end != n:
                b[end] = 10
            return bytes(b)
        return [line(i,*case) for i, case in enumerate(sizes)]
    if task == 'decimal_word':
        return ([b'3', b'62', b'1024', b'00012345', b'4294967295', b'4294967296', b'13+A', b'004096']
                if practice else [b'7', b'16', b'8192', b'00075302', b'4294967294', b'4294967297', b'14x8', b'001024'])
    if task == 'hex_chunk':
        return ([b'AF', b'00E2', b'40017f', b'6b07A0e2', b'11223344', b'FfFfFfFf', b'8A+1', b'fe0']
                if practice else [b'5a', b'A003', b'aA8442', b'a00F0C03', b'88001246', b'ffFeFfFF', b'00+A', b'BD2'])
    if task == 'contract_spelling':
        names = [ode_canon.blake3_b32(data(i,32)).encode('ascii') for i in range(8)]
        for i, p in [(4,0),(5,21 if practice else 28),(6,51)]:
            names[i] = names[i][:p] + (b'b' if p == 51 else b'9') + names[i][p+1:]
        names[7] = names[7][:-1] if practice else names[7]+b'q'
        return names
    if task == 'cancel_pair':
        cases = []
        for i, n in enumerate([0,2,6,16,65,20,8,60] if practice else [1,3,7,18,63,22,9,56]):
            row = bytearray((112+i, 128))
            for c in data(i,n):
                a = 1 + c % 255
                row.extend((a, 256-a))
            if i >= 5:
                row[(0, 5, len(row)-1)[i-5]] ^= 128
            cases.append(bytes(row))
        return cases
    if task == 'blake3_block':
        return [data(i, 112) for i in range(8)]  # CV, message, counter, control
    raise ValueError(f'no workload for {task}')


def expected(task, raw):
    if task == 'line_end':
        return len(raw.partition(b'\n')[0])
    if task == 'decimal_word':
        digits = raw.lstrip(b'0') or b'0'
        return min(int(digits), INVALID) if raw.isdigit() and len(digits) <= 10 else INVALID
    if task == 'hex_chunk':
        return int(raw, 16) if re.fullmatch(rb'(?:[0-9a-fA-F]{2}){1,4}', raw) else INVALID
    if task == 'contract_spelling':
        return int(re.fullmatch(b'[a-z2-7]{51}[aq]', raw) is not None)
    if task == 'cancel_pair':
        return int(len(raw) >= 2 and len(raw)%2 == 0 and sum(raw[:2]) < 256 and
                   all(x+y == 256 for x,y in zip(raw[2::2],raw[3::2])))
    if task == 'blake3_block':
        h = struct.unpack('<8I', raw[:32])
        m = struct.unpack('<16I', raw[32:96])
        t, n, flags = struct.unpack('<QII', raw[96:])
        return struct.pack('<16I', *ode_canon._compress(h,m,t,n,flags))
    raise ValueError(task)


def inputs(raw, index, target, block):
    p, q = 0x100000 + 7*index, 0x201000 + 3*index
    args = (q,p,p+32,*struct.unpack('<QQ',raw[96:])) if block else (p,len(raw))
    regs = ('x0','x1','x2','x3','x4') if target == 'arm64' else ('rdi','rsi','rdx','rcx','r8')
    mem = {p+i:x for i,x in enumerate(raw)}
    if block:
        mem.update({q+i:0xa5 for i in range(64)})
    return dict(zip(regs,args)), mem, p, q


def predict(obj, task, target, cid, *, practice, arch=None):
    """Use a previously accepted object, not a different assembly of its source."""
    arch = arch or TARGET[target]
    raw = obj.read_bytes()
    elf = delivered.parse_elf64(raw)
    entry = ode_canon.accord_symbol(cid)
    names = [s['name'] for s in elf['symbols'] if s['type']==ode_audit.STT_FUNC and s['shndx']]
    if entry not in names or any(s['body'] for s in elf['by_name'].get('.rodata', [])):
        raise ValueError('expected the ordered entry and High-Level Ode code only')
    programs = {f: estimate.decode_object(str(obj), f, target)[1] for f in names}
    table = []
    for i, payload in enumerate(samples(task, practice=practice)):
        want = expected(task, payload)
        block = isinstance(want, bytes)
        regs, mem, p, q = inputs(payload, i, target, block)
        tr = estimate.trace_call(programs, entry, target, arch, init_regs=regs, init_mem=mem, max_steps=LIMIT)
        if not tr['returned']:
            if tr['fault'] == f'hit max_steps ({LIMIT})':
                return dict(arch=arch, missing=tr['fault'], sample=i)
            raise ValueError(f"{task}/{target}/{i}: incomplete trace: {tr['fault']}")
        def final(start,n):
            return bytes(tr['final_mem'][start+j] for j in range(n))
        got = final(q,64) if block else tr['final_regs']['x0' if target=='arm64' else 'rax']
        if got != want or final(p,len(payload)) != payload:
            raise ValueError(f'{task}/{target}/{i}: model disagrees with the independent example')
        row = tr['schedule']
        if tr['steps'] != sum(row['instructions'].values()):
            raise ValueError('incomplete work count')
        row.update(steps=tr['steps'], input_sha256=sha256(payload).hexdigest(),
                   read=sum(a['size'] for a in tr['accesses'] if a['kind']=='R'),
                   written=sum(a['size'] for a in tr['accesses'] if a['kind']=='W'))
        table.append(row)
    return dict(arch=arch, entry=entry, sha256=sha256(raw).hexdigest(), samples=table,
                cycles=sum(r['cycles'] for r in table)/len(table))


def workload(task):
    """The same examples are described in both prompts, without timing data."""
    if task == 'blake3_block':
        return 'Eight complete compressions with distinct inputs, counters and flags.'
    examples = samples(task, practice=True)
    labels = [f'{len(raw)} B → {expected(task,raw)}' for raw in examples]
    return 'Eight practice calls (length → result): ' + ', '.join(labels) + '.'


def feedback(report, helper_map=None):
    if 'missing' in report:
        return 'No estimate: '+report['missing']
    rows = report['samples']
    calls, steps = Counter(), Counter()
    for row in rows:
        calls.update(row['calls'])
        steps.update(row['instructions'])
    n = len(rows)
    msg = [f"{report['arch']} estimate: {report['cycles']:.2f} cycles/call (mean of {n} practice calls).",
           'One hot invocation at a time, helpers included. Assumes correct branch prediction.',
           'Estimated cycles by case: '+', '.join(str(r['cycles']) for r in rows),
           'Busiest functions across these cases (calls, dynamic instructions):']
    original = {v:k for k,v in (helper_map or {}).items()}
    for name, count in steps.most_common(6):
        label = 'entry' if name == report['entry'] else original.get(name,name)
        msg.append(f'  {label}: {calls[name]}, {count}')
    reads, writes = (sum(r[k] for r in rows) for k in ('read','written'))
    msg.append(f'Total traffic in the trace: {reads} B read, {writes} B written.')
    branches = sum(r['conditional'] for r in rows)
    if branches:
        taken = sum(r['taken'] for r in rows)
        msg.append(f'Total conditional branches taken: {taken} of {branches}. No branch misses modeled.')
    msg.append('Modeled limit by case: '+', '.join(r['bottleneck'] for r in rows))
    return '\n'.join(msg)


def high_level(text, *, complete=False):
    """Allow syntax repairs but never admit a raw implementation for delivery."""
    try:
        unit = ode2_parse.parse_ode2(text)
    except ode2_parse.Ode2ParseErr as exc:
        if complete:
            raise ValueError(str(exc)) from None
        return False
    if any(isinstance(n, ode2_parse.AsmBlockStmt) for n in ode2_parse.syntax_nodes(unit)):
        raise ValueError('use High-Level Ode only, with no asm body')
    if any(not ode_canon.B32_RE.fullmatch(use.target) for use in unit.uses):
        raise ValueError('use a full digest for the supplied specification or std module')
    return True


def starting(task, target, cid):
    """Calculate practice feedback before opening a session. Pin it in the prompt digest."""
    source = ROOT/task['reference_solution']
    if not high_level(source.read_text(encoding='utf-8')):
        raise ValueError('starting file did not parse')
    with TemporaryDirectory() as td:
        obj = Path(td)/'entry.o'
        check = ode_audit.pack_verified(str(source), str(obj), fn_name=task['entry_fn'], target=target,
                                        c_abi=True, stores=[str(ROOT/'std')], verifier='both')
        if check['verdict'] != 'shown' or check['contract_b32'] != cid:
            raise ValueError('starting code does not meet the order')
        return feedback(predict(obj, task['id'], target, cid, practice=True), check.get('helper_map'))
