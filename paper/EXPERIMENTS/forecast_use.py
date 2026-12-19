"""An engineering exercise, not a benchmark or a second source of scores.

Use the deliveries to inspect a real registration and their own contracts
and proof records. Python still chooses the files, parses the surrounding
records, and does the general integer arithmetic. We check the outputs
of every native entry. This is not a proof of the Python caller.
"""
from __future__ import annotations

from argparse import ArgumentParser
from base64 import b32encode
from collections import Counter, defaultdict
import ctypes as C
from itertools import zip_longest
from pathlib import Path
import platform
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

import forecast
import forecast_receipt as receipt
from elf_fixture import changed
import ode_audit
import ode_canon
import ode_link
import run_suite as suite


U = C.c_uint64
P = C.c_void_p
IV = struct.pack('<8I',0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                 0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19)


def demand(ok, reason):
    if not ok:
        raise ValueError(reason)


def platform_target():
    pair = platform.system(), platform.machine()
    return {('Linux','x86_64'):'x86_64',('Darwin','arm64'):'arm64'}[pair]


def load(folder, task, target, raw):
    """Recheck the object, place only its code and check the actual bytes at the address called."""
    cid = suite.expected_contract_id_for(task,target)
    symbol = ode_canon.accord_symbol(cid)
    obj = folder/'library.o'
    obj.write_bytes(raw)
    verdict = ode_audit.audit_binary(str(obj),expect_contract=cid,verifier='both')
    demand(verdict['verdict']=='shown' and verdict['target']==target.replace('_','-') and
           all(verdict['verifiers'][r]['ok'] for r in ('odeverify','verify2')), 'wrong delivery')
    image,offset = ode_link.local_text(raw,symbol)
    claim = ode_link._contract(ode_audit.parse_elf64(raw))
    demand(receipt.order(task,target)==claim,'wrong contract')
    lib = folder/'library.so'
    # Both linkers see only the verified instruction bytes, including
    # helpers before entry. No other section of the delivery is linked.
    (folder/'image').write_bytes(image)
    label = '_'+symbol if target=='arm64' else symbol
    lines = ['.text','.p2align 6']
    if offset:
        lines.append(f'.incbin "image", 0, {offset}')
    lines.extend([f'.globl {label}', f'{label}:', f'.incbin "image", {offset}'])
    if target=='arm64':
        options = ['-dynamiclib']
    else:
        options = ['-shared','-nostdlib','-Wl,-z,now']
        lines.append('.section .note.GNU-stack,"",@progbits')
    subprocess.run(['cc',*options,'-x','assembler','-','-o',lib],cwd=folder,
                   input='\n'.join(lines)+'\n',text=True,check=True)
    fn = getattr(C.CDLL(str(lib)),symbol)
    where = C.cast(fn,P).value
    demand(C.string_at(where-offset,len(image))==image,'different linked instructions')
    if task['id']=='blake3_block':
        fn.argtypes,fn.restype = [P,P,P,U,U],None
    else:
        fn.argtypes,fn.restype = [P,U],U
    return fn


class Reader:
    def __init__(self, entries):
        self.fn = entries
        self.calls = Counter()

    def scalar(self, name, data):
        demand(len(data)<=65535,'input does not fit')
        x = self.fn[name](data,len(data))
        self.calls[name] += 1
        demand(x==forecast.expected(name,data), 'wrong answer for '+name)
        return x

    def lines(self, data):
        pos = 0
        while pos<len(data):
            end = pos
            while end<len(data):
                window = data[end:end+65535]
                used = self.scalar('line_end',window)
                end += used
                if used<len(window):
                    break
            yield data[pos:end].removesuffix(b'\r')
            pos = end+1

    def digest(self,data):
        def compress(h,m,t,n,flags):
            out = C.create_string_buffer(64)
            block = m.ljust(64,b'\0')
            self.fn['blake3_block'](out,h,block,t,n+(flags<<32))
            self.calls['blake3_block'] += 1
            args = h + block + struct.pack('<QII',t,n,flags)
            demand(out.raw==forecast.expected('blake3_block',args),'wrong compression')
            return out.raw[:32]
        def tree(start,n,root):
            if n<=1024:
                h,x = IV,0
                while n-x>64:
                    h = compress(h,data[start+x:start+x+64],start//1024,64,int(x==0))
                    x += 64
                return compress(h,data[start+x:start+n],start//1024,n-x,int(x==0)+2+root)
            left = 1024 << (((n-1)//1024).bit_length()-1)
            children = tree(start,left,0) + tree(start+left,n-left,0)
            return compress(IV,children,0,64,4+root)
        answer = tree(0,len(data),8)
        demand(answer==ode_canon.blake3_256(data),'hash differs from scalar reference')
        return answer

    def pins(self,registration,files):
        """Check selected source files against the original hexadecimal pins."""
        pending = set(files)
        for line in self.lines(registration):
            pair = re.fullmatch(rb'- `([^`]+)`: `([0-9a-f]{64})`',line)
            if pair and pair[1].decode() in files:
                path = pair[1].decode()
                demand(path in pending,'repeated pin for '+path)
                raw = pair[2]
                want = b''.join(self.scalar('hex_chunk',raw[i:i+8]).to_bytes(4,'big')
                                for i in range(0,64,8))
                demand(self.digest(files[path])==want,'pin mismatch for '+path)
                pending.remove(path)
                self.calls['pins'] += 1
        demand(not pending,'missing source pin')

    def integer(self,field):
        digits = field.removeprefix(b'-')
        demand(digits,'empty integer')
        if digits.startswith(b'0x'):
            demand(re.fullmatch(rb'0x[0-9a-fA-F]+',digits),'expected a hexadecimal integer')
            return int(field,16)
        n = self.scalar('decimal_word',digits)
        if n==forecast.INVALID:
            demand(digits.isdigit(),'expected a decimal integer')
            self.calls['general_integer'] += 1
            return int(field)
        return -n if field.startswith(b'-') else n

    def step(self,rows,s):
        i,a,j,b,d = [self.integer(x) for x in s]
        demand(0<=i<len(rows) and 0<=j<len(rows) and min(a,b,d)>0,'bad indices or multipliers')
        pairs = list(zip_longest(rows[i],rows[j],fillvalue=0))
        total = [a*x + b*y for x,y in pairs]
        self.calls['steps'] += 1
        result = None
        if (a,b,d)==(1,1,1) and 2*len(pairs)<=65535 and all(-128<=v<=127 for p in pairs for v in p):
            encoded = bytes(v+128 for p in pairs for v in p)
            result = self.scalar('cancel_pair',encoded)
            demand(result==(total[0]<0 and not any(total[1:])),'incorrect cancellation')
            if result:
                self.calls['refutations'] += 1
        demand(all(v%d==0 for v in total[1:]),'inexact coefficient division')
        rows.append([v//d for v in total])
        return result

    def sparse_row(self, fields):
        demand(fields, 'a row needs a constant')
        k = self.integer(fields[0])
        terms = []
        top = -1
        for tok in fields[1:]:
            ci, sep, cv = tok.partition(b':')
            demand(bool(sep), 'expected col:coeff')
            idx = self.integer(ci)
            val = self.integer(cv)
            demand(idx > top and val != 0, 'bad sparse row')
            terms.append((idx, val))
            top = idx
        out = [k] + [0] * (top + 1)
        for idx, val in terms:
            out[idx + 1] = val
        return out

    def arithmetic(self,proof):
        """Read the arithmetic groups from records that already passed both readers.

        Earlier steps may feed a later derivation. Only the last step can
        stand for the conclusion of the group. No premise check here.
        """
        row_dict = []
        rows, result = [], None
        for line in self.lines(proof):
            items = line.split()
            if not items:
                continue
            tag,fields = items[0],items[1:]
            if tag==b'for':
                row_dict = []
            elif tag==b'd':
                row_dict.append(self.sparse_row(fields))
            elif tag==b'q' and fields:
                if b'|' in fields:
                    p = fields.index(b'|')
                    rids = [self.integer(x) for x in fields[:p]]
                    stoks = fields[p+1:]
                    demand(stoks and len(stoks)%5==0, 'bad step tuple')
                    steps = [stoks[m:m+5] for m in range(0, len(stoks), 5)]
                else:
                    rids = [self.integer(x) for x in fields]
                    nr = len(rids)
                    steps = [[str(0 if m==0 else nr+m-1).encode(), b'1', str(m+1).encode(), b'1', b'1']
                             for m in range(max(0, nr-1))]
                demand(rids, 'no premise')
                rows = [list(row_dict[i]) for i in rids]
                result = None
                for st in steps:
                    result = self.step(rows, st)
                if result is not None:
                    self.calls['eligible_ends'] += 1
                    demand(result==1, 'last pair does not cancel')
                else:
                    demand(rows[-1][0]<0 and not any(rows[-1][1:]), 'expected contradiction')
                self.calls['groups'] += 1
                rows, result = [], None
            elif tag==b'r':
                demand(fields,'a row needs a constant')
                rows.append([self.integer(x) for x in fields])
            elif tag==b's':
                result = self.step(rows,fields)
            elif tag==b'q':
                demand(rows,'no premise')
                if result is not None:
                    self.calls['eligible_ends'] += 1
                    demand(result==1,'last pair does not cancel')
                else:
                    demand(rows[-1][0]<0 and not any(rows[-1][1:]),'expected contradiction')
                self.calls['groups'] += 1
                rows, result = [], None
        demand(not rows,'arithmetic group has no end')

    def inspect(self, raw, cid):
        elf = ode_audit.parse_elf64(raw)
        claim = ode_link._contract(elf)
        name = b32encode(self.digest(claim)).lower().rstrip(b'=')
        demand(self.scalar('contract_spelling',name)==1 and name==cid.encode(),'wrong name')
        _,_,proof = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
        self.arithmetic(proof)
        self.calls['objects'] += 1


def controls(entries, folder, task, target, raw, registration, sources):
    def reject(message, action, *args):
        try:
            action(*args)
        except ValueError as exc:
            if str(exc).startswith(message):
                return
            raise
        raise AssertionError('control passed: '+message)

    reader = Reader(entries)
    name = min(sources)
    reject('pin mismatch',reader.pins,registration,{name:sources[name]+b'!'})
    reject('wrong delivery',load,folder,task,target,changed(raw,body=b''))
    # First eliminate y from the first two rows. The last sum cancels x.
    good = b'r -3 1 1\nr 0 0 -1\nr 2 -1\ns 0 1 1 1 1\ns 2 1 3 1 1\nq\n'
    reader.arithmetic(good)
    demand(reader.calls['eligible_ends']==1,'expected a final step')
    reject('last pair',reader.arithmetic,good.replace(b'2 -1',b'2 0 -1'))
    reject('a row needs a constant',reader.arithmetic,b'r\nq\n')
    reject('empty integer',reader.integer,b'-')
    # Two negative coefficients can add to -256 but never to zero.
    reject('last pair',reader.arithmetic,b'r -1 -128\nr 0 -128\ns 0 1 1 1 1\nq\n')
    # An intermediate contradiction does not authorize a different final row.
    reject('expected contradiction',reader.arithmetic,good[:-2]+b's 0 2 1 1 1\nq\n')
    word = b'x'*65535
    demand(list(reader.lines(word+b'\r\nrecord'))==[word,b'record'],'boundary of a slice')


def study_inputs(tasks):
    """Use the 14 pinned inputs of the six original tasks, including their native tests."""
    study = (suite.EXP_DIR/('prereg-'+receipt.RUN+'.md')).read_bytes()
    paths = {t[k] for t in tasks for k in ('spec_file','reference_solution','native_harness','native_header')}
    return study,{s:(suite.ROOT/s).read_bytes() for s in paths}


def run(directory, registration, sources):
    target = platform_target()
    manifest = receipt.read(directory/'manifest.json')
    groups = defaultdict(dict)
    _, tasks, _ = receipt.matrix()
    tasks = {t['id']:t for t in tasks}
    for row in manifest['groups']:
        if row['target']==target:
            for flow in receipt.FLOWS:
                key = (flow, row['model'], row['wave']) if flow!='start' else ('start',)
                if flow=='start' or manifest['score']:
                    groups[key][row['task']] = row[flow]
    demand(('start',) in groups,'missing starting implementations')
    totals = Counter()
    with TemporaryDirectory() as tmp:
        cache = {}
        for group, choices in sorted(groups.items()):
            demand(set(choices)==set(tasks),'incomplete panel')
            entries = {}
            for name,key in choices.items():
                demand(key.startswith(name+'__') and Path(key).name==key,'different entry')
                if key not in cache:
                    folder = Path(tmp)/str(len(cache))
                    folder.mkdir()
                    raw = (directory/(key+'.o')).read_bytes()
                    demand(receipt.sha(raw)==manifest['images'][key]['sha256'],'changed object')
                    cache[key] = load(folder,tasks[name],target,raw),raw
                entries[name] = cache[key][0]
            reader = Reader(entries)
            reader.pins(registration,sources)
            for name,key in choices.items():
                reader.inspect(cache[key][1],suite.expected_contract_id_for(tasks[name],target))
            if group==('start',):
                bad = Path(tmp)/'bad'
                bad.mkdir()
                raw = cache[choices['cancel_pair']][1]
                controls(entries,bad,tasks['cancel_pair'],target,raw,registration,sources)
            print(target,group,dict(sorted(reader.calls.items())),flush=True)
            totals.update(reader.calls)
        expected = {k for k,v in manifest['images'].items() if v['target']==target}
        demand(set(cache)==expected,'not all received objects were called')
        print('READ_BACK',target,len(cache),dict(sorted(totals.items())))


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('kit',type=Path)
    args = p.parse_args()
    _,tasks,_ = receipt.matrix()
    run(args.kit,*study_inputs(tasks))
