"""Replay two substitutions, then test the audited pairs on matching hardware.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/delivery.py build CALLERS NEW_DIRECTORY
    python3 paper/EXPERIMENTS/delivery.py native DIRECTORY x86_64
    python3 paper/EXPERIMENTS/delivery.py native DIRECTORY arm64

CALLERS is the frozen output of contract_first.py. The lab driver needs
the repository. It stages the parties in separate processes; neither a
supplier nor the recipient runs this driver.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from contract_evidence import (HERE, ROOT, audit, check, compile_object, lean_replay,
                               ode_canon, read, require_assertions, save, statement)
import contract_first as first
from contract_first import DEMAND, DEP, OFFER, NAME

sys.path.insert(0, str(ROOT/'paper'))
from make_facts import AUDIT_FILES

TARGET = {'arm64': ('arm64', 'AAPCS64'), 'x86_64': ('x86-64', 'SysV AMD64')}
METHOD = {'sum': 'x + x', 'shift': 'x << 1'}
SERVICE = '''extern "C" fn double(x: u64<0..9223372036854775808>) -> u64
    ensures result == x + x
    stack(0)
{{
    return {body}
}}
'''
PIN = 'eef8ef5854eec4538190f11c83a473fd91e9b95f3118209c96eab8f9a72d2cae'


def put(path, data):
    with path.open('xb') as f:
        f.write(data)


def pin(out):
    require_assertions()
    paths = [f'{m}/{t}/{name}.{ext}' for m in METHOD for t in TARGET
             for name in ('x', 'quad') for ext in ('o', 'proof')]
    digests = {p: sha256(read(out/p)).hexdigest() for p in paths}
    digest = sha256(json.dumps(digests, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    assert digest == PIN, digest
    return digests


def audited(obj, proof, arch, cid, count):
    r = check(obj, proof, cid)
    assert r['target'] == TARGET[arch][0] and r['abi'].startswith(TARGET[arch][1])
    assert r['symbol'] == 'ode_'+cid and r['contract_b32'] == cid
    assert r['coverage']['functions'] == count and r['coverage']['local_helpers'] == count-1
    return r


def produce(arch, cid, contract, entry, source):
    """Stage just one commission and its implementation with the ordinary tools."""
    from comparison_placement import copy_tools, pack
    require_assertions()
    assert ode_canon.blake3_b32(contract.encode()) == cid
    with TemporaryDirectory() as tmp:
        tools = Path(tmp)/'tools'
        copy_tools(tools)
        save(tools/(cid+'.ocl'), contract)
        src = tools/(entry+'.ode')
        save(src, source)
        obj, pf, r = pack(tools, src, entry, arch, tools/'release')
        assert r['verdict'] == 'shown' and r['contract_b32'] == cid, r.get('selected') or r.get('errors')
        return read(obj), read(pf)


def supply(d, arch, need, method):
    obj, pf = produce(arch, DEMAND, need, 'double', SERVICE.format(body=METHOD[method]))
    put(d/'x.o', obj)
    put(d/'x.proof', pf)
    audited(d/'x.o', d/'x.proof', arch, DEMAND, 1)


def install(folder):
    for rel in AUDIT_FILES:
        dest = folder/rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT/rel, dest)
    assert {str(p.relative_to(folder)) for p in folder.rglob('*') if p.is_file()} == set(AUDIT_FILES)


def combine(arch, inputs, expect=None):
    """Take (expected ID, object, proof) triples. The last is the caller."""
    require_assertions()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        ids = []
        for i, (cid, obj, proof) in enumerate(inputs):
            ids.append(cid)
            put(work/f'{i}.o', obj)
            put(work/f'{i}.proof', proof)
        name = 'compose_pair.py'
        shutil.copy2(HERE/name, work/name)
        p = subprocess.run([sys.executable, '-I', '-B', name, TARGET[arch][0], *ids],
                           cwd=work, capture_output=True, text=True)
        assert not p.stderr, p.stderr
        obj, proof = read(work/'joined.o'), read(work/'joined.proof')
        result(p, arch, obj, proof, ids[-1], expect)
        return obj, proof


def assemble(d, obj, proof, arch):
    left = DEMAND, read(d/'x.o'), read(d/'x.proof')
    binary, certificate = combine(arch, [left, (OFFER, obj, proof)])
    put(d/'quad.o', binary)
    put(d/'quad.proof', certificate)


def ledger(d, original, arch):
    obj, st, proof = original
    before, leaf, after = [audit.parse_elf64(b) for b in (obj, read(d/'x.o'), read(d/'quad.o'))]
    c, a, code = [e['by_name']['.text'][0]['body'] for e in (before, leaf, after)]
    offset, pad = (48, bytes.fromhex('1f2003d5')) if arch == 'arm64' else (32, b'\x90')
    assert len(c)+len(pad) == offset and code == c+pad+a
    assert not leaf['by_name'].get('.rela.text')
    assert first.relocations(before) == first.relocations(after)
    symbols = after['symbols']
    assert [(s['name'], s['bind'], s['type'], s['shndx'], s['value'], s['size']) for s in symbols] == [
        ('', 0, 0, 0, 0, 0), (DEP, 0, 2, 1, offset, len(a)), (NAME, 1, 2, 1, 0, len(c))]
    assert after['by_name']['.symtab'][0]['info'] == 2
    assert after['by_name']['.text'][0]['idx'] == 1
    report = {tag: [[s['name'], s['offset'], s['size'], s['align'], s['link'], s['info']]
                    for s in e['sections']] for tag, e in [('caller', before), ('supplier', leaf), ('pair', after)]}
    save(d/'sections.json', json.dumps(report, sort_keys=True)+'\n')

    # Compare whole input records, then also compare their decoded Lean values.
    order, helper, raw = audit.split_proof_bundle(read(d/'quad.proof').decode())
    need, offer = first.contracts()
    assert order == [DEP, NAME] and helper == ode_canon.bind_symbol(need, DEP)
    assert raw.encode() == read(d/'x.proof') + proof
    save(d/'raw.proof', raw)
    spec = ode_canon.bind_symbol(offer, NAME) + '\n' + helper
    supplier = statement.statement(helper, [(str(d/'x.o'), DEP)])
    whole = statement.statement(spec, [(str(d/'quad.o'), n) for n in order])
    old = st.decode().splitlines()
    start = old.index('fn '+NAME)
    assert [l for l in supplier if not l.startswith('i ')] == old[:start]
    assert whole == supplier + old[start:]
    save(d/'x.statement', '\n'.join(supplier)+'\n')
    save(d/'quad.statement', '\n'.join(whole)+'\n')
    print(d.parent.name, arch, 'supplier at', offset, 'text', len(code), 'proof', (d/'quad.proof').stat().st_size)


def recipient(work, arch, obj, proof, cid, expect=None):
    # New isolated interpreter for every case. No working files survive
    # from one delivery to the next, including the absent-file controls.
    argv = [sys.executable, '-I', '-B', 'lang/ode_tool.py', 'audit', 'in.o',
            '--expect-contract', cid, '--verifier', 'both', '--json']
    put(work/'in.o', obj)
    if proof is not None:
        put(work/'in.proof', proof)
        argv += ['--proof', 'in.proof']
    p = subprocess.run(argv, cwd=work, capture_output=True, text=True)
    (work/'in.o').unlink()
    if proof is not None:
        (work/'in.proof').unlink()
    if proof is None:
        assert p.returncode == 2 and '--proof' in p.stderr and 'required' in p.stderr, p.stderr
        return 'usage'
    return result(p, arch, obj, proof, cid, expect)


def result(p, arch, obj, proof, cid, expect):
    assert p.returncode == (0 if expect is None else 1), (p.stdout[:300], p.stderr)
    r = json.loads(p.stdout)
    assert r['binary_b32'] == ode_canon.blake3_b32(obj)
    assert r['target'] == TARGET[arch][0] and r['abi'].startswith(TARGET[arch][1])
    assert (r['verdict'] == 'shown') == (expect is None)
    if isinstance(expect, str):
        assert not r.get('verifiers') and expect in r['errors'][0], r['errors']
        return 'binding'
    assert r['proof_bytes'] == len(proof) and r['contract_b32'] == cid
    assert set(r['verifiers']) == {'odeverify', 'verify2'}
    for engine, reply in r['verifiers'].items():
        if expect is None:
            assert reply['ok'] and reply['returncode'] == 0
        else:
            site, lean, rust = expect
            assert not reply['ok'] and reply['returncode'] == 1
            assert site in reply['output'] and (lean if engine == 'odeverify' else rust) in reply['output'], reply
    return 'shown' if expect is None else 'proof'


def exercise(work, d, arch, how, other, wrong):
    leaf, lp, obj, pf = [read(d/n) for n in ('x.o', 'x.proof', 'quad.o', 'quad.proof')]
    assert pf.count(lp) == 1 and other != lp
    arith = ('proof of arithmetic does not show', 'arithmetic proof does not refute')
    short = ('need entail', 'proof ended early')
    extra = ('proof says more',)*2
    missing = ('no proof section',)*2
    bad = (b'for '+NAME.encode()+b'\nr 0 ')
    assert pf.count(bad) == 1
    yield recipient(work, arch, leaf, lp, DEMAND)
    yield recipient(work, arch, obj, pf, OFFER)
    yield recipient(work, arch, leaf, None, DEMAND)
    yield recipient(work, arch, obj, None, OFFER)
    yield recipient(work, arch, leaf, b'', DEMAND, (DEP, *missing))
    yield recipient(work, arch, obj, pf, DEMAND, 'contract hash mismatch')
    yield recipient(work, arch, obj, pf.replace(b'order: '+DEP.encode(), b'order: other'), OFFER,
                    'local function set mismatch')
    yield recipient(work, arch, obj, pf.replace(lp, b''), OFFER, (DEP, *missing))
    yield recipient(work, arch, obj, pf[:pf.index(b'for '+NAME.encode())], OFFER, (NAME, *missing))
    yield recipient(work, arch, obj, pf.replace(bad, bad[:-2]+b'1 '), OFFER, (NAME, *arith))
    yield recipient(work, arch, obj, pf.replace(lp, other), OFFER, (DEP, *(short if how == 'sum' else extra)))
    yield recipient(work, arch, obj, pf.replace(b'a0 + a0', b'a0 + 1'), OFFER, (DEP, *short))
    yield recipient(work, arch, wrong, pf, OFFER, (DEP, *(arith if how == 'sum' else short)))
    # Redirect just one call back to the caller. Leave every instruction
    # byte and every proof record alone. The symbol index is in r_info.
    section, = audit.parse_elf64(obj)['by_name']['.rela.text']
    for slot in range(2):
        changed = bytearray(obj)
        pos = section['offset'] + 24*slot + 12
        assert struct.unpack_from('<I', obj, pos) == (1,)
        struct.pack_into('<I', changed, pos, 2)
        yield recipient(work, arch, bytes(changed), pf, OFFER,
                        (NAME, 'not a function shown before', 'has not been verified'))


def wrong_call(original, arch):
    # Bind the right promise to a source that returns its input, not twice
    # its input. Offer a real certificate from each correct supplier.
    with TemporaryDirectory() as tmp:
        src = Path(tmp)/'wrong.ode'
        save(src, SERVICE.format(body='x'))
        wrong = compile_object(src, arch, DEMAND, entry='double')
        names = {DEP: DEP, NAME: NAME}
        return audit.merge_elf_objects([original, read(wrong)], TARGET[arch][0], names, NAME,
                                       first.contracts()[1].encode())


def build(root, out):
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    out.mkdir(parents=True)
    need, _ = first.contracts()
    for arch in TARGET:
        original = first.frozen(root/arch, arch)
        for method in METHOD:
            d = out/method/arch
            d.mkdir(parents=True)
            supply(d, arch, need, method)
            assemble(d, original[0], original[2], arch)
            ledger(d, original, arch)
    pin(out)
    p = lean_replay('Substitution', DEP, NAME, root, out)
    save(out/'substitution.log', p.stdout)
    p.check_returncode()
    expected = [f"'Substitution.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in ('cut', 'substitute', 'deliver', 'placement')]
    for arch, offset in [('x86_64', 32), ('arm64', 48)]:
        expected.append('caller '+arch)
        expected.extend(f'closed {how}/{arch} {offset} 2' for how in METHOD)
    assert p.stdout.splitlines() == expected, p.stdout
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        for arch in TARGET:
            wrong = wrong_call(first.frozen(root/arch, arch)[0], arch)
            a, b = [out/label/arch for label in METHOD]
            assert read(a/'x.o') != read(b/'x.o')
            for how, case, other in [('sum', a, b), ('shift', b, a)]:
                counts = Counter(exercise(work, case, arch, how, read(other/'x.proof'), wrong))
                assert counts == dict(shown=2, usage=2, binding=2, proof=9), counts
                print('recipient', arch, how, dict(counts))
    pin(out)


def harness(cid, cases):
    from reduction_component import part
    src = read(HERE/'tasks/x25519_native.c').decode()
    loader = part(src, '#ifdef NATIVE_JIT_BIN\n#include <errno.h>', '\n#else\nextern void ode_')
    template = r'''#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t (*word_fn)(uint64_t);
LOADER
#else
extern uint64_t SYMBOL(uint64_t);
#endif
int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) return 2;
    word_fn f = load_jit(argv[1], argv[2]);
#else
    word_fn f = SYMBOL;
#endif
    const uint64_t cases[][2] = {CASES};
    size_t n = sizeof(cases) / sizeof(*cases);
    for (size_t i = 0; i < n; ++i) {
        if (f(cases[i][0]) != cases[i][1]) return 1;
    }
    printf("NATIVE_PASS %zu/%zu\n", n, n);
    return 0;
}
'''
    rows = []
    for x, y in cases:
        assert all(type(n) is int and 0 <= n < 2**64 for n in (x, y))
        rows.append(f'{{UINT64_C({x}), UINT64_C({y})}}')
    assert rows
    return (template.replace('SYMBOL', ode_canon.ode_symbol(cid))
            .replace('LOADER', loader.replace('x25519_fn', 'word_fn'))
            .replace('CASES', ',\n'.join(rows))), len(rows)


def run_words(arch, obj, cid, cases):
    """Run a pair already audited for this processor on input and expected output words."""
    from run_suite import run_native_test
    require_assertions()
    assert (platform.system(), platform.machine()) == {
        'x86_64': ('Linux', 'x86_64'), 'arm64': ('Darwin', 'arm64')}[arch]
    with TemporaryDirectory() as tmp:
        src = Path(tmp)/'scalar.c'
        code, n = harness(cid, cases)
        save(src, code)
        task = dict(native_harness=str(src), expected_contract_id=cid)
        status, note = run_native_test(obj, task, arch, None)
        assert status == 'pass' and note == f'NATIVE_PASS {n}/{n}', (status, note)
        return note


def run_scalar(arch, obj, cid, factor, limit):
    xs = sorted({x for i in range(limit.bit_length()) for x in (2**i-1, 2**i, 2**i+1) if x < limit})
    assert xs[0] == 0 and xs[-1] == limit-1
    return run_words(arch, obj, cid, ((x, factor*x) for x in xs))


def native(out, arch):
    digests = pin(out)
    for how in METHOD:
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            obj, proof = root/'quad.o', root/'quad.proof'
            for f in obj, proof:
                shutil.copyfile(out/how/arch/f.name, f)
            name = f'{how}/{arch}'
            sums = [sha256(read(f)).hexdigest() for f in (obj, proof)]
            assert sums == [digests[name+'/'+f.name] for f in (obj, proof)]
            audited(obj, proof, arch, OFFER, 2)
            print(name, *sums, run_scalar(arch, obj, OFFER, 4, 2**62))


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) == 4 and sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
    elif len(sys.argv) == 4 and sys.argv[1] == 'native' and sys.argv[3] in TARGET:
        native(Path(sys.argv[2]).resolve(), sys.argv[3])
    else:
        raise SystemExit('use: delivery.py build CALLERS OUT | native OUT {x86_64,arm64}')
