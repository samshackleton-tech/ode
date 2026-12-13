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
                               ode_canon, pinned_parts, read, require_assertions, save, statement)
import contract_first as first
from contract_first import DEMAND, DEP, OFFER, NAME
from elf_fixture import changed as vary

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


def pin_libraries(root, paths, expected):
    """Check each registered input and certificate; return whole-library digests."""
    require_assertions()
    parts, libraries = {}, {}
    for rel in paths:
        data = read(root/rel)
        original, proof = pinned_parts(data)
        libraries[rel] = sha256(data).hexdigest()
        parts[rel.as_posix()] = sha256(original).hexdigest()
        parts[rel.with_suffix('.proof').as_posix()] = sha256(proof).hexdigest()
    digest = sha256(json.dumps(parts, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    assert digest == expected, digest
    return libraries


def pin(out):
    paths = [Path(m)/t/name for m in METHOD for t in TARGET for name in ('x.o', 'quad.o')]
    return pin_libraries(out, paths, PIN)


def audited(obj, arch, cid, count):
    r = check(obj, cid=cid)
    assert r['proof_bytes'] == len(audit.read_proof(obj))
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
        obj, r = pack(tools, src, entry, arch, tools/'release')
        assert r['verdict'] == 'shown' and r['contract_b32'] == cid, r.get('selected') or r.get('errors')
        return read(obj)


def supply(d, arch, need, method):
    obj = produce(arch, DEMAND, need, 'double', SERVICE.format(body=METHOD[method]))
    put(d/'x.o', obj)
    audited(d/'x.o', arch, DEMAND, 1)


def install(folder):
    for rel in AUDIT_FILES:
        dest = folder/rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT/rel, dest)
    assert {str(p.relative_to(folder)) for p in folder.rglob('*') if p.is_file()} == set(AUDIT_FILES)


def combine(arch, inputs, expect=None):
    """Stage the numbered libraries. The last is the caller."""
    require_assertions()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        ids = []
        for i, (cid, obj) in enumerate(inputs):
            ids.append(cid)
            put(work/f'{i}.o', obj)
        name = 'compose_pair.py'
        shutil.copy2(HERE/name, work/name)
        p = subprocess.run([sys.executable, '-I', '-B', name, TARGET[arch][0], *ids],
                           cwd=work, capture_output=True, text=True)
        assert not p.stderr, p.stderr
        obj = read(work/'joined.o')
        result(p, arch, obj, ids[-1], expect)
        return obj


def assemble(d, obj, arch):
    binary = combine(arch, [(DEMAND, read(d/'x.o')), (OFFER, obj)])
    put(d/'quad.o', binary)


def ledger(d, original, arch, job):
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
    evidence = audit.embedded_proof(after)
    left = audit.embedded_proof(leaf)
    order, helper, raw = audit.split_proof_bundle(evidence)
    need, offer = first.contracts()
    assert order == [DEP, NAME] and helper == ode_canon.bind_symbol(need, DEP)
    assert raw == left + proof
    job.mkdir(parents=True)
    put(job/'x.proof', left)
    put(job/'raw.proof', raw)
    spec = ode_canon.bind_symbol(offer, NAME) + '\n' + helper
    supplier = statement.statement(helper, [(str(d/'x.o'), DEP)])
    whole = statement.statement(spec, [(str(d/'quad.o'), n) for n in order])
    old = st.decode().splitlines()
    start = old.index('fn '+NAME)
    assert [l for l in supplier if not l.startswith('i ')] == old[:start]
    assert whole == supplier + old[start:]
    for name, records in [('x.statement', supplier), ('quad.statement', whole)]:
        statement.write_records(d/name, records)
        put(job/name, read(d/name))
    print(d.parent.name, arch, 'supplier at', offset, 'text', len(code), 'proof', len(evidence))


def recipient(work, arch, obj, cid, expect=None):
    # A fresh process receives just the object, including in the omission case.
    argv = [sys.executable, '-I', '-B', 'lang/ode_tool.py', 'audit', 'in.o',
            '--expect-contract', cid, '--verifier', 'both', '--json']
    put(work/'in.o', obj)
    p = subprocess.run(argv, cwd=work, capture_output=True, text=True)
    (work/'in.o').unlink()
    if expect == 'omission':
        assert p.returncode == 1 and '.ode.proof' in p.stdout, (p.stdout, p.stderr)
        assert not json.loads(p.stdout).get('verifiers')
        return 'omission'
    return result(p, arch, obj, cid, expect)


def result(p, arch, obj, cid, expect):
    assert p.returncode == (0 if expect is None else 1), (p.stdout[:300], p.stderr)
    r = json.loads(p.stdout)
    assert r['binary_b32'] == ode_canon.blake3_b32(obj)
    assert r['target'] == TARGET[arch][0] and r['abi'].startswith(TARGET[arch][1])
    assert (r['verdict'] == 'shown') == (expect is None)
    if isinstance(expect, str):
        assert not r.get('verifiers') and expect in r['errors'][0], r['errors']
        return 'binding'
    proof = audit.embedded_proof(audit.parse_elf64(obj))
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
    leaf, obj = read(d/'x.o'), read(d/'quad.o')
    lp, pf = [audit.embedded_proof(audit.parse_elf64(x)) for x in (leaf, obj)]
    assert pf.count(lp) == 1 and other != lp
    arith = ('proof of arithmetic does not show', 'arithmetic proof does not refute')
    short = ('need entail', 'proof ended early')
    extra = ('proof says more',)*2
    missing = ('no proof section',)*2
    bad = (b'for '+NAME.encode()+b'\nr 0 ')
    assert pf.count(bad) == 1
    yield recipient(work, arch, leaf, DEMAND)
    yield recipient(work, arch, obj, OFFER)
    for data, cid in ((leaf, DEMAND), (obj, OFFER)):
        yield recipient(work, arch, vary(data, sh_name=0), cid, 'omission')
    yield recipient(work, arch, vary(leaf, body=b''), DEMAND, (DEP, *missing))
    yield recipient(work, arch, obj, DEMAND, 'contract hash mismatch')
    for evidence, why in (
        (pf.replace(b'order: '+DEP.encode(), b'order: other'), 'local function set mismatch'),
        (pf.replace(lp, b''), (DEP, *missing)),
        (pf[:pf.index(b'for '+NAME.encode())], (NAME, *missing)),
        (pf.replace(bad, bad[:-2]+b'1 '), (NAME, *arith)),
        (pf.replace(lp, other), (DEP, *(short if how == 'sum' else extra))),
        (pf.replace(b'a0 + a0', b'a0 + 1'), (DEP, *short)),
    ):
        yield recipient(work, arch, vary(obj, body=evidence), OFFER, why)
    trial = audit.append_elf_section(wrong, audit.PROOF_SECTION, pf)
    yield recipient(work, arch, trial, OFFER, (DEP, *(arith if how == 'sum' else short)))
    # Redirect just one call back to the caller. Leave every instruction
    # byte and every proof record alone. The symbol index is in r_info.
    section, = audit.parse_elf64(obj)['by_name']['.rela.text']
    for slot in range(2):
        changed = bytearray(obj)
        pos = section['offset'] + 24*slot + 12
        assert struct.unpack_from('<I', obj, pos) == (1,)
        struct.pack_into('<I', changed, pos, 2)
        yield recipient(work, arch, bytes(changed), OFFER,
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
    with TemporaryDirectory() as td:
        client, jobs = Path(td)/'client', Path(td)/'jobs'
        for arch in TARGET:
            original = first.stage(root, arch, client)
            for method in METHOD:
                d = out/method/arch
                d.mkdir(parents=True)
                supply(d, arch, need, method)
                assemble(d, original[0], arch)
                ledger(d, original, arch, jobs/method/arch)
        pin(out)
        p = lean_replay('Substitution', DEP, NAME, client, jobs)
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
                counts = Counter(exercise(work, case, arch, how, audit.read_proof(other/'x.o'), wrong))
                assert counts == dict(shown=2, omission=2, binding=2, proof=9), counts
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
            obj = root/'quad.o'
            rel = Path(how)/arch/obj.name
            shutil.copyfile(out/rel, obj)
            assert sha256(read(obj)).hexdigest() == digests[rel]
            audited(obj, arch, OFFER, 2)
            print(how, arch, digests[rel], run_scalar(arch, obj, OFFER, 4, 2**62))


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) == 4 and sys.argv[1] == 'build':
        build(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
    elif len(sys.argv) == 4 and sys.argv[1] == 'native' and sys.argv[3] in TARGET:
        native(Path(sys.argv[2]).resolve(), sys.argv[3])
    else:
        raise SystemExit('use: delivery.py build CALLERS OUT | native OUT {x86_64,arm64}')
