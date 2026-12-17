"""Build and test four interchangeable tar readers. Give a NEW directory.

    python3 -B paper/EXPERIMENTS/tar_delivery.py DIRECTORY

The caller is compiled and proved on both targets before either supplier is
built. Every handoff uses the evidence in the object. The final products
are four ordinary libraries and the buyer's independently chosen contract.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORE = ROOT/'proof-core'
TASKS = HERE/'tasks'
sys.path.insert(0, str(HERE))
import draft
import tar_join
from tar_join import WANT, NEED, ENTRY, CLIENT, part
import ode_audit as audit
import ode_canon as canon
import ode_unified as source
import odec
import ode_lib
import prove
import statement
from elf_fixture import changed

ARCHS = ('x86_64', 'arm64')
TASK = json.loads((TASKS/'ustar_file.json').read_text())
MATH = 'use spec = "oorych23c3vr3xip3olrz2rrdwdolqxkzcgsk4cj2qwvpz7rdimq"\n'
REQUIRE = '''extern "C" fn end_of_prefix(s: &[trace u8]) -> trace u64<345..501>
    requires s.len == 512
    ensures result == spec.terminator(s,345,500)
    stack(0)'''


def order(text, arch):
    """Translate a declaration alone. No default body or inferred stack."""
    shared, header = text.rsplit('\n\n', 1)
    fn = draft.header(header)
    view = source.parse_unified(shared+'\n', str(TASKS/'order.ode'), target=arch,
                                c_abi_fn=fn.name, declarations=[fn], stores=[str(TASKS)])
    assert not view['fns_by_name'][fn.name]['impls']
    spec, name = source.extract_spec(view, target_key=arch, fn_name=fn.name)
    return canon.canonicalize(spec, name)


def client():
    """Keep the reference's customer equation, code and invariants except for one scan."""
    original = (ROOT/TASK['reference_solution']).read_text()
    before, scan = original.split('    var last: u64 := 345\n')
    _, after = scan.split('    let n = size(src)\n')
    return before+'    let last = end_of_prefix(src)\n    let n = size(src)\n'+after


def require_both(checks, expected):
    assert {k:v['ok'] for k,v in checks.items()} == {'odeverify':expected, 'verify2':expected}, checks


class Caller(NamedTuple):
    rows: list[str]
    records: bytes
    code: list[bytes]


def prepare(folder, arch, buyer, supplier):
    """Use final local symbols before discovery. No symbol is defined for h0 yet."""
    folder.mkdir()
    name = TASK['entry_fn']
    need = draft.header(REQUIRE)
    path = str(folder/'client.ode')
    view = source.parse_unified(client(), path, stores=[str(TASKS)], target=arch,
                                 c_abi_fn=name, verifier='both', declarations=[need])
    bodies = [f['name'] for f in view['fns'] if f['impls']]
    assert bodies[-1] == name and need.name not in bodies and len(bodies) == len(CLIENT)
    spec, _ = source.extract_spec(view, target_key=arch, include_calling=True, fn_names=[need.name, *bodies])
    entry = canon.canonicalize(spec, name)
    assert entry['canonical'] == buyer['canonical']
    mapping = {need.name:'h0', **dict(zip(bodies, CLIENT, strict=True))}
    assert not set(mapping).intersection(mapping.values())
    compiled = {k:odec.compile_info(path, k, target=arch, parsed=view) for k in bodies}
    places = {k:v['places'].get(k, '') for k,v in compiled.items()}
    helpers, defs = canon.build_helper_spec(spec, name, {k:mapping[k] for k in mapping if k != name},
                                            entry, extra_place_texts=places.values())
    full = canon.bind_symbol(entry['canonical'], ENTRY)+'\n'+helpers
    assert canon.canonicalize(full, 'h0')['canonical'] == supplier['canonical']
    with TemporaryDirectory(dir=folder) as tmp:
        d = Path(tmp)
        jobs = []
        for k, info in compiled.items():
            unit = info['elf']
            present = {s['name'] for s in audit.parse_elf64(unit)['symbols']}
            for old in sorted(present.intersection(mapping)):
                unit = audit.rename_elf_symbol(unit, old, mapping[old])
            obj = d/(mapping[k]+'.o')
            obj.write_bytes(unit)
            pl = audit._map_places_text(places[k], entry['glossary'], k, mapping[k], k == name, defs)
            jobs.append((str(obj), mapping[k], pl))
        st, pf = d/'job', d/'records'
        prove.discover(full, jobs, str(st), str(pf), headers=['h0'])
        require_both(draft.replay(st, pf, ['h0']), True)
        require_both(draft.replay(st, pf, []), False)
        original = st.read_bytes()
        assert original.count(b'retfrom 345\n') == 1
        st.write_bytes(original.replace(b'retfrom 345\n', b''))
        require_both(draft.replay(st, pf, ['h0']), False)
        blocks = ode_lib.proof_blocks(pf.read_bytes())
        for obj, label, _ in jobs:
            blob = Path(obj).read_bytes()
            text = statement.record_text(['for '+label, *blocks[label]])
            if label == ENTRY:
                blob = audit.append_elf_section(blob, '.ode.ocl', entry['canonical'].encode())
                text = audit.format_proof_bundle([label], helpers, text)
            (folder/(label+'.o')).write_bytes(audit.append_elf_section(blob, audit.PROOF_SECTION, text.encode()))
        pairs = [(str(folder/(label+'.o')), label) for label in CLIENT]
        units = [Path(p).read_bytes() for p, _ in pairs]
        early, records = tar_join.snapshot(units)
        lines = statement.statement(early, pairs, headers=['h0'])
        assert statement.record_text(lines).encode() == original and records == pf.read_bytes()
    assert audit.audit_binary(pairs[-1][0], expect_contract=WANT, verifier='both')['verdict'] == 'refused'
    print(f'{arch}: pending {NEED}; {len(CLIENT)} functions, {len(records)} bytes of caller records, '
          f'SHA-256 {sha256(records).hexdigest()}', flush=True)
    return Caller(lines, records, [part(u, '.text') for u in units])


# A different namespace, argument names, and separate packs. Both suppliers
# get the same definitions by digest. Neither takes a caller file as input.
SIGNATURE = '''use t = "oorych23c3vr3xip3olrz2rrdwdolqxkzcgsk4cj2qwvpz7rdimq"

extern "C" fn locate(buf: &[trace u8]) -> trace u64<345..501>
    requires buf.len == 512
    ensures result == t.terminator(buf,345,500)
    stack(0)
'''
SCAN = '''{
    for i in 345..500
        invariant t.terminator(buf,345,500) == t.terminator(buf,i,500)
    {
        if buf[i] == 0 { return i }
    }
    return 500
}
'''
EMPTY_FIRST = '''{
    if buf[345] == 0 { return 345 }
    var p: u64 := 346
    while p < 500
        invariant 346 <= p, p <= 500
        invariant t.terminator(buf,345,500) == t.terminator(buf,p,500)
        decreases 500 - p
    {
        if buf[p] == 0 { return p }
        p := p + 1
    }
    return 500
}
'''


def suppliers(folder, arch, expected):
    folder.mkdir()
    with TemporaryDirectory(dir=folder) as tmp:
        shutil.copyfile(ROOT/TASK['spec_file'], Path(tmp)/'math.ode')
        for tag, text in [('scan', SIGNATURE+SCAN), ('empty', SIGNATURE+EMPTY_FIRST),
                          ('room', SIGNATURE.replace('stack(0)', 'stack(16)')+SCAN)]:
            src, obj = Path(tmp)/(tag+'.ode'), folder/(tag+'.o')
            src.write_text(text)
            cmd = [sys.executable, '-B', ROOT/'lang/ode_tool.py', 'pack', src, '--c-abi', '--fn', 'locate',
                   '--target', arch, '--verifier', 'both', '--json', '--out', obj]
            result = subprocess.run(cmd, cwd=tmp, text=True, capture_output=True)
            assert result.returncode == 0, result.stdout + result.stderr
            require_both(json.loads(result.stdout)['verifiers'], True)
            assert (part(obj.read_bytes(), '.ode.ocl') == expected) == (tag != 'room')
    scan = (folder/'scan.o').read_bytes()
    assert part(scan, '.text') != part((folder/'empty.o').read_bytes(), '.text')
    assert part(scan, '.text') == part((folder/'room.o').read_bytes(), '.text')
    (folder/'absent.o').write_bytes(changed(scan, body=b''))


def install(dest, extra=()):
    """Use the report's actual list, plus only what assembly needs, if requested."""
    sys.path.insert(0, str(ROOT/'paper'))
    import make_facts
    for rel in [*make_facts.AUDIT_FILES, *extra]:
        file = dest/rel
        file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT/rel, file)
        shutil.copymode(ROOT/rel, file)
    for rel in ('lang/odec.py', 'proof-core/prove.py', 'lang/ode_unified.py', 'proof-core/proof_cache.py',
                'proof-core/.lake/build/bin/odeprove', 'proof-core/.lake/build/bin/ode-draft'):
        assert not (dest/rel).exists()


def assemble(root, client_dir, supplier, output, failure=None):
    cmd = [sys.executable, '-B', '-I', 'paper/EXPERIMENTS/tar_join.py', client_dir, supplier, output]
    result = subprocess.run(cmd, cwd=root, text=True, capture_output=True)
    if failure:
        assert result.returncode and failure in result.stderr and not output.exists(), result.stderr
    else:
        assert result.returncode == 0 and output.exists(), result.stderr


def receive(where, obj, order, arch, supplier, saved, bad):
    """Receive an ordinary library against a separate expectation, never a draft."""
    def check(path, expected=WANT):
        cmd = [sys.executable, '-B', '-I', 'lang/ode_tool.py', 'audit', path, '--expect-contract', expected,
               '--verifier', 'both', '--json']
        r = subprocess.run(cmd, cwd=where, text=True, capture_output=True)
        assert r.returncode in (0,1), r.stderr
        report = json.loads(r.stdout)
        assert (r.returncode == 0) == (report['verdict'] == 'shown')
        return report
    data = obj.read_bytes()
    assert part(data, '.ode.ocl') == order.read_bytes()
    result = check(obj)
    assert result['verdict'] == 'shown', result['errors']
    require_both(result['verifiers'], True)
    assert result['contract_b32'] == WANT and result['binary_b32'] == canon.blake3_b32(data)
    assert result['target'] == arch.replace('_','-')
    assert result['abi'] == ('SysV AMD64 (x86-64 C ABI)' if arch == 'x86_64' else 'AAPCS64 (arm64 C ABI)')
    cov = result['coverage']
    text = part(data, '.text')
    assert cov['functions'] == 9 and cov['exported_symbols'] == 1
    assert cov['code_bytes'] == cov['text_bytes'] == len(text)
    assert cov['hooks'] == cov['undef_symbols'] == cov['extra_exec_sections'] == 0
    names, _, raw = audit.split_proof_bundle(audit.read_proof(obj))
    offsets = {s['name']:s['value'] for s in audit.parse_elf64(data)['symbols'] if s['shndx']}
    positions = [offsets[n] for n in names]
    assert names == ['h0', *CLIENT] and raw.endswith(saved.records)
    for pos, body in zip(positions, [part(supplier.read_bytes(), '.text'), *saved.code], strict=True):
        assert text.startswith(body, pos)
    assert check(obj, NEED)['verdict'] == 'refused'
    proof = part(data, '.ode.proof')
    for corrupt in (b'', proof[:proof.index(b'for h0\n')]+proof[proof.index(b'for h1\n'):],
                    proof.replace(b'345..501', b'0..501'), proof.replace(b'345..501', b'346..501'),
                    proof+b't live\n'):
        assert corrupt != proof
        bad.write_bytes(changed(data, body=corrupt))
        stop = check(bad)
        assert stop['verdict'] == 'refused'
        if corrupt:
            require_both(stop['verifiers'], False)
    print(f"{obj.name}: {cov['instructions']} instructions, {len(text)} code bytes, {len(proof)} proof bytes; "
          f"{result['binary_b32']}", flush=True)
    return positions


def engine_inputs(path, cid):
    """Observe the normal audit's temporary streams, without changing the commands or files."""
    run = subprocess.run
    inputs = []

    def take(cmd, *args, **kwargs):
        table, job, steps = map(Path, cmd[-3:])
        inputs.append((table.resolve(), job.read_bytes(), steps.read_bytes()))
        return run(cmd, *args, **kwargs)

    with patch.object(subprocess, 'run', take):
        r = audit.audit_binary(path, expect_contract=cid, verifier='both')
    assert r['verdict'] == 'shown' and len(inputs) == 2 and inputs[0] == inputs[1]
    table, job, steps = inputs[0]
    assert table == Path(statement.TABLES[r['target']]).resolve()
    assert steps == audit.split_proof_bundle(audit.read_proof(path))[2]
    return statement.records(job), steps


def different_order(folder, arch):
    """Both code and contract now say '.' instead of '/'. This library
    really does meet that *other* order. It must not answer the original.
    """
    folder.mkdir()
    old = (ROOT/TASK['spec_file']).read_text()
    new = old.replace('i == pre { 47 }', 'i == pre { 46 }')
    assert old != new
    (folder/'math.ode').write_text(new)
    body = client().replace(MATH.split('"')[1], canon.blake3_b32(new.encode()))
    entry = body.replace('return 47', 'return 46').replace('end_of_prefix(src)', 'locate(src)')
    program = entry.replace('extern "C" fn ustar_file',
                            SIGNATURE.split('\n\n')[1].replace('t.terminator', 'spec.terminator') +
                            SCAN.replace('t.terminator', 'spec.terminator') + '\nextern "C" fn ustar_file')
    src, obj = folder/'other.ode', folder/'other.o'
    src.write_text(program)
    other = audit.pack_verified(str(src), str(obj), fn_name=TASK['entry_fn'], target=arch, c_abi=True, verifier='both')
    assert other['verdict'] == 'shown' and other['contract_b32'] != WANT
    mismatch = audit.audit_binary(obj, expect_contract=WANT, verifier='both')
    assert mismatch['verdict'] == 'refused' and 'contract hash mismatch' in str(mismatch['errors'])
    # Project this already complete negative control back to a conditional
    # job. Both jobs agree on the wrong definitions, unlike the positive pair
    # where we really prepared the caller before building a supplier.
    after, proof = engine_inputs(obj, other['contract_b32'])
    native(arch, obj, other['contract_b32'])
    start = after.index('fn h1')
    before = [s for s in after[:start] if not s.startswith('i ')]+after[start:]
    assert 'retfrom 345' in before[:before.index('fn h1')]
    rest = proof[proof.index(b'for h1\n'):]
    st, pf = folder/'job', folder/'steps'
    statement.write_records(st, before)
    pf.write_bytes(rest)
    require_both(draft.replay(st, pf, ['h0']), True)
    symbols, _, _ = audit.split_proof_bundle(audit.read_proof(obj))
    where = {s['name']:s['value'] for s in audit.parse_elf64(obj.read_bytes())['symbols'] if s['shndx']}
    return before, rest, after, proof, [where[n] for n in symbols]


def apply_theorem(folder, deliveries):
    # The only files presented to the Lean test are transient reader
    # inputs. They are never published, or accepted by the object audit.
    args, expected = [], []

    def trial(arch, tag, before, saved, after, final, offsets, stop=None):
        key = arch+'-'+tag
        for phase, rows, records in [('before', before, saved), ('after', after, final)]:
            base = key+'-'+phase
            statement.write_records(folder/(base+'.st'), rows)
            (folder/(base+'.items')).write_bytes(records)
        args.append(arch+':'+key+':'+','.join(map(str,offsets)))
        expected.append('STOP '+key+' '+stop if stop else 'CLOSED '+key)

    def change(lines, old, new):
        assert lines.count(old) == 1
        return [new if row == old else row for row in lines]

    for arch, tag, saved, path, offsets in deliveries:
        original, caller = saved.rows, saved.records
        whole, final = engine_inputs(path, WANT)
        trial(arch, tag, original, caller, whole, final, offsets)
        if tag != 'scan':
            continue
        trial(arch, 'other', *different_order(folder/('different-'+arch), arch), 'meaning')
        trial(arch, 'changed', original, caller, whole, final+b't live\n', offsets, 'client')
        trial(arch, 'missing', [s for s in original if s != 'retfrom 345'], caller, whole, final, offsets, 'premise')
        trial(arch, 'lower', original, caller, change(whole, 'retfrom 345', 'retfrom 344'), final, offsets, 'promise')
        trial(arch, 'empty-proof', original, caller, whole, b'for h0\n'+caller, offsets, 'supplier')
        trial(arch, 'extra', original, caller, whole+['def extra = (num 3)'], final, offsets, 'definitions')
        trial(arch, 'address', original, caller, whole, final, [8192, *offsets[1:]], 'placement')
        trial(arch, 'room', change(original, 'stack 768', 'stack 784'), caller,
              change(whole, 'stack 768', 'stack 784'), final, offsets, 'order')

    for name in ('ReductionMeaning', 'Substitution', 'TarMeaning'):
        build = subprocess.run(['lake', 'env', 'lean', '-R', HERE, '-o', CORE/'.lake/build/lib/lean'/(name+'.olean'),
                                HERE/(name+'.lean')], cwd=CORE, capture_output=True, text=True)
        assert build.returncode == 0, build.stdout + build.stderr
    tables = [Path(statement.TABLES[arch.replace('_','-')]).resolve() for arch in ARCHS]
    cmd = ['lake', 'env', 'lean', '--run', HERE/'TarDelivery.lean', folder, *tables, *args]
    replay = subprocess.run(cmd, cwd=CORE, text=True, capture_output=True)
    assert replay.returncode == 0, replay.stdout + replay.stderr
    for theorem in ('Tar.meaning', 'Tar.certify'):
        assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in replay.stdout
    assert [s for s in replay.stdout.splitlines() if s.startswith(('STOP ', 'CLOSED '))] == expected, replay.stdout
    print(replay.stdout.strip())


def native(arch, obj, contract):
    """Run the very same header through both orders on the matching processor."""
    host = (platform.system(), platform.machine())
    if host not in (('Linux', 'x86_64'), ('Darwin', 'arm64')) or arch != host[1]:
        print(obj.name, 'no local native run for', arch)
        return
    import run_suite
    task = dict(TASK, expected_contract_id=contract)
    source = (ROOT/task['native_harness']).read_text()
    head, _ = source.split('static void examples(void) {')
    head = head.replace(WANT, contract).replace('#include "codec_test.h"', (ROOT/task['native_header']).read_text())

    def examples(label, body, count):
        with TemporaryDirectory() as tmp:
            harness = Path(tmp)/'examples.c'
            harness.write_text(head+'static void examples(void) {\n    uint8_t s[512] = {0};\n'+body+'}\n')
            status, detail = run_suite._native(obj, task, arch, harness, None, None)
            assert status == 'pass' and detail == f'NATIVE_PASS {count}/{count}', detail
            print(obj.name, label, detail)

    path = 'docs/report' if contract == WANT else 'docs.report'
    examples(path, f'''
    memcpy(s, "report", 6);
    memcpy(s+124, "00000000052", 11);
    memcpy(s+257, "ustar\\00000", 8);
    memcpy(s+345, "docs", 4);
    seal(s);
    check(s, 512, 42, (const uint8_t *)"{path}", 11);
''', 1)
    if contract == WANT:
        status, detail = run_suite.run_native_test(obj, task, arch, None)
        assert status == 'pass' and detail == 'NATIVE_PASS 2050/2050', detail
        print(obj.name, detail)
        examples('all field widths', '''
    for (size_t p = 0; p <= 155; p++) {
        for (size_t n = 1; n <= 100; n++) make(s, p, n, (p << 15) + n, p % 2 ? 0 : '0');
    }
''', 31200)


def demonstrate(work, output):
    output.mkdir()
    assert WANT == TASK['expected_contract_id']
    chosen = output/(WANT+'.ocl')
    callers = {}
    interfaces = {}
    for arch in ARCHS:
        buyer = order(TASK['contract_header'], arch)
        supplier = order(MATH+'\n'+REQUIRE, arch)
        assert buyer['contract_id'] == WANT and supplier['contract_id'] == NEED
        if not chosen.exists():
            chosen.write_bytes(buyer['canonical'].encode())
        assert chosen.read_bytes() == buyer['canonical'].encode()
        interfaces[arch] = supplier['canonical'].encode()
        callers[arch] = prepare(work/arch, arch, buyer, supplier)
    # Neither supplier is built until both conditional replays have succeeded.
    assert len(set(interfaces.values())) == 1
    for arch in ARCHS:
        suppliers(work/('supplier-'+arch), arch, interfaces[arch])
    assert not list(work.rglob('*.ode'))
    assembler, receiver = work/'join', work/'receive'
    install(assembler, ['lang/ode_lib.py', 'paper/EXPERIMENTS/tar_join.py'])
    install(receiver)
    deliveries = []
    for arch, other in (ARCHS, ARCHS[::-1]):
        folder = work/('supplier-'+arch)
        for src, stop in [(folder/'room.o', 'different supplier contract'), (folder/'absent.o', 'supplier audit failed'),
                          (work/('supplier-'+other)/'scan.o', 'different machine')]:
            assemble(assembler, work/arch, src, work/'bad.o', stop)
        for tag in ('scan', 'empty'):
            obj = output/(tag+'-'+arch+'.o')
            origin = folder/(tag+'.o')
            assemble(assembler, work/arch, origin, obj)
            offsets = receive(receiver, obj, chosen, arch, origin, callers[arch], work/'altered.o')
            deliveries.append((arch, tag, callers[arch], obj, offsets))
    apply_theorem(work, deliveries)
    for arch, _, _, obj, _ in deliveries:
        native(arch, obj, WANT)


def run(destination):
    if sys.flags.optimize:
        raise RuntimeError('This test needs Python assertions.')
    if destination.exists():
        raise FileExistsError(destination)
    with TemporaryDirectory(dir=destination.parent) as tmp, patch.dict(os.environ, ODE_PROOF_CACHE='0'):
        work = Path(tmp)
        demonstrate(work, work/'deliveries')
        (work/'deliveries').rename(destination)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    run(Path(sys.argv[1]).resolve())
