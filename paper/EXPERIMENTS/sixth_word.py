"""Vary the outer and inner domains without changing any proof item.

    python3 paper/EXPERIMENTS/sixth_word.py build COMPONENT_BUILD REUSE_DIRECTORY OUT
    python3 paper/EXPERIMENTS/sixth_word.py native OUT x86_64
    python3 paper/EXPERIMENTS/sixth_word.py native OUT arm64

The inputs are the builds of reduction_component.py and reuse_arithmetic.py.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import audit, check, ode_canon, read, require_assertions, save
from reduction_component import CID, MATH, OBJECTS, SOURCE, SYMBOL, native
from reduction_meaning import check_call, check_entry, decode, replay
from reuse_arithmetic import ORDER, SWAPPED, no_search
from swap_carrier import crossed
import prove

WIDE = 'rogqtvyq6l7gzx343hk7orhwixz2tg63dfbhchejwasn6anjnujq'
SIXTH = (0, 7, 8, 9, 255, 2**51-1, 2**63, 2**64-1)

# The two call orders differ in code but need the same proof on each target.
BOUNDED_SOURCES = {'original': SOURCE, 'swapped': 'jvr332cuxd372mswayfghz5gbzud6uhxym6w2yrxavlkbuo622oq'}
WIDE_OBJECTS = {
    'original': {'x86_64': 'ta7il2rxxzay4hntzenohvi4rl43r6qzzsjf5plqbx4i2ttaboiq',
                 'arm64': 'wg6pkl3cf3gwkvcocibhy7rp2d5ilmm2ivx245qnbf7abvlc4hwq'},
    'swapped': {'x86_64': 'd3qcuujtyz524uqiohprkju2fv7sd5lef6t4zry4k4nndhcfccaq',
                'arm64': 'wgfw6ckeoxqp2e4xwqivq4lkubiboaqvfzjbcqdrj3ndtngktfdq'},
}
WIDE_PROOFS = {'x86_64': '7366d37fbe018003fda9fcc627192324f209a298769269c2766a4b5facf36ec0',
               'arm64': 'c4173f821912e87da82d2cfbf8983c92964f6206316e73b78447eb371fdcdc6c'}


def prepare(component, trials, out):
    expected = {}
    for mode, folder in [('original', component), ('swapped', trials/'swapped')]:
        program, math = read(folder/'red.ode'), read(folder/'math.ode')
        assert ode_canon.blake3_b32(program) == BOUNDED_SOURCES[mode] and ode_canon.blake3_b32(math) == MATH
        field = 'c: u64<0..8>,'
        narrow = program.decode()
        assert narrow.count(field) == 1
        for domain, code, cid in [('old', narrow, CID), ('wide', narrow.replace(field, 'c: u64,'), WIDE)]:
            root = out/(mode + '-' + domain)
            root.mkdir()
            save(root/'math.ode', math.decode())
            src = root/'red.ode'
            save(src, code)
            for arch in OBJECTS:
                parsed = ode_canon.canonicalize_file(str(src), 'red', arch)
                assert parsed['contract_id'] == cid
                if cid in expected:
                    assert parsed['canonical'] == expected[cid]
                expected[cid] = parsed['canonical']
            print(mode, domain, cid)
    req = '    requires a1.u64(40) < 8\n'
    assert expected[CID].count(req) == 1 and expected[WIDE] == expected[CID].replace(req, '')
    return expected


def certificate(original, symbol, helper):
    order, inner, body = audit.split_proof_bundle(original)
    assert order == ORDER and original.count(SYMBOL) == 2 and body.count('for ' + SYMBOL + '\n') == 1
    assert inner.count('    ensures out.u64(40) < 8\n') == 1
    require = '    requires x.u64(40) < 8\n'
    fifth = '    requires x.u64(32) < 2251799813685248\n'
    assert inner.count(require) == inner.count(fifth) == 1
    assert inner.index('contract h1(') < inner.index(fifth) < inner.index(require)
    if helper != 'narrow':
        inner = inner.replace(require, '')
    if helper == 'fifth':
        inner = inner.replace(fifth, '')
    raw = body.replace('for ' + SYMBOL + '\n', 'for ' + symbol + '\n')
    return audit.format_proof_bundle(order[:-1] + [symbol], inner, raw)


def instructions(data, symbol):
    elf = audit.parse_elf64(data)
    sections = elf['by_name']
    symbols = [dict(s, name=SYMBOL) if s['name'] == symbol else s for s in elf['symbols']]
    return (elf['target'], sections['.text'][0]['body'], sections['.rela.text'][0]['body'], symbols)


def fifth_shift(st, pf, records, symbol):
    pc, fn, msg = prove.locate(str(st), str(pf), only_fn='h1')
    assert fn == 'h1' and 'exact or wrap is expected' in msg
    # Byte offsets start again in each function.
    helper = records[records.index('fn h1'):records.index('fn ' + symbol)]
    instruction, = [s.split() for s in helper if s.startswith(f'i {pc} ')]
    assert instruction[3] in ('.shl64', '.lsl') and int(instruction[-1], 0) == 12
    return pc


def matrix(base, arch, mode, domain, root, pins, expected, traces):
    folder = root/arch
    folder.mkdir()
    wide = domain == 'wide'
    cid = WIDE if wide else CID
    symbol = 'ode_' + cid
    source = root/'red.ode'
    data = read(base/'x.o')
    original = audit.embedded_proof(audit.parse_elf64(data)).decode()
    baseline = instructions(data, SYMBOL)
    names = {'h0': 'h0', 'h1': 'h1', SYMBOL: symbol}
    bare = audit.merge_elf_objects([data], arch.replace('_', '-'), names, symbol, expected[cid].encode())
    assert ode_canon.blake3_b32(bare) == pins[arch]
    for helper in ('narrow', 'broad', 'fifth'):
        obj = folder/('x.o' if helper == 'broad' else helper + '.o')
        blob = certificate(original, symbol, helper)
        if helper == 'narrow':
            assert blob == original.replace(SYMBOL, symbol)
        # Construct the trial separately: a failed pack publishes nothing.
        with obj.open('xb') as f:
            f.write(audit.append_elf_section(bare, audit.PROOF_SECTION, blob.encode()))
        assert audit.read_proof(obj) == blob.encode() and instructions(read(obj), symbol) == baseline
        history = {}
        with TemporaryDirectory() as tmp:
            other = Path(tmp)/'again.o'
            result = audit.pack_verified(str(source), other, proof_from=obj, fn_name='red',
                                         target=arch, c_abi=True, verifier='both', search=history)
            assert not history and other.exists() == (result['verdict'] == 'shown')
            if other.exists():
                assert read(other) == read(obj)

        mismatch = wide and helper == 'narrow'
        failure = None
        if mismatch:
            failure = dict.fromkeys(['odeverify', 'verify2'], 'a called function bounds a field in a read-only buffer')
        if helper == 'fifth':
            failure = {'odeverify': 'exact or wrap is expected', 'verify2': 'expected tag proof item'}
        report = check(obj, cid=cid, failure=failure)
        assert report['verdict'] == result['verdict'] and report['verifiers'] == result['verifiers']
        assert report['binary_b32'] == result['binary_b32'] and report['contract_b32'] == cid
        assert report['canonical_ocl'] == expected[cid]
        assert report['target'] == arch.replace('_', '-')
        assert report['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
        obs, coverage = report['obligations'], report['coverage']
        assert (obs['stack'], obs['trace'], obs['requires_count']) == ('256', 'nothing', 7 if wide else 8)
        assert coverage['functions'] == 3 and coverage['code_bytes'] == coverage['text_bytes']
        st, raw, records = decode(obj, report)
        print(arch, mode, domain, helper, report['verdict'], report['binary_b32'], report['proof_bytes'])
        if failure:
            site = symbol if mismatch else 'h1'
            for name, ending in [('odeverify', 'in ' + site), ('verify2', f'(in `{site}`)')]:
                assert report['verifiers'][name]['output'].strip().endswith(ending)
            if mismatch:
                check_call(st, raw, records, symbol, mode == 'swapped')
            else:
                pc = fifth_shift(st, raw, records, symbol)
                print('  fifth: both rejected at shift +' + str(pc))
        else:
            crossed(obj, CID if wide else WIDE)
            if helper == 'broad':
                # The two broad certificates differ only in their export name.
                rebound = blob.replace(symbol, 'ode_' + WIDE)
                assert sha256(rebound.encode()).hexdigest() == WIDE_PROOFS[arch]
            events = check_entry(st, raw, records, symbol, wide)
            key = arch + '-' + mode
            prior = traces.setdefault(key, events)
            assert prior == events
            count = sum(size == 0 for _, size in events)
            assert count == {'x86_64': 141, 'arm64': 153}[arch]
            print('  trace', key, count, 'fetches', len(events) - count, 'memory events')


def compare_orders(arch, traces):
    a, b = (traces[arch + '-' + mode] for mode in ('original', 'swapped'))
    changed = [(i, x, y) for i, (x, y) in enumerate(zip(a, b, strict=True), 1) if x != y]
    assert changed, 'expected swapping the packs to change the ordered trace'
    print(arch, len(changed), 'differences; first event', changed[0])
    print('  first different memory access', next(row for row in changed if row[1][1] or row[2][1]))


def build(component, trials, out):
    require_assertions()
    expected = prepare(component, trials, out)
    traces = {}
    with patch.object(prove, 'prove', no_search), patch.object(prove, 'refutation', no_search):
        for mode, old in [('original', OBJECTS), ('swapped', SWAPPED)]:
            for arch in OBJECTS:
                base = out/('prior-' + arch + '-' + mode)
                base.mkdir()
                replay(trials/(arch + '-' + mode), base, arch, old)
                for domain, pins in [('old', old), ('wide', WIDE_OBJECTS[mode])]:
                    matrix(base, arch, mode, domain, out/(mode + '-' + domain), pins, expected, traces)
    for arch in OBJECTS:
        compare_orders(arch, traces)
    save(out/'events.json', json.dumps(traces) + '\n')


if __name__ == '__main__':
    require_assertions()
    os.environ['ODE_PROOF_CACHE'] = '0'
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='command', required=True)
    make = sub.add_parser('build')
    for arg in ('component', 'trials', 'out'):
        make.add_argument(arg, type=Path)
    run = sub.add_parser('native')
    run.add_argument('out', type=Path)
    run.add_argument('arch', choices=OBJECTS)
    opt = cli.parse_args()
    if opt.command == 'native':
        for mode, pins in WIDE_OBJECTS.items():
            native(opt.out/(mode + '-wide'), opt.arch, cid=WIDE, objects=pins, proofs=WIDE_PROOFS, sixth=SIXTH)
    else:
        if opt.out.exists():
            raise SystemExit('Choose a fresh destination')
        with TemporaryDirectory() as td:
            try:
                build(opt.component.resolve(), opt.trials.resolve(), Path(td))
            finally:
                shutil.copytree(td, opt.out)
