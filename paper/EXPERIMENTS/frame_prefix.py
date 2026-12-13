"""Replay the same pairs at both revisions of the frame-prefix experiment.

With the ordinary verifier pair, prepare the small compatibility control:
    python3 paper/EXPERIMENTS/frame_prefix.py prepare OUT
Then use both complete builds in turn, with the same inputs:
    python3 paper/EXPERIMENTS/frame_prefix.py replay SPAN_BUILD OUT

This program does not change a verifier. The second build is a lab copy.
"""
from hashlib import sha256
from itertools import product
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import CORE, audit, check, ode_canon, pinned_parts, read, require_assertions, save
from elf_fixture import changed
import prove
from reduction_component import OBJECTS
from reduction_meaning import decode
import reduction_span as span
from reuse_arithmetic import no_search
from sixth_word import WIDE, WIDE_OBJECTS, WIDE_PROOFS

# Recognize exactly the two source trees measured here. The different
# verdicts on the control also test which executables actually ran.
BASE = ('4c5b40511d5221422660f851b9d46d3be70a7bb366a674be2f95e2c533bdabcd',
        '0872508f0c458203341eb3cbae8339bff84301c719d6cdadde34e0d5654f9614',
        '47979053d76346f462e0e05e94f901dd3a65256d089804c4ecf7938165f5a6c8')
TRIAL = ('13c386755b7b96aca6d0fe9c0da4cbc77626a3d839f6e5079e66fb99c52abaa5',
         '0a22a7fe3ba014d90b92615ffb530fbe94b0d8a3c4da566a10720dc3cc700f9e',
         '94475892c1c99a44e8683ec446a3843382fc4dfb9920400a125295d514d5aea6')
CID = '24s23m7sariqaj26oo3gs47nmxbtuel5sapeqnvahxpcxlanbkcq'
BINARY = {'x86_64': '43j6umzmjlmunh5vtoah4spybg3fnglxlsabozkvusjp6wmfznjq',
          'arm64': '2jcrtsjnrakdwjbycnuypl4ow2neebxl2rcpm2oztsc7i6r7pj6a'}
BEFORE = {'x86_64': '20bb8d59140d7399224f84f1b5a2d6cff9d52e8f655994352353c5bf5ba829d5',
          'arm64': '003e027e20463ff3be8826d53e4d997cf9b91216369cdc320453b0abe9bfbc0d'}
SOURCE = '''struct Pair { a: u64, b: u64 }
struct Cell { v: u64 }

fn duplicate(t: &out Pair, x: u64)
    ensures t.a == x, t.b == x
    stack(0)
{
    t.a := x
    t.b := x
}

fn first(u: &out Cell, y: &Pair)
    ensures u.v == y.a
    stack(0)
{
    u.v := y.a
}

extern "C" fn overwrite(o: &out Cell, x: u64)
    ensures o.v == 0
    stack(128)
{
    frame var t: Pair
    frame var u: Cell
    duplicate(&out t, x)
    first(&out u, &t)
    o.v := u.v
    o.v := 0
}
'''


def rule_sources():
    require_assertions()
    return tuple(sha256(read(CORE/name)).hexdigest() for name in
                 ('Core.lean', 'SoundCallW.lean', 'verify2-rs/src/calls.rs'))


def trial_build():
    found = rule_sources()
    assert found in (BASE, TRIAL), ('expected one of the two frame-prefix study builds', found)
    return found == TRIAL


def shorter(full):
    old = 'y: &align(8) [u8; 16]'
    assert full.count(old) == 2
    return full.replace(old, 'y: &align(8) [u8; 8]')


def prepare(out):
    if trial_build():
        raise ValueError('Prepare with the original verifiers')
    out.mkdir()
    path = out/'example.ode'
    save(path, SOURCE)
    for arch in OBJECTS:
        directory = out/arch
        directory.mkdir()
        obj = directory/'x.o'
        expected = ode_canon.canonicalize_file(str(path), 'overwrite', arch)
        assert expected['contract_id'] == CID
        audit.pack_verified(str(path), str(obj), fn_name='overwrite', target=arch,
                            c_abi=True, verifier='both')
        check(obj, cid=CID)
        data, full = pinned_parts(read(obj))
        assert ode_canon.blake3_b32(data) == BINARY[arch]
        # A separate local contract for the same instructions: first reads
        # only one word. Find the ordinary proof for this new small example.
        order, helpers, _ = audit.split_proof_bundle(shorter(full.decode()))
        spec = ode_canon.bind_symbol(expected['canonical'], 'ode_' + CID) + '\n' + helpers
        raw, before = directory/'before.raw', directory/'before.o'
        prove.prove(spec, [(str(obj), name, '') for name in order], str(directory/'before.statement'), str(raw))
        proof = audit.format_proof_bundle(order, helpers, read(raw).decode()).encode()
        with before.open('xb') as f:
            f.write(changed(read(obj), body=proof))
        assert sha256(audit.read_proof(before)).hexdigest() == BEFORE[arch]
        check(before, cid=CID)
        print(arch, 'control prepared')


def replay(data, arch, binary, cid, failure):
    with TemporaryDirectory() as td:
        obj = Path(td)/'x.o'
        with obj.open('xb') as f:
            f.write(data)
        r = check(obj, cid=cid, failure=failure)
        original, proof = pinned_parts(data)
        assert ode_canon.blake3_b32(original) == binary and r['contract_b32'] == cid
        assert r['target'] == arch.replace('_', '-')
        assert r['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
        assert r['coverage']['functions'] == 3 and r['coverage']['code_bytes'] == r['coverage']['text_bytes']
        assert read(obj) == data and audit.read_proof(obj) == proof
        if failure is None:
            return 'shown'
        symbol = 'ode_' + cid
        for name, end in [('odeverify', 'in ' + symbol), ('verify2', f'(in `{symbol}`)')]:
            assert r['verifiers'][name]['output'].strip().endswith(end)
        st, body, _ = decode(obj, r)
        pc, fn, _ = prove.locate(str(st), str(body), only_fn=symbol)
        assert fn == symbol and pc is not None
        return pc


def old_pairs(root, trial):
    alias = {'odeverify': 'the value held is of another use', 'verify2': 'mismatched call'}
    for order, arch in product(span.SOURCES, OBJECTS):
        key = order+'-'+arch
        baseline = audit.read_proof(root/(key+'-48-48')/'x.o')
        assert sha256(baseline).hexdigest() == WIDE_PROOFS[arch]
        for outer, inner in product((48, 40), repeat=2):
            cid = WIDE if outer == 48 else span.SHORT
            pins = WIDE_OBJECTS if outer == 48 else span.SHORT_OBJECTS
            folder = root/f'{key}-{outer}-{inner}'
            data = read(folder/'x.o')
            pf = audit.embedded_proof(audit.parse_elf64(data))
            assert pf.decode() == span.evidence(baseline.decode(), cid, inner)
            if outer < inner:
                failure = span.CALL
                expected = {'x86_64': (85, 71), 'arm64': (84, 72)}[arch][order == 'swapped']
            elif inner == 40 and not trial:
                failure, expected = span.STORE, 113 if arch == 'x86_64' else 108
            elif trial and outer > inner:
                failure, expected = alias, 188 if arch == 'x86_64' else 180
            else:
                failure, expected = None, 'shown'
            result = replay(data, arch, pins[order][arch], cid, failure)
            assert result == expected
            print(key, outer, inner, result)


def compatibility(root, trial):
    missing = {'odeverify': 'a proof of arithmetic is expected', 'verify2': 'expected arithmetic proof'}
    extra = {'odeverify': 'open, carry, or same is expected', 'verify2': 'expected tag proof item'}
    other = {'odeverify': 'need held', 'verify2': 'proof ended early'}
    for arch in OBJECTS:
        folder = root/arch
        data = read(folder/'x.o')
        full = audit.embedded_proof(audit.parse_elf64(data))
        before = audit.read_proof(folder/'before.o')
        assert sha256(before).hexdigest() == BEFORE[arch]
        assert read(folder/'before.o') == changed(data, body=before)
        ok = replay(data, arch, BINARY[arch], CID, None)
        assert ok == 'shown'
        head, body = before.decode().split('for ode_'+CID+'\n')
        groups, tag = body.rsplit('t open', 1)
        assert tag == '\n' and groups.count('\nq\n') == 2
        start = head + 'for ode_' + CID + '\n'
        assert shorter(full.decode()) == start + 't open 1\n'
        for arithmetic, slot in product((True, False), (0, 1)):
            proof = start + (groups if arithmetic else '') + ('t open 1\n' if slot else 't open\n')
            if arithmetic and slot == 0:
                assert proof.encode() == before
            if trial:
                failure = extra if arithmetic else None if slot else other
                pc = 52 if arch == 'x86_64' else 56
            else:
                failure = None if arithmetic else missing
                pc = 35 if arch == 'x86_64' else 36
            result = replay(changed(data, body=proof.encode()), arch, BINARY[arch], CID, failure)
            assert result == ('shown' if failure is None else pc)
            print(arch, 'groups', 2 if arithmetic else 0, 'position', slot, result)


if __name__ == '__main__':
    os.environ['ODE_PROOF_CACHE'] = '0'
    if len(sys.argv) == 3 and sys.argv[1] == 'prepare':
        prepare(Path(sys.argv[2]).resolve())
    elif len(sys.argv) == 4 and sys.argv[1] == 'replay':
        trial = trial_build()
        print('experimental' if trial else 'original')
        with patch.object(prove, 'prove', no_search), patch.object(prove, 'refutation', no_search):
            old_pairs(Path(sys.argv[2]), trial)
            compatibility(Path(sys.argv[3]), trial)
    else:
        raise SystemExit(__doc__)
