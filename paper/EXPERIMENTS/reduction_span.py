"""Compare two input extents on the earlier Ode objects, without proof search.

    python3 paper/EXPERIMENTS/reduction_span.py SIXTH_WORD_BUILD NEW_DIRECTORY

The expected outcomes here are the observations at the registered revision,
not the predictions. The probe explains an intermediate representation; only
the ordinary audits decide the complete machine claims.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import CORE, HERE, audit, check, ode_canon, pinned_parts, read, require_assertions, save
from ladder_argument import lines
import prove
from reduction_component import MATH, OBJECTS
from reduction_meaning import decode
from reuse_arithmetic import no_search
from sixth_word import WIDE, WIDE_OBJECTS, WIDE_PROOFS, instructions
import statement
from swap_carrier import crossed

SHORT = '7lesukzigwpzbdqbpkswykwa2a2sapv5twyz7ldkny4p57ohmlsa'
SOURCES = {'original': 'og3i4p3xlw4qmkbq7eetxvex3g6wtczmmruifmgt7p4cp3jofdca',
           'swapped': 'juymolft7ep2un7hlekbdbcx6tosjtljemepxi7eoubi7ochq7oq'}
# These identify objects in the experiment, not accepted implementations.
SHORT_OBJECTS = {
    'original': {'x86_64': 'speseisyhusmlcqvpj23f7biykf7mfxkojx6bshhmfibhjwqgnia',
                 'arm64': 'lvcnw4rggkk6nk5qi2l4tjg76vorocdvfaybph4rd2qqnbz2jx6q'},
    'swapped': {'x86_64': 'njx3cxvph4fiqdq6pw3dp4vrevgfpnwx4qq7455ozdugwiz3ci2q',
                'arm64': '4xm3acgmflt6jzbyk5rpi4mwsfz6ni52uqltmfi2as25zcjv3kmq'},
}
CALL = {'odeverify': 'a called function bounds a field in memory that is not known to lie below that bound',
        'verify2': 'a called function bounds a field in memory not known to lie below that bound'}
STORE = {'odeverify': 'a proof of arithmetic is expected',
         'verify2': 'expected arithmetic proof for negated goal, got Tag("open", 0)'}


def contract_pair(build, out):
    """Compute both orders before looking at any earlier object or proof."""
    expected = {}
    for mode, key in SOURCES.items():
        folder = build/(mode + '-wide')
        program, math = read(folder/'red.ode'), read(folder/'math.ode')
        assert ode_canon.blake3_b32(program) == key and ode_canon.blake3_b32(math) == MATH
        copy = out/mode
        copy.mkdir()
        save(copy/'red.ode', program.decode())
        save(copy/'math.ode', math.decode())
        for arch in OBJECTS:
            full = ode_canon.canonicalize_file(str(copy/'red.ode'), 'red', arch)['canonical']
            arg = '&align(8) [u8; 48]'
            assert full.count(arg) == 3  # export, selector, serializer
            short = full.replace(arg, '&align(8) [u8; 40]')
            for cid, text in [(WIDE, full), (SHORT, short)]:
                c = ode_canon.canonicalize(text)
                assert c['canonical'] == text and c['contract_id'] == cid
                previous = expected.setdefault(cid, text)
                assert text == previous
    for cid, text in expected.items():
        save(out/(cid+'.ocl'), text)
        print(cid, len(text.encode()), 'canonical bytes')
    return expected


def evidence(original, cid, size):
    old, new = 'ode_' + WIDE, 'ode_' + cid
    order, helpers, raw = audit.split_proof_bundle(original)
    assert order == ['h0', 'h1', old] and original.count(old) == 2 and raw.count('for '+old+'\n') == 1
    arg = 'x: &align(8) [u8; 48]'
    assert original.count(arg) == helpers.count(arg) == 3
    changed = original.replace(old, new).replace(arg, f'x: &align(8) [u8; {size}]')
    names, local, body = audit.split_proof_bundle(changed)
    assert names == ['h0', 'h1', new] and body == raw.replace(old, new)
    assert local.count(f'x: &align(8) [u8; {size}]') == 3
    assert 'contract h0(out: &out align(8) [u8; 48]' in local and 'ensures out.u64(40) < 8' in local
    assert f'contract h1(out: &out align(8) [u8; 32], x: &align(8) [u8; {size}])' in local
    return changed


def inspect(st, pf, sym, inner, folded, caller, code):
    """Compare the symbolic select result with the next actual request."""
    require_assertions()
    run = subprocess.run(['lake', 'env', 'lean', '--run', str(HERE/'ReductionSpan.lean'),
                          statement.table_for(str(st)), str(st), str(pf)], cwd=CORE,
                         capture_output=True, text=True, check=True)
    save(st.with_suffix('.plan'), run.stdout)
    local, external, select = run.stdout.splitlines()
    if caller < folded:
        local, external = external, local
    assert external.split() == ['input', str(caller), 'true', 'true', 'true']
    seen = str(inner == 48).lower()
    meta = ['local', str(folded), str(inner), '6', '8', str(inner//4), 'true', seen, seen, seen]
    *parts, cell = local.split(' ', len(meta))
    assert parts == meta
    tag, at, after, items, named, plain, value = select.split(' ', 6)
    assert (tag, items, named, plain) == ('select', '3', seen, seen)
    assert code[int(at)][0] == int(after) and code[int(at)][1] in ('.cmove', '.csel_eq')
    assert (value == cell) == (inner == 40)

    raw = read(pf).decode().splitlines()
    begin = raw.index('for ' + sym) + 1
    end = raw.index('t open 0', begin)
    assert raw[end-3:end] == ['q', 't live', 't neq 0'] and prove._step_depth(raw[begin:end]) == 3
    prefix = st.with_suffix('.prefix')
    save(prefix, lines(raw[:end]))
    pc, fn, note = prove.locate(str(st), str(prefix), only_fn=sym)
    assert fn == sym
    save(st.with_suffix('.reply'), note)
    r = prove.parse_reply(note)
    if inner == 48:
        assert r.is_need('spec') and pc == max(code)
    else:
        assert pc == int(after) and r.is_need('entail') and list(r.raw_goals) == [value]
        zero, low, high = value.split()
        assert zero == '0' and low.endswith(':1') and high.endswith(':4294967296')
        for term in (low, high):
            col = term.split(':')[0]
            assert f'0 {col}:1' in r.raw_facts and f'4294967295 {col}:-1' in r.raw_facts
    print('  local input', inner, 'of 48 bytes; selected', value, 'next', r.need_kind, '+' + str(pc))
    return pc


def compare(out, origin, mode, arch, expected):
    data, proof = pinned_parts(read(origin/'x.o'))
    assert ode_canon.blake3_b32(data) == WIDE_OBJECTS[mode][arch]
    assert sha256(proof).hexdigest() == WIDE_PROOFS[arch]
    original = 'ode_' + WIDE
    target = arch.replace('_', '-')
    for outer, cid, pins in [(48, WIDE, WIDE_OBJECTS), (40, SHORT, SHORT_OBJECTS)]:
        sym = 'ode_' + cid
        names = {'h0': 'h0', 'h1': 'h1', original: sym}
        binary = audit.merge_elf_objects([data], target, names, sym, expected[cid].encode())
        assert (binary == data) == (outer == 48)
        assert instructions(binary, sym) == instructions(data, original)
        for inner in (48, 40):
            d = out/f'{mode}-{arch}-{outer}-{inner}'
            d.mkdir()
            obj = d/'x.o'
            trial = evidence(proof.decode(), cid, inner).encode()
            with obj.open('xb') as f:
                f.write(audit.append_elf_section(binary, audit.PROOF_SECTION, trial))
            assert (audit.read_proof(obj) == proof) == (outer == inner == 48)
            failure = STORE if inner == 40 else CALL if outer == 40 else None
            result = check(obj, cid=cid, failure=failure)
            assert ode_canon.blake3_b32(binary) == pins[mode][arch] and result['target'] == target
            assert result['canonical_ocl'] == expected[cid] and result['symbol'] == sym
            assert result['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
            assert result['obligations']['stack'] == '256' and result['obligations']['trace'] == 'nothing'
            coverage = result['coverage']
            assert coverage['functions'] == 3 and coverage['code_bytes'] == coverage['text_bytes']
            crossed(obj, SHORT if cid == WIDE else WIDE)
            st, raw, records = decode(obj, result)
            assert f'arg x bytes {inner}' in records and f'arg a1 bytes {outer}' in records
            export = records[records.index('fn ' + sym):]
            code = {int(pc): (int(nxt), op, args) for _, pc, nxt, op, *args in
                    (s.split() for s in export if s.startswith('i '))}
            calls = [pc for pc, (_, op, args) in code.items() if op in ('.call', '.bl') and args == ['h1']]
            folded, caller = calls if mode == 'original' else calls[::-1]
            print(d.name, result['verdict'], result['binary_b32'])
            if failure is CALL:
                site = caller
            else:
                site = inspect(st, raw, sym, inner, folded, caller, code)
            if failure:
                for name, end in [('odeverify', 'in ' + sym), ('verify2', f'(in `{sym}`)')]:
                    assert result['verifiers'][name]['output'].strip().endswith(end)
                pc, fn, msg = prove.locate(str(st), str(raw), only_fn=sym)
                assert fn == sym and pc == site and failure['odeverify'] in msg
                print('  rejected at +' + str(pc), code[pc][1])


def build(frozen, out):
    require_assertions()
    expected = contract_pair(frozen, out)
    with patch.object(prove, 'prove', no_search), patch.object(prove, 'refutation', no_search):
        for mode in SOURCES:
            for arch in OBJECTS:
                compare(out, frozen/(mode+'-wide')/arch, mode, arch, expected)


if __name__ == '__main__':
    require_assertions()
    os.environ['ODE_PROOF_CACHE'] = '0'
    source, dest = (Path(arg).resolve() for arg in sys.argv[1:])
    if dest.exists():
        raise SystemExit('Choose a fresh destination')
    with TemporaryDirectory() as td:
        try:
            build(source, Path(td))
        finally:
            shutil.copytree(td, dest)
