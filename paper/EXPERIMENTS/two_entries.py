"""Prove two typed packers, then place them on one instruction range.

    python3 paper/EXPERIMENTS/two_entries.py SIXTH_WORD_BUILD SPAN_BUILD NEW_DIRECTORY

The two input directories are the outputs of sixth_word.py and reduction_span.py.
Use the ordinary verifiers. Neither layout needs proof discovery.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import struct
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import (B, SHORT as INCOMPLETE, audit, check, ode_canon, ode_unified,
                               odec, pinned_parts, read, require_assertions, save)
from elf_fixture import changed as with_section
from frame_prefix import BASE, old_pairs, rule_sources
import prove
from reduction_component import MATH, OBJECTS, part
from reduction_meaning import decode
import reduction_span as span
from reuse_arithmetic import no_search
from sixth_word import BOUNDED_SOURCES, WIDE, WIDE_PROOFS
from swap_carrier import crossed

EXPORT = 'ode_' + span.SHORT
LOCAL = ('h0', 'h1', 'h2')
ORDER = [*LOCAL, EXPORT]

# Pin complete source combinations, not the alternative frame rule.
# These snapshots differ from BASE in the verdictFrom comment and
# the reasons given at joins and calls.
FULL_RUN = ('e0e42cb165f89c1333fcec441f70033f7180a0d802f11b5904a3a9fb894caff0', *BASE[1:])
JOIN_SITE = ('670733d41452a83aa11678834103396a27bc3733d26e9b9e0bfa1f97e829da94', *BASE[1:])
CALL_SITE = ('b952800e143d9280c212ad2c11de72e24db4842d116c6a54eba18ed379def1e8', BASE[1],
             '591a8e9ca824158a6f383ffd22099a92a54eff9faac503d65fdde7ef04d18964')


def require_full_run():
    found = rule_sources()
    if found not in (BASE, FULL_RUN, JOIN_SITE, CALL_SITE):
        raise ValueError(f'expected the full-run rule in both verifiers and the soundness proof: {found}')


def sources(build, out, expected):
    """Keep the real carry on the temporary. Only the original input loses a field."""
    assert ode_canon.blake3_b32(expected) == span.SHORT
    for mode, pin in BOUNDED_SOURCES.items():
        origin = build/(mode+'-old')
        program, math = read(origin/'red.ode'), read(origin/'math.ode')
        assert ode_canon.blake3_b32(program) == pin and ode_canon.blake3_b32(math) == MATH
        code = program.decode()
        fold = part(code, 'struct Fold {', 'fn fold(')
        pack = part(code, 'fn pack_limbs(', 'extern "C" fn red(')
        five = fold.replace('Fold', 'Five').replace(' c: u64<0..8>,', '')
        other = pack.replace('pack_limbs', 'pack_five').replace('&Fold', '&Five')
        two = (code.replace(fold, five + fold).replace(pack, pack + other)
               .replace('y: &Fold', 'y: &Five').replace('pack_limbs(&out b,y)', 'pack_five(&out b,y)'))
        folder = out/mode
        folder.mkdir()
        src = folder/'red.ode'
        save(src, two)
        save(folder/'math.ode', math.decode())
        for arch in OBJECTS:
            canon = ode_canon.canonicalize_file(str(src), 'red', arch)
            assert canon['contract_id'] == span.SHORT and canon['canonical'].encode() == expected
        print(mode, 'source', ode_canon.blake3_b32(read(src)))


def transfer(spans, mode, arch, names):
    """Use the earlier proof of the packer twice, with a separate header for each use."""
    prior = spans/f'{mode}-{arch}-40-40'
    wide = audit.read_proof(spans/f'{mode}-{arch}-48-48'/'x.o')
    assert sha256(wide).hexdigest() == WIDE_PROOFS[arch]
    old = span.evidence(wide.decode(), span.SHORT, 40)
    assert audit.read_proof(prior/'x.o') == old.encode()
    order, _, raw = audit.split_proof_bundle(old)
    assert order == ['h0', 'h1', EXPORT] and raw.encode() == read(prior/'red.raw')
    assert re.findall(r'(?m)^for (\S+)$', raw) == order
    empty, fold, pack, export = re.split(r'(?m)^for [^\n]+\n', raw)
    assert not empty and fold and pack and export

    bodies = [fold, pack, pack, export]
    sections = {n: f'for {n}\n{b}' for n, b in zip(names, bodies, strict=True)}
    wanted = ''.join(f'for {n}\n{b}' for n, b in zip(ORDER, bodies, strict=True))
    return sections, wanted


def together(left, right, names, records):
    """One explicit layout choice, only for these two Ode leaf units."""
    require_assertions()
    regs = [s for s in records[records.index('fn h1'):records.index('fn ' + EXPORT)]
            if s.startswith(('argregs ', 'keeps '))]
    assert len(regs) == 4 and regs[:2] == regs[2:], 'different calling conventions'

    def leaf(data, name):
        elf = audit.parse_elf64(data)
        sections = elf['by_name']
        assert set(sections) == {'.text', '.note.GNU-stack', '.symtab', '.strtab', '.shstrtab'}
        assert len(elf['sections']) == 6 and not sections['.note.GNU-stack'][0]['size']
        code, = sections['.text']
        _, fn = elf['symbols']
        assert fn['name'] == name and fn['type'] == audit.STT_FUNC and fn['shndx'] == code['idx']
        assert fn['value'] == 0 and fn['size'] == code['size'] > 0
        strings, = sections['.strtab']
        assert strings['body'] == b'\0' + name.encode() + b'\0'
        return elf, strings

    def rebuild(elf):
        return audit._rebuild_elf64(elf['machine'], elf['shstrndx'], elf['sections'])

    a, b = names
    first, strings = leaf(left, a)
    second, other = leaf(right, b)
    # After accounting for the spelling, require equality of the entire units.
    other['body'] = strings['body']
    assert rebuild(first) == rebuild(second), 'different packing bodies'
    # Repeat the single symbol entry with just its string index changed.
    table, = first['by_name']['.symtab']
    assert len(table['body']) == 48
    table['body'] += struct.pack('<I', len(strings['body'])) + table['body'][-20:]
    strings['body'] += b.encode() + b'\0'
    return rebuild(first)


def layout(blob, order):
    """Compare relocation destinations by range, not by symbol number."""
    require_assertions()
    elf = audit.parse_elf64(blob)
    text, = elf['by_name']['.text']
    relocations, = elf['by_name']['.rela.text']
    symbols = elf['symbols']
    assert [s['name'] for s in symbols[1:]] == order
    assert all(s['type'] == audit.STT_FUNC and s['shndx'] == text['idx'] for s in symbols[1:])
    calls = [(pc, info & 0xffffffff, add, symbols[info >> 32])
             for pc, info, add in struct.iter_unpack('<QQq', relocations['body'])]
    assert [s['name'] for _, _, _, s in calls] == ['h0', 'h1', order[-2]]
    return text['body'], [(pc, kind, add, s['value'], s['size']) for pc, kind, add, s in calls]


def calls(records, names):
    """Check the packing roles in the decoded job and return the original-input call site."""
    assert [s[3:] for s in records if s.startswith('fn ')] == ORDER
    assert 'outbelow out 40 8 8' in records[:records.index('fn h1')]
    code = records[records.index('fn ' + EXPORT):]
    assert 'arg a1 bytes 40' in code
    sites = [(int(pc), arg) for _, pc, _, op, *arg in (s.split() for s in code if s.startswith('i '))
             if op in ('.call', '.bl')]
    assert [args for _, args in sites] == [[name] for name in LOCAL]
    for i, op in enumerate(names[1:3], 1):
        here = records.index('fn ' + LOCAL[i])
        after = records.index('fn ' + ORDER[i+1])
        helper = records[here:after]
        long = op == 'pack_limbs'
        assert 'arg x bytes ' + ('48' if long else '40') in helper
        bounds = [f'rbelow x {offset} 8 {B}' for offset in range(0, 40, 8)]
        if long:
            bounds.append('rbelow x 40 8 8')
        assert [s for s in helper if s.startswith('rbelow ')] == bounds
        promise, = [s for s in helper if s.startswith('ensures ')]
        assert 'struct_' + op + '_out_' in promise
    return sites[names.index('pack_five')][0]


def compare(folder, arch, label):
    count = {'separate': {'x86_64': 141, 'arm64': 153},
             'shared': {'x86_64': 113, 'arm64': 120}}[label][arch]
    obj = folder/'x.o'
    info = check(obj, cid=span.SHORT)
    assert info['symbol'] == EXPORT and info['contract_b32'] == span.SHORT
    assert info['target'] == arch.replace('_', '-')
    assert info['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
    assert info['obligations']['stack'] == '256' and info['obligations']['trace'] == 'nothing'
    coverage = info['coverage']
    assert (coverage['functions'], coverage['local_helpers'], coverage['exported_symbols']) == (4, 3, 1)
    assert not any(coverage[k] for k in ('hooks', 'undef_symbols', 'extra_exec_sections'))
    assert coverage['code_bytes'] == coverage['text_bytes'] and coverage['instructions'] == count
    size = len(audit.read_proof(obj))
    assert info['proof_bytes'] == size
    print(folder.parent.name, arch, 'shown', info['binary_b32'], count, 'instructions', coverage['text_bytes'],
          'text bytes', len(read(obj)), 'object bytes', size, 'proof bytes')
    return info


def roles(mode):
    packs = {'original': ('pack_limbs', 'pack_five'), 'swapped': ('pack_five', 'pack_limbs')}
    return ['fold', *packs[mode], 'red']


def build_pair(out, spans, mode, arch, expected):
    src = str(out/mode/'red.ode')
    parsed = ode_unified.parse_unified(odec.read_source(src), src, c_abi_fn='red', target=arch, verifier='both')
    names = roles(mode)
    units = [odec.compile_info(src, fn, target=arch, parsed=parsed) for fn in names]
    assert [u['symbol'] for u in units] == names
    elfs = [u['elf'] for u in units]
    assert audit._called_symbols(elfs[-1]) == names[:-1]
    spec, _ = ode_unified.extract_spec(parsed, target_key=arch, fn_name=None,
                                       include_calling=True, src=src, fn_names=names)
    prior = spans/f'{mode}-{arch}-40-40'
    before, _ = pinned_parts(read(prior/'x.o'))
    assert ode_canon.blake3_b32(before) == span.SHORT_OBJECTS[mode][arch]
    sections, wanted = transfer(spans, mode, arch, names)

    def unit(blob):
        symbols = audit.parse_elf64(blob)['symbols']
        records = ''.join(sections[s['name']] for s in symbols if s['shndx'] and s['type'] == audit.STT_FUNC)
        return audit.append_elf_section(blob, audit.PROOF_SECTION, records.encode())

    def pack(label, blobs):
        d = out/(mode+'-'+label)/arch
        d.mkdir(parents=True)
        obj = d/'x.o'
        history = {}
        result = audit.pack_bundle([unit(b) for b in blobs], names, 'red', spec, obj,
                                   verifier='both', search=history)
        assert not history
        report = compare(d, arch, label)
        assert report['canonical_ocl'].encode() == expected
        assert result['verdict'] == 'shown' and result['verifiers'] == report['verifiers']
        _, p, records = decode(obj, report, local=LOCAL)
        assert read(p) == wanted.encode()
        return d, records, read(obj), audit.read_proof(obj)

    d, records, binary, proof = pack('separate', elfs)
    pc = calls(records, names)
    again, hist = d/'again.o', {}
    result = audit.pack_verified(src, again, proof_from=d/'x.o', fn_name='red', c_abi=True,
                                 target=arch, verifier='both', search=hist)
    assert not hist and result['verdict'] == 'shown'
    assert read(again) == read(d/'x.o') == binary and audit.read_proof(again) == proof
    _, distinct = layout(binary, ORDER)
    assert distinct[1][3] + distinct[1][4] <= distinct[2][3]

    both = together(elfs[1], elfs[2], names[1:3], records)
    shared, second, one, same = pack('shared', [elfs[0], both, elfs[3]])
    assert second == records and same == proof
    assert layout(one, ORDER) == layout(before, ['h0', 'h1', EXPORT])
    print('  one packer range, same instructions and relocation destinations')
    return d, shared, pc


def controls(folder, other, original_call):
    require_assertions()
    print(folder.parent.name, folder.name, 'controls')
    obj = folder/'x.o'
    crossed(obj, WIDE)
    order, helpers, raw = audit.split_proof_bundle(audit.read_proof(obj).decode())

    def reject(label, certificate, reason, site):
        path = folder/(label+'.o')
        with path.open('xb') as f:
            f.write(with_section(read(obj), body=certificate.encode()))
        report = check(path, cid=span.SHORT, failure=reason)
        for verifier, end in [('odeverify', 'in ' + site), ('verify2', f'(in `{site}`)')]:
            assert report['verifiers'][verifier]['output'].strip().endswith(end)
        st, p, _ = decode(path, report, local=LOCAL)
        pc, fn, _ = prove.locate(str(st), str(p), only_fn=site)
        assert fn == site and pc is not None
        print(' ', label, 'both rejected', site, '+' + str(pc))
        return pc

    for i in (1, 2):
        role = order[i]
        header = 'for ' + role + '\n'
        less = raw[:raw.index(header)] + header + raw[raw.index('for ' + order[i+1] + '\n'):]
        reject('omit-' + role, audit.format_proof_bundle(order, helpers, less), INCOMPLETE, role)

        # Follow this contract through its own wrapper. Change only its fifth read.
        block = helpers.split('contract ' + role + '(')[1].split('contract ')[0]
        key, = re.findall(r'ensures out == __ode2_struct_(\w+)\(x\)', block)
        start = helpers.index('spec fn __ode2_elem_' + key + '(')
        law = helpers[start:helpers.index('\n}', start)]
        assert law.count('f6(x, 32)') == 1
        changed = helpers.replace(law, law.replace('f6(x, 32)', 'f6(x, 24)'))
        reject('limb-' + role, audit.format_proof_bundle(order, changed, raw), span.STORE, role)

    # The opposite order provides a real certificate. Only the two contracts trade places.
    prefix, contracts = helpers.split('contract h1(')
    first, second = contracts.split('\ncontract h2(')
    exchange = prefix + 'contract h1(' + second + '\ncontract h2(' + first
    alternate = audit.read_proof(other/'x.o').decode()
    assert alternate == audit.format_proof_bundle(order, exchange, raw)
    pc = reject('exchange', alternate, span.CALL, EXPORT)
    assert pc == original_call


def build(builds, spans, out):
    require_assertions()
    require_full_run()
    expected = read(spans/(span.SHORT+'.ocl'))
    sources(builds, out, expected)
    with patch.object(prove, 'prove', no_search), patch.object(prove, 'refutation', no_search):
        old_pairs(spans, False)
        for arch in OBJECTS:
            a, b = [build_pair(out, spans, mode, arch, expected) for mode in ('original', 'swapped')]
            for i in (0, 1):
                controls(a[i], b[i], a[2])
                controls(b[i], a[i], b[2])


if __name__ == '__main__':
    os.environ['ODE_PROOF_CACHE'] = '0'
    inputs, prior, dest = (Path(s).resolve() for s in sys.argv[1:])
    if dest.exists():
        raise SystemExit('Choose a fresh destination')
    with TemporaryDirectory() as td:
        try:
            build(inputs, prior, Path(td))
        finally:
            shutil.copytree(td, dest)
