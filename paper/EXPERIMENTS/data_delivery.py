"""Deliver a table to the frozen caller. Use earlier certificates without proof search.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/data_delivery.py build CALLERS EARLIER OUT
    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/data_delivery.py native CALLERS OUT ARCH

CALLERS and EARLIER are the outputs of contract_first.py and delivery.py.
Build the Lean imports through Prepared first. Use a new directory for OUT.
"""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

from contract_evidence import (audit, compile_object, lean_replay, ode_canon, odec, read,
                               require_assertions, save, statement)
from contract_first import DEMAND, DEP, OFFER, NAME, contracts, frozen, relocations
from delivery import TARGET, assemble, audited, install, pin, put, recipient
from elf_fixture import changed
from helper_delivery import libraries, native, stage, trace
from piece_preparation import snapshot

# SHA-256 over the 36 study inputs, not an identity for the service.
PAIRS = '14c608600e893db99b48ef60d070eb22ffc0dd0ce93505947c0176da2f06272e'
COMMON = ('shift', 'sum', 'immediate')
POSITIVES = {'x86_64': COMMON+('first', 'other', 'later'), 'arm64': COMMON}
# First word, second word, byte offset of the selected word.
TABLES = {'first': (1, 2, 0), 'other': (1, 3, 0), 'later': (1, 1, 8),
          'zero': (0, 2, 0), 'redirect': (1, 2, 8)}
IMMEDIATE = '''extern "C" fn double(x: u64<0..9223372036854775808>) -> u64
    ensures result == x + x
    stack(0)
{
    for x86_64 asm {
        mov rax, 1
        imul rax, rdi
        add rax, rdi
        ret
    }
    for arm64 asm {
        mov x1, 1
        mul x1, x0, x1
        add x0, x0, x1
        ret
    }
}
'''


def table(tag):
    """Foreign object fixture at the instruction-table level, not Ode source."""
    u, v, offset = TABLES[tag]
    plus = ' + 8' if offset else ''
    code = [f'lea r11, [rip + .Lode_data_coeff{plus}]', 'mov rax, qword ptr [r11]',
            'imul rax, rdi', 'add rax, rdi', 'ret']
    data = [('coeff', [u, 0, v, 0])]
    raw = odec._asm_mod('x86_64').build_elf('product', DEP, code, [], data)
    return audit.merge_elf_objects([raw], 'x86-64', {DEP: DEP}, DEP, contracts()[0].encode())


def supply(earlier, tag, arch):
    if tag in TABLES:
        assert arch == 'x86_64'
        return table(tag)
    if tag == 'immediate':
        with TemporaryDirectory() as tmp:
            src = Path(tmp)/'double.ode'
            save(src, IMMEDIATE)
            return read(compile_object(src, arch, DEMAND, entry='double'))
    return read(earlier/tag/arch/'x.o')


def build(callers, earlier, out):
    require_assertions()
    pin(earlier)
    out.mkdir(parents=True)
    for arch, choices in POSITIVES.items():
        obj, _, _ = frozen(callers/arch, arch)
        for tag in choices:
            old = earlier/('shift' if tag == 'shift' else 'sum')/arch
            d = out/tag/arch
            d.mkdir(parents=True)
            data = supply(earlier, tag, arch)
            if tag not in ('sum', 'shift'):
                data = audit.append_elf_section(data, audit.PROOF_SECTION, audit.read_proof(old/'x.o'))
            put(d/'x.o', data)
            assemble(d, obj, arch)
            assert audit.read_proof(d/'quad.o') == audit.read_proof(old/'quad.o')
        frozen(callers/arch, arch)
    pin(earlier)
    pin(out)


def image(elf, canonical, symbols, rels):
    """Compare symbols including the nameless section symbol. Check the actual indices."""
    sections = elf['by_name']
    contract, = sections['.ode.ocl']
    assert contract['body'] == canonical.encode()
    code, = sections['.text']
    assert (code['idx'], code['flags'], code['align']) == (1, 6, 16)
    symtab, = sections['.symtab']
    assert symtab['info'] == len(symbols)
    assert [(s['name'], s['bind'], s['type'], s['shndx'], s['value'], s['size'])
            for s in elf['symbols']] == [('', 0, 0, 0, 0, 0)]+symbols
    if rels:
        assert relocations(elf) == [(pc, kind, add, elf['symbols'][i]['name']) for pc, kind, i, add in rels]
        rel, = sections['.rela.text']
        raw = struct.iter_unpack('<QQq', rel['body'])
        assert [(pc, info & 0xffffffff, info >> 32, add) for pc, info, add in raw] == rels
    else:
        assert not sections.get('.rela.text')
    return code['body']


def layout(arch, tag, caller, supplier, joined):
    """Return the code offsets and the selected data address at each model placement."""
    arm, data = arch == 'arm64', tag in TABLES
    start, pad = (48, bytes.fromhex('1f2003d5')) if arm else (32, b'\x90')
    c, x, q = map(audit.parse_elf64, (caller, supplier, joined))
    before = c['by_name']['.text'][0]['body']
    assert len(before)+len(pad) == start and not c['by_name'].get('.rodata')
    size = (16 if arm else 15) if tag == 'immediate' else (8 if arm else 7)
    section, references, addresses = [], [], {}
    if data:
        assert not arm
        size = 18
        u, v, offset = TABLES[tag]
        section = [('', 0, 3, 2, 0, 0)]
        references = [(3, 2, 1, offset-4)]
        for e in x, q:
            ro, = e['by_name']['.rodata']
            text, = e['by_name']['.text']
            assert (ro['idx'], ro['flags'], ro['align'], ro['size']) == (2, 2, 64, 16)
            assert struct.unpack('<QQ', ro['body']) == (u, v)
            assert text['offset']+text['size'] <= ro['offset'] and ro['offset'] % 64 == 0
    else:
        assert all(not e['by_name'].get('.rodata') for e in (x, q))
    index = 1+len(section)
    calls = ([(pc, 283, index, 0) for pc in (8, 20)] if arm else [(pc, 4, index, -4) for pc in (5, 16)])
    assert relocations(c) == [(pc, k, a, DEP) for pc, k, _, a in calls]
    all_rels = calls+[(start+pc, k, i, a) for pc, k, i, a in references]
    need, offer = contracts()
    body = image(x, need, section+[(DEP, 1, 2, 1, 0, size)], references)
    both = image(q, offer, section+[(DEP, 0, 2, 1, start, size), (NAME, 1, 2, 1, 0, len(before))], all_rels)
    assert len(body) == size and both == before+pad+body
    if data:
        pc, _, addend, _ = relocations(q)[-1]
        assert both[pc:pc+4] == bytes(4)
        for base in (8192, 12288):
            assert 2048 < 4096+len(both) <= base and base % 64 == 0
            # PC32 stores S + A - P. The processor adds the address following the field.
            place = 4096+pc
            delta = base+addend-place
            assert -(2**31) <= delta < 2**31
            addresses[base] = place+4+delta
            assert addresses[base] == base+offset and offset+8 <= 16
    return {NAME: 0, DEP: start}, addresses


def decode(d, original, arch, tag):
    caller, obligations, proof = original
    x, xp, pair, pf = libraries(d)
    positions, addresses = layout(arch, tag, caller, x, pair)
    names, helper, raw = audit.split_proof_bundle(pf)
    need, offer = contracts()
    assert names == [DEP, NAME] and helper == ode_canon.bind_symbol(need, DEP) and raw == xp+proof
    spec = ode_canon.bind_symbol(offer, NAME)+'\n'+helper
    supplier = statement.statement(helper, [(str(d/'x.o'), DEP)])
    full = statement.statement(spec, [(str(d/'quad.o'), n) for n in names])
    old = statement.records(obligations)
    cut = old.index('fn '+NAME)
    assert full == supplier+old[cut:]
    assert [r for r in supplier if not r.startswith(('i ', 'data ', 'piece '))] == old[:cut]
    if addresses:
        u, v, offset = TABLES[tag]
        assert supplier[:5] == ['piece 64 '+struct.pack('<QQ', u, v).hex().upper(), 'fn '+DEP, 'data 0',
                                f'i 0 7 .lea_data .r11 {hex(offset)}', 'i 7 10 .mov 64 (.reg .rax) (.mem .r11 0x0)']
    else:
        assert not any(r.startswith(('piece ', 'data ')) for r in supplier)
    statement.write_records(d/'x.statement', supplier)
    statement.write_records(d/'quad.statement', full)
    put(d/'x.proof', xp)
    put(d/'raw.proof', raw)
    return trace(full, positions, arch == 'arm64'), addresses


def expected(tag, arch, fixed, addresses):
    """Insert the two data loads into the call and stack events predicted from the ELF."""
    label = tag+'/'+arch
    if not addresses:
        return [f'closed {label} 0 {fixed}']
    load = f'{4096+32+7}:0'  # Origin, supplier offset, instruction after lea.
    assert fixed.split().count(load) == 2
    lines = []
    for base, addr in addresses.items():
        events = fixed.replace(load, f'{load} {addr}:8')
        lines.extend([f'closed {label} {base} {events}', f'denied {label} {addr} 4'])
    lines.append(f'moved {label} {addresses[8192]} {addresses[12288]}')
    if tag == 'first':
        lines.append('wrong omit 8192 1')
    return lines


def cases(work, snap, tag, arch, original, lines):
    d = snap/tag/arch
    leaf, _, obj, proof = libraries(d)
    audited(d/'x.o', arch, DEMAND, 1)
    result = audited(d/'quad.o', arch, OFFER, 2)
    lines.extend(expected(tag, arch, *decode(d, original, arch, tag)))
    print(tag, arch, result['coverage']['instructions'], 'text', result['coverage']['text_bytes'],
          'object', len(obj), 'proof', len(proof), 'records', len(read(d/'raw.proof')))
    # A shift needs just the header. An addition needs the arithmetic steps.
    other = snap/('sum' if tag == 'shift' else 'shift')/arch
    reason = ('proof says more',)*2 if tag == 'shift' else ('need entail', 'proof ended early')
    for name, binary, cid, wrong in [('x', leaf, DEMAND, OFFER), ('quad', obj, OFFER, DEMAND)]:
        yield recipient(work, arch, binary, cid)
        yield recipient(work, arch, changed(binary, sh_name=0), cid, 'omission')
        yield recipient(work, arch, binary, wrong, 'contract hash mismatch')
        crossed = changed(binary, body=audit.read_proof(other/(name+'.o')))
        yield recipient(work, arch, crossed, cid, (DEP, *reason))
    short = changed(obj, body=proof[:-len(original[2])])
    yield recipient(work, arch, short, OFFER, (NAME, 'no proof section', 'no proof section'))


def contrast(work, snap, original, lines):
    """Compare whole files. The two negative pairs stay in the model study."""
    arch = 'x86_64'
    first = snap/'first'/arch
    reason = DEP, 'proof of arithmetic does not show', 'arithmetic proof does not refute'
    for tag, result in [('zero', 1), ('redirect', 9)]:
        d = snap/tag/arch
        d.mkdir(parents=True)
        leaf = table(tag)
        pair = audit.merge_elf_objects([original[0], leaf], 'x86-64', {DEP: DEP, NAME: NAME},
                                       NAME, contracts()[1].encode())
        for name, binary, cid in [('x', leaf, DEMAND), ('quad', pair, OFFER)]:
            proof = audit.read_proof(first/(name+'.o'))
            trial = audit.append_elf_section(binary, audit.PROOF_SECTION, proof)
            put(d/(name+'.o'), trial)
            yield recipient(work, arch, trial, cid, reason)
        _, addresses = decode(d, original, arch, tag)
        lines.append(f'wrong {tag}/{arch} {addresses[8192]} {result}')
    for name in ('x', 'quad'):
        def blob(tag):
            d = snap/tag/arch
            assert audit.read_proof(d/(name+'.o')) == audit.read_proof(first/(name+'.o'))
            return read(d/(name+'.o'))

        ref = blob('first')
        elf = audit.parse_elf64(ref)
        ro, = elf['by_name']['.rodata']
        rel, = elf['by_name']['.rela.text']
        start = ro['offset']
        pos = rel['offset']+rel['size']-8
        assert blob('other') == ref[:start+8]+b'\x03'+ref[start+9:]
        assert blob('zero') == ref[:start]+b'\0'+ref[start+1:]
        changed = blob('redirect')
        assert changed == ref[:pos]+struct.pack('<q', 4)+ref[pos+8:]
        assert blob('later') == changed[:start+8]+b'\x01'+changed[start+9:]


def receive(callers, out, snap):
    require_assertions()
    sums = stage(out, snap, POSITIVES, PAIRS)
    client = snap/'client'
    snapshot(callers, client)
    lines = []
    for thm in ('required', 'denied', 'second', 'deliver', 'moved'):
        axioms = 'propext' if thm == 'second' else 'propext, Classical.choice, Quot.sound'
        lines.append(f"'DataDelivery.{thm}' depends on axioms: [{axioms}]")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        for arch, choices in POSITIVES.items():
            original = frozen(client/arch, arch)
            lines.append('caller '+arch)
            counts = Counter()
            for tag in choices:
                counts.update(cases(work, snap, tag, arch, original, lines))
            if arch == 'x86_64':
                counts.update(contrast(work, snap, original, lines))
            n = len(choices)
            assert counts == dict(shown=2*n, omission=2*n, binding=2*n, proof=3*n+(4 if arch == 'x86_64' else 0))
            print(arch, 'isolated CLI', dict(counts))
    result = lean_replay('DataDelivery', DEP, NAME, client, snap)
    if result.returncode:
        print(result.stdout, result.stderr, file=sys.stderr)
        result.check_returncode()
    assert result.stdout.splitlines() == lines, result.stdout
    for arch in POSITIVES:
        frozen(client/arch, arch)
    assert all(sha256(read(snap/rel)).hexdigest() == h for rel, h in sums.items())
    return result.stdout


if __name__ == '__main__':
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    _, command, folder, a, b = sys.argv
    callers = Path(folder).resolve()
    with TemporaryDirectory() as tmp:
        staging = Path(tmp)
        if command == 'build':
            out = Path(b).resolve()
            build(callers, Path(a).resolve(), out)
            report = receive(callers, out, staging)
            save(out/'binding.log', report)
            print(report, end='')
        elif command == 'native' and b in TARGET:
            out = Path(a).resolve()
            report = receive(callers, out, staging)
            assert report == read(out/'binding.log').decode()
            native(staging, b, POSITIVES[b])
        else:
            raise SystemExit(__doc__)
