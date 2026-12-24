"""Separate receipt and composition of proof-carrying ELF64 objects.

The envelope is a deterministic Unix ar archive. Each member holds its own
contract and proof. Only the caller-selected orders determine the imports.
No object is executed, no archive path is extracted, and no prover is used.
"""
from pathlib import Path
import struct
import tempfile

import ode_audit as obj
import ode_canon as canon
import ode_exec as exe
import statement
import kdecode
import obj as arm64_obj

MAGIC = b'!<arch>\n'


def _header(i, size):
    # A short System V member name, zero timestamp and ownership, mode 0644.
    name = f'{i}.o/'
    if not 0 < size < 10**10 or len(name) > 16:
        raise ValueError('member does not fit in an ar header')
    return f'{name:16}{0:<12}{0:<6}{0:<6}{644:<8}{size:<10}`\n'.encode('ascii')


def publish(destination, data):
    """Put only a complete checked archive at the destination."""
    path = Path(destination)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        candidate = Path(tmp)/'archive'
        candidate.write_bytes(data)
        candidate.replace(path)


def archive(members):
    data = bytearray(MAGIC)
    for i, member in enumerate(members):
        data.extend(_header(i, len(member)))
        data.extend(member)
        if len(member) % 2:
            data.append(10)
    if data == MAGIC:
        raise ValueError('expected at least one object')
    return bytes(data)


def members(data):
    """Read every member, including its boundary, from one snapshot."""
    at = len(MAGIC)
    if not data.startswith(MAGIC) or at == len(data):
        raise ValueError('expected a nonempty archive of Ode objects')
    result = []
    while at < len(data):
        header = data[at:at+60]
        size = header[48:58].rstrip(b' ')
        if not size.isdigit() or header != _header(len(result), int(size)):
            raise ValueError(f'invalid ar member header at byte {at}')
        at += 60
        end = at + int(size)
        if end > len(data) or (end % 2 and data[end:end+1] != b'\n'):
            raise ValueError(f'incomplete ar member at byte {at}')
        result.append(data[at:end])
        at = end + end % 2
    return result


def orders(directory):
    """The order is an exact set of canonical, content-addressed Accord contracts
    (either a directory of `<contract ID>.acc` files or a single .acc file)."""
    root = Path(directory)
    if root.is_file():
        files = [root]
    elif root.is_dir():
        files = sorted(root.iterdir())
    else:
        raise ValueError('a library order is a directory of <contract ID>.acc files or one .acc file')
    result = {}
    for p in files:
        if not p.is_file() or p is not root and not canon.HASH_ACC_RE.fullmatch(p.name):
            raise ValueError(f'expected only hash-named .acc files, found {p.name}')
        content = p.read_bytes()
        cid = canon.blake3_b32(content)
        canon.check_acc_filename(p, cid)
        if not canon.is_canonical(content.decode('utf-8')):
            raise ValueError(f'not a canonical contract: {p.name}')
        result[canon.accord_symbol(cid)] = content
    if not result:
        raise ValueError('the library order has no contracts')
    return result


def join(objects, out, *, verifier='both'):
    """One object from several: the function of the first, with the functions of the others inside it.

    Each of the others keeps a contract that one of them requires. The result is what `pack` would have written had all of
    them been in one file, but no proof is searched for. It requires nothing, and is audited as any object is.
    """
    import ode_lib
    given = {}
    for raw in objects:
        name = canon.accord_symbol(canon.blake3_b32(_contract(obj.parse_elf64(raw))))
        if name in given:
            raise ValueError(f'two objects keep the contract {name.removeprefix("accord_")}')
        given[name] = raw
    first = next(iter(given))
    parts, definitions = {}, []

    def visit(name, path):
        if name in path:
            ring = ' -> '.join(n.removeprefix('accord_') for n in [*path[path.index(name):], name])
            raise ValueError(f'these contracts rely on each other, so nothing shows that a call ever ends: {ring}')
        if name in parts:
            return
        if name not in given:
            raise ValueError(f'no object keeps the contract {name.removeprefix("accord_")}, which '
                             f'{path[-1].removeprefix("accord_")} requires')
        for other in obj.needed(obj.parse_elf64(given[name])):
            visit(other, [*path, name])
        done = {n: p['provides'] for n, p in parts.items()}
        parts[name] = ode_lib.part(given[name], f'p{len(parts)}', done, '\n\n'.join(definitions))
        definitions.extend(parts[name]['definitions'])

    visit(first, [])
    if extra := given.keys() - parts.keys():
        raise ValueError('nothing requires the contract ' + ', '.join(sorted(n.removeprefix('accord_') for n in extra)))
    spec = '\n\n'.join([*definitions, *(c for p in parts.values() for c in p['contracts'])])
    order = [n for p in parts.values() for n in p['order']]
    return obj.pack_bundle([p['elf'] for p in parts.values()], order, order[-1], spec, out, verifier=verifier)


def _contract(elf):
    sections = elf['by_name'].get(obj.CONTRACT_SECTION, [])
    if len(sections) != 1 or sections[0]['flags'] or sections[0]['type'] != obj.SHT_PROGBITS:
        raise ValueError(f'expected exactly one non-allocated {obj.CONTRACT_SECTION}')
    return sections[0]['body']


def local_text(data, entry):
    """Text and entry offset for a library member with only local calls.
    Use the very bytes accepted by audit; placement is not verification.
    No other section contributes to the image.
    """
    elf = obj.parse_elf64(data)
    if entry != canon.accord_symbol(canon.blake3_b32(_contract(elf))):
        raise ValueError('entry differs from the contract symbol')
    section, = elf['by_name']['.text']
    if (section['type'], section['flags']) != (obj.SHT_PROGBITS, obj.SHF_ALLOC | obj.SHF_EXECINSTR):
        raise ValueError('expected executable text without other flags')
    code = bytearray(section['body'])
    symbols = elf['symbols']
    exports = [s for s in symbols if s['bind'] != obj.STB_LOCAL]
    if (len(exports) != 1 or exports[0]['name'] != entry or exports[0]['bind'] != obj.STB_GLOBAL
            or exports[0]['type'] != obj.STT_FUNC or exports[0]['shndx'] != section['idx']
            or not exports[0]['size'] or exports[0]['value'] + exports[0]['size'] > len(code)):
        raise ValueError('expected one global entry in text')
    fields = set()
    for s in elf['sections']:
        if s['flags'] & obj.SHF_ALLOC and s['idx'] != section['idx']:
            raise ValueError('only text can contribute to a local image')
        if s['type'] not in (obj.SHT_REL, obj.SHT_RELA):
            continue
        if (s['type'] != obj.SHT_RELA or s['info'] != section['idx'] or s['link'] != elf['symtab_idx']
                or s['entsize'] != 24 or s['size'] % 24):
            raise ValueError('expected only explicit call relocations in text')
        for off, info, addend in struct.iter_unpack('<QQq', s['body']):
            index, kind = divmod(info, 1 << 32)
            if not 0 < index < len(symbols) or not fields.isdisjoint(range(off, off+4)):
                raise ValueError('expected a distinct call site and a function symbol')
            fields.update(range(off, off+4))
            fn = symbols[index]
            if (fn['shndx'] != section['idx'] or fn['bind'] != obj.STB_LOCAL
                    or fn['type'] != obj.STT_FUNC or not fn['size'] or fn['value'] + fn['size'] > len(code)):
                raise ValueError('expected a local call to a function in text')
            exe.place_call(code, elf['target'], off, kind, addend, fn['value'])
    return bytes(code), exports[0]['value']


def entry_code(path, target):
    """Decode a relocatable entry spanning the entire text section, including
    both exit paths. A Linux entry does not end at a return instruction.
    """
    try:
        if target == 'arm64':
            return arm64_obj.read_with_needs(path, '_start')
        elf = kdecode.Elf(path)
        text = elf.bytes_of('.text')
        relocs = kdecode.Named(elf)
        rows, pc = [], 0
        while pc < len(text):
            n, ins, need = kdecode.decode_with_need(text, pc, relocs, b'', 0, 0, 0, sym_size=len(text))
            rows.append((pc, pc + n, ins, need))
            pc += n
        if pc != len(text) or set(relocs.table) != relocs.consumed:
            raise ValueError('entry instructions and call relocations must cover the same code')
        return rows
    except (kdecode.Stop, arm64_obj.Stop) as exc:
        raise ValueError(f'cannot decode _start: {exc}') from exc


def _entry(data, path, imports, order):
    """One entry only. Every import has a real call relocation, and vice versa."""
    elf = obj.parse_elf64(data)
    sections = elf['by_name']
    types = {'.text': (1, 6), '.note.GNU-stack': (1, 0), '.rela.text': (4, 64),
             '.symtab': (2, 0), '.strtab': (3, 0), '.shstrtab': (3, 0),
             obj.CONTRACT_SECTION: (1, 0), obj.PROOF_SECTION: (1, 0)}
    if (len(elf['sections']) != 1 + len(types) or sections.keys() != types.keys()
            or any((sections[k][0]['type'], sections[k][0]['flags']) != v for k, v in types.items())):
        raise ValueError('expected just entry code, call relocations, ELF tables, contract and proof')
    embedded = _contract(elf)
    if embedded != order:
        raise ValueError('runner does not embed the chosen executable contract')
    proof = obj.embedded_proof(elf)
    if not proof.startswith(b'for _start\n'):
        raise ValueError('expected the embedded proof of _start')
    text = sections['.text'][0]
    rel = sections['.rela.text'][0]
    if (not text['size'] or rel['info'] != text['idx'] or rel['link'] != elf['symtab_idx']
            or rel['entsize'] != 24 or rel['size'] % 24):
        raise ValueError('invalid runner text or call relocations')
    syms = elf['symbols']
    actual = [(s['name'], s['bind'], s['type'], s['shndx'], s['value'], s['size']) for s in syms]
    expected = [('', 0, 0, 0, 0, 0), ('_start', 1, 2, text['idx'], 0, text['size'])]
    expected.extend((n, 1, 0, 0, 0, 0) for n in imports)
    if not actual or actual[0] != expected[0] or sorted(actual) != sorted(expected):
        raise ValueError('runner symbols differ from the required contracts')
    calls = set()
    kind, add = (obj.R_AARCH64_CALL26, 0) if elf['target'] == 'arm64' else (obj.R_X86_64_PLT32, -4)
    for off, info, addend in struct.iter_unpack('<QQq', rel['body']):
        sid = info >> 32
        if (off+4 > text['size'] or (info & 0xffffffff, addend) != (kind, add)
                or sid >= len(syms) or syms[sid]['name'] not in imports):
            raise ValueError('expected a direct call to a required contract')
        calls.add(syms[sid]['name'])
    if calls != set(imports):
        raise ValueError('required contracts differ from the runner calls')
    path.write_bytes(data)
    rows = entry_code(str(path), elf['target'])
    return elf['target'], rows, embedded, proof


def _runner(root, data, order, needs, local, paths, verifier, report):
    """Derive every assumed clause from the order, not from the runner.
    Local functions still require their actual proofs under the shared definitions.
    """
    interfaces = dict(needs)
    for name, raw in local.items():
        if name in needs:
            raise ValueError('a runner may not provide one of its own imports')
        interfaces[name] = _contract(obj.parse_elf64(raw))
    target, rows, embedded, proof = _entry(data, root/'entry.o', interfaces, order)
    _target(report, target)
    buyer = order.decode('utf-8')
    defs, names = exe._extract_carol_defs_ode2(buyer)
    chunks, records, bodies, assumed = [defs], [], [], {}
    for i, (symbol, contract) in enumerate(interfaces.items()):
        text = contract.decode('utf-8')
        rename, private = obj.match_definitions(text, buyer, f'lib{i}')
        if symbol in needs:
            assumed[symbol] = (text, rename)        # each verifier reads this contract itself
            continue
        decls, mapping = exe._build_lib_ode2_chunks(text, '', symbol, {}, rename, private, i)
        chunks.extend(decls)
        pf = obj.embedded_proof(obj.parse_elf64(local[symbol]))
        if obj.split_proof_bundle(pf)[0] is not None:
            raise ValueError('a runner-local object must contain one function')
        records.append(exe._rewrite_proof_sections(pf.decode('utf-8'), {}, mapping) + '\n')
        bodies.append((str(paths[symbol]), symbol))
    spec = '\n\n'.join(chunks)
    for name in local:
        if canon.canonicalize(spec, name)['canonical'].encode() != interfaces[name]:
            raise ValueError(f'contract changed during binding: {name}')
    job = statement.for_verifiers(statement.statement(spec, bodies, assumed=assumed, target=target))
    job = [s for s in job if not (s.startswith('def ') and s.split()[1] in names)]
    job.extend(exe.entry_lines(target, rows))
    checks = exe.replay_entry(root, target, order, embedded, job, ''.join(records).encode()+proof,
                              verifier, assumed=assumed)
    report.update(contract_b32=canon.blake3_b32(order), requires=[s.removeprefix('accord_') for s in assumed],
                  verifiers=checks, entry_instructions=len(rows), entry_proof_bytes=len(proof))
    for name, r in checks.items():
        if not r['ok']:
            report['errors'].append(f"{name}: {r['output']}")
    return rows


def _target(report, target):
    if report.setdefault('target', target) != target:
        raise ValueError('members for different machines in the same archive')


def _check(data, needs, order, verifier):
    """Return reports and the exact snapshots the linker may use. A successful
    conditional replay does not constitute a complete executable verdict.
    """
    is_runner = order is not None
    report = dict(kind='runner' if is_runner else 'library', binary_b32=canon.blake3_b32(data),
                  verdict='refused', members=[], errors=[])
    units, entry, rows = {}, None, None
    try:
        if not needs:
            raise ValueError('expected the customer’s library contracts')
        objects = members(data)
        if is_runner:
            entry = objects.pop(0)
        # Match the entire delivery before replaying any proofs. A missing
        # or repeated order is a property of the set, not of its last proof.
        for raw in objects:
            elf = obj.parse_elf64(raw)
            _target(report, elf['target'])
            content = _contract(elf)
            cid = canon.blake3_b32(content)
            name = canon.accord_symbol(cid)
            if name in units:
                raise ValueError(f'duplicate contract: {cid}')
            if not is_runner and needs.get(name) != content:
                raise ValueError(f'library member differs from the chosen contracts: {cid}')
            units[name] = raw
        if not is_runner and needs.keys() != units.keys():
            raise ValueError('missing library contracts: ' + ', '.join(sorted(needs.keys() - units.keys())))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = {}
            for i, (name, raw) in enumerate(units.items()):
                cid = name.removeprefix('accord_')
                path = root/f'{i}.o'
                path.write_bytes(raw)
                r = obj.audit_binary(str(path), expect_contract=cid, verifier=verifier)
                if r['verdict'] != 'shown':
                    report['verifiers'] = r.get('verifiers', {})
                    raise ValueError(f"member {i}: " + '; '.join(r['errors']))
                report['members'].append({k:r[k] for k in ('binary_b32','contract_b32','coverage','verifiers','obligations')})
                paths[name] = path
            if is_runner:
                rows = _runner(root, entry, order, needs, units, paths, verifier, report)
    except (ValueError, OSError, SystemExit) as exc:
        report['errors'].append(str(exc))
    if not report['errors']:
        report['verdict'] = None if is_runner else 'shown'
    return report, units, entry, rows


def audit(data, needs, order=None, *, verifier='both'):
    return _check(data, needs, order, verifier)[0]


def link(library, runner, needs, order, output, *, verifier='both'):
    """Check both deliveries and re-verify the complete, settled executable."""
    a, supplied, _, _ = _check(library, needs, None, verifier)
    if a['verdict'] != 'shown':
        raise ValueError('library: ' + '; '.join(a['errors']))
    b, local, start, rows = _check(runner, needs, order, verifier)
    if b['verdict'] is not None or not b.get('requires'):
        raise ValueError('runner: ' + '; '.join(b['errors']))
    if a['target'] != b['target']:
        raise ValueError('library and runner target different machines')
    # Use the same definition namespaces as in the early proof, regardless
    # of the supplier's choice of member order, filenames or function names.
    parts = [(name, supplied[name]) for name in needs] + list(local.items())
    return exe.link_executable(parts, start, order, a['target'], entry_rows=rows,
                               out_path=output, verifier=verifier)
