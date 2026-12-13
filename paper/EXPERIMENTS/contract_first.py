"""Build and verify the conditional caller. There is no supplier input.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/contract_first.py NEW_DIRECTORY

Build the ordinary tools and SoundTop first. Only this experiment maps a
use of a contract ID to its C signature. The ordinary audit requires a
complete object and must refuse this intermediate one.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from contract_evidence import (HERE, audit, lean_replay, ode_canon, odec, ode_unified,
                               pinned_parts, prove, read, require_assertions, save, statement)
import ode2_lower
import ode2_parse
import ode2_proto
import ode2_type

DEMAND = 'm2pf5kqrovvvqrmfpo3hi3vhatghbm3beexakcraaomkuh44qksq'
OFFER = 'oprokuudsvfdq7btjfwwy46vsixxcbfbgl5bnbppomxjdqmvnvfa'
DEP = ode_canon.ode_symbol(DEMAND)
NAME = ode_canon.ode_symbol(OFFER)
SOURCE = f'''use d = "{DEMAND}"

extern "C" fn quadruple(x: u64<0..4611686018427387904>) -> u64
    ensures result == 4 * x
    stack(16)
{{
    let y: u64 = d.entry(x)
    let z: u64 = d.entry(y)
    return z
}}
'''

# SHA-256 of the object, decoded obligations and caller certificate, in order.
FROZEN = {
    'x86_64': ('bec20d80860ef7bc78c324154a881f41863229e1aa11d4af47c0f75f2facdf37',
               '7a53b053842d5cc05cc6990d6e3fb2ab9643b50fc4c7a8e48e0ef005fe46b5e6',
               '9ea8bf898a6eb29228cdd9cecff8af1f1e91141e3ca6c820dbe177228da8482b'),
    'arm64': ('b0d0e17ac388d2aef46f22211d5603477583cd9d33e95f2229e908f4cc66ed4e',
              'fdbdf542f746a4ecc2b7a0548732914a460856e62b232470273e24f009c87926',
              'c1faa6ccb8e251b54a0fd9f0003b5dc258ee63a063232aaf7b1702a523952682'),
}


def contracts():
    plan = read(HERE/'prereg-contract-first.md').decode()
    need, offer = re.findall(r'```ocl\n(.*?)```', plan, re.S)
    for text, cid in ((need, DEMAND), (offer, OFFER)):
        assert ode_canon.is_canonical(text) and ode_canon.blake3_b32(text.encode()) == cid
    return need, offer


def compile_caller(path, arch, needs, offer):
    """Supply only the imported scalar signatures to the ordinary lowering passes."""
    require_assertions()
    src = str(path)
    module = ode2_parse.parse_ode2(read(path).decode(), src=src)
    fn, = module.items
    assert fn.extern_abi == 'C'
    aliases, signatures = {}, []
    for dep, need in zip(module.uses, needs, strict=True):
        assert ode_canon.is_canonical(need) and dep.target == ode_canon.blake3_b32(need.encode())
        assert dep.alias not in aliases
        decl, = ode2_parse.parse_ode2(need).items
        arg, = decl.params
        assert arg.ty.base.name == decl.ret.ty.base.name == 'u64' and decl.calling is None
        symbol = ode_canon.ode_symbol(dep.target)
        aliases[dep.alias] = {'entry': symbol}
        signatures.append(dict(name=symbol, extern_c=True, hl_params=[(arg.name, arg.ty.base.name)],
                               ocl_ret=' -> u64', impls={}))
    own = ode_unified._rewrite_item_names(fn, '', aliases, {fn.name: fn.name})
    local = ode2_parse.FileAst(uses=[], items=[own], src=src)
    ast, maps = ode2_proto.stage_file(local, target=arch)
    typed = ode2_type.check_module(ast, mod_maps=maps)
    bundle = ode2_lower.DirectLowerer(typed).lower()
    entry, = bundle['fns']
    assert not bundle['ocl_decls']
    ode_unified._lower_all_hl([*signatures, entry], src, c_abi_fn=fn.name,
                              file_consts=bundle['consts'], root_names={fn.name})
    parsed = dict(fns=[entry], fns_by_name={fn.name: entry}, spec_defs=[])
    text, symbol = ode_unified.extract_spec(parsed, target_key=arch, fn_name=fn.name, src=src)
    assert ode_canon.canonicalize(text, contract_name=symbol)['canonical'] == offer
    name = ode_canon.ode_symbol(ode_canon.blake3_b32(offer.encode()))
    unit = odec.compile_info(src, fn.name, symbol=name, target=arch, parsed=parsed)
    assert unit['places'] == {name: ''}
    return audit.append_elf_section(unit['elf'], '.ode.ocl', offer.encode())


def relocations(elf):
    section, = elf['by_name']['.rela.text']
    text, = elf['by_name']['.text']
    assert section['type'] == 4 and section['entsize'] == 24
    assert section['info'] == text['idx'] and section['link'] == elf['symtab_idx']
    return [(offset, info & 0xffffffff, addend, elf['symbols'][info >> 32]['name'])
            for offset, info, addend in struct.iter_unpack('<QQq', section['body'])]


def decode(obj, arch, name=NAME, targets=(DEP, DEP)):
    elf = audit.parse_elf64(read(obj))
    arm = arch == 'arm64'
    assert elf['target'] == ('arm64' if arm else 'x86-64')
    text, = elf['by_name']['.text']
    _, entry, *deps = elf['symbols']
    assert (entry['name'], entry['shndx'], entry['bind'], entry['type']) == (name, text['idx'], 1, 2)
    assert entry['value'] == 0 and entry['size'] == text['size']
    assert sorted(d['name'] for d in deps) == sorted(set(targets))
    assert all((d['shndx'], d['bind'], d['size'], d['value']) == (0, 1, 0, 0) for d in deps)
    if arm:
        rows = statement.arm64_obj.read_with_needs(str(obj), name)
    else:
        rows, data = statement.kdecode.read_with_needs(str(obj), name, 0, 0)
        assert not data
    cursor, calls = 0, []
    op = '.bl ' if arm else '.call '
    for pc, end, ins, _ in rows:
        assert cursor == pc < end
        cursor = end
        if ins.startswith(op):
            target = ins[len(op):]
            calls.append((pc, 283, 0, target) if arm else (pc+1, 4, -4, target))
    assert cursor == text['size'] and calls == relocations(elf)
    assert tuple(row[3] for row in calls) == tuple(targets)
    return rows


def obligations(spec, rows, arch, order=(DEP, NAME)):
    # Only the final declaration has code. The full audit requires every body.
    out = []
    for symbol in order:
        out.append('fn ' + symbol)
        if arch == 'arm64':
            out.append('machine arm64')
        if symbol == order[-1]:
            for pc, end, ins, need in rows:
                feature = f'needs={need} ' if need else ''
                out.append(f'i {pc} {end} {feature}{ins}')
        out.extend(statement.contract_lines(spec.contracts[symbol], symbol, is_arm64=arch == 'arm64'))
    return '\n'.join(map(statement.one_line, out)) + '\n'


def files(directory):
    return tuple(directory/('caller.' + suffix) for suffix in ('o', 'statement', 'proof'))


def frozen(directory, arch):
    require_assertions()
    obj, st, _ = files(directory)
    library, decoded = read(obj), read(st)
    original, proof = pinned_parts(library)
    digests = tuple(sha256(data).hexdigest() for data in (original, decoded, proof))
    assert digests == FROZEN[arch], digests
    return library, decoded, proof


def stage(root, arch, folder):
    """Derive the private Lean job from the pinned conditional object."""
    contents = frozen(root/arch, arch)
    directory = folder/arch
    directory.mkdir(parents=True)
    for path, data in zip(files(directory), contents, strict=True):
        with path.open('xb') as f:
            f.write(data)
    return contents


def incomplete(obj, st, pf, expected=OFFER, dep=DEP):
    require_assertions()
    result = audit.audit_binary(str(obj), expect_contract=expected, verifier='both')
    error, = result['errors']
    assert result['contract_b32'] == expected and result['symbol'] == ode_canon.ode_symbol(expected)
    assert result['verdict'] != 'shown' and not result.get('verifiers')
    assert error.startswith('binary has external ') and error.endswith(str([dep])), error
    # Also try both standalone whole-program tools on the raw job. Each
    # must stop at the dependency, before accepting the caller.
    for cmd in ([prove.EXE], audit._find_verify2()):
        result = subprocess.run([*cmd, statement.table_for(str(st)), str(st), str(pf)],
                                capture_output=True, text=True)
        reason = (result.stdout + result.stderr).strip()
        assert result.returncode == 1 and reason.startswith('refused:') and dep in reason, reason
        print(reason)


def prove_caller(name, spec, arch, st, pf):
    """Prove the caller alone, given the declarations in the statement."""
    require_assertions()
    regs = prove.REGISTERS_ARM if arch == 'arm64' else prove.REGISTERS
    history = []
    lines, queries, count = prove._prove_one_function(
        name, '', str(st), str(pf), [], [], [True, False], spec, prove.sequences(spec), {}, regs,
        history=history)
    assert [s for s in lines if s.startswith('for ')] == ['for ' + name]
    assert count == len(lines)-1 and queries == sum(h['queries'] for h in history)
    statement.write_records(pf, lines)
    return lines, queries, history


def build(out, arch, need, offer):
    directory = out/arch
    directory.mkdir()
    obj, st, _ = files(directory)
    bound = ode_canon.bind_symbol(need, DEP) + '\n' + ode_canon.bind_symbol(offer, NAME)
    spec = statement.ode.Spec(bound)
    assert not statement.definitions(bound)
    c = spec.contracts[DEP]
    assert c['stack'] == 0 and not c['needs'] and c['calling'] is None
    original = compile_caller(out/'caller.ode', arch, [need], offer)
    with TemporaryDirectory() as td:
        unit, _, pf = files(Path(td))
        with unit.open('xb') as f:
            f.write(original)
        rows = decode(unit, arch)
        save(st, obligations(spec, rows, arch))
        lines, queries, history = prove_caller(NAME, spec, arch, st, pf)
        with obj.open('xb') as f:
            f.write(audit.append_elf_section(original, audit.PROOF_SECTION, read(pf)))
        assert decode(obj, arch) == rows
        incomplete(obj, st, pf)
    save(directory/'search.json', json.dumps(history, indent=2)+'\n')
    binary, decoded, proof = frozen(directory, arch)
    print(arch, len(rows), rows[-1][1], len(binary), len(decoded), len(proof), queries)
    return len(rows), lines.count('q')


def run(out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    out.mkdir(parents=True)
    need, offer = contracts()
    save(out/(DEMAND+'.ocl'), need)
    save(out/(OFFER+'.ocl'), offer)
    save(out/'caller.ode', SOURCE)
    expected = [f"'ContractFirst.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in ('twice', 'four', 'boundary', 'caller')]
    for arch in FROZEN:
        count, items = build(out, arch, need, offer)
        expected.append(f'conditional {NAME} on {DEP} {count} {items}')
        for tag in ('absent', 'other-name', 'stack', 'wide', 'premise', 'row', 'short'):
            expected.append('control ' + tag)
        expected.append('controls contracts and binding')
    with TemporaryDirectory() as td:
        work = Path(td)
        for arch in FROZEN:
            stage(out, arch, work)
        run = lean_replay('ContractFirst', DEP, NAME, work/'x86_64', work/'arm64')
    save(out/'conditional.log', run.stdout)
    run.check_returncode()
    assert run.stdout.splitlines() == expected, run.stdout
    for arch in FROZEN:
        frozen(out/arch, arch)
    print('Both caller proofs are conditional on', DEP)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: contract_first.py NEW_DIRECTORY')
    run(Path(sys.argv[1]).resolve())
