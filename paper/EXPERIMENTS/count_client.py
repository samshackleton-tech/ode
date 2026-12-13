"""Prepare the BLAKE3 unit counters before any index supplier is available.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_client.py REFERENCE NEW_DIRECTORY

REFERENCE is the selected c2sp/BLAKE3 directory. Build SoundTop, odeprove,
odespec and both verifiers first. Only the caller is submitted for proof.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from bit_client import manifest
import blake_stream
from contract_evidence import CORE, HERE, audit, lean_replay, ode_canon, read, require_assertions, save, statement
from contract_first import compile_caller, decode, files, incomplete, obligations, prove_caller, relocations
from delivery import put

PLAN = '721802696be6f95a38507e2b186d9612d9e9189ebd637a6e7ec740acbc98217e'
FROZEN = '2d40e20767cd4f380e12ea6b17731767b72a2e381abce61a0558ba134d7fda2d'
ALL = '6458b126aad316390c8d76c0ab95baf70fab489538eaf01359f1b3599719c9c2'
ARCHES = ('x86_64', 'arm64')
# Index contract, count contract. The same two promises serve both targets.
IDS = {
    64: ('amrzltswjp2npzrim3a4bvtjamsu2a3i5fvbbxrlids6qiys243q',
         'nczo5ed2a5ddnmtbvumpbh7c4ybg6w5mu3ge4oxp4a2osqgiyxdq'),
    1024: ('3hxrzge7hefczw56lcacl7wq3r4j7mnoqdgtgb27kpiupdhkxo7a',
           'kevlcaqifccouqank7jshn44jgfddrdmaozpvpgem6rvlp7nhlhq'),
}
SOURCE = '''use locate = "{supplier}"

extern "C" fn units(n: u64) -> u64
    ensures result == (if n == 0 {{ 1 }} else {{ (n + {bias}) >> {shift} }})
    stack(16)
{{
    let one: u64 = 1
    let safe: u64 = select(n == 0, one, n)
    let i: u64 = safe - 1
    let q: u64 = locate.entry(i)
    return q + 1
}}
'''


def prepare(reference):
    """Build the selected Lean definitions beside the machine proofs."""
    require_assertions()
    with TemporaryDirectory() as tmp:
        ref = Path(tmp)
        blake_stream.select(reference, ref)
        assert read(ref/'lean-toolchain') == read(CORE/'lean-toolchain')
        for name in ('Blake3', 'Theorems'):
            blake_stream.build(CORE, name, ref)
    for name in ('BlakeClient', 'BlakeTree', 'BlakeFeed', 'BlakeCount', 'Selected', 'ContractFirst',
                 'Substitution', 'ReductionMeaning', 'HelperDelivery', 'Partners', 'BitClient', 'BitPromise'):
        blake_stream.build(CORE, name)


def names(d):
    return tuple(ode_canon.ode_symbol(cid) for cid in IDS[d])


def contracts():
    require_assertions()
    plan = read(HERE/'prereg-blake-count.md')
    assert sha256(plan).hexdigest() == PLAN
    rows = re.findall(r'^\| ([0-9,]+) \| `([^`]+)` \| `([^`]+)` \|$', plan.decode(), re.M)

    def promise(arg, expr, stack):
        rhs = re.sub(r'\b[ni]\b', 'a0', expr)
        src = (f'contract (a0: {arg}) -> u64 {{\n'
               f'    ensures result == {rhs}\n    stack({stack})\n}}\n')
        return ode_canon.canonicalize(src)['canonical']

    texts = {}
    for width, index, result in rows:
        d = int(width.replace(',', ''))
        assert d not in texts
        texts[d] = promise('u64<0..18446744073709551615>', index, 0), promise('u64', result, 16)
    assert {d: tuple(ode_canon.blake3_b32(c.encode()) for c in pair)
            for d, pair in texts.items()} == IDS
    return texts


def pin(folder, copy=None):
    """The open object, statement and caller section suffice for later replay."""
    require_assertions()
    paths = [p for arch in ARCHES for d in IDS for p in files(folder/arch/str(d))]
    digest = manifest(folder, paths)
    assert digest == FROZEN, digest
    if copy is not None:
        for path in paths:
            dest = copy/path.relative_to(folder)
            dest.parent.mkdir(parents=True, exist_ok=True)
            put(dest, read(path))
        pin(copy)
    return paths


def decode_caller(obj, arch, d, texts):
    dep, name = names(d)
    need, offer = texts[d]
    bound = ode_canon.bind_symbol(need, dep)+'\n'+ode_canon.bind_symbol(offer, name)
    assert not statement.definitions(bound)
    spec = statement.ode.Spec(bound)
    rows = decode(obj, arch, name, (dep,))
    return spec, rows, obligations(spec, rows, arch, (dep, name))


def inspect(folder):
    pin(folder)
    texts = contracts()
    for arch in ARCHES:
        code = []
        for d in IDS:
            obj, st, proof = files(folder/arch/str(d))
            _, rows, obligation = decode_caller(obj, arch, d, texts)
            assert obligation.encode() == read(st)
            elf = audit.parse_elf64(read(obj))
            part, = elf['by_name']['.text']
            note, = elf['by_name']['.ode.ocl']
            assert note['body'] == texts[d][1].encode() and not elf['by_name'].get('.rodata')
            code.append(part['body'])
            dep, _ = names(d)
            assert relocations(elf) == ([(32, 283, 0, dep)] if arch == 'arm64' else [(30, 4, -4, dep)])
            print(arch, d, len(rows), len(code[-1]), len(read(obj)), len(read(proof)))
            incomplete(obj, st, proof, IDS[d][1], dep)
        assert code[0] == code[1]


def replay(folder):
    pin(folder)
    reply = lean_replay('CountClient', folder, *(name for d in IDS for name in names(d)))
    if reply.returncode:
        print(reply.stdout, reply.stderr, file=sys.stderr)
        reply.check_returncode()
    results = ('requested', 'appropriate', 'promised', 'value', 'domain', 'answer',
               'available', 'common', 'forTree', 'forStream', 'conditional')
    expected = [f"'CountClient.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in results]
    expected.extend(['conditional x86_64 13 13 9 9', 'conditional arm64 14 14 9 9'])
    assert reply.stdout.splitlines() == expected, reply.stdout
    pin(folder)
    return reply.stdout


def build(folder):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    texts = contracts()
    folder.mkdir(parents=True)
    for d, (need, offer) in texts.items():
        for cid, text in zip(IDS[d], (need, offer), strict=True):
            save(folder/(cid+'.ocl'), text)
        src = folder/f'{d}.ode'
        save(src, SOURCE.format(supplier=IDS[d][0], bias=d-1, shift=d.bit_length()-1))
        for arch in ARCHES:
            dest = folder/arch/str(d)
            dest.mkdir(parents=True)
            obj, st, pf = files(dest)
            put(obj, compile_caller(src, arch, [need], offer))
            spec, _, obligation = decode_caller(obj, arch, d, texts)
            save(st, obligation)
            lines, queries, _ = prove_caller(names(d)[1], spec, arch, st, pf)
            print(arch, d, 'requests', queries, 'groups', lines.count('q'))
    inspect(folder)
    print(replay(folder), end='')
    paths = [p for p in folder.rglob('*') if p.is_file()]
    digest = manifest(folder, paths)
    assert digest == ALL, digest
    print('all', len(paths), digest)


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    prepare(Path(sys.argv[1]))
    build(Path(sys.argv[2]).resolve())
