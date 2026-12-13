"""Replay the same objects and certificates through three contract translations.

    python3 paper/EXPERIMENTS/word_scalars.py NEW_DIRECTORY

Run from the study revision after building the ordinary tools. Only A is
Ode's reader. N and P are measurements in separate temporary directories.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from contract_evidence import (HERE, ROOT, audit, compile_object, ode_canon, pinned_parts,
                               prove, read, require_assertions, save, statement, text as code_bytes)
import ode2_ocl

TARGETS = ('x86_64', 'arm64')
READERS = ('A', 'N', 'P')
ARRAY = 'x: &mut [u32; 4] ~> [u32; 4]'
WORDS = '[x[0], x[1], x[2], x[3]]'
HALVES = '[lo(t), hi(t), 0, 0]'


def sources():
    start, = re.findall(r'`{3}ode\n(.*?)`{3}', read(HERE/'prereg-word-scalars.md').decode(), re.S)
    assert sha256(start.encode()).hexdigest() == 'd37450407f586552128eddadc8869d907a1fb6a5a0c49f624be028b50032f071'
    refined = start.replace('a: u64, b: u64', 'a: u64<0..5>, b: u64<0..6>')
    yield 'bound', 'asks', start
    yield 'bound', 'range', refined.replace('    requires a < 5, b < 6\n', '')
    yield 'bound', 'narrow', start.replace('u64', 'u32')
    for fn in ('copy', 'halves', 'mixed', 'scalar'):
        for variant in ('plain', 'asks', 'range'):
            if variant == 'plain' and fn in ('mixed', 'scalar'):
                continue
            ty = 'u64<1..5>' if variant == 'range' else 'u64'
            cond = '    requires t >= 1, t < 5\n' if variant == 'asks' else ''
            if fn == 'scalar':
                yield fn, variant, (f'extern "C" fn scalar(t: {ty}) -> u64\n'
                                    f'{cond}    ensures result == t stack(0)\n{{ return t }}\n')
                continue
            if fn == 'copy':
                formal, arg, result, v = 'x: &[u32; 4]', 'old(x)', WORDS, 'x.u32x4(0)'
            else:
                formal, arg, result, v = 't: u64', 't', HALVES, 'u64_to_vec(t)'
                if fn == 'mixed':
                    result = 'if t < 5 { ' + result + ' } else { [0, 0, 0, 0] }'
            body = f'''spec fn expected({formal}) -> [u32; 4] {{ {result} }}
extern "C" fn {fn}({ARRAY}, t: {ty})
{cond}    ensures x == expected({arg}) stack(0)
{{
    let v: u32x4 = {v}
    x.u32x4(0) := v
}}
'''
            yield fn, variant, body
            if fn == 'halves' and variant == 'plain':
                yield fn, 'reverse', body.replace('lo(t), hi(t)', 'hi(t), lo(t)')


def freeze(where):
    where.mkdir(parents=True)
    data = {}
    for fn, shape, body in sources():
        label = f'{fn}-{shape}'
        f = where/(label+'.ode')
        assert not f.exists()
        save(f, body)
        data[label] = {'sha': sha256(body.encode()).hexdigest()}
        for arch in TARGETS:
            expected = ode_canon.canonicalize_file(str(f), fn, arch)
            cid, contract = expected['contract_id'], expected['canonical']
            assert cid == ode_canon.blake3_b32(contract.encode())
            data[label][arch] = cid
            dst = where/(cid+'.ocl')
            if not dst.exists():
                save(dst, contract)
            assert read(dst) == contract.encode()
    snapshot = json.dumps(data, sort_keys=True, indent=2)+'\n'
    save(where/'frozen.json', snapshot)
    return sha256(snapshot.encode()).hexdigest()


MODULE = 'lang/ode2_ocl.py'
READER = '3eab6c007dbcb238ffd381c380ccf9b02e0c14bb88b89d9be385a493246460d2'
HASHES = {'A': READER,
          'N': 'ce7741f288f8bbbf76743444c71ebc5ae7a92557e070d418ec863dcd2159cd2c',
          'P': '93bc73a349b6159ce53fd7b0371dd882c01f39122ac88af29d55981c5d0471e7'}
FROZEN = 'f143ed23ce91c2700fc9fa8dfb29b3007c21c494b7f57cfa5a30cf9ceec4fa89'


def translation(mode):
    old = read(ROOT/MODULE)
    assert sha256(old).hexdigest() == READER and mode in READERS
    text = old.decode()
    if mode == 'A':
        return text
    branch = '''            if word_mode and isinstance(b, IntType) and b.name == "u64":
                args.append((p.name, "counter"))
            else:
                args.append((p.name, "number"))
                _emit_scalar_req_tuples(p.name, p.ty, consts, asks)'''
    assert text.count(branch) == 1
    text = text.replace(branch, '''            args.append((p.name, "number"))
            _emit_scalar_req_tuples(p.name, p.ty, consts, asks)''')
    if mode == 'P':
        old = '                return ("call", nm, [a0])'
        assert text.count(old) == 1
        text = text.replace(old, '''                if word_mode:
                    a0 = ("call", "counter", [a0])
''' + old)
    return text


def cases(out):
    raw = read(out/'inputs/frozen.json')
    assert sha256(raw).hexdigest() == FROZEN
    for label, row in json.loads(raw).items():
        src = out/'inputs'/(label+'.ode')
        assert sha256(read(src)).hexdigest() == row['sha']
        for arch in TARGETS:
            cid = row[arch]
            assert ode_canon.blake3_b32(read(out/'inputs'/(cid+'.ocl'))) == cid
            yield label, arch, src, cid


def expected(mode, label):
    fn, shape = label.split('-')
    if mode == 'N' and fn in ('halves', 'mixed'):
        return 'words'
    if shape == 'reverse':
        return 'wrong halves'
    if mode == 'A' and fn != 'scalar':
        if shape == 'asks':
            return 'translation'
        if shape == 'range' and fn in ('bound', 'mixed'):
            return 'words'
    return 'shown'


def coverage(report, obj, cid, arch):
    assert report['contract_b32'] == cid and report['symbol'] == 'ode_'+cid
    assert report['target'] == arch.replace('_', '-')
    assert report['abi'].startswith('SysV AMD64' if arch == 'x86_64' else 'AAPCS64')
    assert report['binary_b32'] == ode_canon.blake3_b32(read(obj))
    assert report['proof_bytes'] == len(audit.read_proof(obj)) and not report.get('auto_proved')
    c = report['coverage']
    assert c['functions'] == c['exported_symbols'] == 1 and c['instructions'] > 0
    assert c['code_bytes'] == c['text_bytes'] == len(code_bytes(obj))
    assert not any(c[k] for k in ('local_helpers', 'hooks', 'extra_exec_sections', 'undef_symbols'))


FOLLOW = "the specification's words are not followed on the terms the function made"
WRONG = 'a word of the run is not known to hold what the specification says'


def dual(report, reason=None):
    assert (report['verdict'] == 'shown') == (reason is None), report['errors']
    assert bool(report['errors']) == (reason is not None)
    assert set(report['verifiers']) == {'odeverify', 'verify2'}
    for tool, answer in report['verifiers'].items():
        assert answer['ok'] == (reason is None) and answer['returncode'] == int(reason is not None)
        if reason is None:
            assert answer['output'].startswith('shown')
        else:
            msg = reason[tool] if isinstance(reason, dict) else reason
            assert msg in answer['output'] and report['symbol'] in answer['output'], answer


def discover(mode, label, src, arch, cid, dest, basis):
    require_assertions()
    obj, search = dest/'x.o', {}
    fn = label.split('-')[0]
    # Compare the compiler input even when search stops before publication.
    merge = audit.merge_elf_objects
    inputs = []

    def observe(*args, **kwargs):
        data = merge(*args, **kwargs)
        inputs.append(data)
        return data

    try:
        with patch.object(audit, 'merge_elf_objects', observe):
            r = audit.pack_verified(str(src), str(obj), fn_name=fn, target=arch,
                                    c_abi=True, verifier='both', search=search)
    except audit.PackProofError as exc:
        assert not obj.exists() and not exc.reason.startswith('refused with a proof:')
        if exc.reason.startswith('statement:'):
            assert not search and '`requires a1 < 5`' in exc.reason
            outcome = 'translation'
        else:
            assert search and exc.fn_sym == fn and exc.pc is not None and FOLLOW in exc.reason
            outcome = 'words'
        save(dest/'stop', exc.reason+'\n')
        save(dest/'input.sha256', sha256(inputs[0]).hexdigest())
    else:
        coverage(r, obj, cid, arch)
        dual(r)
        outcome = 'shown'
        assert pinned_parts(read(obj))[0] == inputs[0]
    assert inputs == [read(basis/'x.o')]
    if outcome != 'translation':
        entry, = search.values()
        assert entry['source'] == 'search' and entry['attempts']
    save(dest/'search.json', json.dumps(search, sort_keys=True, indent=1)+'\n')
    assert outcome == expected(mode, label), (mode, label, arch, outcome)
    return outcome


def check_input(spec, sym, mode, label):
    fn, shape = label.split('-')
    declaration = spec.contracts[sym]
    use_counter = mode == 'A' and fn != 'scalar' and shape != 'narrow'
    kinds = [] if fn == 'scalar' else ['4 u32']
    kinds += ['counter' if use_counter else 'number'] * (2 if fn == 'bound' else 1)
    assert [kind for _, kind in declaration['args']] == kinds
    if shape in ('plain', 'reverse') or (use_counter and shape == 'range'):
        assert not declaration['asks']
    else:
        assert len(declaration['asks']) == (4 if shape == 'narrow' else 2)
    if fn == 'halves' and shape in ('plain', 'reverse') and mode != 'N':
        # Evaluate the expression actually supplied to bytes_of, including
        # any argument conversion. This is a sample, not an execution.
        leaf, = declaration['leaves']
        e = statement.by_kind(leaf['expr'], statement.kinds_of(declaration, sym), sym)
        result = spec.eval(statement.ode.Numbers(), e, {'a1': 2 * 2**32 + 1})
        assert [w.v for w in result] == ([1, 2, 0, 0] if shape == 'plain' else [2, 1, 0, 0])
    return dict(args=declaration['args'], asks=declaration['asks'])


def replay(mode, label, arch, cid, dest, basis, contract, wrong_id):
    require_assertions()
    obj = basis/'x.o'
    before = read(obj), audit.read_proof(obj)
    sym = 'ode_'+cid
    ocl = read(contract).decode()
    bound = ode_canon.bind_symbol(ocl, sym)
    record = check_input(statement.ode.Spec(bound), sym, mode, label)
    build = statement.statement
    captured = []

    def observe(spec, functions):
        assert spec == bound
        (path, name), = functions
        assert name == sym and read(Path(path)) == before[0]
        lines = build(spec, functions)
        captured.append(lines)
        return lines

    with patch.object(prove, 'prove', side_effect=AssertionError('replacement proof')) as generate:
        wrong = audit.audit_binary(str(obj), expect_contract=wrong_id, verifier='both')
        assert wrong['verdict'] != 'shown' and not wrong.get('verifiers')
        assert wrong['errors'] == [f'contract hash mismatch: expected {wrong_id}, binary carries {cid}']
        with patch.object(statement, 'statement', observe):
            r = audit.audit_binary(str(obj), contract_path=str(contract),
                                   expect_contract=cid, verifier='both')
        generate.assert_not_called()
    assert (read(obj), audit.read_proof(obj)) == before and r['canonical_ocl'] == ocl
    coverage(r, obj, cid, arch)
    outcome = expected(mode, label)
    if outcome == 'translation':
        assert not captured and not r.get('verifiers') and r['verdict'] != 'shown'
        error, = r['errors']
        assert error.startswith('statement build failed: statement:') and '`requires a1 < 5`' in error
    else:
        lines, = captured
        save(dest/'x.statement', '\n'.join(lines)+'\n')
        if label == 'bound-range' and mode == 'A':
            # The arithmetic proof refers to both missing bounds.
            dual(r, {'odeverify': 'proof of arithmetic does not show',
                     'verify2': 'arithmetic proof does not refute negated goal'})
            outcome = 'arithmetic'
        else:
            dual(r, {'words': FOLLOW, 'wrong halves': WRONG, 'shown': None}[outcome])
    record.update(result=outcome, errors=r['errors'], coverage=r['coverage'],
                  inputs=[sha256(b).hexdigest() for b in pinned_parts(before[0])])
    save(dest/'replay.json', json.dumps(record, sort_keys=True, indent=1)+'\n')
    return outcome


def worker(out, mode, phase):
    require_assertions()
    assert Path(ode2_ocl.__file__).resolve() == ROOT/MODULE
    assert sha256(read(ROOT/MODULE)).hexdigest() == HASHES[mode]
    assert phase in ('discover', 'replay') and os.environ['ODE_PROOF_CACHE'] == '0'
    counts = Counter()
    ids = json.loads(read(out/'inputs/frozen.json'))
    for label, arch, src, cid in cases(out):
        basis, dest = out/'pairs'/label/arch, out/mode/label/arch
        if phase == 'discover':
            dest.mkdir(parents=True)
            if label != 'halves-reverse':
                counts[discover(mode, label, src, arch, cid, dest, basis)] += 1
        else:
            other = 'halves-plain' if label == 'halves-reverse' else 'halves-reverse'
            contract = out/'inputs'/(cid+'.ocl')
            counts[replay(mode, label, arch, cid, dest, basis, contract, ids[other][arch])] += 1
    print(mode, phase, dict(counts))


def collect(out):
    # Where several readers found evidence, require exact byte identity.
    # Use the very first available file, starting with A.
    require_assertions()
    for label, arch, _, cid in cases(out):
        basis = out/'pairs'/label/arch
        if label == 'halves-reverse':
            old = out/'pairs/halves-plain'/arch
            assert code_bytes(old/'x.o') == code_bytes(basis/'x.o')
            header = audit.read_proof(out/'A/halves-plain'/arch/'x.o').decode()
            plain_id = json.loads(read(out/'inputs/frozen.json'))['halves-plain'][arch]
            assert header == 'for ode_'+plain_id+'\n'
            evidence = header.replace(plain_id, cid).encode()
        else:
            paths = [out/mode/label/arch/'x.o' for mode in READERS]
            evidence, = {audit.read_proof(p) for p in paths if p.exists()}
            assert evidence.startswith(('for ode_'+cid+'\n').encode())
        obj = basis/'x.o'
        library = audit.append_elf_section(read(obj), '.ode.proof', evidence)
        with obj.open('wb') as f:
            f.write(library)


def compare(out):
    require_assertions()
    for label, arch, _, cid in cases(out):
        fn, shape = label.split('-')
        dirs = [out/m/label/arch for m in READERS]
        a, n, p = [d/'x.statement' for d in dirs]
        records = [json.loads(read(d/'replay.json')) for d in dirs]
        basis = out/'pairs'/label/arch
        pair = [sha256(data).hexdigest() for data in pinned_parts(read(basis/'x.o'))]
        assert all(r['inputs'] == pair for r in records)
        body = read(n).decode()
        assert 'fn ode_'+cid+'\n' in body and '(call counter ' not in body
        conditions = [s for s in body.splitlines() if s.startswith(('linpre ', 'atleast ', 'below '))]
        if fn == 'bound':
            wanted = ['below a1 5', 'below a2 6']
            if shape == 'narrow':
                wanted += ['below a1 4294967296', 'below a2 4294967296']
        elif shape in ('plain', 'reverse'):
            wanted = []
        else:
            var = 'a0' if fn == 'scalar' else 'a1'
            wanted = [f'atleast {var} 1', f'below {var} 5']
        assert sorted(conditions) == sorted(wanted)

        # Account for every change to a decoded line, not just the verdict.
        use = body
        if fn in ('halves', 'mixed'):
            for op in ('lo', 'hi'):
                raw = f'(call {op} (name a0))'
                assert use.count(raw) == 1
                use = use.replace(raw, f'(call {op} (call counter (name a0)))')
        assert use.encode() == read(p)
        if expected('A', label) == 'translation':
            assert not a.exists()
            continue
        old = body
        if fn != 'scalar' and shape != 'narrow':
            if shape == 'range':
                for line in conditions:
                    old = old.replace('\n'+line+'\n', '\n')
            if fn != 'copy':
                output, = [s for s in old.splitlines() if s.startswith('ensuresw ')]
                wrapped = output
                for name in (('a1', 'a2') if fn == 'bound' else ('a1',)):
                    arg = f'(name {name})'
                    assert wrapped.count(arg) == 1
                    wrapped = wrapped.replace(arg, f'(call counter {arg})')
                old = old.replace(output, wrapped)
        assert old.encode() == read(a), (label, arch)

    for arch in TARGETS:
        for group in (('copy', 'bound'), ('halves', 'mixed'), ('scalar',)):
            runs = [d/arch/'x.o' for d in (out/'pairs').iterdir() if d.name.split('-')[0] in group]
            assert len({code_bytes(obj) for obj in runs}) == 1
        for fn in ('copy', 'halves'):
            bodies = []
            for shape in ('plain', 'range'):
                line = read(out/'A'/f'{fn}-{shape}'/arch/'x.statement').decode()
                bodies.append(re.sub(r'(?m)^fn ode_[a-z2-7]{52}$', 'fn ENTRY', line))
            assert bodies[0] == bodies[1]
    print('All pairs and statement differences accounted for.')


def run(out):
    from comparison_placement import copy_tools
    require_assertions()
    out.mkdir(parents=True)
    digest = freeze(out/'inputs')
    assert digest == FROZEN
    print('Inputs SHA-256:', digest, flush=True)
    for label, arch, src, cid in cases(out):
        pair = out/'pairs'/label/arch
        pair.mkdir(parents=True)
        shutil.copyfile(src, pair/'x.ode')
        fn = label.split('-')[0]
        compile_object(pair/'x.ode', arch, cid, fn)
    with TemporaryDirectory() as temp:
        for mode in READERS:
            root = Path(temp)/mode
            copy_tools(root)
            if mode != 'A':
                save(root/MODULE, translation(mode))
            dest = root/'paper/EXPERIMENTS'
            dest.mkdir(parents=True)
            for path in (Path(__file__), HERE/'contract_evidence.py'):
                shutil.copy2(path, dest/path.name)
        for phase in ('discover', 'replay'):
            for mode in READERS:
                script = Path(temp)/mode/'paper/EXPERIMENTS'/Path(__file__).name
                subprocess.run([sys.executable, str(script), str(out), mode, phase],
                               check=True, env=dict(os.environ, ODE_PROOF_CACHE='0'))
            if phase == 'discover':
                collect(out)
    compare(out)


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) == 2:
        run(Path(sys.argv[1]).resolve())
    elif len(sys.argv) == 4:
        worker(Path(sys.argv[1]), sys.argv[2], sys.argv[3])
    else:
        raise SystemExit('usage: word_scalars.py NEW_DIRECTORY')
