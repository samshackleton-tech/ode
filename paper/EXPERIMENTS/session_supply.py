"""Issue two offers for the frozen session order, without the caller.

Run python3 session_supply.py NEW_DIRECTORY with ODE_PROOF_CACHE=0.
Each offer is four relocatable units. Three implement operations. The
fourth exports the commissioned symbol but still needs a client. No
unit by itself is a release.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for directory in (HERE, ROOT/'lang'):
    sys.path.insert(0, str(directory))
import ode_audit as audit
import ode_canon
import statement
from session_order import CID, LOCAL, PARAMETERS, SYMBOL, commission

OPS = ('start', 'feed', 'readout')
TARGETS = ('x86_64', 'arm64')


def read(path):
    with path.open('rb') as f:
        return f.read()


def put(path, data):
    with path.open('xb') as f:
        f.write(data)


def inputs(folder, arch, temp):
    """Derive two private jobs solely from the offer and the order.
    There is a declaration for client, never instructions or evidence.
    """
    jump = folder/'entry.o'
    elf = audit.parse_elf64(read(jump))
    section, = elf['by_name']['.ode.ocl']
    assert section['body'] == commission().encode()
    assert ode_canon.blake3_b32(section['body']) == CID
    order, defs, proof = audit.split_proof_bundle(audit.embedded_proof(elf))
    assert order == [SYMBOL]
    bound = ode_canon.bind_symbol(commission(), SYMBOL)
    spec = statement.ode.with_proof(bound, defs+'\n'+LOCAL)
    full = bound+'\n'+defs+'\n'+LOCAL
    names = [line.split(' = ')[0].split()[1:] for line in statement.definitions(defs)]
    assert names == [[fn,*args] for fn, args in PARAMETERS]
    leaves = [(folder/(op+'.o'), op) for op in OPS]
    job = statement.statement(full, [(str(path), name) for path, name in leaves])
    statement.write_records(temp/'roles.statement', job)
    put(temp/'roles.proof', b''.join(audit.read_proof(path) for path, _ in leaves))

    arm = arch == 'arm64'
    if arm:
        rows = statement.arm64_obj.read_with_needs(str(jump), SYMBOL)
    else:
        rows, data = statement.kdecode.read_with_needs(str(jump), SYMBOL, 0, 0)
        assert not data
    text, = elf['by_name']['.text']
    assert rows == [(0, text['size'], '.b client' if arm else '.jmp client', None)]
    lines = []
    for n in ('client', SYMBOL):
        lines.append('fn '+n)
        if arm:
            lines.append('machine arm64')
        if n == SYMBOL:
            pc, after, ins, _ = rows[0]
            lines.append(f'i {pc} {after} {ins}')
        lines.extend(statement.contract_lines(spec.contracts[n], n, is_arm64=arm))
    lines.extend(statement.definitions(full))
    statement.write_records(temp/'jump.statement', [statement.one_line(line) for line in lines])
    put(temp/'jump.proof', proof)


def inspect(folder, arch):
    for key in (*OPS, 'entry'):
        path = folder/(key+'.o')
        result = audit.audit_binary(str(path), expect_contract=CID, verifier='both')
        error, = result['errors']
        assert result['verdict'] != 'shown' and not result.get('verifiers')
        if key == 'entry':
            assert error.startswith('binary has external ') and error.endswith("['client']")
        else:
            assert error.startswith('binary has no embedded `.ode.ocl`')
        data = read(path)
        text, = audit.parse_elf64(data)['by_name']['.text']
        print(arch, key, len(data), text['size'], len(audit.read_proof(path)),
              sha256(data).hexdigest())
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        inputs(folder, arch, d)
        # The two whole-program engines can check the operations. For
        # the jump the producer can only ask a conditional question.
        locate = [str(ROOT/'proof-core/.lake/build/bin/odeprove'), '--locate', '--only', SYMBOL]
        for part, cmd in [('roles', [audit._find_odeverify()]), ('roles', audit._find_verify2()),
                          ('jump', locate)]:
            st, pf = d/(part+'.statement'), d/(part+'.proof')
            result = subprocess.run([*cmd, statement.table_for(st), st, pf],
                                    capture_output=True, text=True)
            assert result.returncode == 0 and not result.stderr, result
            assert result.stdout.startswith('shown'), result.stdout


def issue(source, arch, folder):
    import odec, ode_unified
    parsed = ode_unified.parse_unified(read(source).decode(), str(source), target=arch)
    full, _ = ode_unified.extract_spec(parsed, target_key=arch, include_calling=True)
    chosen = commission()
    canon = ode_canon.canonicalize_file(str(source), 'entry', arch)
    assert canon['canonical'] == chosen and canon['contract_id'] == CID
    defs = '\n\n'.join(parsed['spec_defs'][1:])+'\n'
    bound = ode_canon.bind_symbol(chosen, SYMBOL)
    actual = statement.ode.with_proof(bound, defs+'\n'+LOCAL)
    author = statement.ode.Spec(full)
    assert list(author.contracts) == [*OPS, 'entry']
    assert all(actual.contracts[n] == author.contracts[n] for n in OPS)
    assert actual.contracts[SYMBOL] == author.contracts['entry']
    assert statement.definitions(full) == statement.definitions(bound+'\n'+defs)
    folder.mkdir()
    for name in (*OPS, 'entry'):
        symbol = SYMBOL if name == 'entry' else name
        fn = odec.compile_info(str(source), name, symbol=symbol, target=arch, parsed=parsed)
        assert fn['places'] == {symbol: ''}
        obj = fn['elf']
        if name == 'entry':
            # Open the three inner calls as their values are needed.
            # Then expand answer (3) and f0 (4), and use the resulting
            # equality to carry the most recent value (0) to the result.
            raw = 'for '+symbol+'\n'+'t open 0\n'*3+'t open 3\nt open 4\nt carry 0\n'
            proof = audit.format_proof_bundle([symbol], defs, raw)
            obj = audit.append_elf_section(obj, '.ode.ocl', chosen.encode())
        else:
            proof = f'for {symbol}\nt open 0\n'
        put(folder/(name+'.o'), audit.append_elf_section(obj, audit.PROOF_SECTION, proof.encode()))
    inspect(folder, arch)


def supplier():
    if sys.flags.optimize or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise RuntimeError('run with assertions and ODE_PROOF_CACHE=0')
    for target in TARGETS:
        issue(ROOT/'service.ode', target, ROOT/'out'/target)


def build(out, variants):
    sys.path.insert(0, str(ROOT/'paper'))
    from make_facts import AUDIT_FILES
    # Install only the tools, the order and this supplier's own input.
    # Neither author directory contains any part of the frozen caller.
    files = [*AUDIT_FILES, 'core/asm.py', 'arm64/asm.py', 'proof-core/.lake/build/bin/odeprove',
             *('lang/'+n+'.py' for n in ('odec', 'ode_unified', 'ode2_lower', 'ode_hl', 'ode_lib',
                                         'hl_ast', 'hl_place', 'hl_alloc')),
             'paper/EXPERIMENTS/session_order.py', 'paper/EXPERIMENTS/prereg-session-caller.md',
             'paper/EXPERIMENTS/session_supply.py']
    setup = "import runpy; runpy.run_path('paper/EXPERIMENTS/session_supply.py')['supplier']()"
    for variant in variants:
        with TemporaryDirectory() as tmp:
            stage = Path(tmp)
            for file in files:
                (stage/file).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT/file, stage/file)
            source = HERE/f'session_{variant}.ode'
            print(variant, sha256(read(source)).hexdigest(), flush=True)
            shutil.copy2(source, stage/'service.ode')
            folder = stage/'out'
            folder.mkdir()
            expected = {stage/file for file in [*files, 'service.ode']}
            assert {p for p in stage.rglob('*') if p.is_file()} == expected
            subprocess.run([sys.executable, '-IB', '-c', setup], cwd=stage, check=True)
            additions = {folder/t/(n+'.o') for t in TARGETS for n in (*OPS, 'entry')}
            assert {p for p in stage.rglob('*') if p.is_file()} == expected | additions
            shutil.copytree(folder, out/variant)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: session_supply.py NEW_DIRECTORY')
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir()
    build(dest, ('direct', 'flip'))
