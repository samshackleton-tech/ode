"""Test two insertion searches in local copies of the ordinary producer.

    python3 paper/EXPERIMENTS/comparison_placement.py NEW_DIRECTORY

Build the normal tools at the revision of the results first. Each variant
has its own tool directory; both final verifiers are the ordinary binaries.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from comparison_cases import IDS, MISSING
from contract_evidence import CORE, HERE, ROOT, audit, check, read, save
from proof_choice import ARITH, prepare, sources
import ode_proof_view

MODES = ('original', 'previous', 'cursor')
SHOWN = {'original': {'adjust', 'either'}, 'previous': set(IDS),
         'cursor': set(IDS) | {'keep_left', 'inline_change'}}
EXPECTED = dict(IDS,
    keep_left='5h6k4wzoqttpegqmdf3swx3a3q4klupccegfot7cooqziold4ova',
    inline_change='cofw2iv5xlpp2udtxpot4owwftdnaaeftq37ake4ssyqeq4bztxa',
    parity='36spvpuagmurbpyejd55rxubyyuhbvjhcch77ktmyuqb5avwecka',
    before_return='owfnd25qj3s4zh3lbugr4o7n2phdpar5dxgxleb6lposgkhmvfsq')

# Keep each question's existing order of tests. In a three-way comparison
# we already asked whether d >= 0 before we tried to prove equality.
BOTH = '''            elif what in ("below", "compare"):
                d = goals[0]
                three = what == "compare"
                nonneg = three and refutation(facts + [negation(d)])
                if nonneg and refutation(facts + [negation(-d)]): proof = proof + ["t eq"]
                elif refutation(facts + [d]): proof = proof + ["t lt"]
                elif not three and refutation(facts + [negation(d)]): proof = proof + ["t ge"]
                elif three and refutation(facts + [-d]): proof = proof + ["t gt"]
                else:
                    self.saw_undecided_order = True
                    if nonneg:
                        d = -d
'''


def producer(mode):
    raw = read(CORE/'prove.py')
    assert sha256(raw).hexdigest() == '1e9f69c01394bcc5b34a68a52105d8b43b70935ebf2eb25b4cc4b26c4c566196'
    text = raw.decode()
    assert mode in MODES
    if mode == 'original':
        return text
    start = text.index('            elif what == "below":')
    common = text.index('                    split_row = row_text', start)
    other = text.index('            elif what == "compare":', common)
    stop = text.index('            elif what == "spec":', other)
    text = text[:start] + BOTH + text[common:other] + text[stop:]
    text = text.replace('saw_undecided_below', 'saw_undecided_order')
    assert text.count('saw_undecided_order') == 3
    if mode == 'cursor':
        before = 'for cut in range(len(proof) - 1, max(-1, len(proof) - 96), -1):'
        assert text.count(before) == 1
        text = text.replace(before, 'for cut in range(len(proof), max(-1, len(proof) - 95), -1):')
    return text


def copy_tools(folder):
    """Stage the Python tools, tables and ordinary binaries for a local experiment."""
    folder.mkdir(parents=True)
    for package in ('core', 'arm64', 'kcheck', 'advice', 'lang', 'proof-core', 'std'):
        (folder/package).mkdir()
        for path in (ROOT/package).iterdir():
            if path.is_file() and (path.suffix in ('.py', '.tab', '.json', '.ode', '.lean')
                                   or path.name in ('lean-toolchain', 'lakefile.toml')):
                shutil.copy2(path, folder/package/path.name)
    for executable in ['.lake/build/bin/' + n for n in ('odeverify', 'odeprove', 'odespec')] + [
            'verify2-rs/target/release/ode-verify2']:
        dest = folder/'proof-core'/executable
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(CORE/executable, dest)
        assert read(CORE/executable) == read(dest)


def isolate(folder, mode):
    copy_tools(folder)
    source = producer(mode)
    save(folder/'proof-core/prove.py', source)
    print(mode, 'producer SHA-256', sha256(source.encode()).hexdigest())


def programs():
    old = read(HERE/'prereg-comparison-cases.md').decode()
    new = read(HERE/'prereg-comparison-placement.md').decode()
    pieces = re.findall(r'```ode\n(.*?)```', old + '\n' + new, re.S)
    return dict(sources(), **dict(zip(('low', 'distance', 'keep_left', 'inline_change',
                                       'parity', 'before_return'), pieces, strict=True)))


def freeze(folder):
    for fn, source in programs().items():
        for arch in ('x86_64', 'arm64'):
            prepare(folder/fn/arch, fn, source, arch, EXPECTED[fn])


def pack(tools, src, fn, arch, folder):
    folder.mkdir(parents=True)
    obj = folder/'x.o'
    cmd = [sys.executable, 'lang/ode_tool.py', 'pack', str(src.resolve()), '--target', arch,
           '--fn', fn, '--c-abi', '--verifier', 'both', '--out', str(obj.resolve()),
           '--show-search', '--json']
    p = subprocess.run(cmd, cwd=tools, capture_output=True, text=True)
    save(folder/'pack.json', p.stdout)
    if p.stderr:
        save(folder/'stderr.log', p.stderr)
    assert p.returncode in (0, 1), (p.returncode, p.stderr[:300])
    result = json.loads(p.stdout)
    assert result['verdict'] == ('shown' if p.returncode == 0 else 'no proof found')
    assert obj.exists() == (p.returncode == 0)
    return obj, result


def same_build(obj, before):
    assert read(obj) == audit.append_elf_section(read(before), '.ode.proof', audit.read_proof(obj))


def summary(result):
    trials = [a for record in result['search'].values() for a in record['attempts']]
    assert all(len(a['events']) == a['queries'] for a in trials)
    probes = [e for a in trials for e in a['events'] if e['end'] == 't split']
    queries, trim, units = [sum(a[k] for a in trials) for k in ('queries', 'trim_queries', 'solver_units')]
    return dict(discovery=queries-trim, trim=trim, units=units, splits=len(probes),
                stopped=sum(e['reply'] == 'probe stopped' for e in probes))


def examine(obj, cid, negative):
    report = check(obj, cid=cid)
    view = ode_proof_view.inspect(obj, expect=cid)
    part, = view['functions']
    assert not part['other_splits'] and report['verdict'] == view['verdict'] == 'shown'
    pcs = [tree['pc'] for tree in part['cases']]
    if negative:
        # Delete only the first division. Preserve all other decisions.
        rows = audit.read_proof(obj).decode().splitlines()
        i = part['split_lines'][0] - 1
        assert rows[i] == 't split' and rows[i+1].startswith('k ')
        from elf_fixture import changed
        damaged = obj.with_name('missing.o')
        with damaged.open('xb') as f:
            f.write(changed(read(obj), body=('\n'.join(rows[:i] + rows[i+2:]) + '\n').encode()))
        reason = ARITH if cid == EXPECTED['inline_change'] else MISSING
        rejected = check(damaged, cid=cid, failure=reason)
        save(damaged.with_suffix('.json'), json.dumps(rejected['verifiers']))
    return report['proof_bytes'], pcs, part['split_lines']


def compare(folder):
    totals = {mode: 0 for mode in MODES}
    for fn in programs():
        for arch in ('x86_64', 'arm64'):
            src = folder/'inputs'/fn/arch/(fn+'.ode')
            for mode in MODES:
                obj, result = pack(folder/'tools'/mode, src, fn, arch, folder/mode/fn/arch)
                assert (result['verdict'] == 'shown') == (fn in SHOWN[mode]), (fn, arch, mode, result['verdict'])
                if mode == 'original':
                    original = result
                if original['verdict'] == 'shown':
                    assert result['verdict'] == 'shown'
                    assert read(obj) == read(folder/'original'/fn/arch/'x.o')
                if result['verdict'] == 'shown':
                    same_build(obj, src.with_suffix('.o'))
                    detail = examine(obj, EXPECTED[fn], original['verdict'] != 'shown')
                else:
                    cut = result['selected']
                    assert cut == original['selected']
                    detail = cut['pc'], cut['request']
                stats = summary(result)
                totals[mode] += stats['units']
                print(fn, arch, mode, result['verdict'], stats, detail, flush=True)
    count = sum(len(list((folder/m).glob('*/*/missing.json'))) for m in MODES)
    assert count == 16, count
    print('missing-division controls', count, 'arithmetic units', totals)


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    out = Path(sys.argv[1]).resolve()
    out.mkdir()
    freeze(out/'inputs')
    for key in MODES:
        isolate(out/'tools'/key, key)
    compare(out)
