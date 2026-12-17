"""Prepare release libraries and compare identical callers with bench-hashes.

`prepare DIR` runs at the built crate. `run DIR CLOCKS_RLIB OUT` belongs
inside pinned-run under the bench lock; each pair gets two fresh links.
The preparation and a correctness run alone never measure time.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CRATE = HERE.parent
CLOCKS = 'd4c88a44ad51f855fbdfd9569e3db0482dc14655'
REFERENCE = '0.20.0+5d7c17810c5c5d1cd4ccf6d8df2e6f29d504d822'
PAIRS = 8


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compiler():
    return subprocess.check_output(['rustc', '-vV'], text=True).strip()


def inputs():
    """The candidate and comparison must come from the same files on both hosts."""
    paths = ('Cargo.toml', 'build.rs', 'src/**/*.rs', 'kernels/prepare.py',
             'kernels/**/*.ode', 'kernels/orders/**/*.ocl', 'checks/pairs.py', 'checks/receipt.py')
    sources = {p.relative_to(CRATE).as_posix(): sha(p) for pattern in paths for p in CRATE.glob(pattern)}
    return dict(compiler=compiler(), clocks=CLOCKS, sources=sources,
                caller=sha(HERE/'cost.rs'), lock=sha(CRATE/'Cargo.lock'))


def check_inputs(meta):
    for name, value in inputs().items():
        if meta[name] != value:
            raise ValueError('different comparison '+name)


def prepare(dest):
    import receipt
    dest.mkdir()
    manifest = inputs()
    # A copied edit can predate the last build on this host. Never ask
    # Cargo to decide whether another build's outputs are still current.
    command = ['cargo', 'build', '--offline', '--locked', '--release', '--tests', '--message-format=json',
               '--target-dir', dest.resolve()/'build']
    build = subprocess.run(command, cwd=CRATE, stdout=subprocess.PIPE, text=True)
    artifacts = {}
    for line in build.stdout.splitlines():
        row = json.loads(line)
        if row['reason'] == 'compiler-message':
            print(row['message']['rendered'],file=sys.stderr)
        if row['reason'] != 'compiler-artifact': continue
        for file in row['filenames']:
            if file.endswith('.rlib'):
                artifacts[row['target']['name']] = Path(file)
    build.check_returncode()
    paths = {'accord':'blake3_accord', 'reference':'blake3_servil_core','version':'blake3_servil_version'}
    hashes = {}
    for tag, name in paths.items():
        src = artifacts[name]
        shutil.copyfile(src, dest/f'lib{tag}.rlib')
        hashes[tag] = sha(src)
    _, results = receipt.inspect((dest/'libaccord.rlib').read_bytes(), 'x86_64')
    check_inputs(manifest)
    manifest.update(libraries=hashes, receipt=results)
    with (dest/'inputs.json').open('x') as f: json.dump(manifest,f,sort_keys=True)
    print('prepared', sha(dest/'inputs.json'))


def run(src, clocks, out):
    import receipt
    if 'RUN_DIR' not in os.environ or Path(os.environ['RUN_DIR']).resolve() != out.resolve().parent:
        raise ValueError('use pinned-run with the bench lock')
    with (src/'inputs.json').open() as f: meta=json.load(f)
    check_inputs(meta)
    for name, digest in meta['libraries'].items():
        if sha(src/f'lib{name}.rlib') != digest:
            raise ValueError('different library: '+name)
    shutil.copyfile(src/'inputs.json', out/'inputs.json')
    # Keep the dependency filename that rustc searches for.
    shutil.copyfile(src/'libversion.rlib',src/'libblake3_servil_version.rlib')
    expected = None
    entries = {'reference':set(), 'accord':set()}
    placements, linked = [], []
    for i in range(PAIRS):
        programs = {}
        for j, name in enumerate(('reference','accord')):
            seed = 6700417*(2*i+j+1)
            path = src/f'{name}-{i}'
            subprocess.run(['rustc','--edition=2024',HERE/'cost.rs','-Copt-level=3',
                            '-C',f'link-arg=-Wl,--shuffle-sections=.text.*={seed}',
                            '-L',f'dependency={src}','--extern',f'clocks={clocks}',
                            '--extern',f'contender={src}/lib{name}.rlib','-o',path],check=True)
            if name == 'accord':
                linked.append(receipt.linked_x86(path.read_bytes(), meta['receipt']))
            verify = subprocess.check_output([path,'answers'],text=True).splitlines()
            answers = [line for line in verify if line.startswith('answer ')]
            if expected is None: expected = answers
            if len(answers) != 23 or answers != expected:
                raise ValueError(f'different output: {name} pair {i}')
            if name=='reference' and verify[0] != 'version '+REFERENCE:
                raise ValueError('different reference version')
            entries[name].add(verify[2])
            placements.append((name, i, seed, sha(path), verify[:3]))
            programs[name] = path
    if any(len(p) < 2 for p in entries.values()): raise ValueError('no placement variation')
    with (out/'placements.json').open('x') as f: json.dump(placements,f)
    with (out/'linked.json').open('x') as f: json.dump(linked, f, sort_keys=True)
    # Discard both sides together if the common load monitor reports activity.
    # Save the raw readings of every attempt, including those rejected.
    selected = []
    subprocess.run([programs['accord'],'quiet'],check=True)
    for i in range(PAIRS):
        names = ('accord','reference') if i%2 else ('reference','accord')
        for attempt in range(4):
            pair = {}
            clean = True
            for side in names:
                log = out/f'{i}-{attempt}-{side}.samples'
                with log.open('x') as f:
                    subprocess.run([src/f'{side}-{i}','sample'],stdout=f,check=True)
                with log.open() as f: lines = f.read().splitlines()
                if [line for line in lines if line.startswith('answer ')] != expected:
                    raise ValueError('different answers in measured process')
                if lines[-1] == 'load busy': clean=False
                elif lines[-1] != 'load quiet': raise ValueError('no load reading')
                pair[side] = log
            if clean:
                selected.extend([pair['reference'],pair['accord']])
                break
            subprocess.run([programs['accord'],'quiet'],check=True)
        else: raise ValueError('no quiet pair; no comparison')
    with (out/'judgments.txt').open('x') as f:
        subprocess.run([programs['accord'],'compare',*selected],stdout=f,check=True)
    with (out/'selected.json').open('x') as f:json.dump([s.name for s in selected],f)
    print(f'COMPARED {PAIRS} pairs; 23 cells; clocks {CLOCKS}')


if __name__ == '__main__':
    mode,*args=sys.argv[1:]
    if mode=='prepare': prepare(*map(Path,args))
    elif mode=='run': run(*map(Path,args))
    else: raise SystemExit(__doc__)
