"""Build the released multithreaded caller with just a Cargo dependency alias.

Give the two crates.io archives (core first). No Rust source or test changes.
The core package contains two of the companion's test fixtures, so restore
both packages at their original relative paths in an empty directory.
"""
import hashlib
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

CRATE = Path(__file__).resolve().parents[1]
CORE = '7c228752fe5d5886ec5c7ac3b915c969931eb6e5cb340631e3348f8f281726dc'
CALLER = '05aeba46462e3de2fe7ab167b5342794da5e7de13d4a99f48223a856892b9f0d'


def restore(src, digest, dst):
    with src.open('rb') as f:
        if hashlib.sha256(f.read()).hexdigest() != digest:
            raise ValueError(f'{src.name}: expected the pinned release')
        f.seek(0)
        with tarfile.open(mode='r:gz', fileobj=f) as package:
            for m in package:
                if m.isdir(): continue
                p = Path(m.name)
                if not m.isfile() or p.is_absolute() or '..' in p.parts or len(p.parts)<2:
                    raise ValueError('expected regular package contents')
                path = dst.joinpath(*p.parts[1:])
                path.parent.mkdir(parents=True, exist_ok=True)
                with package.extractfile(m) as body, path.open('xb') as out:
                    out.write(body.read())


def run(core, caller):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        threads = root/'threads'
        restore(core, CORE, root)
        restore(caller, CALLER, threads)
        def snapshot():
            return {p:hashlib.sha256(p.read_bytes()).digest() for p in root.glob('**/src/**/*.rs')
                    if 'target' not in p.relative_to(root).parts}
        before = snapshot()
        manifest = threads/'Cargo.toml'
        header = '[dependencies.blake3-servil-core]\n'
        start, end = manifest.read_text().split(header)
        version, rest = end.split('\n',1)
        if not version.startswith('version = "=0.20.0+'):
            raise ValueError('different companion version')
        # The only edit outside the generated lockfile is this one dependency.
        import json
        alias = 'package = "blake3-accord"\npath = '+json.dumps(str(CRATE))+'\n'
        manifest.write_text(start+header+alias+rest)
        for command in (['build','--release'], ['tree','--locked','-e','normal'],
                        ['nextest','run','--release','--locked','--test-threads','4','--no-fail-fast'],
                        ['test','--release','--locked','--doc']):
            subprocess.run(['cargo',*command], cwd=threads, check=True)
        if before != snapshot(): raise ValueError('the reference sources changed')
        print('Companion tests passed; source contents match the release.')


if __name__ == '__main__':
    if len(sys.argv) != 3: raise SystemExit(__doc__)
    run(*map(Path, sys.argv[1:]))
