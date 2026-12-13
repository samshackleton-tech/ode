"""Replay the streaming study with the selected one-shot BLAKE3 specification.

    python3 paper/EXPERIMENTS/blake_stream.py PATH_TO_C2SP_BLAKE3

Pass the directory containing Blake3.lean. Use the exact source and Lake
inputs named in the registration, not a supplier's compiled modules.
The handover study also fixes the original client, tree and chunk code.
"""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
VECTORS = HERE.parents[1]/'reference/blake3-servil/test_vectors/test_vectors.json'
PLAN = '9ae7164d8ada2e4328115f79e400332dc3e80125a952865d18c490f3d157eea9'
HANDOVER = '4eef88b10ca5132ef3749bd68440346a9c529d040c67fa9c16b511ef829c7954'


def checked(path, expected):
    with path.open('rb') as f:
        data = f.read()
    if sha256(data).hexdigest() != expected:
        raise ValueError('different file: '+path.name)
    return data


def stage(reference, work, registration, expected):
    plan = checked(HERE/registration, expected).decode('utf-8')
    for digest, name in re.findall(r'^([a-f0-9]{64})  ([A-Za-z0-9_.-]+)$', plan, re.M):
        source = VECTORS if name == VECTORS.name else reference/name
        data = checked(source, digest)
        with (work/name).open('xb') as f:
            f.write(data)


def select(reference, work):
    stage(reference, work, 'prereg-blake-stream.md', PLAN)


def build(work, name, source=HERE):
    module = '.lake/build/lib/lean/'+name+'.olean'
    subprocess.run(['lake', 'env', 'lean', '-R', source, '-o', module, source/(name+'.lean')],
                   cwd=work, check=True)


def replay(reference):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        select(reference, work)
        stage(HERE, work, 'prereg-blake-handover.md', HANDOVER)
        subprocess.run(['lake', 'build'], cwd=work, check=True)
        for name in ('BlakeClient', 'BlakeTree', 'BlakeFeed'):
            build(work, name, work)
        for name in ('BlakeBlock', 'BlakeCompact', 'BlakeMove', 'BlakeRestore', 'BlakeTrials'):
            build(work, name)
        main = 'import BlakeTrials\ndef main := BlakeTrials.replay\n'
        subprocess.run(['lake', 'env', 'lean', '--stdin', '--run', '-', VECTORS.name],
                       cwd=work, input=main, text=True, check=True)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    replay(Path(sys.argv[1]))
