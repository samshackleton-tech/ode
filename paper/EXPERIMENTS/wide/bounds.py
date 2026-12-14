"""Apply the two-bound theorem to the earlier applications.

    ODE_PROOF_CACHE=0 python3 -IB bounds.py WIDE_CALLERS

This is a reproduction experiment, not a recipient. Rebuild the
samples from the original sources and frozen callers. Require the
original application bytes before checking any conclusions.
"""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from trial import (CASES, CORE, RECEIVE, TARGETS, WIDER, ask, combine, install,
                   produce, put, read, require_assertions, stage, stage_job)

# SHA-256 of the twelve original object digests in order of sample name.
ORIGINAL = '8b35e9425092cefb75a530d768c22e81143ea2d3b688be409f92f6d7df7e3145'


def samples(callers):
    result = {}
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        assembly = root/'assembly'
        install(assembly)
        shutil.copy2(HERE.parent/'compose_session.py', assembly/'compose_session.py')
        for name, k, j in CASES:
            equal = produce(root/name, name, k, k)
            different = produce(root/(name+'-diff'), name, j, k)
            for arch in TARGETS:
                client = read(callers/arch/'client.o')
                assert sha256(client).hexdigest() == WIDER[arch]
                paths = [equal/arch/'base', equal/arch/'laws', different/arch/'laws']
                for tag, path in zip(('base','laws','diff'), paths, strict=True):
                    data, _ = combine(assembly, arch, path, client)
                    result[f'{arch}-{name}-{tag}'] = data
    return result


def expected():
    for arch in TARGETS:
        for name, k, j in CASES:
            yield f'{arch} {name}'
            yield f'base {k} {k}: no four facts'
            yield f'laws {k} {k}: agreement and caller shown'
            outcome = 'agreement and caller shown' if j <= k else 'no inclusion'
            yield f'diff {j} {k}: {outcome}'


def compare(objects):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    pins = b''.join(sha256(objects[key]).digest() for key in sorted(objects))
    assert len(objects) == 12 and sha256(pins).hexdigest() == ORIGINAL
    with TemporaryDirectory() as tmp, TemporaryDirectory() as isolated:
        jobs = Path(tmp)
        work = Path(isolated)
        stage(work, RECEIVE)
        for key, data in sorted(objects.items()):
            arch, _, label = key.split('-')
            rc, count = ask(work, arch, data, label)
            assert rc == (0 if label == 'laws' else 2)
            assert stage_job(jobs, key, data) == count
        # Keep the supplemental proof out of the recipient. The fixed
        # command reads the jobs derived from these very same objects.
        driver = jobs/'Compare.lean'
        put(driver, '''import BoundReceipt
open Lean Elab Command
run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing directory"
  BoundReceipt.replay dir.toString
'''.encode())
        p = subprocess.run(['lake','-d','../paper/EXPERIMENTS/wide','env','lean','-R',jobs,driver],
                           cwd=CORE, text=True, capture_output=True)
        assert not p.returncode and not p.stderr and p.stdout.splitlines() == list(expected()), p
        print(p.stdout, end='')


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) != 2 or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise SystemExit('usage: ODE_PROOF_CACHE=0 python3 -IB bounds.py WIDE_CALLERS')
    compare(samples(Path(sys.argv[1]).resolve()))
