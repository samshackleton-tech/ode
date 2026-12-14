"""Reproduce the expression test on the earlier objects and controls.

    ODE_PROOF_CACHE=0 python3 -IB expressions.py WIDE_CALLERS

Only this experiment sees all stages. The recipient and its questions
remain fixed. No library code runs and no applications are distributed.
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
from bounds import samples
from contrast import issue
from trial import (CASES, CORE, RECEIVE, TARGETS, WIDER, ask, combine, install,
                   put, read, require_assertions, stage, stage_job, variations)

# Digest the sixteen original object digests in order of case name.
ORIGINAL = 'e6bff2a7f496ff62e0fd354695b6604ad42a45fd5663d57b592f78e5b79ee9e0'


def originals(callers):
    objects = samples(callers)
    with TemporaryDirectory() as temp:
        root = Path(temp)
        units = issue(root/'author')
        assembly = root/'assembly'
        install(assembly)
        shutil.copy2(HERE.parent/'compose_session.py', assembly/'compose_session.py')
        for arch in TARGETS:
            client = read(callers/arch/'client.o')
            assert sha256(client).hexdigest() == WIDER[arch]
            for tag in ('bounds', 'complete'):
                data, _ = combine(assembly, arch, units/arch/tag, client)
                objects[f'{arch}-toggle-{tag}'] = data
    return objects


def replay(jobs):
    driver = jobs/'Compare.lean'
    put(driver, '''import StateReceipt
open Lean Elab Command
run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing directory"
  StateReceipt.replay dir.toString
'''.encode())
    p = subprocess.run(['lake','-d','../paper/EXPERIMENTS/wide','env','lean','-R',jobs,driver],
                       cwd=CORE, text=True, capture_output=True)
    assert not p.returncode and not p.stderr, p
    return p.stdout.splitlines()


def compare(objects):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    pins = b''.join(sha256(objects[key]).digest() for key in sorted(objects))
    assert len(objects) == 16 and sha256(pins).hexdigest() == ORIGINAL
    edits = {}
    for arch in TARGETS:
        for name, k, _ in CASES:
            key = f'{arch}-{name}-laws'
            edits[key] = dict(variations(arch, objects[key], k))
    order = [f'{a}-{name}-{tag}' for a in TARGETS for name in ('low','stamp','toggle')
             for tag in (('bounds','complete') if name == 'toggle' else ('base','laws','diff'))]
    assert set(order) == set(objects)
    with TemporaryDirectory() as isolated:
        reader = Path(isolated)
        stage(reader, RECEIVE)
        counts = {}
        # Repeat the original receipt first and last. Each intervening
        # round changes just the four files with a common expression.
        for mode in ('original','omit-A','omit-B','omit-C','omit-D','other','shadow',
                     'at-return','past-return','extra','restored'):
            expected = []
            with TemporaryDirectory() as temp:
                jobs = Path(temp)
                for key in order:
                    arch, name, tag = key.split('-')
                    data = objects[key]
                    if key in edits and mode not in ('original','restored'):
                        data = edits[key][mode]
                        assert data != objects[key]
                        tag = mode
                    positive = tag in ('laws','extra')
                    if mode in ('original','restored') or key in edits:
                        rc, count = ask(reader, arch, data, tag if name != 'toggle' else 'base')
                        assert rc == (0 if positive else 2)
                        assert counts.setdefault(key, count) == count
                    assert stage_job(jobs, key, data) == counts[key]
                    result = 'shown' if positive else 'no proof found'
                    expected.append(f'{key}: remainder {result}; expression {result}')
                actual = replay(jobs)
                assert actual == expected, actual
                if mode == 'original':
                    print(*actual, sep='\n')
                else:
                    print(mode, 'expression shown', sum(s.endswith('expression shown') for s in actual))


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) != 2 or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise SystemExit('usage: ODE_PROOF_CACHE=0 python3 -IB expressions.py WIDE_CALLERS')
    compare(originals(Path(sys.argv[1]).resolve()))
