"""Compare two libraries with the same two bounds and different replies.

    ODE_PROOF_CACHE=0 python3 -IB contrast.py WIDE_CALLERS

Run only in the experiment. Give producers their own files, assemble
only from objects and audit every complete application. Keep none of
the candidates for distribution. Never execute library code.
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
from bounds import ORIGINAL, samples
from delivery import recipient
from toggle import additions
from trial import (BUILD, CID, CORE, OPS, RECEIVE, TARGETS, WIDER, ask, audit, changed,
                   combine, install, inventory, proof, put, read, require_assertions,
                   stage, stage_job)

AUTHOR = 'paper/EXPERIMENTS/wide/toggle.py'
MODES = ('base','laws','bounds','complete')


def issue(work):
    tools = [*BUILD, AUTHOR, 'lang/elf_fixture.py']
    stage(work, tools)
    shutil.copy2(HERE/'toggle.ode', work/'service.ode')
    files = [*tools, 'service.ode']
    inventory(work, files)
    (work/'out').mkdir()
    p = subprocess.run([sys.executable, '-IB', AUTHOR], cwd=work, text=True, capture_output=True)
    assert not p.returncode and not p.stderr, p
    assert p.stdout.splitlines() == [f'{a} {m} three operations: shown'
                                    for a in TARGETS for m in ('bounds','complete')]
    units = [f'out/{a}/{m}/{r}.o' for a in TARGETS for m in MODES for r in (*OPS,'entry')]
    inventory(work, files+units)
    return work/'out'


def raw(data):
    return audit.split_proof_bundle(proof(data))[2]


def account(arch, before, after, facts):
    """Erase just the prescribed deductions. Require the original
    object back, including declarations, code and all four facts if present.
    """
    reduced = proof(after)
    for role in ('start','feed'):
        block = additions(arch, role, facts).encode()
        assert reduced.count(block) == 1
        reduced = reduced.replace(block, b'')
    assert changed(after, body=reduced) == before
    assert changed(before, body=proof(after)) == after
    return len(proof(after))-len(reduced)


def edits(data):
    """Change one premise constant, change one multiplier or omit one group."""
    lines = proof(data).splitlines(True)
    first = None
    for i, line in enumerate(lines):
        if line.startswith(b'for '):
            role = line.split()[1].decode()
        elif line.startswith((b'r ',b's ')):
            if first is None:
                first = i
            fields = line.split()
            column = 1 if fields[0] == b'r' else 2
            fields[column] = str(int(fields[column])+1).encode()
            body = b''.join(lines[:i]+[b' '.join(fields)+b'\n']+lines[i+1:])
            yield changed(data, body=body), (role, 'does not show', 'does not refute')
        elif line == b'q\n':
            assert first is not None
            body = b''.join(lines[:first]+lines[i+1:])
            reason = ('does not show','does not refute') if lines[i+1].startswith(b'r ') else (
                'proof of arithmetic is expected', 'expected arithmetic proof')
            yield changed(data, body=body), (role, *reason)
            first = None
    assert first is None


def compare(assembly, reader, jobs, arch, client, inputs, earlier):
    assert sha256(client).hexdigest() == WIDER[arch]
    assembled = [combine(assembly, arch, inputs/tag, client) for tag in MODES]
    size, = {n for _,n in assembled}
    base, laws, short, full = [data for data,_ in assembled]
    low, mixed = (earlier[f'{arch}-low-{label}'] for label in ('laws','diff'))
    assert raw(base) == raw(earlier[arch+'-low-base'])
    assert raw(laws) == raw(mixed)
    ranges = account(arch, base, short, False)
    added = account(arch, laws, full, True)
    print(arch, 'raw', len(raw(laws)), 'extra for ranges', ranges, 'extra for B', added-ranges)

    # Low's raw records do not establish Toggle's obligations.
    for blob, why in [(base, ('proof of arithmetic is expected', 'expected arithmetic proof')),
                      (laws, ('need spec','proof ended early'))]:
        assert recipient(reader, arch, blob, CID, ('start',*why)) == 'proof'
    inventory(reader, RECEIVE)
    counts = {}
    for tag, label, blob in [('low','laws',low), ('mixed','diff',mixed),
                             ('bounds','base',short), ('toggle','diff',full)]:
        rc, count = ask(reader, arch, blob, label)
        assert rc == (0 if tag == 'low' else 2)
        assert stage_job(jobs, arch+'-'+tag, blob) == count
        counts[tag] = count
    assert counts['low'] == counts['mixed'] and counts['bounds'] == counts['toggle']
    print(arch, 'instructions', counts['toggle'], 'code bytes', size, 'object', len(full),
          'records', len(raw(full)), sha256(full).hexdigest(), flush=True)

    changed_files = set()
    for blob, failure in edits(full):
        assert recipient(reader, arch, blob, CID, failure) == 'proof'
        changed_files.add(blob)
    assert len(changed_files) == 36 and full not in changed_files
    assert ask(reader, arch, full, 'diff') == (2,counts['toggle'])
    print(arch, len(changed_files), 'arithmetic changes stopped by both verifiers')


def replay(jobs):
    driver = jobs/'Contrast.lean'
    put(driver, '''import Toggle
open Lean Elab Command
run_cmd do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing directory"
  Toggle.replay dir.toString
'''.encode())
    p = subprocess.run(['lake','-d','../paper/EXPERIMENTS/wide','env','lean','-R',jobs,driver],
                       cwd=CORE, text=True, capture_output=True)
    assert not p.returncode and not p.stderr, p
    expected = []
    for arch in TARGETS:
        expected.append(arch+': both carry 257 and 256; on two zeros Low gives 0 and Toggle gives 1')
        expected.append('Toggle running checksum: refused with a proof')
    assert p.stdout.splitlines() == expected, p
    print(p.stdout, end='')


def run(callers):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    earlier = samples(callers)
    pins = b''.join(sha256(earlier[key]).digest() for key in sorted(earlier))
    assert sha256(pins).hexdigest() == ORIGINAL
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        units = issue(root/'author')
        assembly, reader, jobs = root/'assembly', root/'reader', root/'jobs'
        install(assembly)
        shutil.copy2(HERE.parent/'compose_session.py', assembly/'compose_session.py')
        stage(reader, RECEIVE)
        jobs.mkdir()
        for arch in TARGETS:
            client = read(callers/arch/'client.o')
            compare(assembly, reader, jobs, arch, client, units/arch, earlier)
        replay(jobs)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: contrast.py WIDE_CALLERS')
    run(Path(sys.argv[1]).resolve())
