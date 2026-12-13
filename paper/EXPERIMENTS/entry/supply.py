"""Add the same two proof blocks to one supplier's original units.

Private stage of trial.py. Use just the commission, the four units for
this supplier on each target and the ordinary tools. The outputs are
attempts, not releases. The supplier does not have the caller.
"""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from session_supply import OPS, TARGETS, audit, inputs, put, read, statement
from elf_fixture import changed

# A bare open expands the inner call needed as a number. For the last
# step select the outer answer by its index among the calls so far.
ADD = {
    'start': (b'check 0\n'
              b'fact (bin == (call answer (call initial (name x))) (name x))\n'
              b't open\nt open 1\n'),
    'feed': (b'check 0\n'
             b'fact (bin == (call answer (call absorb (name s) (name b))) '
             b'(bin ^ (call answer (name s)) (name b)))\n'
             b't open\nt open\nt open 2\n'),
}


def extend(blob, role):
    if role not in ADD:
        return blob
    records = audit.embedded_proof(audit.parse_elf64(blob))
    label, rest = records.split(b'\n', 1)
    assert label == b'for '+role.encode() and rest == b't open 0\n'
    return changed(blob, body=label+b'\n'+ADD[role]+rest)


def attempt(arch):
    source = Path('units')/arch
    folder = Path('new')/arch
    folder.mkdir(parents=True)
    for role in (*OPS, 'entry'):
        name = role+'.o'
        put(folder/name, extend(read(source/name), role))
    # The operations form a complete job. The jump still needs a caller.
    with TemporaryDirectory() as temp:
        private = Path(temp)
        inputs(folder, arch, private)
        st, pf = private/'roles.statement', private/'roles.proof'
        job = [statement.table_for(st), st, pf]
        lean, rust = [subprocess.run([*cmd, *job], capture_output=True, text=True)
                      for cmd in ([audit._find_odeverify()], audit._find_verify2())]
    if lean.returncode == rust.returncode == 0:
        assert all(not r.stderr and r.stdout.startswith('shown') for r in (lean,rust))
        return True
    assert lean.returncode == rust.returncode == 1, (lean,rust)
    assert 'in feed' in lean.stdout+lean.stderr, lean
    assert 'in `feed`' in rust.stdout+rust.stderr, rust
    return False


if __name__ == '__main__':
    if sys.flags.optimize or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise RuntimeError('run with assertions and ODE_PROOF_CACHE=0')
    replies = [attempt(arch) for arch in TARGETS]
    for arch, ok in zip(TARGETS, replies, strict=True):
        print(arch, 'shown' if ok else 'no proof found at feed')
    raise SystemExit(0 if all(replies) else 2)
