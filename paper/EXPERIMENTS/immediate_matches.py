"""Ask an experimental adviser which links need no extra arithmetic proof.

    python3 paper/EXPERIMENTS/immediate_matches.py build NEW_ADVISER_DIR
    python3 paper/EXPERIMENTS/immediate_matches.py try ADVISER_DIR PREP CERTIFICATE OUT

The diagnostic is confined to a copy of the prover's helper. Final verification
uses the usual two binaries, neither built here. See prereg-immediate-matches.md.
"""
import argparse
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys

from contract_evidence import CORE, ode_canon, read, save
from ladder_continuation import LIMIT, Script, inputs
from operation_boundary import Boundary, Stop, build, replay, resolve
from swap_carrier import CORRECTED_ID, ENTRY
import session

# Only in the failure message at end of input. A successful sameUse on
# an empty item stream needs no supplementary proof from the producer.
BEFORE = r'''        let holdLine := if canHold then "h 1\n" else ""'''
AFTER = r'''        let immediate := (heldValues s.spec).zipIdx.filterMap fun ((other, _), k) =>
          if !ms.contains (toString k) then none
          else match sameUse ctx s c other (Items.ofList []) with
            | .ok _ => some (toString k)
            | .error _ => none
        let immediateLine := "i " ++ String.intercalate " " immediate ++ "\n"
        let holdLine := immediateLine ++ (if canHold then "h 1\n" else "")'''


def make(directory, *, advice=None):
    directory.mkdir()
    original = read(CORE/'Core.lean')
    assert sha256(original).hexdigest() == '4c5b40511d5221422660f851b9d46d3be70a7bb366a674be2f95e2c533bdabcd'
    assert original.decode().count(BEFORE) == 1
    for name in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'Arithmetic.lean',
                 'Table.lean', 'Machine.lean', 'Contract.lean', 'Reader.lean', 'ProveMain.lean'):
        shutil.copyfile(CORE/name, directory/name)
    if advice is None:
        shutil.copyfile(CORE/'Advice.lean', directory/'Advice.lean')
    else:
        save(directory/'Advice.lean', advice)
    save(directory/'Core.lean', original.decode().replace(BEFORE, AFTER))
    for name in ('Core.lean', 'Advice.lean'):
        print('adviser', name, 'SHA-256', sha256(read(directory/name)).hexdigest(), flush=True)
    subprocess.run(['lake', 'build', 'odeprove'], cwd=directory, check=True)
    assert not (directory/'.lake/build/bin/odeverify').exists()


def immediate(r):
    row, = [l for l in r.lines if l.startswith('i ')]
    slots = tuple(map(int, row.split()[1:]))
    assert set(slots) <= set(r.held_matches) and len(set(slots)) == len(slots)
    return slots


class Meter(Script):
    """Separate the new local work from Python's requests. Include previews."""
    def __init__(self, *args):
        super().__init__(*args)
        self.local = Counter()

    def query(self, *records):
        sent = self.q.sent
        r = super().query(*records)
        assert self.q.begun == 1
        if r.is_need('held'):
            if sent == self.q.sent:
                self.local['cached replies'] += 1
            else:
                self.local['held replies'] += 1
                self.local['comparisons'] += len(r.held_matches)
                self.local['immediate'] += len(immediate(r))
        return r


class Direct(Boundary):
    def __init__(self, names, compare, poison):
        super().__init__(names)
        self.compare = compare
        self.poison = poison

    def candidates(self, s):
        slots = immediate(s.r)
        self.stats['questions'] += 1
        self.stats['possible'] += len(s.r.held_matches)
        self.stats['immediate'] += len(slots)
        if self.compare:
            full = super().candidates(s)
            assert slots == tuple(i for i, _ in full), (slots, [k for k, _ in full])
            return full
        if len(slots) > 1:
            raise Stop('several immediate matches')
        if not slots:
            return []
        chosen, = slots
        other = None
        if self.poison:
            other = next((k for k in s.r.held_matches if k != chosen), None)
            if other is not None:
                print('deliberately replaced', chosen, 'by', other)
                chosen = other
        answer = s.query(f't held {chosen}')
        if other is not None:
            assert answer.is_need('same'), ('expected a missing argument equality', answer.raw[:120])
            self.poison = False
        if not (answer.is_need('spec') or answer.is_need('held')):
            raise Stop('local choice did not suffice: ' + answer.raw.splitlines()[0])
        return [(chosen, answer)]


def attempt(args):
    args.out.mkdir()
    canon = ode_canon.canonicalize_file(str(args.prep/'shared.ode'), ENTRY, 'arm64')
    assert canon['contract_id'] == CORRECTED_ID
    strategy = Direct(resolve(canon, args.names), args.compare, args.poison)
    st, head, start = inputs(args.prep)
    ordinary = session.EXE
    alternate = args.directory/'.lake/build/bin/odeprove'
    assert alternate.is_file() and not alternate.samefile(ordinary)
    try:
        session.EXE = str(alternate.resolve())
        s = Meter(st, 'h16', head, start, LIMIT)
        try:
            body = build(s, strategy, args.shift)
        except Stop as exc:
            if not args.poison or strategy.poison:
                raise
            print('CONTROL_OK: altered advice rejected, no proof found:', exc)
            return
        finally:
            print('adviser', dict(s.local))
    finally:
        session.EXE = ordinary
    assert not args.poison, 'the control did not stop at a rival'
    replay(args.prep, args.certificate, args.out, st, head, start, body, args.shift)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    commands.add_parser('build').add_argument('directory', type=Path)
    trial = commands.add_parser('try')
    for path in ('directory', 'prep', 'certificate', 'out'):
        trial.add_argument(path, type=Path)
    trial.add_argument('names', nargs='*')
    test = trial.add_mutually_exclusive_group()
    test.add_argument('--compare', action='store_true')
    test.add_argument('--poison', action='store_true')
    trial.add_argument('--shift', action='store_true')
    args = parser.parse_args()
    if args.action == 'build':
        make(args.directory)
    else:
        try:
            attempt(args)
        except Stop as e:
            if args.poison:
                parser.error(f'control stopped before testing the substitution: {e}')
            sys.exit(f'no proof found: {e}')
