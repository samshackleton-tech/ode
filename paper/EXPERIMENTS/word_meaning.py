"""Check WordMeaning.lean against the exact contract translations.

    python3 paper/EXPERIMENTS/word_meaning.py NEW_DIRECTORY

Build the ordinary tools and SoundTop first. Only the original pairs have
object verdicts. The controls below are separate decoded statements.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from contract_evidence import CORE, HERE, audit, check_records, pinned_parts, read, require_assertions, save
import word_scalars as study

MANIFEST = '73aa58643ca708889f8f0b12297407679933b78209d8e6cdd5c74c22570e2af1'
FOCUS = ('halves-plain', 'halves-range', 'halves-asks', 'mixed-range', 'mixed-asks')
CASES = (0, 1, 4, 5, 2 * 2**32 + 1, 2**64 - 1)
THEOREMS = ('selected linked place ready exact_domain boundary meaning no_value outside '
            'result agree attainable impossible checked').split()


def pin(root):
    # The registered manifest names compiler inputs and proofs separately.
    # Hash both from each library. A failed attempt only recorded its input.
    entries = {}
    for p in root.rglob('*'):
        if not p.is_file():
            continue
        rel = p.relative_to(root)
        assert p.suffix != '.proof'
        if p.name == 'x.o':
            original, evidence = pinned_parts(read(p))
            entries[rel.as_posix()] = sha256(original).hexdigest()
            entries[rel.with_suffix('.proof').as_posix()] = sha256(evidence).hexdigest()
        elif p.name == 'input.sha256':
            assert not p.with_name('x.o').exists() and p.with_name('stop').exists()
            entries[rel.with_name('x.o').as_posix()] = read(p).decode()
        else:
            entries[rel.as_posix()] = sha256(read(p)).hexdigest()
    digest = sha256(json.dumps(entries, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    assert digest == MANIFEST, digest


def variants(source):
    def change(old, new):
        assert old != new and source.count(old) == 1, old
        return source.replace(old, new)

    def toggle(line):
        if line in source:
            return change(line+'\n', '')
        return change('stack 0\n', line+'\nstack 0\n')

    yield 'lower', toggle('atleast a1 1')
    yield 'upper', toggle('below a1 5')
    yield 'alignment', change('align a0 4', 'align a0 8')
    for name, op, var in [('argument', 'f0', 'a1'), ('lo', 'lo', 'a0'), ('hi', 'hi', 'a0')]:
        simple = f'(call {op} (name {var}))'
        cast = f'(call {op} (call counter (name {var})))'
        yield name, change(simple, cast) if simple in source else change(cast, simple)
    assert source.count('(call hi ') == 1
    swap = change('(call lo ', '(call first ')
    yield 'reverse', swap.replace('(call hi ', '(call lo ').replace('(call first ', '(call hi ')
    if '(bin <' in source:
        for i in (4, 6):
            yield f'test{i}', change('(bin < (name a0) (num 5))', f'(bin < (name a0) (num {i}))')


def jobs(root, controls):
    controls.mkdir()
    for label, arch, _, cid in study.cases(root):
        if label not in FOCUS:
            continue
        proof = audit.read_proof(root/'pairs'/label/arch/'x.o')
        name = 'ode_'+cid
        assert proof.decode() == f'for {name}\n'
        pf = controls/f'{label}-{arch}.raw'
        with pf.open('xb') as f:
            f.write(proof)
        instructions = set()
        for mode in study.READERS:
            src = root/mode/label/arch
            st = src/'x.statement'
            result = json.loads(read(src/'replay.json'))['result']
            if mode == 'A' and label.endswith('-asks'):
                assert result == 'translation' and not st.exists()
                continue
            passed = mode == 'P' or (mode == 'A' and label.startswith('halves'))
            assert result == ('shown' if passed else 'words')
            key = f'{arch}/{mode}/{label}/'
            yield key+'actual', name, st, pf, passed
            text = read(st).decode()
            code = tuple(line for line in text.splitlines() if line.startswith('i '))
            assert len(code) == 3
            instructions.add(code)
            dest = controls/key
            dest.mkdir(parents=True)
            for tag, changed in variants(text):
                copy = dest/(tag+'.statement')
                save(copy, changed)
                yield key+tag, name, copy, pf, passed
        assert len(instructions) == 1


# The controls differ from the requested reading. Some still have valid
# machine proofs. The keys are (reader, definition); each value lists the
# individual changes for which the supplied certificate still works.
SURVIVE = {
    ('A', 'halves'): {'alignment', 'lo', 'hi', 'lower', 'upper'},
    ('N', 'halves'): {'argument'},
    ('P', 'halves'): {'alignment', 'argument', 'lower', 'upper'},
    ('P', 'mixed'): {'alignment', 'lower', 'test6'},
}


def verify(item):
    key, name, statement, proof, original = item
    _, mode, label, tag = key.split('/')
    family = label.split('-')[0]
    accepted = original if tag == 'actual' else tag in SURVIVE.get((mode, family), set())
    if accepted:
        reason = 'shown'
    else:
        reason = study.WRONG if tag == 'reverse' and original else study.FOLLOW
    check_records(statement, proof, name, reason, reason)
    return accepted


def assess(items, replies, lines):
    require_assertions()
    output = iter(lines)
    for theorem in THEOREMS:
        axioms = 'propext, Quot.sound' if theorem == 'place' else 'propext, Classical.choice, Quot.sound'
        assert next(output) == f"'WordMeaning.{theorem}' depends on axioms: [{axioms}]", theorem
    counts = Counter()
    for (key, _, _, _, _), accepted in zip(items, replies, strict=True):
        _, mode, label, tag = key.split('/')
        original = tag == 'actual'
        row = next(output)
        assert row == f'job {key} {str(original).lower()} {str(accepted).lower()}', row
        counts[original, accepted] += 1
        if not original:
            continue
        for n in CASES:
            admitted = mode == 'A' or label == 'halves-plain' or 1 <= n < 5
            row = next(output)
            if admitted and accepted:
                assert row == f'run {key} {n} {n} 0 3072', row
                counts['run'] += 1
            else:
                assert row == f'entry {key} {n} {str(admitted).lower()}', row
    assert next(output, None) is None
    assert counts == {(True, True): 14, (True, False): 12, (False, True): 62,
                      (False, False): 140, 'run': 52}, counts
    print('Original statements: 26 match, 14 shown. Controls: 0/202 match, 62 shown.')
    print('Model executions:', counts['run'])


def run(out):
    require_assertions()
    out.mkdir(parents=True)
    root = out/'translations'
    study.run(root)
    pin(root)
    items = list(jobs(root, out/'controls'))
    with ThreadPoolExecutor(8) as pool:
        replies = list(pool.map(verify, items))
    args = [str(x) for key, name, st, pf, _ in items for x in (key, name, st, pf)]
    result = subprocess.run(['lake', 'env', 'lean', '--run', str(HERE/'WordMeaning.lean'),
                             '../core/x86.tab', '../arm64/arm64.tab', *args],
                            cwd=CORE, stdout=subprocess.PIPE, text=True)
    save(out/'meaning.log', result.stdout)
    result.check_returncode()
    pin(root)
    assess(items, replies, result.stdout.splitlines())


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: word_meaning.py NEW_DIRECTORY')
    run(Path(sys.argv[1]).resolve())
