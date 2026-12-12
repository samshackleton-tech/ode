"""Reuse arithmetic from a checked export, not its call slots or registers.

    python3 paper/EXPERIMENTS/reuse_arithmetic.py COMPONENT_BUILD NEW_DIRECTORY

COMPONENT_BUILD is the output of reduction_component.py build. Build the
ordinary verifiers, adviser and Lean's arith test program first. This is
the fixed comparison in prereg-reuse-arithmetic.md, not an Ode reader.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

from carry_link import capture, link_words
from contract_evidence import BAD_ROW, CORE, audit, check, ode_canon, read, save, text
from ladder_argument import lines, verify_prefix
from ladder_continuation import Script
import ode_proof_view as view
import prove
from reduction_component import CID, MATH, OBJECTS, SOURCE, SYMBOL, audited

DONORS = {'x86_64': '88db359d36b7efb9502abd38f9d5893bdf3986b60c5baf7ff4bb07e4aecee8e1',
          'arm64': '14e215d2b35acebe8628266e119de4a01fabd85b07b9464da0c17d4883e0f0d8'}
# Reproduction pins for the new build. The expected contract is the
# original CID, checked on the source before either search.
SWAPPED = {'x86_64': '7i2qlku72ddmfbo6iquhov7i3ftl6t7tqu6hhxwdslvifmpbruqa',
           'arm64': 'nuf3kby3rpf6vl4om7tk3kqhahrrpassmaaf6nblvwjrf2hjosua'}
ORDER = ['h0', 'h1', SYMBOL]
ARITH = ('entail', 'same', 'compare', 'below')


class Stop(Exception):
    """A limit on the author-side substitution, not a verifier verdict."""


def shape(row):
    return row.k, tuple(sorted(a for _, a in row.c))


def by_coefficient(row):
    columns = {a: name for name, a in row.c}
    if len(columns) != len(row.c):
        raise Stop('ambiguous coefficients')
    return columns


def question(reply):
    goal = prove.parse_row(reply.raw_goals[0], reply.sparse_rows)
    by_coefficient(goal)
    return (reply.need_kind, *shape(goal)), goal


def substitute(row, names):
    return prove.klin.Lin([(names[v], a) for v, a in row.c], row.k)


def abstract(goal, records):
    # (0, a) names the variable with coefficient a in the question. If
    # absent there, use its coefficient where it first occurs in this
    # deduction. No parameter retains a machine column number.
    names = {v: (0, a) for v, a in goal.c}
    rows = []
    for line in records:
        if not line.startswith('r '):
            break
        row = prove.parse_row(line[2:])
        by_coefficient(row)
        for v, a in row.c:
            names.setdefault(v, (len(rows) + 1, a))
        rows.append(substitute(row, names))
    tail = tuple(records[len(rows):])
    if rows:
        assert tail[-1] == 'q' and all(l.startswith('s ') for l in tail[:-1])
    else:
        assert len(tail) == 1 and tail[0] in ('t eq', 't lt', 't gt', 't ge')
    return tuple(rows), tail


def collect(deductions):
    pieces = {}
    for key, piece in deductions:
        if pieces.setdefault(key, piece) != piece:
            raise Stop('conflicting deductions')
    return pieces


def instantiate(rows, goal, facts, extend, counts):
    """Bind by the question alone, or also by premises with one match."""
    names = {(0, a): v for v, a in goal.c}
    missing = {v for row in rows for v, _ in row.c} - set(names)
    counts['extra'] += len(missing)
    if missing and not extend:
        raise Stop(f'{len(missing)} parameters absent from the question')
    trials = 0
    while missing:
        before = len(missing)
        for row in rows:
            new = {v for v, _ in row.c if v in missing}
            if not new or len(new) == len(row.c):
                continue  # complete, or no connection to a known column yet
            signature = shape(row)
            used = set(names.values())
            matches = set()
            for fact in facts:
                if trials >= 65536:
                    raise Stop('row comparison limit')
                trials += 1
                counts['comparisons'] += 1
                counts['peak'] = max(counts['peak'], trials)
                if shape(fact) != signature:
                    continue
                cols = by_coefficient(fact)
                pairs = tuple((v, cols[a]) for v, a in row.c)
                # Bound names must agree. Fresh ones take distinct columns
                # because all coefficients in this row are distinct.
                if all(w not in used if v in new else w == names[v] for v, w in pairs):
                    matches.add(pairs)
            if len(matches) != 1:
                raise Stop('ambiguous premise' if matches else 'missing premise')
            names.update(matches.pop())
            missing -= new
        if len(missing) == before:
            raise Stop('no connection')
    available = set(facts)
    available.add(prove.negation(goal))
    records = []
    for row in rows:
        local = substitute(row, names)
        if local not in available:
            raise Stop('missing premise')
        records.append('r ' + prove.row_text(dict(local.c), local.k))
    return records


def inputs(source, folder, arch, objects):
    """Copy just four inputs. The last header must have an empty body."""
    folder.mkdir()
    for f in ('x.o', 'red.statement', 'combined', 'header'):
        shutil.copyfile(source/f, folder/f)
    obj, st = folder/'x.o', folder/'red.statement'
    data = read(obj)
    assert ode_canon.blake3_b32(data) == objects[arch]
    clause, = audit.parse_elf64(data)['by_name']['.ode.ocl']
    assert ode_canon.blake3_b32(clause['body']) == CID
    bound = ode_canon.bind_symbol(clause['body'].decode(), SYMBOL) + '\n'
    combined = read(folder/'combined').decode()
    assert combined.startswith(bound)
    assert lines(prove.statement(combined, [(str(obj), n) for n in ORDER])).encode() == read(st)
    head = read(folder/'header').decode().splitlines()
    assert head[-1] == 'for ' + SYMBOL
    verify_prefix(st, SYMBOL, head[:-1], folder/'prior.proof', 'shown')
    return obj, st, head, combined[len(bound):]


def learn(source, folder, arch):
    obj, st, head, helpers = inputs(source, folder, arch, OBJECTS)
    proof = folder/'donor.proof'
    shutil.copyfile(source/'red.proof', proof)
    assert sha256(read(proof)).hexdigest() == DONORS[arch]
    audited(obj, proof, arch)
    order, definitions, raw = audit.split_proof_bundle(read(proof).decode())
    assert order == ORDER and definitions == helpers
    items = view._items(view._index(order, raw, 0)[SYMBOL])
    found = []
    s = Script(st, SYMBOL, head, [], 256)
    try:
        s.ask()
        for item in items:
            records = [' '.join(tokens) for _, tokens in item]
            if s.r.need_kind in ARITH:
                key, goal = question(s.r)
                found.append((key, abstract(goal, records)))
            s.give(*records)
    finally:
        s.q.close()
    assert s.r.is_shown and lines(head + s.body) == raw
    counts = Counter(k for k, _ in found)
    print(arch, 'donor replay', s.asks, 'requests')
    for k, (rows, tail) in collect(found).items():
        extra = {v for row in rows for v, _ in row.c if v[0] != 0}
        print(k[0], 'uses', counts[k], 'extra', len(extra), 'rows', len(rows),
              'steps', sum(t.startswith('s ') for t in tail))
    return found, s.body


class Receiver(Script):
    def __init__(self, st, head, pieces, extend, reverse):
        super().__init__(st, SYMBOL, head, [], 256)
        self.pieces = pieces
        self.extend, self.reverse = extend, reverse
        self.cost, self.uses = Counter(), Counter()

    def arithmetic(self):
        while self.r.need_kind in ARITH:
            key, goal = question(self.r)
            if key not in self.pieces:
                raise Stop('missing deduction')
            rows, tail = self.pieces[key]
            facts = [prove.parse_row(x, self.r.sparse_rows) for x in self.r.raw_facts]
            if self.reverse:
                facts.reverse()
            records = instantiate(rows, goal, facts, self.extend, self.cost) if rows else []
            self.give(*records, *tail)
            self.uses[key] += 1


def attempt(st, head, book, extend, reverse, dest):
    s = Receiver(st, head, book, extend, reverse)
    reason = None
    try:
        link_words(s)
    except Stop as e:
        reason = str(e)
        save(dest.with_suffix('.stop'), reason + '\n' + s.r.raw)
    finally:
        s.q.close()
    save(dest, lines(s.body))
    print(dest.name, s.asks, 'requests', dict(s.cost), reason or 'complete candidate')
    return s, reason


def challenge(first, book):
    # Use a real incomplete transfer's pending question. Only the ambiguous
    # alternatives here are synthetic. None of them go to a verifier.
    key, goal = question(first)
    rows, _ = book[key]
    facts = [prove.parse_row(x, first.sparse_rows) for x in first.raw_facts]
    known = {(0, a): v for v, a in goal.c}
    partial = next(r for r in rows if 0 < sum(v in known for v, _ in r.c) < len(r.c))
    example = next(f for f in facts if shape(f) == shape(partial) and
                   all(f.get(known[v]) == a for v, a in partial.c if v in known))
    extra = next(n for n, _ in example.c if n not in known.values())
    fresh = max(int(n[1:]) for row in facts + [goal] for n, _ in row.c) + 1
    another = substitute(example, {v: (f'v{fresh:05d}' if v == extra else v) for v, _ in example.c})
    for order in (facts + [another], [another] + facts):
        try:
            instantiate(rows, goal, order, True, Counter())
        except Stop as e:
            assert str(e) == 'ambiguous premise', e
        else:
            raise AssertionError('chose between distinct bindings')
    try:
        by_coefficient(prove.parse_row('0 1 1'))
    except Stop as e:
        assert str(e) == 'ambiguous coefficients'
    else:
        raise AssertionError('broke a tie by position')


def faults(body):
    # Exchange two variables consistently in the first arithmetic group.
    # This retains the calculation but denies a different goal.
    wrong = body.copy()
    a, b = [prove.parse_row(line[2:]).c[0][0] for line in body[:2]]
    exchange = {a: b, b: a}
    for i, line in enumerate(body):
        if not line.startswith('r '):
            break
        row = prove.parse_row(line[2:])
        wrong[i] = 'r ' + prove.row_text({exchange.get(v, v): k for v, k in row.c}, row.k)
    assert wrong != body
    yield 'binding', wrong
    broken = body.copy()
    j = next(j for j, line in enumerate(body) if line.startswith('s '))
    step = body[j].split()
    step[2] = str(int(step[2]) + 1)
    broken[j] = ' '.join(step)
    yield 'multiplier', broken


def receive(st, head, found, out):
    """No receiving proof, donor positions, target name or column map."""
    complete = []
    for reverse in (False, True):
        book = collect(reversed(found) if reverse else found)
        suffix = '-reversed' if reverse else ''
        first, reason = attempt(st, head, book, False, reverse, out/('direct' + suffix))
        assert reason == '6 parameters absent from the question' and first.asks == 35
        challenge(first.r, book)
        full, reason = attempt(st, head, book, True, reverse, out/('extended' + suffix))
        assert not reason and full.r.is_shown and full.counts['refutation'] == 17
        assert full.uses == Counter(key for key, _ in found)
        complete.append((full.body, full.asks, full.cost, first.body, first.r.raw))
    assert complete[0] == complete[1]

    key = next(iter(first.uses))
    rows, steps = book[key]
    # A local premise one unit stronger no longer occurs in the facts.
    changed = ((rows[0] - 1, *rows[1:]), steps)
    for name, replacement, why in [('absent', None, 'missing deduction'),
                                    ('stronger', changed, 'missing premise')]:
        faulty = book.copy()
        if replacement is None:
            del faulty[key]
        else:
            faulty[key] = replacement
        stop, reason = attempt(st, head, faulty, True, False, out/name)
        assert reason == why and stop.asks == 1
    try:
        collect(found + [(key, changed)])
    except Stop as e:
        assert str(e) == 'conflicting deductions'
    else:
        raise AssertionError('chose a conflicting deduction')
    return complete[0][0]


def trial(src, arch, objects, found, literal, out):
    obj, st, head, helpers = inputs(src, out, arch, objects)
    frozen = read(obj)

    def verify(label, body, bad=False):
        path = out.parent/(out.name + '.literal.proof') if label == 'literal' else out/(label + '.proof')
        blob = audit.format_proof_bundle(ORDER, helpers, lines(head + body))
        save(path, blob)
        r = check(obj, path, CID, BAD_ROW if bad else None)
        assert r['binary_b32'] == objects[arch] and read(obj) == frozen and read(path) == blob.encode()
        if bad:
            for name, ending in [('odeverify', 'in ' + SYMBOL), ('verify2', f'(in `{SYMBOL}`)')]:
                assert r['verifiers'][name]['output'].strip().endswith(ending)
            print(label, 'rejected at export')
        else:
            assert r['target'] == arch.replace('_', '-')
            assert r['abi'].startswith('AAPCS64' if arch == 'arm64' else 'SysV AMD64')
            assert (r['obligations']['stack'], r['obligations']['trace']) == ('256', 'nothing')
            c = r['coverage']
            assert c['functions'] == 3 and c['code_bytes'] == c['text_bytes']
            print(out.name, 'both shown', c['instructions'], 'instructions', c['text_bytes'],
                  'bytes, proof', len(blob.encode()), 'bytes')

    verify('literal', literal, True)
    body = receive(st, head, found, out)
    verify('red', body)
    wrong = list(faults(body))
    for label, changed in wrong:
        verify(label, changed, True)

    # Ask a different question of the first group: do the steps refute
    # their written rows, without regard to where those rows came from?
    groups = [body] + [changed for _, changed in wrong]
    data = ''.join(lines(b[:b.index('q') + 1]) for b in groups)
    arith = CORE/'.lake/build/bin/arith'
    r = subprocess.run([str(arith)], input=data, text=True, capture_output=True, check=True)
    assert r.stdout.split() == ['y', 'y', 'n'], r.stdout
    print('calculation alone: original yes, exchanged columns yes, wrong multiplier no')


def exchange(source, out):
    code, math = read(source/'red.ode'), read(source/'math.ode')
    assert ode_canon.blake3_b32(code) == SOURCE and ode_canon.blake3_b32(math) == MATH
    a, b = '    pack_limbs(&out a,&t)\n', '    pack_limbs(&out b,y)\n'
    assert code.decode().count(a + b) == 1
    swapped = code.decode().replace(a + b, b + a)
    out.mkdir()
    src = out/'red.ode'
    save(src, swapped)
    save(out/'math.ode', math.decode())
    for arch in OBJECTS:
        assert ode_canon.canonicalize_file(str(src), 'red', arch)['contract_id'] == CID
    for arch in OBJECTS:
        dest = out/arch
        dest.mkdir()
        history = capture(src, dest, entry='red', arch=arch, symbol=SYMBOL, expected=CID)
        save(dest/'search.json', json.dumps(history))
        assert ode_canon.blake3_b32(read(dest/'x.o')) == SWAPPED[arch]


def no_search(*args, **kwargs):
    raise AssertionError('arithmetic search during transfer')


def run(source, out):
    exchange(source, out/'swapped')
    # Only setup runs the ordinary prover. Neither direction gets the
    # other direction's deductions. The verifiers always run as supplied.
    with patch.object(prove, 'refutation', no_search):
        for donor, target in [('x86_64', 'arm64'), ('arm64', 'x86_64')]:
            found, literal = learn(source/donor, out/('donor-' + donor), donor)
            trial(source/target, target, OBJECTS, found, literal, out/(target + '-original'))
            trial(out/'swapped'/target, target, SWAPPED, found, literal, out/(target + '-swapped'))
    # Compare only after all the transfers. Both original proofs are pinned.
    for arch in OBJECTS:
        original, swapped = [out/(arch + '-' + tag) for tag in ('original', 'swapped')]
        before, after = text(original/'x.o'), text(swapped/'x.o')
        delta = sum(x != y for x, y in zip(before, after, strict=True))
        assert delta
        for folder in (original, swapped):
            assert sha256(read(folder/'red.proof')).hexdigest() == DONORS[arch]
        print(arch, delta, 'different text bytes, both proofs match the earlier certificate')


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    source, destination = [Path(x).resolve() for x in sys.argv[1:]]
    if destination.exists():
        raise SystemExit('Choose a fresh destination')
    with TemporaryDirectory() as td:
        try:
            run(source, Path(td))
        finally:
            shutil.copytree(td, destination)
