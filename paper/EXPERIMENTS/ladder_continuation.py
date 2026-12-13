"""Directed continuation on the experimental AArch64 statement.

    python3 paper/EXPERIMENTS/ladder_continuation.py SWAP_DIRECTORY NEW_DIRECTORY

Use the output of swap_carrier.py's ladder mode. All slot numbers below are
part of a recipe for this frozen fixture, not rules of the language.
"""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import sys

from advance import local_decision
from contract_evidence import audit, check, issue, ode_canon, read, save
from ladder_argument import lines, verify_prefix
from swap_carrier import CORRECTED_ID, OLD_ID, capture_statement, crossed
import prove
import session

OBJECT = '7r3i5shpa2t2o2ozmkgmryhwwqydxbssene3c2n4xhg3szb7xglq'
STATEMENT = 'e8d50c37b94c692aede9ad5d406ef7df2758f90ff0f743554ca86412cf5544cf'
PHASE_ONE = '6dab9b5254937032697660e8abe2f82c34c73838067da3693de293566574ecc6'
LIMIT = 8192


class Script:
    """Submit each decision with its evidence. No restarts or alternate guesses."""
    def __init__(self, st, name, head, body, budget):
        self.q = session.Session(str(st), head, name, only=True, with_pc=True)
        self.body = list(body)
        self.budget = budget
        self.asks = 0
        self.counts = Counter()

    def query(self, *records):
        if self.asks >= self.budget:
            raise ValueError('directed request limit')
        self.asks += 1
        return prove.parse_reply(self.q.ask(self.body + list(records)))

    def take(self, records, answer):
        assert answer.is_need() or answer.is_shown, answer.raw[:200]
        self.body.extend(records)
        for line in records:
            if line.startswith('t '):
                self.counts[line.split()[1]] += 1
        self.counts['refutation'] += records.count('q')
        self.r = answer

    def ask(self):
        self.take((), self.query())

    def give(self, *records):
        assert records and not self.r.is_shown
        self.take(records, self.query(*records))

    def arithmetic(self):
        while self.r.need_kind in ('below', 'compare', 'same', 'entail'):
            answer = local_decision(self.r)
            assert answer, (self.r.need_kind, self.r.raw_goals)
            self.give(*answer)

    def branches(self):
        while self.r.need_kind in ('branch', 'branch_neq'):
            facts = [prove.parse_row(x, self.r.sparse_rows) for x in self.r.raw_facts]
            if self.r.is_need('branch_neq'):
                # Choose the two strict inequalities, not a single disequality.
                # The first branch adds g > 0. Its premise is not in the reply.
                g = prove.parse_row(self.r.raw_goals[0], self.r.sparse_rows)
                assert len(g.c) == 1 and g.c[0][1] == 1
                facts.insert(0, prove.negation(-g))
            pf = prove.refutation(facts, 0)
            if pf:
                self.give('t dead', *prove.proof_text(pf))
            else:
                self.give('t live')

    def expand(self, i):
        assert self.r.is_need('spec')
        self.give(f't open {i}')

    def reveal(self, slots, action):
        for i in slots:
            assert self.r.spec_meta[i][3] == 1  # a call whose value we have
            self.expand(i)
            while self.r.is_need('held'):
                if action == 'hold':
                    assert self.r.can_hold
                self.give('t ' + action)
            assert self.r.is_need('spec')

    def link(self, *slots):
        for i in slots:
            assert self.r.is_need('held')
            if i is None:
                self.give('t open')
            else:
                assert i in self.r.held_matches, (i, self.r.held_matches)
                self.give(f't held {i}')


def prepare(s, phase):
    """Expose the results. Open initializers, but keep field operations intact."""
    if phase == 7:
        s.reveal(range(28, 32), 'open')   # AA * BB
        s.reveal(range(32, 36), 'hold')   # E * G: keep both arguments
        s.reveal(range(48, 56), 'hold')   # G = AA + F, E = AA - BB
        s.reveal(range(60, 64), 'hold')   # F = 121665 * E
    elif phase == 8:
        s.reveal(range(28, 36), 'hold')   # two products, each a square
        s.reveal(range(36, 40), 'open')   # sum
        s.reveal(range(44, 48), 'open')   # difference
    elif phase != 12:
        s.reveal(range(28, 32 if phase == 9 else 36), 'open')


def match_results(s, phase, word):
    """The first word establishes intermediate equalities. The other seven
    use the same equalities. Nested call arguments are visited right to left."""
    if phase == 12:
        return  # the four idle slots
    first = {5: 16, 7: 20, 8: 16, 9: 4}.get(phase, 8)
    for j in range(4 if phase == 9 else 8):
        if word == 0:
            if phase == 6:
                s.link(None)  # square(x) = multiply(x, x)
            elif phase == 7 and j < 4:
                s.link(None, 7, 6, 5, 4, None)  # expose E, then the product
                for g in (11, 10, 9, 8):
                    if j == 0:
                        s.link(None, 3, 2, 1, 0)  # expose F within G once
                    s.link(g)
            elif phase == 8:
                hi = 11 if j < 4 else 15
                s.link(None, *range(hi, hi - 4, -1), None)
        s.link(first + j)


def direct_interval(r, column):
    """Check which direct bounds the selected branch supplied."""
    assert r.is_need('below')
    facts = [prove.parse_row(x, r.sparse_rows) for x in r.raw_facts]
    bounds = [(v.c[0][1], v.k) for v in facts if len(v.c) == 1 and v.c[0][0] == f'v{column:05d}']
    assert {1, -1} <= {a for a, _ in bounds}, ('missing interval bound', column, bounds)
    return max(-c for a, c in bounds if a == 1), min(c for a, c in bounds if a == -1)


def current_step(s, phase, word):
    left, right = prove._goal_operands(s.r)
    assert left == 4 + 2 * word and s.r.spec_meta[right][1] == 'ladder'
    current = 20 + word
    assert s.r.spec_meta[current][1:3] == ('ladder', 1)
    s.expand(current)
    assert s.r.spec_meta[right][1] == 'f23'
    s.expand(right)
    assert s.r.raw_goals == ('-4080 87:1',)
    interval = direct_interval(s.r, 115)
    assert interval == (phase, 15 if phase == 12 else phase), interval
    s.arithmetic()
    return interval


def back_edge(s, phase):
    start = s.asks
    s.branches()
    prepare(s, phase)
    for word in range(8):
        interval = current_step(s, phase, word)
        match_results(s, phase, word)
        # Now the next iteration is the same call on both sides.
        assert s.r.is_need('spec')
        s.expand(prove._goal_operands(s.r)[1])
    print('phase interval', interval, 'eight words, requests', s.asks - start, flush=True)


def finish(s):
    start = s.asks
    for word in range(8):
        result, = prove._goal_operands(s.r)
        assert s.r.spec_meta[result][1] == '__ode2_elem_runladder_o_17'
        s.expand(result)
        s.expand(20 + word)
        step, = [i for i, f, g, *_ in s.r.spec_meta if g and f == 'f23']
        s.expand(step)
        assert s.r.is_need('below') and s.r.raw_goals == ('-4080 87:1',)
        s.arithmetic()
        assert s.r.carry_ks == (0,)
        s.give('t carry 0')
        s.arithmetic()
    assert s.r.is_shown
    print('exit, eight words, requests', s.asks - start)


def inputs(folder):
    st = folder/'shared.statement'
    obj = read(folder/'shared.o')
    assert ode_canon.blake3_b32(obj) == OBJECT
    embedded, = audit.parse_elf64(obj)['by_name']['.ode.ocl']
    assert ode_canon.blake3_b32(embedded['body']) == CORRECTED_ID
    assert sha256(read(st)).hexdigest() == STATEMENT
    prefix = read(folder/'shared-end.prefix')
    assert sha256(prefix).hexdigest() == PHASE_ONE
    body = read(folder/'shared.body').decode().splitlines()
    assert len(body) == 196 and prefix.endswith(lines(body).encode())
    head = prefix.decode().splitlines()[:-len(body)]
    assert head[-3:-1] == ['marked x12 x0 x30', 'marked_frame -16 -120 -128 -136 -144']
    head[-3] += ' x1 x2'
    head[-2] += ' -24 -32 -40 -48 -88 -96 -104 -112'
    return st, head, body


def ladder(folder, out):
    st, head, body = inputs(folder)
    s = Script(st, 'h16', head, body, LIMIT)
    try:
        s.ask()
        for phase in (10, 11, 12, 2, 3, 4, 5, 6, 7, 8, 9):
            back_edge(s, phase)
        finish(s)
    finally:
        s.q.close()
    print('directed', s.asks, 'requests from line 196, including first query', dict(s.counts))
    print('body', len(s.body), 'lines', prove._step_depth(s.body), 'items')
    verify_prefix(st, 'h17', head + s.body, out/'through16.proof', 'shown')

    # Negative control: omit the last link from the value of the terminating call to the output.
    j = max(i for i, line in enumerate(s.body) if line == 't carry 0')
    verify_prefix(st, 'h17', head + s.body[:j], out/'no-link.proof', 'need spec')
    return s.asks


def inverse(s):
    # At entry, both sides reduce to the same initial inversion loop.
    for word in range(4):
        s.expand(prove._goal_operands(s.r)[0])
        while s.r.is_need('held'):
            s.link(None)
        wrapper, = [i for i, f, g, *_ in s.r.spec_meta if g and f == 'f40']
        s.expand(wrapper)

    # In bits 2 and 4 only the base is squared. In all other bits
    # the accumulator is also multiplied by the base.
    for interval in ((2, 2), (4, 4), (5, 254), (3, 3), (0, 1)):
        square_only = interval in ((2, 2), (4, 4))
        s.branches()
        s.reveal(range(20, 24 if square_only else 28), 'open')
        for word in range(4):
            current = 16 + word
            assert s.r.spec_meta[current][1:3] == ('f41', 1)
            s.expand(current)
            assert s.r.raw_goals == ('-255 85:1',) and direct_interval(s.r, 85) == interval
            s.arithmetic()
            if word == 0:
                first = 4 if square_only else 8
                for k in range(first, first + 4):
                    s.link(None, k)  # a square is a product
                for k in range(12, 16):
                    s.link(None)  # expose the conditional accumulator
                    s.arithmetic()
                    if not square_only:
                        s.link(k)
            else:
                s.link(*range(8, 12 if square_only else 16))
    # The return writes a whole range via init. Prove it word by word.
    s.give('t each')
    for word in range(4):
        s.expand(20)  # initializer
        s.expand(21)  # promised word
        s.expand(16 + word)
        s.arithmetic()
        assert s.r.carry_ks == (0,)
        s.give('t carry 0')


def export(s):
    # Identify the same mathematical calls on the machine side, once.
    for i in range(8):
        s.expand(i)   # runladder results
    for i in range(12, 20):
        s.expand(i)   # start
        while s.r.is_need('held'):
            assert s.r.can_hold
            s.give('t hold')   # decoded input
    for i in range(20, 32):
        s.expand(i)   # decode and ladder wrappers
    for i in range(8, 12):
        s.expand(i)   # final product
        if i == 8:
            for _ in range(4):
                assert s.r.is_need('held') and s.r.can_hold
                s.give('t hold')  # inverse
            s.link(None, None, None, None)  # initializer
    s.reveal(range(44, 48), 'open')
    for i in range(56, 60):
        s.expand(i)   # inverseword
        while s.r.is_need('held'):
            s.link(None)
    for byte in range(32):
        result, = prove._goal_operands(s.r)
        assert s.r.spec_meta[result][1] == 'f1'
        s.expand(result)
        while s.r.is_need('held'):
            matches = s.r.held_matches
            assert len(matches) <= 1, (byte, matches)
            s.link(matches[0] if matches else None)
        extract, = [i for i, f, g, *_ in s.r.spec_meta if g and f == 'f2']
        s.expand(extract)
        if s.r.is_need('spec') and s.r.opened:
            assert 0 in s.r.carry_ks
            s.give('t carry 0')
            s.arithmetic()


def rest(folder, out, asks):
    # Rebuild from source for the exact helper contracts and loop declarations.
    save(out/'x25519_spec.ode', read(folder/'x25519_spec.ode').decode())
    st, obj, spec, items = capture_statement(out, 'full', read(folder/'shared.ode').decode())
    assert read(obj) == read(folder/'shared.o') and sha256(read(st)).hexdigest() == STATEMENT
    order = [sym for _, sym, _ in items]
    assert order == [f'h{i}' for i in range(18)] + ['ode_' + CORRECTED_ID]
    embedded, = audit.parse_elf64(read(obj))['by_name']['.ode.ocl']
    bound = ode_canon.bind_symbol(embedded['body'].decode(), order[-1]) + '\n'
    assert spec.startswith(bound)
    raw = read(out/'through16.proof').decode().splitlines()
    for (_, name, decls), recipe in zip(items[-2:], (inverse, export)):
        raw.append('for ' + name)
        if name == 'h17':
            regs = prove.REGISTERS_ARM
            _, _, writes, _ = prove.fn_statement_info(str(st), name, regs)
            keep = {88: prove.loop_written_regs(writes, 88, regs)}
            raw.extend(prove.places(decls, keep, name=name, regs=regs, marked={88: ['x0', 'x1', 'x30']},
                                    marked_frame={88: [-40, -48, -56, -64]}))
        else:
            assert not decls
        s = Script(st, name, raw, [], LIMIT - asks)
        try:
            s.ask()
            recipe(s)
            assert s.r.is_shown
        finally:
            s.q.close()
        asks += s.asks
        print(recipe.__name__, s.asks, 'requests', len(s.body), 'lines', dict(s.counts), flush=True)
        raw.extend(s.body)
    print('complete directed attempt', asks, 'requests')
    helpers = spec[len(bound):]
    proof = audit.format_proof_bundle(order, helpers, lines(raw)).encode()
    library = issue(obj, proof, out/'ladder.o')
    result = check(library, cid=CORRECTED_ID)
    assert result['target'] == 'arm64' and result['abi'].startswith('AAPCS64')
    print(result['verdict'], result['coverage'], len(proof), 'proof bytes', ode_canon.blake3_b32(proof))
    crossed(library, OLD_ID)
    # Same code and ID, but choose a different product in phase 5.
    choice = raw.index('t held 16', raw.index('for h16'), raw.index('for h17'))
    raw[choice] = 't held 8'
    other = audit.format_proof_bundle(order, helpers, lines(raw)).encode()
    bad = issue(obj, other, out/'other-product.o')
    reason = {'odeverify': 'the value held is of another use', 'verify2': 'mismatched call'}
    check(bad, cid=CORRECTED_ID, failure=reason)
    print('the previous ID and the wrong product both failed as expected')


if __name__ == '__main__':
    if sys.flags.optimize:
        raise SystemExit('Run with assertions enabled')
    os.environ['ODE_PROOF_CACHE'] = '0'
    folder, out = map(Path, sys.argv[1:])
    out.mkdir()
    rest(folder, out, ladder(folder, out))
