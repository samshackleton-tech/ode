"""One measured return-case position, in disposable tools only.

    python3 paper/EXPERIMENTS/comparison_placement.py BASELINE
    python3 paper/EXPERIMENTS/case_start.py BASELINE NEW_DIRECTORY

Use the base and result revisions specified in prereg-case-start.md and the
results. No changes to the tool directories from which the experiment runs.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from comparison_placement import (CORE, EXPECTED, SHOWN, examine, isolate, pack, producer,
                                  programs, read, save, summary)
import statement


def replace(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


# Move the existing case walk earlier in the disposable driver, so that we
# can use its error position as well as its successful spans. When the
# second child fails, a completed first child with n splits had n+1 leaves.
STOP = '''private structure LeafStop where
  why : String
  first : Nat
  depth : Nat
  bodies : Nat

'''

NOTE = r'''private def reportCase (ctx : Ctx) (st : DriverState) (arr : Array Item) (msg : String) : String := Id.run do
  if !(msg.startsWith "need compare\n" || msg.startsWith "need below\n") then return msg
  if let some (first, cols) := st.returnSite then
    return msg ++ s!"\ncase-start {first} {cols} {RETURN_DEPTH} 0"
  let .afterClears _ _ _ _ _ s pc i :: _ := st.stack | return msg
  let some (.tag "split" _) := arr[st.next]? | return msg
  match shape i.effect with
  | .ret | .retLink _ =>
    match caseSpans ctx pc RETURN_DEPTH s (itemsAt arr st.next) with
    | .error e =>
      if e.why == msg then
        return msg ++ s!"\ncase-start {e.first} {s.nvars} {e.depth} {e.bodies}"
      return msg ++ "\ncase-start mismatch"
    | .ok _ => return msg ++ "\ncase-start mismatch"
  | _ => return msg

'''

# Count actual replies, not Python requests that reuse a saved reply.
METER = r'''  if text.startsWith "need compare\n" || text.startsWith "need below\n" then
    for line in text.splitOn "\n" do
      if line.startsWith "case-start " then IO.eprintln line
'''


def adviser():
    raw = read(CORE/'ProveMain.lean')
    assert sha256(raw).hexdigest() == 'e5c9f4cd74b3666cbea1d95088c884e941a962615e787f308a5db292d5d065ac'
    src = raw.decode()
    src = replace(src, '  let out ← IO.getStdout', METER + '  let out ← IO.getStdout')
    src = replace(src, '  stack : List StepTask\n',
                  '  stack : List StepTask\n  returnSite : Option (Nat × Nat) := none\n')
    src = replace(src, "next := it'.next, stack := .retEnsures (symEnvAfter",
                  "next := it'.next, returnSite := some (it.next, s.nvars), stack := .retEnsures (symEnvAfter")
    src = replace(src, "else .next { st with next := it'.next, stack := tail }\n    | .finishPlace",
                  "else .next { st with next := it'.next, stack := tail, returnSite := none }\n    | .finishPlace")
    start, end = src.index('/-- Locate both arms'), src.index('/-- Observe only a straight-line')
    walk = src[start:end]
    src = src[:start] + src[end:]
    walk = replace(walk, 'Except String', 'Except LeafStop')
    walk = replace(walk, 'throw "missing split row"', 'throw ⟨"missing split row", first, fuel, 0⟩')
    walk = replace(walk, 'let (b, stop) ← caseSpans', 'let (b, stop) ← (caseSpans')
    walk = replace(walk, 's.facts } mid\n', '''s.facts } mid).mapError fun e =>
      { e with bodies := e.bodies + a.size + 1 }
''')
    walk = replace(walk, '← symReturnBody ctx s it',
                   '← (symReturnBody ctx s it).mapError fun msg => ⟨msg, it.next, fuel, 1⟩')
    src = replace(src, '← caseSpans ctx pc RETURN_DEPTH s (itemsAt arr cur.next)',
                  '← (caseSpans ctx pc RETURN_DEPTH s (itemsAt arr cur.next)).mapError LeafStop.why')
    i = src.index('/-- Advance from the latest checkpoint')
    src = src[:i] + STOP + walk + NOTE + src[i:]
    return replace(src, "(.error msg', cs)", "(.error (reportCase ctx cur arr msg'), cs)")


CUT = '''def _case_line(head, proof, reply, row):
    notes = [line.split()[1:] for line in reply.lines if line.startswith('case-start ')]
    if not notes or notes == [['mismatch']]:
        return None
    note, = notes
    first, columns, depth, _ = map(int, note)
    if depth <= 0 or any(int(v[1:]) >= columns for v, _ in row.c):
        return None
    # The index is local to the function, including any supplied items.
    start = next(i for i in range(len(head)-1, -1, -1) if head[i].startswith('for '))
    first -= _step_depth(head[start+1:])
    if first == 0:
        return 0
    for i, line in enumerate(proof, 1):
        if line == 'q' or line.startswith(('t ', 'k ', 'clear ')):
            first -= 1
            if first == 0:
                return i if line != 't split' else None
    return None


'''

TRY = '''                    if nonneg:
                        d = -d
                    cut = _case_line(self.lines, proof, rep, d)
                    if cut is not None:
                        self.saw_undecided_order = True
                        if allow_split and split_depth < self.split_depth_cap and self.split_tries < self.split_tries_cap:
                            cand = proof[:cut] + ["t split", "k " + row_text(dict(d.c), d.k)]
                            ans = self.ask(cand)
                            if ans != said and (ans == "shown" or ans.startswith("need ")):
                                self.split_tries += 1
                                with self.speculative() as ok:
                                    done = self.solve(cand, allow_split=allow_split, split_depth=split_depth + 1, in_spec=in_spec)
                                    if done is not None:
                                        ok[0] = True
                                        return done
                        elif allow_split and self.fast_fail:
                            self.fast_limit_reasons.add(f"case-split limit (depth {self.split_depth_cap}, tries {self.split_tries_cap})")
'''


def located():
    source = producer('previous')
    start = source.index('                    self.saw_undecided_order = True')
    end = source.index('                    if not in_spec:', start)
    source = source[:start] + TRY + source[end:]
    return replace(source, 'def _step_depth(proof):', CUT + 'def _step_depth(proof):')


def build(out):
    guide, tools = out/'guide', out/'tools'
    guide.mkdir()
    for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Arithmetic.lean',
                 'Table.lean', 'Machine.lean', 'Contract.lean', 'Core.lean', 'Reader.lean', 'Advice.lean'):
        shutil.copy2(CORE/name, guide/name)
    save(guide/'ProveMain.lean', adviser())
    subprocess.run(['lake', 'build', 'odeprove'], cwd=guide, check=True)
    assert not (guide/'.lake/build/bin/odeverify').exists()
    isolate(tools, 'previous')
    engine = Path('.lake/build/bin/odeprove')
    shutil.copy2(guide/engine, tools/'proof-core'/engine)
    save(tools/'proof-core/prove.py', located())
    for f in (guide/'ProveMain.lean', tools/'proof-core/prove.py'):
        print(f.name, len(read(f).splitlines()), 'lines', sha256(read(f)).hexdigest())


def intact(out):
    tools = out/'tools/proof-core'
    for f in ('Core.lean', '.lake/build/bin/odeverify', 'verify2-rs/target/release/ode-verify2'):
        assert read(CORE/f) == read(tools/f)
    assert read(out/'guide/Core.lean') == read(CORE/'Core.lean')
    assert read(out/'guide/ProveMain.lean').decode() == adviser()
    assert read(tools/'prove.py').decode() == located()
    assert read(out/'guide/.lake/build/bin/odeprove') == read(tools/'.lake/build/bin/odeprove')


def notes(log):
    for line in log.splitlines():
        # The producer keeps the original question and offers no cut. The
        # experiment must still make disagreement visible to the observer.
        if line == 'case-start mismatch':
            raise AssertionError('case walk and ordinary replay disagree')
        tag, *fields = line.split()
        assert tag == 'case-start' and len(fields) == 4, line
        yield tuple(map(int, fields))


def compare(baseline, out):
    total = bodies = 0
    for fn in programs():
        for arch in ('x86_64', 'arm64'):
            src = baseline/'inputs'/fn/arch/(fn+'.ode')
            prior = baseline/'cursor'/fn/arch
            dest = out/'cases'/fn/arch
            obj, pf, result = pack(out/'tools', src, fn, arch, dest)
            assert read(obj) == read(src.with_suffix('.o')) == read(prior/'x.o')
            stats = summary(result)
            assert not stats['stopped'], stats
            log = dest/'stderr.log'
            marks = list(notes(read(log).decode())) if log.exists() else []
            total += len(marks)
            bodies += sum(n for _, _, _, n in marks)
            if fn in SHOWN['cursor']:
                assert result['verdict'] == 'shown'
                detail = examine(obj, pf, EXPECTED[fn], fn not in SHOWN['original'])
                assert read(pf) == read(prior/'x.proof')
            else:
                assert result['verdict'] == 'no proof found' and stats['splits'] == 0
                selected = result['selected']
                assert selected == json.loads(read(prior/'pack.json'))['selected']
                if fn == 'before_return':
                    assert not marks
                else:
                    assert fn == 'parity' and marks
                    width = len(selected['arithmetic']['raw_goals'][0]) - 1
                    assert all(width > cols for _, cols, _, _ in marks)
                detail = selected['pc'], selected['request']
            print(fn, arch, result['verdict'], stats, detail)
    print('actual notes', total, 'extra leaf evaluations', bodies)
    assert (total, bodies) == (104, 96), 'check the diagnostic work counts'


def replay(baseline, out, fn, arch, prefix, batches=''):
    """Ask both advisers the same questions, including checkpoint rollbacks."""
    import re
    st = baseline/'inputs'/fn/arch/(fn+'.statement')
    symbol = 'ode_' + EXPECTED[fn]
    head = out/'sample.head'
    save(head, '\n'.join(['for ' + symbol] + prefix) + '\n')
    def ask(exe):
        cmd = [str(exe), '--only', statement.table_for(str(st)), str(st), str(head), symbol]
        return subprocess.run(cmd, input=batches, text=True, capture_output=True, check=True)
    ordinary = ask(CORE/'.lake/build/bin/odeprove')
    trial = ask(out/'tools/proof-core/.lake/build/bin/odeprove')
    assert re.sub(r'\ncase-start [^\n]+', '', trial.stdout) == ordinary.stdout
    assert not ordinary.stderr
    assert trial.stderr.splitlines() == [l for l in trial.stdout.splitlines() if l.startswith('case-start ')]
    return list(notes(trial.stderr))


def controls(baseline, out):
    # Test the actual generated reader, including a supplied prefix and a
    # boundary between split and row that is not a legal insertion point.
    subprocess.run([sys.executable, '-c', r'''
import prove
head = ['for g', 't lt', 'for f', 't live']
body = ['r -1', 'q', 't split', 'k 0', 't open 1']
def cut(note):
    r = prove.parse_reply('need compare\ngs 0 0:1\ncase-start ' + note + '\n')
    return prove._case_line(head, body, r, prove.parse_row('0 0:1', True))
assert cut('mismatch') is None
assert cut('1 1 0 1') is None and cut('1 0 8 0') is None
assert [cut(f'{k} 1 8 0') for k in range(7)] == [None, 0, 2, None, 4, 5, None]
'''], cwd=out/'tools/proof-core', check=True)
    # Withhold the note by using the ordinary adviser and the same new
    # Python producer. Do not change either verifier.
    absent = out/'absent'
    isolate(absent, 'previous')
    save(absent/'proof-core/prove.py', located())
    for arch in ('x86_64', 'arm64'):
        def body(fn):
            return read(out/'cases'/fn/arch/'x.proof').decode().splitlines()[1:]
        raw = body('keep_left')
        def send(xs):
            return f'lines {len(xs)}\n' + '\n'.join(xs) + '\n'
        batches = ''.join(map(send, (raw[:2], raw[2:4], raw[4:5], raw[5:6])))
        batches += 'back\n' + send(raw[5:6]) + send(raw[6:])
        trace = replay(baseline, out, 'keep_left', arch, [], batches)
        # Current item, remaining depth and replayed leaves. The second
        # arm of the outer split has greater remaining depth than its sibling's children.
        assert [(i, k, n) for i, _, k, n in trace] == [
            (0, 8, 0), (2, 7, 1), (4, 6, 1), (5, 6, 2), (6, 7, 3), (6, 7, 3)]
        width, = {w for _, w, _, _ in trace}
        full = replay(baseline, out, 'keep_left', arch, ['t split', 'k 0'] * 8)
        assert full == [(16, width, 0, 1)]
        for fn in ('inline_change', 'changed'):
            raw = body(fn)
            before = raw[:raw.index('t split')]
            assert len(before) == 12 and before.count('q') == 2
            if fn == 'changed':
                before.append('t open 0')
            assert replay(baseline, out, fn, arch, before) == [(2, width+2, 8, 0)]
        raw = body('distance')
        at = [i for i, line in enumerate(raw) if line == 't open 0']
        assert replay(baseline, out, 'distance', arch, raw[:at[0]+1]) == [(6, width, 8, 0)]
        assert replay(baseline, out, 'distance', arch, raw[:at[1]+1]) == [(15, width, 7, 1)]
        assert replay(baseline, out, 'parity', arch, []) == [(0, width+3, 8, 0)]
        for fn in ('keep_left', 'changed', 'inline_change'):
            src = baseline/'inputs'/fn/arch/(fn+'.ode')
            obj, _, result = pack(absent, src, fn, arch, out/'withheld'/fn/arch)
            assert read(obj) == read(src.with_suffix('.o'))
            assert result['verdict'] == 'no proof found' and result['selected']['request'] == 'need compare'
            assert summary(result)['splits'] == 0
        print(arch, 'positions, replies, depth and withheld diagnostics agree')


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    baseline, out = [Path(path).resolve() for path in sys.argv[1:]]
    out.mkdir()
    build(out)
    compare(baseline, out)
    controls(baseline, out)
    intact(out)
