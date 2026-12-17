"""A cOder's working file. The only route to a score is the usual full submission."""
from __future__ import annotations

import collections
import hashlib
import itertools
import re
import time


WORKFLOWS = ('batch', 'workshop')  # prior pairs
INCREMENTAL = ('editor', 'split', 'shared')
CONTRACT_FIRST = ('current', 'headers')
FORECAST = ('listing', 'forecast')
PAIRS = {'contract-first': CONTRACT_FIRST, 'forecast': FORECAST}
ENTRY_PROOF = CONTRACT_FIRST + FORECAST
NS = 1_000_000_000


class SessionClock:
    """Measure delivery, not subprocess lifetime. Never interrupt a local proof."""
    def __init__(self, trial):
        self.start = time.monotonic_ns()
        self.limit = trial['window_s'] * NS

    def elapsed(self):
        return time.monotonic_ns() - self.start

    def remaining(self):
        return max(0, self.limit - self.elapsed()) / NS

    def finish(self, cell):
        delivered = cell.get('delivery_ns')
        if cell['strict_pass'] != (delivered is not None):
            raise ValueError('missing delivery time or result')
        cell['late_pass'] = delivered is not None and delivered > self.limit
        if cell['late_pass']:
            cell['strict_pass'] = False
            cell['stopped_reason'] = 'late_pass'
        cell['wait_ns'] = delivered if cell['strict_pass'] else self.limit

INSTRUCTIONS = '''- Work on one persistent .ode file. You see its current numbered lines after each action.
  Line numbers are for editing, NOT part of the code. Start with an empty file.
- Reply with zero or more edits followed by ONE action. No prose or shell.
  Each edit is a header on its own line, then a fenced ```ode block:
    WRITE       replace the file
    APPEND      add lines to the end
    EDIT N M    replace lines N through M inclusive (empty block deletes them)
  All EDIT ranges use the old line numbers and must not overlap. EDIT 5 4 inserts
  before line 5. Use WRITE alone, or any number of EDITs followed by at most one APPEND.
- Choose one action on a final line OUTSIDE the fence:
    SHOW        save and display the current file
    ASM name    compile and inspect generated code for that function
    PROBE name  try concrete examples for that function (not a proof)
    SUBMIT      grade the entire program and return the result
  The action line ends the edit. Text after it is only a note; another command or
  fence rejects the turn. You can work on helpers before writing the entry.
  Tools use the private Ode convention for helpers. Only SUBMIT exports the entry.
  The whole file still has to parse. You decide what to work on and when to submit.
  For example, to add a helper to the end of your file and display it:
APPEND
```ode
fn take(x: u64) -> u64 ensures result == x stack(0) { return x }
```
SHOW
- A single complete ```ode block by itself means WRITE then SUBMIT. You may
  also reply with just SUBMIT for the current file. Only SUBMIT can succeed.
  Submit before exhausting the budget. Keep notes in source comments if needed.
  Only the latest file, tool report and a short action log carry forward.
  If offered a note index, LOAD lines go in a separate reply.'''


def _waves(tasks, models, targets, config):
    """Reverse each pair between waves, or balance all six triplet orders."""
    seed = config['seed']
    pairs = PAIRS.get(config.get('contrast'))
    orders = list(itertools.permutations(INCREMENTAL))
    if config['waves'] != 2 or not isinstance(seed, str) or not seed:
        raise ValueError('repeated assignments require two waves and a seed')
    if not pairs and ('contrast' in config or len(tasks) != len(orders)):
        raise ValueError('expected six tasks for triplets or a registered paired comparison')

    def rank(*fields):
        return hashlib.sha256('\n'.join((seed, *map(str, fields))).encode()).digest()

    for wave in range(1, config['waves'] + 1):
        groups = []
        for model, target in itertools.product(models, targets):
            shuffled = sorted(orders, key=lambda p: rank('seats', wave, model, target, *p))
            for index, task in enumerate(tasks):
                if pairs:
                    reverse = (rank('seats', model, target, task['id'])[0] & 1) ^ (wave - 1)
                    order = pairs[::-1] if reverse else pairs
                else:
                    order = shuffled[index]
                groups.append((rank('queue', wave, model, target, task['id']), task, model, target, order))
        for _, task, model, target, order in sorted(groups, key=lambda g: g[0]):
            for seat, flow in enumerate(order, 1):
                trial = dict(workflow=flow, wave=wave, seat=seat, window_s=config['window_s'], experience='exp_selfload')
                yield dict(task, trial=trial), model, target, f'{flow}_w{wave}'


def jobs(tasks, models, targets, config):
    """Admit a matched group together, without sharing any session state."""
    if type(config['window_s']) is not int or config['window_s'] <= 0:
        raise ValueError('expected a positive observation window in seconds')
    for keys in (models, targets, [t['id'] for t in tasks]):
        if not keys or len(keys) != len(set(keys)):
            raise ValueError('duplicate or empty Workshop dimension')
    if not all(t.get('native_harness') for t in tasks):
        raise ValueError('Workshop tasks require native tests')
    if 'waves' in config:
        return list(_waves(tasks, models, targets, config))
    out = []
    for i, t in enumerate(tasks):
        for j, m in enumerate(models):
            for k, target in enumerate(targets):
                for b, mode in enumerate(('prompt', 'selfload')):
                    first = (i+j+k+b) % 2
                    for flow in (WORKFLOWS[first], WORKFLOWS[1-first]):
                        trial = dict(workflow=flow, window_s=config['window_s'], experience='exp_' + mode)
                        out.append((dict(t, trial=trial), m, target, flow + '_' + mode))
    return out


def cache_env(work, trial, operation):
    """One private producer cache per session, except for B's local work."""
    separate = trial['workflow'] == 'split' and operation == 'PROVE'
    return {'ODE_PROOF_CACHE': str(work / ('helper-cache' if separate else 'proof-cache'))}


def prompts(system, user, trial):
    if trial['workflow'] != 'batch':
        # Replace delivery instructions only. Keep the same language and task material.
        a = system.index('- Output the complete')
        b = system.index('- Correctness first', a)
        c = system.index('- If the compiler', b)
        instructions = INSTRUCTIONS
        if trial['workflow'] in ENTRY_PROOF:
            instructions = instructions.replace('    SUBMIT ', '    PROVE name  check a helper or the entry with its dependencies (no delivery)\n    SUBMIT ')
            instructions = instructions.replace('Tools use the private Ode convention for helpers. Only SUBMIT exports the entry.',
                'Helpers use the private Ode convention unless you declare extern "C".')
            if trial['workflow'] == 'headers':
                instructions += '''
- Optional: to try a caller BEFORE implementing a function, append its ordinary
  header using HEADER. Put each HEADER after your other edits, even WRITE.
  For example, in an empty file:
WRITE
```ode
fn caller(x: u8) -> u64 ensures result == x + 1 stack(64) { return successor(x) }
```
HEADER
```ode
extern "C" fn successor(x: u8) -> u64 ensures result == x + 1 stack(0)
```
PROVE caller
  Each HEADER adds the header and one numbered body-needed row. No body, custom
  calling convention, features or recursion in this edit. Include extern "C",
  ensures and stack(N) with a number. Several HEADER blocks can follow in a turn.
  ASM can inspect a caller now. PROVE checks it under the listed promises only.
  EDIT the vacant row to a body including braces (here, EDIT 3 3 followed by a
  fenced block containing { return x + 1 }). Never type the marker yourself.
  PROBE needs actual callees. Fill or remove every gap before SUBMIT. After
  edits, ask again to see the current obligations.'''
        elif trial['workflow'] != 'editor':
            instructions = instructions.replace('    SUBMIT ', '    PROVE name  try to prove a helper with its dependencies, not the entry\n    SUBMIT ')
        if trial['workflow'] in FORECAST:
            system = '''You are a systems programmer improving a working High-Level Ode implementation.
Make it run faster on the target CPU over the workload described. Keep the exact
entry name, signature, mathematical definitions, contract ID and CPU requirements.
Use only High-Level Ode, no asm bodies. Use the supplied spec and std modules by
full digest. Factor repeated work with helpers, inline templates or unroll.

No hardware timing is available here. ASM shows registers and instructions. Use
PROVE on the entry as often as useful while comparing designs. SUBMIT the file
YOU choose. The first successful SUBMIT is final. The starting file is eligible
but keeping its machine code earns no speed improvement.

Actions have numbers, W1, W2, ... Two requests work on earlier files, without
edits. SHOW W3 2 reads page 2 of the tool report from W3. SUBMIT W3 chooses the
exact file from W3 if PROVE checked that entry against the required order. All
delivery checks still run. Leave time for your reply as well as those checks.
Prefer a small edit to rewriting a file near the end of the window.

''' + instructions.replace('Start with an empty file.', 'Start with the supplied numbered file.')
        else:
            system = system[:a] + system[b:c] + instructions
            user = user.replace('Return a single complete `.ode` file implementing',
                                'Your eventual SUBMIT must be a single complete `.ode` file implementing', 1)
    system += ("\n- A reply of just STOP ends work with no delivery and the full time penalty. "
               "Use it rather than repeating a failed submission or explaining that you cannot finish."
               f"\n- Finish within {trial['window_s']} seconds of real time. No limit on submissions. "
               "Your thinking, replies, tools, verification and native tests all take time. "
               "Only a complete program passing every check before the clock runs out counts. "
               + ("Use the time to improve execution speed; leave time for the final checks."
                  if trial['workflow'] in FORECAST else "Aim to finish as early as possible."))
    return system, user


def apply_action(source, reply, entry, *, helpers=True, workflow=None):
    """Validate the whole transaction against one snapshot before writing anything."""
    lines = source.splitlines()
    commands = collections.deque(reply.strip().splitlines())
    if commands and commands[0].strip() in ('```ode', '```'):
        commands.appendleft('WRITE')
    edits = []
    while commands:
        cmd = commands.popleft().strip()
        if not cmd:
            continue
        span = re.fullmatch(r'EDIT\s+([0-9]+)\s+([0-9]+)', cmd)
        if cmd not in ('WRITE', 'APPEND') and not span and not (cmd == 'HEADER' and workflow == 'headers'):
            break
        if not commands or commands.popleft().strip() not in ('```ode', '```'):
            raise ValueError('an edit needs a fenced ode block')
        body = []
        while commands and commands[0].strip() != '```':
            body.append(commands.popleft())
        if not commands:
            raise ValueError('missing closing fence')
        commands.popleft()
        if any('⟦' in line or '⟧' in line for line in body):
            raise ValueError('edit a body row by number; do not type the marker')
        if cmd == 'HEADER':
            if __package__:
                from .draft import header
            else:
                from draft import header
            f = header('\n'.join(body))
            body.append(f'⟦body needed: {f.name}⟧')
        if span:
            lo, hi = map(int, span.groups())
            if not (1 <= lo <= len(lines) and lo - 1 <= hi <= len(lines)):
                raise ValueError(f'EDIT outside current lines 1..{len(lines)}')
            edits.append((lo - 1, hi, body, 'EDIT'))
        else:
            edits.append((0 if cmd == 'WRITE' else len(lines), len(lines), body, cmd))
    else:
        if len(edits) != 1 or edits[0][3] != 'WRITE':
            raise ValueError('end the turn with one action, for example SHOW or SUBMIT')
        cmd = 'SUBMIT'
    action = re.fullmatch(r'(SHOW|SUBMIT)|(?:ASM|PROBE|PROVE)\s+([A-Za-z_][A-Za-z_0-9]*)', cmd)
    # A note cannot add another operation or supply more source blocks.
    conflict = any('```' in line or re.match(r'\s*(?:WRITE|APPEND|HEADER|EDIT|SHOW|SUBMIT|ASM|PROBE|PROVE|STOP|LOAD)\b', line)
                   for line in commands)
    if cmd.split()[:1] == ['LOAD']:
        raise ValueError('if offered, send LOAD by itself: one LOAD <filename> line per file, no edits or tool actions')
    if action and conflict:
        raise ValueError('another command or code block after the final action. '
                         'Send edits first, then one tool request or SUBMIT.')
    if not action or (not helpers and cmd.startswith('PROVE')):
        choices = 'SHOW, ASM name, PROBE name' + (', PROVE name' if helpers else '')
        raise ValueError(f'expected one final action: {choices} or SUBMIT')
    op, name = cmd.split()[0], action[2]
    if op == 'PROVE' and name == entry and workflow not in ENTRY_PROOF:
        raise ValueError('use SUBMIT to prove the entry')
    cut = next((i for i,e in enumerate(edits) if e[3] == 'HEADER'), len(edits))
    regular = edits[:cut]
    if any(e[3] != 'HEADER' for e in edits[cut:]):
        raise ValueError('put HEADER blocks after the other edits')
    if len(regular) > 1 and any(e[3] == 'WRITE' for e in regular):
        raise ValueError('WRITE replaces the file; do not combine it with EDIT or APPEND')
    if any(e[3] == 'APPEND' for e in regular[:-1]):
        raise ValueError('APPEND must come last among the edits, after all EDIT blocks')
    previous = len(lines) + 1
    for start, end, body, _ in sorted(regular, reverse=True):
        if end > previous or start == end == previous:
            raise ValueError(f'overlapping EDIT ranges at {start+1}..{end} and the edit starting at {previous+1}. '
                             'Use distinct lines in the same numbered file.')
        lines[start:end] = body
        previous = start
    for _, _, body, _ in edits[cut:]:
        lines.extend(body)
    updated = '\n'.join(lines) + ('\n' if lines else '')
    if '\x00' in updated:
        raise ValueError('source contains a NUL')
    if op != 'SHOW' and not updated.strip():
        raise ValueError('the file is empty')
    return updated, op, name, [dict(op=k, removed=b-a, added=len(c)) for a, b, c, k in edits]


def tool_command(python, cli, std, source, target, op, name, *, entry=None, external=False):
    # The model supplies one identifier, not a command line or filesystem path.
    if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', name):
        raise ValueError('expected a function identifier')
    command, options = {
        'ASM': ('advise', ['--asm']),
        'PROBE': ('refute', []),
        'PROVE': ('check', ['--verifier', 'both', '--search-summary', '--json']),
    }[op]
    if name != entry and not external:
        options.append('--as-helper')
    return [python, str(cli), command, str(source), '--target', target, '--fn', name, '--store', str(std), *options]


class LastStop:
    """One negative diagnostic per private workspace, never a proof or verdict.

    The target, tool revision, stores and proof settings are fixed for the
    session. Any intervening invocation invalidates the saved report.
    """
    def __init__(self):
        self.last = None

    def recall(self, command, source):
        if self.last:
            previous, text, step, rc, report = self.last
            if command == previous and text == source:
                return step, rc, f'Same source and operation as {step}. No new check.\n{report}'
        self.last = None
        return None

    def remember(self, command, source, step, rc, report, cause):
        if cause == 'workspace_storage':
            self.last = None
            return
        if ((rc == 2 and report.startswith('ode:')) or (rc == 1 and cause in ('proof_stop', 'counterexample'))):
            self.last = (command, source, step, rc, report)


# Leave room around a page for the action reference in a Workshop report.
PAGE = 5600


def excerpt(report, step):
    """Give the whole report or the first page, with a way to read every page."""
    return report if len(report) <= PAGE else page(report, step, 1)


def page(report, step, number):
    count = max(1, (len(report)+PAGE-1)//PAGE)
    if number < 1 or number > count:
        raise ValueError(f'W{step} report pages: 1..{count}')
    more = f'; SHOW W{step} {number+1} for the next page' if number < count else ''
    return f'Report W{step}, page {number}/{count}{more}:\n' + report[PAGE*(number-1):PAGE*number]


def earlier(reply, history):
    """Only the author can select a matching entry preview for submission."""
    match = re.fullmatch(r'(SHOW|SUBMIT) W([1-9][0-9]*)(?: ([0-9]+))?',reply.strip())
    if not match:
        return None
    op, ref, number = match.groups()
    i = int(ref)
    if i > len(history):
        raise ValueError('choose an earlier action number')
    step = history[i-1]
    if op=='SUBMIT':
        if number or 'forecast' not in step:
            raise ValueError('SUBMIT Wn needs an entry PROVE that met the chosen order')
        return i, None
    if step['op'] not in ('ASM','PROVE','PROBE'):
        raise ValueError('choose a tool report: SHOW Wn PAGE')
    return i, int(number or '1')


def previous_report(history, event):
    """A saved answer to the same local question in this session. Never a delivery."""
    op = event['op']
    if op not in ('ASM','PROVE'):
        return None
    for i in range(len(history),0,-1):
        prev = history[i-1]
        if (prev['op']==op and prev.get('fn')==event['fn'] and prev.get('source_b3')==event['source_b3']
                and (prev['result']=='run' or 'forecast' in prev)):
            return i
    return None


def status(source, cell, feedback):
    """Show the actual saved file, not the model's proposed edit."""
    history = cell['actions']
    offers = cell['trial']['workflow'] in FORECAST
    log = []
    older = len(history[:-8])
    if older:
        counts = collections.Counter(a['op'] for a in history[:older])
        log.append('Earlier actions: ' + ', '.join(f'{n} {op}' for op, n in counts.items()))
    for i, a in enumerate(history[older:], older+1):
        line = f"{i}: {a['op']} {a.get('fn') or ''} {a.get('result', '')}"
        log.append(('W' if offers else '') + line.strip())
    if offers:
        for i in range(len(history),0,-1):
            event = history[i-1]
            if 'forecast' in event:
                log.append(f'Most recent entry to meet the order: W{i}. SUBMIT W{i} to deliver that file, '
                           'or SUBMIT for the current file. Allow time for both audits and the native test.')
                break
    numbered = '\n'.join(f'{n}: {s}' for n, s in enumerate(source.splitlines(), 1))
    return ('\n'.join(log) + '\nCurrent file:\n' + (numbered or '(empty)')
            + '\nLast report:\n' + feedback + '\nReply with optional edits and one action, or LOAD if offered.')


def measure(cells):
    """All assigned sessions count. A missing answer is distinct from a missing record."""
    groups = {}
    repeated = any('wave' in c['trial'] for c in cells)
    new_pairs = next((pair for pair in PAIRS.values()
                      if any(c['trial']['workflow'] in pair for c in cells)), None)
    triple = repeated and not new_pairs
    flows = new_pairs or (INCREMENTAL if triple else WORKFLOWS)
    seats = set(range(1, len(flows)+1))
    for c in cells:
        trial = c['trial']
        wave = trial.get('wave')
        key = (c['task'], c['model'], c['target'], c['experience_mode'], wave)
        flow = trial['workflow']
        p = groups.setdefault(key, {})
        if (repeated or new_pairs) and (wave not in (1,2) or trial['experience'] != 'exp_selfload' or trial.get('seat') not in seats):
            raise ValueError(f'wrong group assignment for {key}')
        arm = f'{flow}_w{wave}' if repeated else flow + '_' + trial['experience'][4:]
        if (flow not in flows or flow in p or trial['experience'] not in ('exp_prompt', 'exp_selfload')
                or c['arm'] != arm or type(trial['window_s']) is not int or trial['window_s'] <= 0
                or c['experience_mode'] != ('prompt' if trial['experience'] == 'exp_prompt' else 'self-load')):
            raise ValueError(f'wrong or duplicate workflow for {key}')
        delivery = c.get('delivery_ns')
        window = trial['window_s'] * NS
        if delivery is not None and not (type(delivery) is int and delivery >= 0 and c['dual_verified']
                                         and c['verify2_pass'] and c['native_status'] == 'pass'
                                         and c.get('rounds_to_pass')):
            raise ValueError(f'incomplete success evidence for {key}')
        if ((delivery is None) != (c['native_status'] != 'pass')
                or c['strict_pass'] != (delivery is not None and delivery <= window)
                or c['late_pass'] != (delivery is not None and delivery > window)
                or c['wait_ns'] != (delivery if c['strict_pass'] else window)):
            raise ValueError(f'inconsistent clock for {key}')
        p[flow] = c
    counts = collections.Counter()
    for key, group in groups.items():
        if set(group) != set(flows):
            raise ValueError(f'missing workflow record for {key}')
        ids = {v.get('expected_contract_id') for v in group.values()}
        if len(ids) != 1 or not all(ids):
            raise ValueError(f'group differs on contract: {key}')
        if repeated and {c['trial']['seat'] for c in group.values()} != seats:
            raise ValueError(f'duplicate seat for {key}')
        if new_pairs:
            other = groups.get((*key[:-1], 3-key[-1]), {})
            if any(k not in other or group[k]['trial']['seat'] == other[k]['trial']['seat'] for k in flows):
                raise ValueError(f'expected a second pair with seats reversed for {key}')
        winners = [k for k in flows if group[k]['strict_pass']]
        if triple:
            counts['+'.join(winners) or 'none'] += 1
        else:
            counts[winners[0] if len(winners) == 1 else 'both' if winners else 'neither'] += 1
    windows = {c['trial']['window_s'] for c in cells}
    if len(windows) != 1:
        raise ValueError('expected one common window')
    horizon, = windows
    report = {'triplets' if triple else 'pairs': dict(counts), 'window_s': horizon}
    for flow in flows:
        cohort = [p[flow] for p in groups.values()]
        passes = sorted(c['delivery_ns'] for c in cohort if c['strict_pass'])
        report[flow] = dict(
            mean_wait_s=sum(c['wait_ns'] for c in cohort) / (NS * len(cohort)),
            deliveries_ns=passes, late=sum(c['late_pass'] for c in cohort),
            by_second={str(t): sum(x <= t*NS for x in passes) for t in (120, 300, 600, horizon) if t <= horizon},
        )
    if triple:
        report['seconds_saved'] = {f'{b}_over_{a}': report[a]['mean_wait_s'] - report[b]['mean_wait_s']
                                   for a, b in (('editor','shared'), ('editor','split'), ('split','shared'))}
    else:
        report['mean_seconds_saved'] = report[flows[0]]['mean_wait_s'] - report[flows[1]]['mean_wait_s']
    return report


def workflows(report):
    return next((pair for pair in PAIRS.values() if pair[1] in report),
                INCREMENTAL if 'triplets' in report else WORKFLOWS)


def format_score(report):
    """The score uses all assigned sessions, not just those that delivered."""
    triple = 'triplets' in report
    flows = workflows(report)
    counts = collections.Counter(report['triplets' if triple else 'pairs'])
    n = sum(counts.values())
    times = list(report[flows[0]]['by_second'])
    lines = ['### Time to a working library', '',
             f"A miss counts as {report['window_s']} seconds. The columns count complete deliveries by each time, out of {n} assignments per workflow.", '',
             '| Workflow | Mean wait | ' + ' | '.join(t + ' s' for t in times) + ' | Late passes |',
             '| --- | ---: |' + ' ---: |' * (len(times) + 1)]
    for flow in flows:
        row = report[flow]
        values = ' | '.join(str(row['by_second'][t]) for t in times)
        lines.append(f"| {flow} | {row['mean_wait_s']:.2f} s | {values} | {row['late']} |")
    if triple:
        lines += ['', 'Mean seconds saved per assignment (positive favors the first workflow):', '']
        lines += [f"- {k.replace('_over_', ' over ')}: {v:+.2f} s" for k,v in report['seconds_saved'].items()]
        lines += ['', 'Timely deliveries within triplets: ' + ', '.join(f'{k}: {v}' for k,v in sorted(counts.items())) + '.']
        return '\n'.join(lines)
    a, b = flows
    label = 'Workshop' if b == 'workshop' else b
    lines += ['', f"Mean seconds saved per assignment by {label}: {report['mean_seconds_saved']:+.2f}.",
              f"Pairs delivered on time: both {counts['both']}, {a} only {counts[a]}, "
              f"{label} only {counts[b]}, neither {counts['neither']}."]
    return '\n'.join(lines)


def milestones(cell):
    """Observe accepted snapshots and primary cache writes, never diagnostic probes."""
    first_entry = first_helper = first_submit = None
    before_entry = stops = 0
    hits = collections.Counter()
    last_writer = {}
    for event in cell['actions']:
        op = event['op']
        if first_entry is None and event.get('entry_present'):
            first_entry = event['reply_ns']
        if op == 'SUBMIT':
            row = cell['rounds'][event['round']-1]
            if first_submit is None:
                first_submit = event['elapsed_ns']
        elif op == 'PROVE':
            row = event
            if first_entry is None and not event.get('is_entry'):
                before_entry += 1
                stops += event['result'] == 'stopped'
            if first_helper is None and event['result'] == 'shown' and not event.get('is_entry'):
                first_helper = event['elapsed_ns']
        else:
            continue
        primary = [f for f in row.get('proof_search', {}).values() if f['role']=='primary']
        for fn in sorted(primary, key=lambda f:f.get('order', -1)):
            key = fn.get('cache_key')
            if not key:
                if fn['source'] == 'cache':
                    hits['unknown'] += 1
                continue
            location = row.get('cache'), key
            if fn['source'] == 'cache':
                from_op = last_writer.get(location, 'unknown')
                hits[f'{from_op}_to_{op}'] += 1
            if fn.get('saved'):
                last_writer[location] = op
    return dict(first_entry_reply_ns=first_entry, first_helper_shown_ns=first_helper,
                first_submit_ns=first_submit, pre_entry_requests=before_entry,
                pre_entry_stops=stops, primary_reuse=dict(hits))


def summary(cell):
    """Separate local work from attempts to deliver an object. Count each search once."""
    actions = cell['actions']
    counts = collections.Counter(a['op'] for a in actions if a['op'] != 'SUBMIT')
    searches = [r.get('proof_search', {}) for r in cell['rounds'] + actions]
    primary = [f for s in searches for f in s.values() if f.get('role') == 'primary']
    design = {}
    if cell['trial']['workflow'] in FORECAST:
        design['forecasts'] = sum('forecast' in a for a in actions)
        design['asm_queries'] = counts['ASM']
        design['saved_reports'] = sum('saved_report' in a for a in actions)
        design['earlier_submissions'] = sum('chosen' in a for a in actions)
    if cell['trial']['workflow'] in CONTRACT_FIRST:
        if __package__:
            from .workshop_pairs import history
        else:
            from workshop_pairs import history
        design['design'] = history(cell)
    return dict(
        trial=cell['trial'], expected_contract_id=cell['expected_contract_id'], local_actions=dict(counts),
        **design,
        **(milestones(cell) if 'wave' in cell['trial'] else {}),
        edits=sum(e['op'] == 'EDIT' for a in actions for e in a.get('edits', ())),
        helper_passes=sum(a['op'] == 'PROVE' and not a.get('is_entry') and a['result'] == 'shown' for a in actions),
        primary_queries=sum(a['queries'] for f in primary for a in f['attempts']),
        primary_cache_hits=sum(f.get('source') == 'cache' for f in primary),
        note_requests=len(cell.get('experience_loads', ())),
        storage_faults=sum(x.get('stop_cause') == 'workspace_storage' for x in cell['rounds'] + actions),
        late_reply='late_reply' in cell, queue_wait_s=cell.get('queue_wait_s'),
        delivery_ns=cell.get('delivery_ns'), wait_ns=cell['wait_ns'], late_pass=cell['late_pass'],
    )
