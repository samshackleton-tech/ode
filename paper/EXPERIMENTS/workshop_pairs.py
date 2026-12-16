"""Matched Workshop pairs. Run on the published JSON; no model or session access.

The runner calls history() before it discards per-action records. These are
observations, not scoring conditions. The assigned pair is the timing unit.
"""
from collections import Counter, defaultdict
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import sys

if __package__:
    from . import incremental, workshop
else:
    import incremental, workshop

RUN = 'crucible32-ode2-contract-first-c653'
HERE = Path(__file__).resolve().parent
BASE, NEW = workshop.CONTRACT_FIRST
NS = workshop.NS
LEVELS = {
    'zstd_frame_decode': 'returning anchor',
    'radix64_crc': 'new composite', 'zlib_stored': 'new composite',
    'ustar_file': 'new boundary',
    'x25519': 'returning frontier', 'zstd_huffman_literals': 'returning frontier',
}


def history(cell):
    """What work happened before the first parsed body, and what was replayed?

    Follow a hit back to an actual verified selection in this session. A
    digest by itself, a diagnostic probe, or a second search earns no reuse.
    A later write, even of identical bytes, starts a new chain.
    """
    facts = Counter()
    seen = set()
    had_entry = False
    previous = {}
    retained = {}
    first_submit = False
    for action in cell['actions']:
        op = action['op']
        bodies = action.get('bodies')
        if bodies is not None:
            seen.update(bodies)
            had_entry |= bool(action['entry_present'])
        facts['headers'] += sum(e['op'] == 'HEADER' for e in action.get('edits', ()))
        facts['blocked'] += op == 'BLOCKED'
        if op not in ('PROVE','SUBMIT'):
            continue
        event = action if op == 'PROVE' else cell['rounds'][action['round']-1]
        is_entry = action.get('is_entry', False)
        subject = action.get('fn')
        draft = action.get('draft') or {}
        required = draft.get('required', {})
        pending = set(action.get('pending', ()))
        status = action.get('result')
        local = op == 'PROVE' and status in ('conditional','shown')
        if local:
            if (not all(action['verifiers'][v]['ok'] for v in ('odeverify','verify2'))
                    or bool(required) != (status == 'conditional') or not set(required) <= pending):
                raise ValueError('inconsistent local evidence')
        if cell['trial']['workflow'] == BASE and (pending or required or facts['headers']):
            raise ValueError('control received a header')
        if op == 'SUBMIT':
            if pending:
                raise ValueError('submission still owes a body')
            first_submit = True
        elif bodies is not None and subject in bodies:
            if not is_entry and not had_entry:
                facts['bottom'] += 1
                facts['bottom_shown'] += status == 'shown'
            if is_entry and not first_submit:
                facts['early_entry_checks'] += 1
            if status == 'conditional':
                facts['conditional'] += 1
                facts['premises'] += len(required)
                facts['conditional_entry'] += is_entry
            # A caller check is top-down only when we saw its actual calls to
            # a gap and never saw a body with that name in a parsed snapshot.
            fresh = set(required) - seen
            if fresh:
                facts['top'] += 1
                facts['top_stops'] += status == 'stopped'
                facts['top_replays'] += status == 'conditional'
                facts['chosen_entry'] += (is_entry and status == 'conditional'
                                          and draft.get('entry_contract') == cell['expected_contract_id'])
            for gap in fresh:
                k = subject, gap
                prev = previous.get(k)
                previous[k] = action
                if prev is None or prev['draft']['required'][gap] == required[gap]:
                    continue
                facts['revised_links'] += 1
                if prev['result'] == 'stopped' and status == 'conditional':
                    facts['stop_to_replay'] += 1
                    if (prev.get('stop_cause') == 'proof_stop'
                            and prev['draft']['body_source'] == draft['body_source']
                            and {**prev['draft']['required'], gap:required[gap]} == required):
                        facts['isolated_changes'] += 1
        primary = [(name,row) for name,row in event.get('proof_search', {}).items() if row['role'] == 'primary']
        for sym, row in sorted(primary, key=lambda x:x[1].get('order',-1)):
            key = row.get('cache_key')
            if not key:
                continue
            loc = event.get('cache'),key
            if row.get('saved'):
                retained.pop(loc,None)
            if row['source'] == 'cache' and loc in retained:
                before = retained[loc]
                if op == 'SUBMIT':
                    facts['local_to_pack'] += 1
                    facts['conditional_to_pack'] += before['conditional']
                    if event['category'] == 'passed':
                        facts['in_delivery'] += 1
                        if before['conditional']:
                            facts['conditional_delivered'] += 1
                            facts['same_records'] += row['records_sha256'] == before['raw']
                            facts['nonempty_records'] += row['record_count'] > 0
                            facts['chosen_entry_delivered'] += before['chosen'] and sym == 'ode_'+cell['expected_contract_id']
                else:
                    facts['local_to_local'] += 1
            if local and row.get('function',sym) == subject and (row.get('saved') or row['source'] == 'cache'):
                old = retained.get(loc)
                # An intervening local hit does not erase the earlier check.
                if not old or (not old['conditional'] and status == 'conditional'):
                    retained[loc] = dict(raw=row['records_sha256'],conditional=status == 'conditional',
                        chosen=(is_entry and status == 'conditional' and bool(set(required)-seen)
                                and draft.get('entry_contract') == cell['expected_contract_id']))
    mode = ('mixed' if facts['bottom'] else 'top') if facts['top'] else ('bottom' if facts['bottom'] else 'neither')
    return dict(mode=mode, **{k:v for k,v in facts.items() if v})


def receipt_records(raw, submitted):
    """After full receipt verification, compare the actual embedded proof to
    the submitted section measurements. Never load a proof from the cache.
    """
    sections = {}
    for line in raw.splitlines(keepends=True):
        if line.startswith(b'for '):
            name = line[4:].rstrip(b'\n').decode('utf-8')
            if name in sections:
                raise ValueError('duplicate proof section')
            sections[name] = []
        elif sections:
            sections[name].append(line)
        else:
            raise ValueError('expected a proof section')
    search = submitted['proof_search']
    if not sections or set(search) != set(sections):
        raise ValueError('section names differ')
    for name, lines in sections.items():
        row = search[name]
        if (row['role'] != 'primary' or len(lines) != row['record_count'] or
                hashlib.sha256(b''.join(lines)).hexdigest() != row['records_sha256']):
            raise ValueError('proof records differ for '+name)
    return len(sections)


def groups_for(results, config):
    if results['status'] != 'complete' or len(results['cells']) != results['total_cells']:
        raise ValueError('need complete results')
    if (results['run_id'] != config['name'] or any(results[k] != config[k] for k in ('models','targets','tasks'))
            or set(results['tasks']) != set(LEVELS)):
        raise ValueError('wrong registered matrix')
    cells = results['cells']
    if workshop.measure(cells) != results['paired_outcomes']:
        raise ValueError('clock totals differ')
    tasks = [json.loads((HERE/'tasks'/(t+'.json')).read_text()) for t in config['tasks']]
    jobs = workshop.jobs(tasks,config['models'],config['targets'],config['workshop'])
    expected = {(t['id'],m,a,arm):(t['trial'],t['expected_contract_id']) for t,m,a,arm in jobs}
    groups = defaultdict(dict)
    for c in cells:
        k = c['task'],c['model'],c['target'],c['arm']
        if expected.pop(k,None) != (c['trial'],c['expected_contract_id']):
            raise ValueError('wrong seat, order, or assignment')
        if c['delivery_ns'] is not None and c['final_metrics']['contract_id'] != c['expected_contract_id']:
            raise ValueError('delivery does not match order')
        groups[(*k[:3],c['trial']['wave'])][c['trial']['workflow']] = c
    if expected:
        raise ValueError('missing assignments')
    return groups


def cohort(cells):
    n = len(cells)
    passes = sorted(c['delivery_ns'] for c in cells if c['strict_pass'])
    def to(percent):
        rank = (n*percent+99)//100
        return passes[rank-1] if rank <= len(passes) else None
    spend = sum(Decimal(str(c['total_cost_usd'])) for c in cells)
    counts = Counter()
    users = Counter()
    for c in cells:
        h = c['design']
        counts.update({k:v for k,v in h.items() if k != 'mode'})
        users.update(k for k,v in h.items() if k != 'mode' and v)
    return dict(n=n, timely=len(passes), late=sum(c['late_pass'] for c in cells),
                by_second={s:sum(p <= s*NS for p in passes) for s in (120,300,600,720)},
                to_percent_ns={p:to(p) for p in (25,50,70,90)},
                wait_ns=sum(c['wait_ns'] for c in cells),cost_usd=str(spend),
                usd_per_delivery=str(spend/len(passes)) if passes else None,
                api_s=sum(round(c['total_api_s']*100) for c in cells)/100,
                tool_s=sum(round(c['total_tool_s']*100) for c in cells)/100,
                primary_queries=sum(c['primary_queries'] for c in cells),
                modes=dict(Counter(c['design']['mode'] for c in cells)),
                users=dict(users), events=dict(counts))


def differences(groups):
    """Partition total seconds into the shared successes and each kind of flip."""
    counts = Counter()
    ns = Counter()
    times = []
    for g in groups:
        a,b = g[BASE],g[NEW]
        delta = a['wait_ns'] - b['wait_ns']
        outcome = ('both' if b['strict_pass'] else BASE) if a['strict_pass'] else (NEW if b['strict_pass'] else 'neither')
        times.append(delta)
        counts[outcome] += 1
        ns[outcome] += delta
    pairs = len(times)
    return dict(n=pairs,pairs=dict(counts),saved_ns=dict(ns),
                mean_saved_s=sum(times)/(pairs*NS) if pairs else None,
                earlier={BASE:sum(t<0 for t in times),NEW:sum(t>0 for t in times),'tie':times.count(0)})


def comparison(results, config=None):
    if config is None:
        config = json.loads((HERE/'suites'/(RUN+'.json')).read_text())
    groups = groups_for(results,config)
    blocks = Counter()
    by = defaultdict(list)
    clean, shared = [], []
    for key, group in sorted(groups.items()):
        a,b = group[BASE], group[NEW]
        blocks[key[:3]] += a['wait_ns'] - b['wait_ns']
        for label,x in zip(('task','model','target','wave','level'), (*key,LEVELS[key[0]])):
            by[f'{label}: {x}'].append(group)
        if not any(map(incremental.disrupted, group.values())):
            clean.append(group)
        if a['strict_pass'] and b['strict_pass']:
            shared.append(group)
    return {BASE:cohort([g[BASE] for g in groups.values()]),NEW:cohort([g[NEW] for g in groups.values()]),
            'all':differences(groups.values()), 'clean':differences(clean), 'shared':differences(shared),
            'blocks':len(blocks),'tail':incremental.sign_tail(list(blocks.values())),
            'strata':{k:differences(v) for k,v in sorted(by.items())},
            'leave_one_out':{task:differences(g for k,g in groups.items() if k[0]!=task)['mean_saved_s']
                             for task in results['tasks']}}


if __name__ == '__main__':
    with Path(sys.argv[1]).open() as f:
        print(json.dumps(comparison(json.load(f)),indent=2))
