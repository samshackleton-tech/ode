"""Reproduce the three-way delivery comparisons from a completed results file.

Usage: python3 incremental.py results-crucible31-ode2-incremental-c652.json
No model calls or private session files. Positive differences favor the new workflow.
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import permutations, product
import json
from pathlib import Path
import sys

if __package__:
    from . import workshop
else:
    import workshop


CONTRASTS = (('editor', 'shared'), ('editor', 'split'), ('split', 'shared'))


def sign_tail(values):
    """Two-sided exact tail, in integer nanoseconds. Count ties in the tail."""
    threshold = abs(sum(values))
    if threshold == 0:
        return 1.0

    def sums(xs):
        choices = [0]
        for x in xs:
            choices = [v + delta for delta in (x,-x) for v in choices]
        return choices

    half = len(values) // 2
    right = sorted(sums(values[half:]))
    tail = 0
    for x in sums(values[:half]):
        tail += bisect_right(right,-threshold-x) + len(right) - bisect_left(right,threshold-x)
    return tail / (2 ** len(values))


def groups_for(results):
    """Require the full balanced design. Losing even a whole triplet must be visible."""
    cells = results['cells']
    if results['status'] != 'complete' or len(cells) != results['total_cells']:
        raise ValueError('need complete results')
    if workshop.measure(cells) != results['paired_outcomes']:
        raise ValueError('time score does not match the records')
    groups = defaultdict(dict)
    for c in cells:
        key = (c['task'], c['model'], c['target'], c['trial']['wave'])
        groups[key][c['trial']['workflow']] = c
    expected = set(product(results['tasks'],results['models'],results['targets'],(1,2)))
    if set(groups) != expected:
        raise ValueError('missing or extra group')
    orders = defaultdict(Counter)
    for (_,model,target,wave), g in groups.items():
        order = tuple(sorted(g, key=lambda name:g[name]['trial']['seat']))
        orders[model,target,wave][order] += 1
    complete = Counter(permutations(workshop.INCREMENTAL))
    if any(c != complete for c in orders.values()):
        raise ValueError('need each seat order once per model, target and wave')
    return groups


def disrupted(c):
    return (c['stopped_reason'] in ('api_error','native_transport_error')
            or c['stopped_reason'].startswith('budget_cap_')
            or 'api_error' in c['round_categories'])


def contrast(groups, base, new):
    """Hold the third workflow's seat fixed in each triplet. The other two
    can be swapped in pairs of triplets, not in independent single triplets:
    each block must still use every seat order exactly once.
    """
    other, = set(workshop.INCREMENTAL) - {base,new}
    by_slot = defaultdict(list)
    by_task = defaultdict(list)
    by_wave = defaultdict(list)
    counts = Counter()
    clean = []
    for (task,model,target,wave), g in groups.items():
        a, b = g[base], g[new]
        diff = a['wait_ns'] - b['wait_ns']
        by_slot[model,target,wave,g[other]['trial']['seat']].append(diff)
        by_task[task].append(diff)
        by_wave[wave].append(diff)
        if not any(map(disrupted,g.values())):
            clean.append(diff)
        counts['both' if a['strict_pass'] and b['strict_pass'] else base if a['strict_pass'] else
               new if b['strict_pass'] else 'neither'] += 1
    if any(len(values)!=2 for values in by_slot.values()):
        raise ValueError('need paired seat orders')
    units = [sum(ds) for ds in by_slot.values()]
    total = sum(units)
    return dict(base=base, new=new, pairs=dict(counts),
                seconds=total/(len(groups)*workshop.NS),
                complete_groups=len(clean), clean_seconds=sum(clean)/(len(clean)*workshop.NS) if clean else None,
                wave_seconds={w:sum(ds)/(len(ds)*workshop.NS) for w,ds in sorted(by_wave.items())},
                task_seconds={t:sum(ds)/(len(ds)*workshop.NS) for t,ds in sorted(by_task.items())},
                leave_one_out={t:(total-sum(ds))/((len(groups)-len(ds))*workshop.NS)
                               for t,ds in sorted(by_task.items())},
                swaps=len(units), tail=sign_tail(units))


def comparison(results):
    groups = groups_for(results)
    return [contrast(groups, base, new) for base,new in CONTRASTS]


if __name__ == '__main__':
    with Path(sys.argv[1]).open() as f:
        print(json.dumps(comparison(json.load(f)),indent=2))
