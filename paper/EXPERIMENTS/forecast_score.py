"""Score prediction, ranking and author benefit separately, after measurements."""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import product
from math import exp, fsum, log
from pathlib import Path
from statistics import median
import sys

from forecast_receipt import (CLOCKS, FLOWS, TARGETS, matrix, read, require, selected,
                              sha, write)


def randomization(blocks):
    """Randomize the order once per task and model, reversing seats for wave two."""
    changes = []
    for waves in blocks.values():
        require(set(waves)=={1,2}, 'missing wave')
        changes.append(waves[1]+waves[2])
    n = len(changes)
    observed = abs(fsum(changes))
    extreme = sum(abs(fsum(s*x for s,x in zip(signs,changes))) >= observed
                  for signs in product((-1,1),repeat=n))
    return dict(ratio=exp(fsum(changes)/(2*n)),p=extreme/(2**n),extreme=extreme,orders=2**n)


def direction(x):
    return (x>0) - (x<0)


def rank(rows):
    # Each item is one program pair. A tie in the prediction earns half a hit.
    out = Counter()
    for ratio, predicted, work in rows:
        out['all'] += 1
        if max(ratio,1/ratio) <= 1.05:
            out['small'] += 1
        elif predicted is None:
            out['missing'] += 1
        else:
            out['compared'] += 1
            for label,value in [('sim',predicted),('steps',work)]:
                result = direction(ratio-1)*direction(value-1)
                out[label+{1:'_right',0:'_tie',-1:'_wrong'}[result]] += 1
    for label in ('sim','steps'):
        if out['compared']:
            out[label+'_fraction'] = (out[label+'_right']+0.5*out[label+'_tie']) / out['compared']
    return dict(out)


def accuracy(unique):
    # Repeated copies of an image have one vote. Combine their observations
    # by arithmetic mean before taking the absolute relative error.
    errors = []
    for predictions in unique.values():
        predicted, = set(p[0] for p in predictions)
        values = [p[1] for p in predictions]
        if predicted is not None and all(values):
            errors.append(abs(predicted/(fsum(values)/len(values))-1))
    return dict(images=len(unique),measured=len(errors),within10=sum(e<=0.1 for e in errors),
                within25=sum(e<=0.25 for e in errors),median=median(errors) if errors else None)


def totals(path, keys, hardware):
    lines = path.read_text().splitlines()
    require(lines[-1]=='load quiet', 'expected quiet window')
    sums = defaultdict(Counter)
    costs = {}
    for line in lines:
        tag, *fields = line.split()
        if tag=='batch':
            k, _, wall, repetitions, cycles, _ = fields
            sums[k].update(wall=int(wall),calls=8*int(repetitions),cycles=int(cycles),n=1)
        elif tag=='total':
            k,wall,n,cycles = fields
            w,c,t = int(wall),int(n),int(cycles)
            require(sums[k]==Counter(wall=w,calls=c,cycles=t,n=12) and w>0 and c>0,
                    'batches and totals differ')
            require(k not in costs and (t>0 or not hardware), 'duplicate or missing counts')
            costs[k] = (w/c,t/c if t else None)
    require(set(costs)==set(sums)==keys, 'incomplete run')
    return costs


def decisions(path, keys):
    rows = {}
    for line in path.read_text().splitlines():
        tag,k,v,w,c = line.split()
        require(tag=='decision' and k not in rows and v in ('Level','Faster','Slower'), 'bad decision')
        rows[k] = (v,int(w)/1000, None if c=='NA' else int(c)/1000)
    require(set(rows)==keys,'missing decisions')
    return rows


def evaluate(folder, seal, score):
    manifest = read(seal)
    images = manifest['images']
    cfg,_,jobs = matrix()
    selected(read(score),cfg,jobs)
    done = read(folder/'completed.json')
    profile = done['profile']
    isa = TARGETS[profile]
    require(done['score']==manifest['score']==sha(score.read_bytes()) and done['placements']==576 and
            done['seal']==sha(seal.read_bytes()) and done['clocks']==manifest['clocks']==CLOCKS,'different run')
    groups = {f'p{i:02d}':g for i,g in enumerate(manifest['groups']) if g['target']==isa}
    keys = set(groups)
    require(len(keys)==24 and {r['key']:r['group'] for r in read(folder/'entries.json')}==groups,'matrix mismatch')
    schedule = read(folder/'schedule.json')
    accepted = schedule['accepted']
    require(len(accepted)==8 and len({f for trip in accepted for f in trip.values()})==24,'need eight triples')
    values = {flow:[totals(folder/t[flow],keys,isa=='x86_64') for t in accepted] for flow in FLOWS}
    comparisons = [('listing','forecast'),('start','listing'),('start','forecast')]
    votes = {(a,b):decisions(folder/f'{a}-{b}.txt',keys) for a,b in comparisons}
    new, starts = defaultdict(list), defaultdict(list)
    ranks, controls = [], []
    changes = defaultdict(dict)
    per_task, results = defaultdict(list), []
    for key, group in sorted(groups.items()):
        raw, row = {}, dict(key=key,**group)
        for flow in FLOWS:
            image = images[group[flow]]
            estimate = image['estimates'][profile]
            predicted = estimate.get('cycles')
            steps = sum(r['steps'] for r in estimate['samples'])/8 if predicted is not None else None
            wall = fsum(v[key][0] for v in values[flow])/8
            counts = [v[key][1] for v in values[flow]]
            cycles = fsum(counts)/8 if all(counts) else None
            identity = (group['task'],image['image'],image['offset'])
            raw[flow] = dict(ns=wall,cycles=cycles,steps=steps,predict=predicted,identity=identity,
                             code=image['code_bytes'],proof=image['proof_bytes'])
            if flow=='start':
                starts[identity].append((predicted,cycles))
            elif identity!=raw['start']['identity']:
                new[identity].append((predicted,cycles))
        row['costs'] = raw
        for a,b in comparisons:
            left, right = raw[a], raw[b]
            verdict, wall_ratio, cycle_ratio = votes[a,b][key]
            same = left['identity']==right['identity']
            row[f'{a}-{b}'] = dict(verdict=verdict,wall_ratio=wall_ratio,cycle_ratio=cycle_ratio,same=same)
            # Compare the reported whole-run ratio against the original
            # batches, keeping the clocks library's fixed-point decisions.
            observed = exp(fsum(log(y[key][0]/x[key][0]) for x,y in zip(values[a],values[b]))/8)
            require(abs(observed-wall_ratio)<0.002*max(1,observed), 'wall ratio differs')
            if a=='listing':
                delta = 0.0 if same else log(observed)
                changes[group['task'],group['model']][group['wave']] = delta
                per_task[group['task']].append(delta)
            if same or (a=='listing' and group['start'] in (group[a],group[b])):
                continue
            metric = 1 if cycle_ratio is not None else 0
            ratio = exp(fsum(log(y[key][metric]/x[key][metric]) for x,y in zip(values[a],values[b]))/8)
            def quotient(field):
                return right[field]/left[field] if left[field] and right[field] else None
            (ranks if a=='listing' else controls).append((ratio,quotient('predict'),quotient('steps')))
        results.append(row)
    require(len(changes)==12,'missing order blocks')
    return dict(profile=profile,new=accuracy(new),start=accuracy(starts),rank=rank(ranks),
                vs_start=rank(controls),effect=randomization(changes),
                tasks={k:exp(fsum(d)/len(d)) for k,d in per_task.items()},
                votes={a+'-'+b:dict(Counter(v[0] for v in votes[a,b].values())) for a,b in comparisons},
                retries=len(schedule['history'])//3-8,results=results)


if __name__=='__main__':
    directory,seal,score,dest = map(Path,sys.argv[1:])
    report = evaluate(directory,seal,score)
    write(dest,report)
    for key,val in report.items():
        if key!='results':
            print(key,val)
