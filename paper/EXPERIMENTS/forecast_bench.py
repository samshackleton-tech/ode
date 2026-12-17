"""Lay out sealed objects, check every placed image and judge matched triples.

Without --sample this only checks layouts and output. The measurement
command is for the reserved Linux runners under the benchmark lock.
"""
import argparse
from itertools import permutations
import os
from pathlib import Path
import platform
import struct
import subprocess

import forecast
from forecast_receipt import (CLOCKS, FLOWS, TARGETS, assignment, matrix, order, read,
                              require, selected, sha, write)
import ode_canon
import ode_link
import run_suite as suite


def run(cmd, dest=None):
    result = subprocess.run(cmd, text=True, capture_output=True)
    if dest:
        with dest.open('x') as f:
            f.write(result.stdout)
    if result.returncode:
        raise ValueError(f'{cmd[0]} exit {result.returncode}: {result.stderr[:600]}')
    return result.stdout.strip()


def inputs(name, practice):
    out = bytearray()
    digests = []
    for src in forecast.samples(name, practice=practice):
        expected = forecast.expected(name,src)
        if isinstance(expected,int):
            expected = struct.pack('<Q',expected)
        out += struct.pack('<Q',len(src)) + src + expected
        digests.append(sha(src))
    require(len(digests)==8,'workload size')
    return bytes(out),digests


def approved(kit, profile, sample):
    """Match the manifest to the fixed matrix and original score, including misses."""
    cfg, tasks, jobs = matrix()
    manifest = read(kit/'manifest.json')
    groups, images = manifest['groups'], manifest['images']
    target = TARGETS[profile]
    require(manifest['clocks']==CLOCKS and len(groups)*2==len(jobs), 'wrong protocol')
    if sample:
        require(suite.git_head()==manifest['revision'], 'wrong source revision')
        require(sha((kit/'score.json').read_bytes())==manifest['score'], 'changed score')
        results = read(kit/'score.json')
        require(results['prereg_commit']==manifest['revision'], 'score revision')
        decisions = selected(results,cfg,jobs)
    else:
        require(manifest['score'] is None and manifest['revision'] is None, 'expected rehearsal')
        decisions = {}
    rows = []
    for index,group in enumerate(groups):
        for task,model,arch,arm in jobs[2*index:2*index+2]:
            key = assignment(task['id'],model,arch,arm)
            require((group['task'],group['model'],group['target'],group['wave']) ==
                    (task['id'],model,arch,task['trial']['wave']), 'swapped pair')
            start = task['id']+'__'+arch
            active = sample and decisions[key]['strict_pass']
            require(group['start']==start and group[task['trial']['workflow']]==(key if active else start),
                    'substitution after scoring')
        if arch != target:
            continue
        data,digests = inputs(task['id'],practice=False)
        cid = ode_canon.blake3_b32(order(task,arch))
        row = dict(key=f'p{index:02d}',group=group,input=sha(data),entry='ode_'+cid,
                   kind='block' if task['id']=='blake3_block' else 'read')
        for flow in FLOWS:
            label = group[flow]
            image = images[label]
            require(image['cid']==cid and image['target']==target, 'different order or target')
            path = kit/(label+'.o')
            raw = path.read_bytes()
            require(sha(raw)==image['sha256'], 'object changed after receipt')
            if label in decisions:
                require(ode_canon.blake3_b32(raw)==decisions[label]['final_metrics']['binary_id'], 'different delivery')
            text, offset = ode_link.local_text(raw, row['entry'])
            require(sha(text)==image['image'] and offset==image['offset'], 'different executable image')
            costs = image['estimates'][profile]
            if 'missing' not in costs:
                require(costs['sha256']==sha(raw) and [s['input_sha256'] for s in costs['samples']]==digests,
                        'different forecast workload')
            row[flow] = {k:image[k] for k in ('sha256','image','offset')}
        rows.append(row)
    require(len(rows)==24,'wrong group count')
    return manifest, rows


def prepare(kit, rows, repeat, out):
    # Place each text section at the same address modulo the page within a
    # triple. Entry offsets within the section follow the submitted layout.
    tables = {}
    links = []
    for i in range(repeat):
        for flow in FLOWS:
            lines = []
            for j,row in enumerate(rows):
                name, key = row['group']['task'], row['key']
                data = Path(key+'.bin')
                if not data.exists():
                    data.write_bytes(inputs(name,practice=False)[0])
                require(sha(data.read_bytes())==row['input'],'input changed')
                symbol = row['entry']
                label = row['group'][flow]
                obj = kit/(label+'.o')
                image = Path(label+'.text')
                if not image.exists():
                    image.write_bytes(ode_link.local_text(obj.read_bytes(),symbol)[0])
                require(sha(image.read_bytes())==row[flow]['image'],'code changed')
                offset = row[flow]['offset']
                placement = 0x20000 + 64*((3+7*j+19*i)%64)
                so = Path(f'{key}-{i}-{flow}.so').resolve()
                run(['cc','-nostdlib','-shared','-Wl,-z,now','-Wl,--build-id=none',
                     f'-Wl,-Ttext={placement:#x}',obj,'-o',so])
                entries = {int(l.split()[1],16) for l in run(['readelf','-sW',so]).splitlines()
                           if l.split() and l.split()[-1]==symbol}
                require(entries=={placement+offset},'link placement differs')
                address = (placement+offset)%4096
                links.append([key,i,flow,sha(so.read_bytes()),address])
                lines.append('\t'.join(map(str,[key,so,symbol,image,offset,address,data,row['kind']])))
            dst = Path(f'{flow}{i}.tsv')
            dst.write_text('\n'.join(lines)+'\n',encoding='utf-8')
            tables[i,flow] = dst
    write(out/'links.json',links)
    return tables


def measure(clock, tables, out):
    accepted, history = [], []
    orders = list(permutations(FLOWS)) + [FLOWS, FLOWS[::-1]]
    run([*clock,'quiet'],out/'quiet.log')
    for i,sequence in enumerate(orders):
        for attempt in range(3):
            if attempt:
                run([*clock,'quiet'],out/f'quiet-{i}-{attempt}.log')
            triple, quiet = {}, True
            for flow in sequence:
                dest = out/f'{i}-{attempt}-{flow}.log'
                result = run([*clock,'sample',tables[i,flow]],dest).splitlines()
                require(result[-1] in ('load quiet','load busy'), 'no load readings')
                quiet &= result[-1]=='load quiet'
                triple[flow] = dest.name
                history.append([i,attempt,flow,dest.name,result[-1]])
            if quiet:
                accepted.append(triple)
                break
        else:
            raise ValueError(f'no quiet triple for placement {i}')
    write(out/'schedule.json',dict(accepted=accepted,history=history))
    for a,b in [('listing','forecast'), ('start','listing'), ('start','forecast')]:
        pairs = [out/t[flow] for t in accepted for flow in (a,b)]
        lines = run([*clock,'compare',*pairs],out/f'{a}-{b}.txt').splitlines()
        require(len(lines)==24 and all(s.startswith('decision ') for s in lines), 'missing decisions')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', choices=list(TARGETS))
    parser.add_argument('kit', type=Path)
    parser.add_argument('clock', type=Path)
    parser.add_argument('--sample',action='store_true')
    args = parser.parse_args()
    target = TARGETS[args.profile]
    require(platform.machine()==('aarch64' if target=='arm64' else target),'wrong timing machine')
    manifest, rows = approved(args.kit,args.profile,args.sample)
    out = Path('out')
    out.mkdir(exist_ok=True)
    write(out/'entries.json',rows)
    tables = prepare(args.kit,rows,8 if args.sample else 1,out)
    cores = sorted(os.sched_getaffinity(0))
    clock = ['taskset','-c',str(cores[len(cores)//4]),args.clock.resolve()]
    for flow in FLOWS:
        text = run([*clock,'check',tables[0,flow]],out/f'check-{flow}.txt')
        require(text.splitlines()==['checked '+r['key'] for r in rows],'output control failed')
    if args.sample:
        measure(clock,tables,out)
    write(out/'completed.json', dict(score=manifest['score'],profile=args.profile,
                                     seal=sha((args.kit/'manifest.json').read_bytes()),
                                     placements=len(tables)*len(rows),clocks=CLOCKS))
    print('MEASUREMENTS_OK' if args.sample else 'PLACEMENT_OK')


if __name__=='__main__':
    main()
