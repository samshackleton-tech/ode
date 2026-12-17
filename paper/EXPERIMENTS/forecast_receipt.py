"""Seal the predictions BEFORE taking the first hardware sample.

Run with cache disabled in a clean registration checkout. Only objects
which survive fresh discovery, both readers on the received bytes and
negative controls enter a measurement. No execution of the candidate here.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import run_suite as suite
import forecast
import workshop
import workshop_pairs
import ode_audit
import ode_canon
import ode_link
from elf_fixture import changed

RUN = 'crucible33-ode2-forecast'
TARGETS = {'zen5':'x86_64', 'icelake':'x86_64', 'ampere1':'arm64'}
FLOWS = ('start', *workshop.FORECAST)
CLOCKS = 'd4c88a44ad51f855fbdfd9569e3db0482dc14655'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    with path.open(encoding='utf-8') as f:
        return json.load(f)


def write(path, value):
    with path.open('x', encoding='utf-8') as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write('\n')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matrix():
    _, cfg = suite.load_preset(RUN)
    tasks = [read(suite.TASKS_DIR/(t+'.json')) for t in cfg['tasks']]
    jobs = workshop.jobs(tasks, cfg['models'], cfg['targets'], cfg['workshop'])
    return cfg, tasks, jobs


def assignment(t, model, arch, arm):
    return f"{t}__{suite.slug(model.split('/')[-1])}__{arch}__{arm}"


def selected(score, cfg, jobs):
    require(score['status']=='complete' and score['run_id']==RUN and
            len(score['cells'])==score['total_cells']==len(jobs), 'need the entire study')
    require(all(score[k]==cfg[k] for k in ('models','targets','tasks')), 'matrix differs')
    require(workshop.measure(score['cells'])==score['paired_outcomes'], 'clock totals differ')
    index = {assignment(c['task'],c['model'],c['target'],c['arm']): c for c in score['cells']}
    require(len(index)==len(jobs), 'duplicate result')
    for task,model,arch,arm in jobs:
        name = assignment(task['id'], model, arch, arm)
        row = index[name]
        require(row['trial']==task['trial'] and row['expected_contract_id']==suite.expected_contract_id_for(task,arch),
                'seat or order differs for '+name)
    return index


def order(task, arch):
    """Derive the order from buyer inputs alone. Never ask the object what to require."""
    cid = suite.expected_contract_id_for(task,arch)
    if 'orders_dir' in task:
        raw = (suite.ROOT/task['orders_dir']/arch/(cid+'.ocl')).read_bytes()
    else:
        spec = (suite.ROOT/task['spec_file']).read_text(encoding='utf-8')
        fields = task['contract_header'].split('extern "C" fn '+task['entry_fn'])[1].splitlines()
        clauses = '\n'.join(fields[1:]).replace('spec.','')
        claim = spec + '\ncontract ' + fields[0] + ' {\n' + clauses + '\n}\n'
        raw = ode_canon.canonicalize(claim)['canonical'].encode()
    require(ode_canon.blake3_b32(raw)==cid,'buyer order mismatch')
    return raw


def seal(task, arch, dest, source, supplied=None, row=None, detail=None):
    name = task['id']
    desired = order(task,arch)
    cid = ode_canon.blake3_b32(desired)
    require(forecast.high_level(source.read_text(encoding='utf-8'),complete=True), 'source form')
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        shutil.copy2(suite.ROOT/task['spec_file'], d/task['spec_basename'])
        src = d/(name+'.ode')
        shutil.copy2(source,src)
        fresh = d/'reproduction.o'
        check = ode_audit.pack_verified(str(src), str(fresh), fn_name=task['entry_fn'], target=arch,
                                        c_abi=True, stores=[str(suite.ROOT/'std')], verifier='both')
        require(check['verdict']=='shown' and check['contract_b32']==cid, 'reproduction failed')
        raw = (supplied or fresh).read_bytes()
        require(raw==fresh.read_bytes(), 'reproduction differs from delivery')
        if supplied:
            require(row['final_metrics']['binary_id']==ode_canon.blake3_b32(raw), 'score refers to different bytes')
        obj = d/'delivery.o'
        obj.write_bytes(raw)
        accepted = ode_audit.audit_binary(str(obj),expect_contract=cid,verifier='both')
        require(accepted['verdict']=='shown' and accepted['target']==arch.replace('_','-') and
                all(accepted['verifiers'][r]['ok'] for r in ('odeverify','verify2')), 'receipt failed')
        elf = ode_audit.parse_elf64(raw)
        require(ode_link._contract(elf)==desired, 'different contract bytes')
        text, off = ode_link.local_text(raw,'ode_'+cid)
        proof = ode_audit.embedded_proof(elf)
        coverage = accepted['coverage']
        require(len(text)==coverage['text_bytes']==coverage['code_bytes'] and proof, 'incomplete receipt')
        if detail:
            submitted = detail['rounds'][row['rounds_to_pass']-1]
            require(submitted['source_b3']==ode_canon.blake3_256(source.read_bytes()).hex(), 'different source')
            sections = workshop_pairs.receipt_records(ode_audit.split_proof_bundle(proof)[2],submitted)
            require(sections==coverage['functions'], 'section count differs')
        other = ('a' if cid[0]!='a' else 'b') + cid[1:]
        require(ode_audit.audit_binary(str(obj),expect_contract=other,verifier='both')['verdict']!='shown',
                'wrong order accepted')
        bad = d/'empty.o'
        bad.write_bytes(changed(raw,body=b''))
        require(ode_audit.audit_binary(str(bad),expect_contract=cid,verifier='both')['verdict']!='shown',
                'absent proof accepted')
        estimates = {profile:forecast.predict(obj,name,arch,cid,practice=False,arch=profile)
                     for profile,isa in TARGETS.items() if isa==arch}
        with dest.open('xb') as f:
            f.write(raw)
        return dict(task=name,target=arch,cid=cid,sha256=sha(raw),proof=sha(proof),proof_bytes=len(proof),
                    image=sha(text),offset=off,code_bytes=len(text),functions=coverage['functions'],
                    instructions=coverage['instructions'],estimates=estimates)


def freeze(dest, score_path=None, private=None):
    require(os.environ.get('ODE_PROOF_CACHE')=='0','disable the producer cache for replay')
    cfg, tasks, jobs = matrix()
    require(bool(score_path)==bool(private),'give both the score and the original deliveries')
    score = read(score_path) if score_path else None
    records = selected(score,cfg,jobs) if score else None
    if score:
        require(score['prereg_commit']==suite.git_head(), 'use the registered commit')
    dest.mkdir()
    images, groups = {}, []
    for arch in cfg['targets']:
        for task in tasks:
            key = task['id']+'__'+arch
            images[key] = seal(task,arch,dest/(key+'.o'),suite.ROOT/task['reference_solution'])
            print('start',key,flush=True)
    for j in range(0,len(jobs),2):
        task,model,arch,arm = jobs[j]
        name = task['id']
        start = name+'__'+arch
        group = dict(task=name,model=model,target=arch,wave=task['trial']['wave'],start=start)
        for t,m,a,seat in jobs[j:j+2]:
            require((t['id'],m,a,t['trial']['wave'])==(name,model,arch,group['wave']), 'wrong pair')
            flow = t['trial']['workflow']
            key = assignment(name,model,arch,seat)
            if records and records[key]['strict_pass']:
                row = records[key]
                detail = read(private/(key+'.json'))
                require(detail['cell_id']==key and detail['strict_pass'] and
                        detail['final_metrics']==row['final_metrics'], 'score and delivery differ')
                images[key] = seal(t,arch,dest/(key+'.o'),private/(key+'.ode'),
                                   private/(key+'.o'),row,detail)
                group[flow] = key
                print('sealed',key,flush=True)
            else:
                # With no timely replacement, the existing function stays in service.
                # Never count that as an authored delivery or forecast hit.
                group[flow] = start
        require(all(f in group for f in FLOWS),'incomplete pair')
        groups.append(group)
    # A source-only rehearsal may not have a Git checkout. It can check
    # placements and outputs but can never authorize any measurement.
    write(dest/'manifest.json',dict(revision=score['prereg_commit'] if score else None,
                                    clocks=CLOCKS,groups=groups,images=images,
                                    score=sha(score_path.read_bytes()) if score_path else None))
    print('SEALED',len(images),len(groups),flush=True)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--score',type=Path)
    p.add_argument('--private',type=Path)
    args = p.parse_args()
    freeze(args.output,args.score,args.private)
