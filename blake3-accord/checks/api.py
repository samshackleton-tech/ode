"""Compare the callable surface of this crate with the pinned release.

Run from any directory after `cargo fetch --locked`. Rustdoc must describe
both crates on the same target with the same schema. Local module layout,
argument labels and private fields are not caller-facing. Re-exports, trait
bounds, tuple constructors, widths, safety and constness are.
"""
from collections import Counter
from pathlib import Path
import copy
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
NIGHTLY = '+nightly-2026-09-24'
REFERENCE = 'blake3-servil-core'
VERSION = 'blake3-servil-version'
CANDIDATE = 'blake3-accord'


def documents():
    cargo = ['cargo', NIGHTLY]
    packages = json.loads(subprocess.check_output(cargo + ['metadata', '--locked', '--offline', '--format-version', '1'], cwd=ROOT))
    by_name = {p['name']: p for p in packages['packages']}
    release = by_name[REFERENCE]['version']
    if release != '0.20.0+5d7c17810c5c5d1cd4ccf6d8df2e6f29d504d822':
        raise ValueError(f'different reference: {release}')
    dest = Path(packages['target_directory'])/'api'
    for name in (REFERENCE, CANDIDATE, VERSION):
        # Each manifest is the root of its own rustdoc invocation. The
        # comparison library is only a dev-dependency, never runtime code.
        subprocess.run(cargo + ['rustdoc', '--manifest-path', by_name[name]['manifest_path'], '--lib',
                                '--target-dir', dest, '--locked', '--offline', '--', '-Z', 'unstable-options',
                                '--output-format', 'json', '--document-hidden-items'], cwd=ROOT, check=True)
        with (dest/'doc'/(name.replace('-', '_')+'.json')).open() as f:
            yield json.load(f)


def surface(doc, version):
    index = doc['index']
    def item(i): return index[str(i)]
    def inner(x): return next(iter(x['inner'].items()))
    def compact(x): return json.dumps(x, sort_keys=True, separators=(',',':'))

    paths = {}
    def walk(x, path):
        kind, dst = inner(x)
        if kind == 'use':
            path = path.rsplit('::', 1)[0]+'::'+dst['name']
            if str(dst['id']) in index:
                x = item(dst['id'])
            else:
                ref = doc['paths'][str(dst['id'])]
                if ref['path'] != ['blake3_servil_version', 'BUILD_VERSION']:
                    raise ValueError(f'unknown external export {ref}')
                x, = (x for x in version['index'].values() if not x['crate_id'] and x['name']=='BUILD_VERSION')
            kind, dst = inner(x)
        if kind == 'module':
            for i in dst['items']:
                child = item(i)
                if child['visibility'] == 'public':
                    walk(child, path+'::'+str(child['name']))
        else:
            if path in paths: raise ValueError(f'duplicate {path}')
            paths[path] = x
    walk(item(doc['root']), '')
    local = {x['id']:path for path,x in paths.items() if x['name'] != 'BUILD_VERSION'}

    def norm(obj):
        if isinstance(obj, (list, tuple)): return list(map(norm, obj))
        if not isinstance(obj,dict): return obj
        if 'id' in obj and 'path' in obj:
            i = obj['id']
            name = local.get(i)
            if name is None:
                target = doc['paths'][str(i)]
                if not target['crate_id']: raise ValueError(f'non-exported type {target}')
                name = '::'.join(target['path'])
            return {'path':name,'args':norm(obj.get('args'))}
        return {k:norm(v) for k,v in obj.items()}

    result = {}
    def record(key, obj):
        value = compact(norm(obj))
        if key in result and result[key] != value:
            raise ValueError(f'conflicting declarations: {key}')
        result[key] = value

    def method(path, method):
        k, props = inner(method)
        if k == 'function':
            props = copy.deepcopy(props)
            args = props['sig']['inputs']
            props['sig']['inputs'] = [(name=='self', ty) for name,ty in args]
        record(k+' '+path,props)

    def field_list(shape):
        if shape in ('plain','unit'): return shape
        if 'tuple' in shape:
            return {'tuple':[inner(item(i))[1] if i is not None else None for i in shape['tuple']]}
        if 'plain' not in shape or shape['plain']['fields']:
            raise ValueError(f'expected an opaque struct: {shape}')
        return 'opaque'

    for name, entry in sorted(paths.items()):
        k, info = inner(entry)
        if k == 'function':
            method(name,entry)
        elif k == 'constant':
            # BUILD_VERSION names this implementation. Its type must match.
            record(k+' '+name,[info['type'], None if name=='::BUILD_VERSION' else info['const']['value']])
        elif k in ('trait','struct','enum'):
            rep = [a['repr'] for a in entry['attrs'] if 'repr' in a]
            spec = {field:v for field,v in info.items() if field not in ('items','kind','impls','variants','implementations')}
            if k == 'struct': spec.update(fields=field_list(info['kind']), repr=rep)
            if k == 'enum':
                spec['variants'] = [(item(i)['name'],field_list(inner(item(i))[1]['kind'])) for i in info['variants']]
            record(k+' '+name,spec)
            for i in info.get('items',[]):
                m = item(i)
                method(name+'::'+m['name'],m)
            for i in info.get('impls',[])+info.get('implementations',[]):
                impl = item(i)['inner']['impl']
                if impl['blanket_impl'] is not None: continue
                trait = impl['trait']
                if trait:
                    key = 'impl '+compact(norm(trait))+' for '+compact(norm(impl['for']))
                    record(key,{f:impl[f] for f in ('generics','is_unsafe','is_negative','is_synthetic')})
                for j in impl['items']:
                    m = item(j)
                    if trait and inner(m)[0] == 'assoc_type':
                        method(key+'::'+m['name'],m)
                    elif not trait and m['visibility']=='public':
                        method(name+'::'+m['name'],m)
        else: raise ValueError(f'new kind: {k} {name}')
    return result


def check(before, after, version):
    if before['target'] != after['target'] or not before['format_version'] == after['format_version'] == 61:
        raise ValueError('target or schema mismatch')
    a, b = surface(before,version), surface(after,version)
    differences = sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k))
    for key in differences:
        print(key)
        print('  release:',a.get(key))
        print('  here:   ',b.get(key))
    if differences: raise SystemExit(f'{len(differences)} interface differences')
    print('MATCH', before['target']['triple'], dict(Counter(x.split()[0] for x in a)))
    for namespace in ('::convenience::','::throughput::','::__private::','::'):
        print(namespace, sum(x.startswith('function '+namespace) for x in a))
    # Witness that the comparison sees a type change as well as a deletion.
    altered = copy.deepcopy(after)
    for x in altered['index'].values():
        if not x['crate_id'] and x['name']=='left_len' and 'function' in x['inner']:
            x['inner']['function']['sig']['output'] = {'primitive':'u32'}
        if not x['crate_id'] and x['name']=='compress_at' and 'function' in x['inner']:
            x['visibility'] = 'crate'
    wrong = surface(altered,version)
    if {k for k in a.keys() | wrong.keys() if a.get(k)!=wrong.get(k)} != {
            'function ::throughput::left_len', 'function ::throughput::TreeHasher::compress_at'}:
        raise SystemExit('interface controls failed')
    print('STOP changed width and missing method')


if __name__ == '__main__':
    check(*documents())
