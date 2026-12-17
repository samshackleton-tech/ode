"""Source-only Workshop rehearsal. No draft can be submitted as a library."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT/'lang') not in sys.path:
    sys.path[:0] = [str(ROOT / d) for d in ('lang', 'proof-core', 'kcheck')]
import ode2_parse as syntax

GAP = re.compile(r'⟦body needed: ([A-Za-z_]\w*)⟧')
CORE = ROOT / 'proof-core'
READERS = (CORE/'.lake/build/bin/ode-draft', CORE/'verify2-rs/target/release/ode-draft2')


class Headers(syntax.Parser):
    """Stop at a boundary explicitly selected by the editor, never at a parse error."""
    def parse_block(self, allow_tail=False, context='this block'):
        if self.cur().kind == 'EOF' and context.startswith('the body of `fn '):
            return None
        return super().parse_block(allow_tail, context)


def header(text):
    try:
        unit = Headers(text, src='HEADER').parse_file()
    except syntax.Ode2ParseErr as exc:
        raise ValueError(str(exc)) from exc
    if not unit.uses and len(unit.items) == 1 and isinstance(unit.items[0], syntax.FnDecl):
        f = unit.items[0]
        kinds = [c.kind for c in f.contracts]
        stack = [c.items[0] for c in f.contracts if c.kind == 'stack']
        if (f.body is None and f.extern_abi == 'C' and not f.calling and not f.is_override
                and not f.idx_params and len(stack) == 1 and isinstance(stack[0], syntax.IntLit)
                and 'ensures' in kinds and not {'needs', 'decreases'}.intersection(kinds)):
            return f
    raise ValueError('HEADER takes one extern "C" fn with ensures and stack(N), no body, features or recursion')


def separate(source):
    """Keep line coordinates and do not turn a gap into an empty function."""
    lines = source.splitlines(keepends=True)
    pending = {}
    boundary = 0
    if '⟦' not in source:
        return source, pending
    # A comment cannot introduce a premise. Only the lexical pass sees
    # this stand-in for the editor row, never the ordinary parser.
    try:
        tokens = syntax.tokenize(GAP.sub('body_needed', source))
        visible = {t.line for t in tokens if t.kind == 'IDENT' and t.val == 'body_needed'}
        starts = {t.line for t in tokens if t.kind == 'KW' and t.val == 'extern'}
    except syntax.Ode2ParseErr as exc:
        raise ValueError(str(exc)) from exc
    for end, line in enumerate(lines):
        if '⟦' not in line:
            continue
        if end+1 not in visible:
            raise ValueError(f'line {end+1}: keep the body row outside comments')
        match = GAP.fullmatch(line.strip())
        if not match:
            raise ValueError('replace the entire body row, not part of it')
        start = next((i for i in range(end-1, boundary-1, -1) if i+1 in starts), None)
        if start is None:
            raise ValueError(f'line {end+1}: no header for {match[1]}')
        f = header('\n'*start + ''.join(lines[start:end]))
        if f.name != match[1] or f.name in pending:
            raise ValueError(f'line {end+1}: expected a distinct header for {match[1]}')
        pending[f.name] = f
        lines[start:end+1] = ['\n'] * (end-start+1)
        boundary = end+1
    return ''.join(lines), pending


def snapshot(text):
    """Return explicit gaps and the parsed body names. An edit need not compile."""
    source, pending = separate(text)
    try:
        unit = syntax.parse_ode2(source)
    except syntax.Ode2ParseErr:
        return list(pending), None
    bodies = {f.name:f.extern_abi == 'C' for f in unit.items if isinstance(f, syntax.FnDecl)}
    duplicate = bodies.keys() & pending.keys()
    if duplicate:
        raise ValueError(f'replace the body row for {min(duplicate)} rather than defining it twice')
    return list(pending), bodies


def replay(statement, proof, required):
    import statement as records, prove, ode_audit
    if required:
        tools = READERS
        expect = 'requires ' + ' '.join(required)
    else:
        tools = (prove.EXE, ode_audit._find_verify2()[0])
        expect = 'shown'
    checks = {}
    for key, exe in zip(('odeverify','verify2'), tools):
        r = subprocess.run([exe, records.table_for(statement), statement, proof, *required],
                           text=True, capture_output=True)
        msg = (r.stdout + r.stderr).strip()
        ok = msg == expect if required else msg.startswith(expect)
        checks[key] = dict(ok=r.returncode == 0 and ok, output=msg)
    return checks


def inspect(path, target, op, name, entry, record):
    import ode_unified as u, ode_audit, ode_canon, ode_tool, odec
    source, pending = separate(path.read_text(encoding='utf-8'))
    if not pending:
        if op != 'ASM':
            raise ValueError('a draft needs a saved header')
        # Use the ordinary compiler boundary. Neither seat needs the
        # static simulation, memory report or a second decode for ASM.
        _, bodies = snapshot(source)
        private = name != entry and not (bodies or {}).get(name)
        parsed = ode_tool._source_module(str(path), [name], target, [str(ROOT/'std')], private)
        _, compiled = ode_tool.compile_source(str(path), [name], target=target, parsed=parsed)
        return 'run', ode_tool.assembly_listing(str(path),target,parsed,compiled[-1])
    if name in pending:
        raise ValueError(f'`{name}` has a header but no body')
    parsed = u.parse_unified(source, str(path), stores=[str(ROOT/'std')], target=target,
                             c_abi_fn=entry, verifier='both', helper_names=[name] if name!=entry else (),
                             declarations=list(pending.values()))
    bodies = {}
    queue = [name]
    edges = {}
    for f in queue:
        if f not in parsed['fns_by_name']:
            raise ValueError(f'no function `{f}`')
        info = odec.compile_info(str(path), f, target=target, parsed=parsed)
        bodies[f] = info
        sites = {}
        for callee, offset in ode_audit._call_relocations(info['elf']):
            if callee in pending:
                # x86 relocates the displacement inside the instruction;
                # ARM relocates the word. Do not search assembly for names.
                pc = offset - info['where'][info['symbol']]
                row, = [x for x in info['line_map'] if x['pc'] <= pc < x['pc'] + x['len']]
                sites.setdefault(callee, []).append(row['line'])
            elif callee not in queue:
                queue.append(callee)
        for callee, lines in sites.items():
            edges.setdefault(callee, []).append(dict(caller=f, lines=lines))
    needs = list(edges)
    spec, _ = u.extract_spec(parsed, target_key=target, fn_names=needs+queue, include_calling=True)
    digest = lambda b: ode_canon.blake3_256(b).hex()
    ids = {sym:ode_canon.canonicalize(spec, sym)['contract_id'] for sym in needs}
    caps = {k:parsed['fns_by_name'][k]['stack_budget'] for k in needs}
    local = {k:(v['hl_meta'] or {}).get('local_stack') for k,v in bodies.items()}
    record['draft'] = dict(required=ids, calls=edges, functions=queue, caps=caps, local=local,
                           body_source=digest(source.encode('utf-8')),
                           objects={k:digest(v['elf']) for k,v in bodies.items()})
    if entry in bodies:
        record['draft']['entry_contract'] = ode_canon.canonicalize(spec,entry)['contract_id']
    conditions = []
    for key in needs:
        sites = []
        for edge in edges[key]:
            f = edge['caller']
            stack = '' if local[f] is None else f', local stack {local[f]} B'
            sites.append(f"{f} lines {edge['lines']}{stack}")
        conditions.append(f'  {key}: needs body (C, stack {caps[key]} B, header line {pending[key].line}; '
                          f'called from {"; ".join(sites)}) · {ids[key]}')
    info = bodies[name]
    if op == 'ASM':
        return 'run', ode_tool.assembly_listing(str(path),target,parsed,info)
    if op == 'PROBE' and needs:
        raise ValueError('a concrete probe needs bodies for: ' + ', '.join(needs))
    with tempfile.TemporaryDirectory(dir=path.parent) as d:
        work = Path(d)
        jobs = []
        for sym, data in bodies.items():
            obj = work / (sym+'.o')
            obj.write_bytes(data['elf'])
            jobs.append((str(obj),sym,data['places'].get(sym, '')))
        if op == 'PROBE':
            import estimate, refute_conc
            programs = {s:estimate.decode_object(p,s,target)[1] for p,s,_ in jobs}
            ref = refute_conc.refute_function(programs,name,spec,target,cases=16,seed=1,
                                              line_maps={s:v['line_map'] for s,v in bodies.items()})
            return 'run', refute_conc.format_refutation(ref,name)
        if op != 'PROVE':
            raise ValueError('not a proof action')
        import prove, ode
        st, pf = work/'statement', work/'records'
        record['search'] = prove.SearchCounts()
        try:
            prove.discover(spec,jobs,str(st),str(pf),headers=needs,search=record['search'])
        except SystemExit as exc:
            if not st.exists():
                raise ValueError(str(exc)) from exc
            pc,sym,why = prove.locate_failure(str(st),str(pf),str(exc))
            is_limit = 'search budget exceeded' in str(exc) or 'prover resource limit' in str(exc)
            record['stop_cause'] = 'search_limit' if is_limit else 'proof_stop'
            record['selected'] = dict(function=sym,pc=pc,search_limited=is_limit)
            msg,_ = ode_tool.format_source_diagnostic(bodies,pc,sym,why,target=target,
                    contract=ode.Spec(spec).contracts.get(sym),spec_text=spec,search_limited=is_limit)
            return 'no proof found', '\n'.join([msg, *conditions])
        finally:
            for symbol,row in record['search'].items():
                row['function'] = symbol
        record['draft'].update(statement=digest(st.read_bytes()),proof=digest(pf.read_bytes()))
        checks = replay(st,pf,needs)
        record['verifiers'] = checks
        if not all(v['ok'] for v in checks.values()):
            record['stop_cause'] = ('verifier_disagreement' if any(v['ok'] for v in checks.values())
                                    else 'evidence_rejected')
            return 'no proof found', ' | '.join(f"{v}: {r['output']}" for v,r in checks.items())
        if not needs:
            return 'shown', f'{name}: shown for the selected functions only. No delivery.'
        msg = f'{name}: both readers replayed the proof under these conditions. No delivery.'
        return None, '\n'.join([msg, *conditions])


def main(args):
    src, target, op, name, entry = args
    record = {}
    try:
        verdict,msg = inspect(Path(src),target,op,name,entry,record)
        rc = int(verdict == 'no proof found')
    except (ValueError, SystemExit) as exc:
        rc,verdict,msg = 2,None,'ode: '+str(exc)
    record.update(verdict=verdict,diagnostic=msg)
    print(json.dumps(record))
    return rc


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
