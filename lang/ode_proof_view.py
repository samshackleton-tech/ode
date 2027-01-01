"""Alice's view of a supplied certificate. Only the two verifiers give a verdict.

The index uses physical file lines. Full replay locates the two sides of a
split. A selected prefix explains a request, not the original proof search.
"""
import itertools
from itertools import zip_longest
from pathlib import Path
import shutil
import subprocess
import tempfile

import accord1
import ode_audit
import ode_canon
import prove
import session
import statement
from delivered import File
import instructions
from ode_tool import format_inequality, _fmt_lin_expr, _format_var_origins, _parse_sparse_row_tokens


# Keep the column numbers printed by the verifier. In particular a symbolic
# column is not the current contents of a physical register after a write.
def _number(token):
    # A long run of leading decimal zeros can exceed Python's digit limit
    # even when both verifiers read a small index. Keep the limit in force.
    magnitude = token.removeprefix('-')
    if magnitude.startswith('0x'):
        return int(token, 16)
    value = int(magnitude.lstrip('0') or '0')
    return -value if token.startswith('-') else value


def _numbers(tokens):
    return [_number(t) for t in tokens]


def _negated(row):
    return [-row[0]-1] + [-a for a in row[1:]]


def _group_rows(row, a, other, b, d):
    # The step supplies its divisor. The producer's preferred gcd need not
    # be that divisor. All coefficients divide exactly; the constant floors.
    return [(a*x + b*y) // d for x, y in zip_longest(row, other, fillvalue=0)]


def _prefix_rows(message):
    facts, goals = set(), []
    for line in message.splitlines():
        tag, _, rest = line.partition(' ')
        if tag in ('fs', 'gs'):
            row = _parse_sparse_row_tokens(rest.split())
        elif tag in ('f', 'g'):
            row = _numbers(rest.split())
        else:
            continue
        if row:
            if tag.startswith('f'):
                facts.add(tuple(row))
            else:
                goals.append(row)
    return facts, goals


def _parse_sparse_row(tokens):
    if not tokens:
        return None
    k = _number(tokens[0])
    terms = []
    top = -1
    for tok in tokens[1:]:
        i_s, c_s = tok.split(':')
        idx, c = _number(i_s), _number(c_s)
        if idx < 0:
            return None
        if c:
            terms.append((idx, c))
            if idx > top:
                top = idx
    row = [k] + [0] * (top + 1)
    for idx, c in terms:
        row[idx + 1] = c
    return row


def _build_row_dict(entries):
    return [_parse_sparse_row(tokens[1:]) for _, tokens in entries if tokens[0] == 'd']


def _parse_q_tokens(tokens, row_dict):
    args = tokens[1:]
    if '|' in args:
        p = args.index('|')
        rids = [_number(x) for x in args[:p]]
        stoks = [_number(x) for x in args[p + 1 :]]
        steps = [tuple(stoks[m : m + 5]) for m in range(0, len(stoks), 5)]
    else:
        rids = [_number(x) for x in args]
        nr = len(rids)
        steps = [(0 if m == 0 else nr + m - 1, 1, m + 1, 1, 1) for m in range(max(0, nr - 1))]
    return [row_dict[i] for i in rids], steps


def _detail(records, msg, row_dict, sources=None):
    facts, goals = _prefix_rows(msg)
    kind = msg.split('\n', 1)[0]
    target = goals[0] if goals and kind in ('need entail', 'need same') else None
    out = {"request": kind, "items": [], "derivation": []}
    if target:
        out["goal"] = format_inequality(target, [])
    elif goals and kind == 'need compare':
        out["comparison"] = _fmt_lin_expr(goals[0], [])
    for line in msg.splitlines():
        if line.startswith('obligation '):
            out['site'] = line[11:]
        elif line.startswith('m goal '):
            out['spec_goal'] = line[7:]
    out['origins'] = _format_var_origins([s for s in msg.splitlines() if s.startswith('vo ')], [])
    rows = []
    for n, tokens in records:
        tag, *args = tokens
        if tag == 'q':
            starts, steps = _parse_q_tokens(tokens, row_dict)
            for row in starts:
                why = 'premise (origin not reported)'
                if tuple(row) in facts:
                    matches = (sources or {}).get(len(rows), [])
                    why = '; '.join(matches) if matches else 'in prefix context'
                if target and row == _negated(target):
                    why = 'negated goal'
                out['derivation'].append(dict(line=n, index=len(rows), fact=format_inequality(row, []), reason=why))
                rows.append(row)
            for i, a, j, b, d in steps:
                row = _group_rows(rows[i], a, rows[j], b, d)
                why = f'{a} * [{i}] + {b} * [{j}]'
                if d != 1:
                    why = f'floor(({why}) / {d})'
                out['derivation'].append(dict(line=n, index=len(rows), fact=format_inequality(row, []), reason=why))
                rows.append(row)
            if not rows or rows[-1][0] >= 0 or any(rows[-1][1:]):
                raise ValueError('display calculation differs from the verified contradiction')
            out['conclusion'] = 'contradiction'
        else:
            out['items'].append(' '.join(tokens))
            if tag == 'k' and out['items'][0].split()[:2] == ['t', 'split']:
                row = row_dict[_number(args[0])]
                out['cases'] = [format_inequality(r, []) for r in (row, _negated(row))]
    return out


def _index(order, raw, offset):
    """Index already accepted records. Preserve declarations on prefix replay."""
    by_fn = {name: [] for name in order}
    name = None
    for n, line in enumerate(statement.records(raw), offset+1):
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == 'for':
            name = tokens[1]
        elif name is not None:
            by_fn[name].append((n, tokens))
    return by_fn


def _items(entries):
    """Each proof item (`t`, `clear`, `k`, `q`) is one item in the replay cursor (`d` defines rows)."""
    for record in entries:
        tag = record[1][0]
        if tag in ('t', 'clear', 'k', 'q'):
            yield [record]


def _groups(items):
    stream = iter(items)
    for item in stream:
        if item[0][1][:2] in (['t', 'dead'], ['t', 'split']):
            following = next(stream, None)
            if not following:
                raise ValueError('missing proof item after a case decision')
            item = item + following
        yield item


def _summary(name, groups, row_dict):
    steps = 0
    large = None
    splits = []
    items = 0
    for group in groups:
        count = 0
        for _, tokens in group:
            if tokens[0] == 'q':
                _, ss = _parse_q_tokens(tokens, row_dict)
                count += len(ss)
        steps += count
        items += sum(tokens[0] in ('t', 'k', 'clear', 'q') for _, tokens in group)
        if group[0][1][:2] == ['t', 'split']:
            splits.append(group[0][0])
        if group[-1][1][0] == 'q' and (not large or count > large['steps']):
            large = dict(first=group[0][0], last=group[-1][0], steps=count)
    return dict(function=name, items=items, steps=steps, largest=large, split_lines=splits)


def _outline(st, pf, name, items, group, code, row_dict):
    """Map the cursors returned by odeprove to physical lines. Never infer
    case boundaries from repeated tags, row values or instruction offsets."""
    focus = next((i for i, item in enumerate(items) if group and item[0][1][0] == 'q'
                  and group[0][0] <= item[0][0] <= group[-1][0]), None)
    focus_starts = _parse_q_tokens(items[focus][0][1], row_dict)[0] if focus is not None else []
    cmd = [session.EXE, '--outline', name, '-' if focus is None else str(focus),
           statement.table_for(str(st)), str(st), str(pf)]
    replay = subprocess.run(cmd, capture_output=True, text=True)
    lines = replay.stdout.splitlines()
    if replay.returncode or not lines or lines[0] != f'items {len(items)}':
        raise ValueError(f'cannot map proof items of {name}: {(replay.stderr or replay.stdout)[:160]}')
    roots, path, sources = [], [], {}
    site = None
    mapped = set()
    # A nested split must start exactly at its parent's arm cursor.
    children = {}
    last_return_end = 0
    for line in lines[1:]:
        kind, *fields = line.split()
        if kind in ('entry', 'made'):
            if focus is None or len(fields) < (3 if kind == 'made' else 2):
                raise ValueError('missing premise in outline')
            index = int(fields[0])
            if not 0 <= index < len(focus_starts):
                raise ValueError('premise index outside selected item')
            n = items[focus][0][0]
            given = _parse_sparse_row_tokens(fields[2 if kind == 'made' else 1:])
            if focus_starts[index] != given:
                raise ValueError(f'premise replay differs at line {n}')
            source = 'also an entry fact'
            if kind == 'made':
                pc = int(fields[1])
                if pc not in code:
                    raise ValueError('premise origin outside decoded instructions')
                source = f'after +{pc}  {code[pc]}'
            sources.setdefault(index, []).append(source)
            continue
        if kind != 'case' or len(fields) < 8 or any(x not in ('true', 'false') for x in fields[4:7]):
            raise ValueError(f'invalid outline record: {kind}')
        pc, start, middle, end = map(int, fields[:4])
        if start < 0 or not start+2 <= middle <= end <= len(items) or pc not in code:
            raise ValueError('invalid case span')
        split, tag = items[start][0]
        kline, k = items[start+1][0]
        if tag[:2] != ['t', 'split'] or k[0] != 'k':
            raise ValueError(f'case replay differs at line {split}')
        row = list(row_dict[_number(k[1])])
        while len(row) > 1 and row[-1] == 0:
            row.pop()
        if row != _parse_sparse_row_tokens(fields[7:]):
            raise ValueError(f'case replay differs at line {split}')
        mapped.add(split)
        if group and split <= group[0][0] <= items[end-1][-1][0]:
            site = pc
        node = dict(line=split, row_line=kline, pc=pc, arms=[])
        if start in children:
            parent, stop, parent_pc = children.pop(start)
            if stop != end or pc != parent_pc:
                raise ValueError('nested split disagrees with its enclosing arm')
            parent['split'] = node
        else:
            if start < last_return_end:
                raise ValueError('overlapping return case ranges')
            last_return_end = end
            roots.append(node)
        for side, (lo, hi, premise) in enumerate(((start+2, middle, row), (middle, end, _negated(row)))):
            arm = dict(condition=format_inequality(premise, []), first=None, last=None,
                       follows_before_split=fields[5+side] == 'true')
            if fields[4] == 'true':
                arm['value'] = f'v{row.index(-1)-1} == {side}'
            node['arms'].append(arm)
            if lo == hi:
                continue
            arm.update(first=items[lo][0][0], last=items[hi-1][-1][0])
            if items[lo][0][1][:2] == ['t', 'split']:
                children[lo] = (arm, hi, pc)
            if group and arm['first'] <= group[0][0] <= arm['last']:
                path.append(dict(line=split, side=side+1, condition=arm['condition'], value=arm.get('value'),
                                 follows_before_split=arm['follows_before_split']))
            if focus is not None and lo <= focus < hi:
                for index, prow in enumerate(focus_starts):
                    if prow == premise:
                        sources.setdefault(index, []).append(f'split at line {split}, case {side+1}')
    if children:
        raise ValueError('missing nested split in replay')
    return roots, mapped, path, sources, site


def _replay(st, name, entries, group, row_dict, sources, site):
    first, last = group[0][0], group[-1][0]
    pf = st.with_suffix('.prefix.proof')
    prefix = ['for ' + name]
    prefix.extend(' '.join(tokens) for n, tokens in entries if n < first or tokens[0] not in ('t', 'clear', 'k', 'q', 'd'))
    statement.write_records(pf, prefix)
    pc, fn, msg = prove.locate(str(st), str(pf), only_fn=name)
    # A split is optional. Omitting it can finish the function or lead to
    # a request at a later instruction. Use the full replay for its site.
    if msg == 'shown' and fn is None:
        msg = 'prefix replay needed no more items'
    elif not msg or fn != name:
        raise ValueError(f'no prefix location for {name} at proof line {first}: {msg[:120]}')
    return dict(function=name, first=first, last=last, pc=site if site is not None else pc,
                prefix_pc=pc, **_detail(group, msg, row_dict, sources))


def statement_of(path):
    """What the verifiers are asked of a file, as a statement and its proof, in lines."""
    file = File.of(Path(path).read_bytes())
    arm = file.target == 'arm64'
    text = file.contract.decode()
    _, *exported = statement.assumed_lines(file.functions[-1].name, text, {}, arm)[0]
    lines = statement.records(file.proof)
    head = next((n for n, line in enumerate(lines) if line.startswith('for ')), len(lines))
    out = []
    for line in lines[:head]:
        out.append(line)
        if line.startswith('fn '):
            name = line.split()[1]
            out += ['machine arm64'] * arm + instructions.lines(instructions.instructions(file.target, file.function(name)))
            if name == file.functions[-1].name:
                out += [l for l in exported if not l.startswith(('fn ', 'machine '))]
    return [*out, *statement.definitions(text).values()], lines[head:]


def inspect(binary, *, line=None, fn=None, target=None, expect=None, asm=False):
    """Check and explain the same snapshot against Carol's chosen `expect` contract ID."""
    if not expect:
        raise ValueError("proof inspection requires an explicit contract ID (`--contract ID`)")
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        obj = tmp/'view.o'
        shutil.copyfile(binary, obj)
        audit = ode_audit.audit_binary(str(obj), contract=expect, verifier='both')
        if audit['verdict'] != 'shown':
            return dict(verdict=audit['verdict'], errors=audit['errors'])
        for verifier in ('lean', 'rust'):
            answer = audit.get('verifiers', {}).get(verifier, {})
            if not answer.get('ok') or answer.get('returncode') != 0:
                raise ValueError(f'{verifier} did not confirm the supplied certificate')
        if target and target.replace('_', '-') != audit['target']:
            raise ValueError(f"expected {target}, object is {audit['target']}")
        file, before = File.of(obj.read_bytes()), 0
        if accord1.carried(file.contract):                  # (the proof is about the contract that it has first)
            file, before = accord1.restated(file)
            obj.write_bytes(file.bytes())
        evidence, order = file.proof, [f.name for f in file.functions]
        header = [line for line in itertools.takewhile(lambda line: not line.startswith(b'for '), evidence.splitlines(True))]
        raw = evidence[sum(map(len, header)):]
        sections = _index(order, raw, before + len(header))
        if fn and fn not in sections:
            raise ValueError(f'no function {fn} in the proof; use its binary symbol')
        names = [fn] if fn else order
        row_dicts = {name: _build_row_dict(sections[name]) for name in names}
        items = {name: list(_items(sections[name])) for name in names}
        groups = {name: list(_groups(items[name])) for name in names}
        result = {k: audit[k] for k in ('verdict', 'binary_b32', 'contract_b32', 'chosen',
                                       'target', 'abi', 'symbol', 'code')}
        result['proof_b32'] = ode_canon.blake3_b32(evidence)
        result['functions'] = [_summary(name, groups[name], row_dicts[name]) for name in names]
        if line is None and not asm and not any(f['split_lines'] for f in result['functions']):
            return result
        instructions, _ = statement_of(str(obj))
        st, full = tmp/'view.statement', tmp/'full.proof'
        statement.write_records(st, instructions)
        with full.open('wb') as f:
            f.write(raw)
        code = {}
        for record in instructions:
            if record.startswith('fn '):
                current = record.split()[1]
                code[current] = {}
            elif record.startswith('i '):
                _, pc, _, instruction = record.split(maxsplit=3)
                code[current][int(pc)] = instruction
        for summary in result['functions']:
            name = summary['function']
            group = next((g for g in groups[name] if any(n == line for n, _ in g)), None) if line else None
            if not group and not summary['split_lines']:
                continue
            roots, mapped, path, sources, site = _outline(st, full, name, items[name], group, code[name], row_dicts[name])
            summary['cases'] = roots
            summary['other_splits'] = [n for n in summary['split_lines'] if n not in mapped]
            if group:
                detail = _replay(st, name, sections[name], group, row_dicts[name], sources, site)
                detail['instruction'] = code[name].get(detail['pc'])
                detail['case_path'] = path
                result['detail'] = detail
        if line is not None and 'detail' not in result:
            raise ValueError(f'line {line} is not a proof item in the selected function(s)')
        if asm:
            result['assembly'] = {name: code[name] for name in names}
        return result


def _case_lines(node, indent='      '):
    yield f"{indent}split at line {node['line']}  (return +{node['pc']})"
    for arm in node['arms']:
        span = 'no items' if arm['first'] is None else f"lines {arm['first']}..{arm['last']}"
        note = ' (already follows before split)' if arm['follows_before_split'] else ''
        yield f"{indent}  {arm.get('value', arm['condition'])}    {span}{note}"
        if 'split' in arm:
            yield from _case_lines(arm['split'], indent+'    ')


def render(report):
    if report['verdict'] != 'shown':
        return '\n'.join(report['errors'])
    scope = 'matches expected ID' if report['chosen'] else 'embedded only; no expected ID'
    lines = [f"{report['target']}  {report['abi']}  shown by both verifiers",
             f"Contract {report['contract_b32']} ({scope})",
             f"Proof    {report['proof_b32']}"]
    if 'detail' not in report:
        lines.append('Certificate counts, not search attempts or verification time. Use --line N to inspect a group.')
        lines.append('   items    steps    most steps (lines)       function')
        for item in report['functions']:
            group = item['largest']
            span = f"{group['first']}..{group['last']}" if group else '-'
            lines.append(f"{item['items']:8} {item['steps']:8}    {span:23} {item['function']}")
            for node in item.get('cases', []):
                lines.extend(_case_lines(node))
            for n in item.get('other_splits', []):
                lines.append(f'      split at line {n}: replay supplied no ranges')
    else:
        d = report['detail']
        lines.append(f"{d['function']}  proof lines {d['first']}..{d['last']}")
        if d['pc'] is not None:
            lines.append(f"  +{d['pc']}  {d['instruction'] or '(no decoded instruction)'}")
        else:
            lines.append('  Prefix replay supplied no instruction offset.')
        for arm in d['case_path']:
            note = ' (already follows before split)' if arm['follows_before_split'] else ''
            lines.append(f"  Split at line {arm['line']}, case {arm['side']}: {arm['value'] or arm['condition']}{note}")
        where = f" at +{d['prefix_pc']}" if d['prefix_pc'] not in (None, d['pc']) else ''
        lines.append(f"  Before this group{where}: {d['request']}")
        if 'site' in d:
            lines.append('  Obligation: ' + d['site'])
        if 'spec_goal' in d:
            lines.append('  Specification goal: ' + d['spec_goal'])
        if 'goal' in d:
            lines.append('  To show: ' + d['goal'])
        if 'comparison' in d:
            lines.append('  Compare with zero: ' + d['comparison'])
        lines.extend('  ' + s for s in d['origins'])
        lines.extend('  ' + s for s in d['items'])
        if 'cases' in d:
            lines.append('  Proof cases: ' + ' or '.join(d['cases']))
        for row in d['derivation']:
            lines.append(f"  {row['line']:5}  [{row['index']}] {row['fact']}    {row['reason']}")
        if 'conclusion' in d:
            lines.append('  Last row: contradiction.')
    for name, instructions in report.get('assembly', {}).items():
        lines.append(name + ' (byte offsets)')
        lines.extend(f'  +{pc:<6} {ins}' for pc, ins in instructions.items())
    return '\n'.join(lines)
