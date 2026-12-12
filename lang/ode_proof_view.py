"""Alice's view of a supplied certificate. Only the two verifiers give a verdict.

The index uses physical file lines. Only the selected group needs a diagnostic
replay. Its prefix explains a request, not the original search for a proof.
"""
from itertools import zip_longest
from pathlib import Path
import shutil
import tempfile

import ode_audit
import ode_canon
import prove
import statement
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


def _detail(records, msg):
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
        if tag == 'r':
            row = _numbers(args)
            why = 'premise (origin not reported)'
            if tuple(row) in facts:
                why = 'in prefix context'
            if target and row == _negated(target):
                why = 'negated goal'
        elif tag == 's':
            i, a, j, b, d = _numbers(args)
            row = _group_rows(rows[i], a, rows[j], b, d)
            why = f'{a} * [{i}] + {b} * [{j}]'
            if d != 1:
                why = f'floor(({why}) / {d})'
        elif tag == 'q':
            if not rows or rows[-1][0] >= 0 or any(rows[-1][1:]):
                raise ValueError('display calculation differs from the verified contradiction')
            out['conclusion'] = 'contradiction'
            continue
        else:
            out['items'].append(' '.join(tokens))
            if tag == 'k' and out['items'][0].split()[:2] == ['t', 'split']:
                row = _numbers(args)
                out['cases'] = [format_inequality(r, []) for r in (row, _negated(row))]
            continue
        out['derivation'].append(dict(line=n, index=len(rows), fact=format_inequality(row, []), reason=why))
        rows.append(row)
    return out


def _index(order, raw, offset):
    """Index already accepted records. Preserve declarations on prefix replay."""
    by_fn = {name: [] for name in order}
    name = None
    for n, line in enumerate(raw.split('\n'), offset+1):
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == 'for':
            name = tokens[1]
        elif name is not None:
            by_fn[name].append((n, tokens))
    return by_fn


_ITEMS = {'t', 'k', 'clear', 'r', 's', 'q'}


def _groups(entries):
    pending = []
    for record in entries:
        tokens = record[1]
        if tokens[0] not in _ITEMS:
            continue
        pending.append(record)
        if tokens[0] in ('r', 's') or tokens[:2] in (['t', 'dead'], ['t', 'split']):
            continue
        yield pending
        pending = []
    if pending:
        raise ValueError('cannot group the final proof records')


def _summary(name, groups):
    steps = 0
    large = None
    splits = []
    items = 0
    for group in groups:
        count = sum(tokens[0] == 's' for _, tokens in group)
        steps += count
        items += sum(tokens[0] in ('t', 'k', 'clear', 'q') for _, tokens in group)
        if group[0][1][:2] == ['t', 'split']:
            splits.append(group[0][0])
        if group[-1][1][0] == 'q' and (not large or count > large['steps']):
            large = dict(first=group[0][0], last=group[-1][0], steps=count)
    return dict(function=name, items=items, steps=steps, largest=large, split_lines=splits)


def _replay(tmp, instructions, name, entries, group):
    first, last = group[0][0], group[-1][0]
    st, pf = tmp/'view.statement', tmp/'prefix.proof'
    with st.open('w') as f:
        f.write('\n'.join(instructions) + '\n')
    with pf.open('w') as f:
        f.write('for ' + name + '\n')
        for n, tokens in entries:
            if n < first or tokens[0] not in _ITEMS:
                f.write(' '.join(tokens) + '\n')
    pc, fn, msg = prove.locate(str(st), str(pf), only_fn=name)
    if not msg or fn != name:
        raise ValueError(f'no prefix location for {name} at proof line {first}: {msg[:120]}')
    return dict(function=name, first=first, last=last, pc=pc, **_detail(group, msg))


def inspect(binary, proof, *, line=None, fn=None, target=None, expect=None, asm=False):
    """Run both verifiers on private copies before interpreting any proof steps."""
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        obj, pf = tmp/'view.o', tmp/'view.proof'
        shutil.copyfile(binary, obj)
        shutil.copyfile(proof, pf)
        audit = ode_audit.audit_binary(str(obj), str(pf), expect_contract=expect, verifier='both')
        if audit['verdict'] != 'shown':
            return dict(verdict=audit['verdict'], errors=audit['errors'])
        for verifier in ('odeverify', 'verify2'):
            answer = audit.get('verifiers', {}).get(verifier, {})
            if not answer.get('ok') or answer.get('returncode') != 0:
                raise ValueError(f'{verifier} did not confirm the supplied certificate')
        if target and target.replace('_', '-') != audit['target']:
            raise ValueError(f"expected {target}, object is {audit['target']}")
        with pf.open('rb') as f:
            evidence = f.read()
        bundle = evidence.decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
        order, helper, raw = ode_audit.split_proof_bundle(bundle)
        order = order or [audit['symbol']]
        sections = _index(order, raw, bundle.count('\n') - raw.count('\n'))
        if fn and fn not in sections:
            raise ValueError(f'no function {fn} in the proof; use its binary symbol')
        names = [fn] if fn else order
        groups = {name: list(_groups(sections[name])) for name in names}
        result = {k: audit[k] for k in ('verdict', 'binary_b32', 'contract_b32', 'expect_contract',
                                       'target', 'abi', 'symbol', 'coverage')}
        result['proof_b32'] = ode_canon.blake3_b32(evidence)
        result['functions'] = [_summary(name, groups[name]) for name in names]
        if line is None and not asm:
            return result
        # Reconstruct the same statement from the very same object, contract
        # and helper block, without calling the compiler or searching for a proof.
        spec = ode_canon.bind_symbol(audit['canonical_ocl'], audit['symbol'])
        if helper:
            spec += '\n' + helper
        instructions = statement.statement(spec, [(str(obj), sym) for sym in order])
        code = {}
        for record in instructions:
            if record.startswith('fn '):
                current = record.split()[1]
                code[current] = {}
            elif record.startswith('i '):
                _, pc, _, instruction = record.split(maxsplit=3)
                code[current][int(pc)] = instruction
        if line is not None:
            match = next(((name, g) for name in names for g in groups[name]
                          if any(n == line for n, _ in g)), None)
            if match is None:
                raise ValueError(f'line {line} is not a proof item in the selected function(s)')
            name, group = match
            detail = _replay(tmp, instructions, name, sections[name], group)
            detail['instruction'] = code[name].get(detail['pc'])
            result['detail'] = detail
        if asm:
            result['assembly'] = {name: code[name] for name in names}
        return result


def render(report):
    if report['verdict'] != 'shown':
        return '\n'.join(report['errors'])
    scope = 'matches expected ID' if report['expect_contract'] else 'embedded only; no expected ID'
    lines = [f"{report['target']}  {report['abi']}  shown by odeverify and verify2",
             f"Contract {report['contract_b32']} ({scope})",
             f"Proof    {report['proof_b32']}"]
    if 'detail' not in report:
        lines.append('Certificate counts, not search attempts or verification time. Use --line N to inspect a group.')
        lines.append('   items    steps    most steps (lines)       function')
        for item in report['functions']:
            group = item['largest']
            span = f"{group['first']}..{group['last']}" if group else '-'
            lines.append(f"{item['items']:8} {item['steps']:8}    {span:23} {item['function']}")
            if item['split_lines']:
                lines.append('    Proof splits at lines ' + ', '.join(map(str, item['split_lines'])))
    else:
        d = report['detail']
        lines.append(f"{d['function']}  proof lines {d['first']}..{d['last']}")
        if d['pc'] is not None:
            lines.append(f"  +{d['pc']}  {d['instruction'] or '(no decoded instruction)'}")
        else:
            lines.append('  Prefix replay supplied no instruction offset.')
        lines.append('  Before this group: ' + d['request'])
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
