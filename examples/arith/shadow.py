"""Shadow-mode runner for the proof-carrying arithmetic refutation verifier.

    python3 -I -B examples/arith/shadow.py VERIFIER.o TARGET.o [TARGET2.o ...]

Audits VERIFIER.o with both `accord-verify-lean` and `accord-verify-rust`, loads only its verified
`.text` bytes (checking exact byte identity at the runtime call address), audits
each TARGET.o with both `accord-verify-lean` and `accord-verify-rust`, and replays every embedded
`r ... s ... q` arithmetic refutation group through the native `refute_check`
binary alongside both existing verifiers. For every accepted group, also replays
the exact same proof bytes with one required premise dropped from `given` to
confirm refusal.

This runner is for shadow comparison only; it grants no proof authority over
`accord-verify-lean` or `accord-verify-rust`.
"""
import argparse
import ctypes as C
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORE = ROOT / 'proof-core'
sys.path[:0] = [str(ROOT / 'lang'), str(CORE)]
import ode_audit
import ode_canon
import delivered
from delivered import File

CONTRACT_ID = 'g67g7mbn6d3qnxuhwwlrfzx6j3k4ijq5hgfzcuatb477wzpsgkrq'
MAX_SLICE = 1048576
MAX_ROWS = 256
B126 = 1 << 126


def platform_target():
    pair = (platform.system(), platform.machine())
    targets = {('Linux', 'x86_64'): 'x86_64', ('Darwin', 'arm64'): 'arm64'}
    if pair not in targets:
        raise RuntimeError(f'host platform {pair} has no native loader here')
    return targets[pair]


def load_verified(folder, raw, target):
    """Audit raw object bytes with both verifiers, link only `.text`, verify runtime bytes."""
    symbol = ode_canon.accord_symbol(CONTRACT_ID)
    obj = folder / 'refute_check.o'
    obj.write_bytes(raw)
    verdict = ode_audit.audit_binary(str(obj), contract=CONTRACT_ID, verifier='both')
    if (verdict['verdict'] != 'shown' or verdict['target'] != target.replace('_', '-') or
            not all(verdict['verifiers'][v]['ok'] for v in ('lean', 'rust'))):
        raise ValueError(f"verifier object refused on {target}: {verdict['errors']}")
    image, offset = File.of(raw).placed()
    lib = folder / ('refute_check.dylib' if target == 'arm64' else 'refute_check.so')
    (folder / 'image').write_bytes(image)
    label = '_' + symbol if target == 'arm64' else symbol
    asm = ['.text', '.p2align 6']
    if offset:
        asm.append(f'.incbin "image", 0, {offset}')
    asm.extend([f'.globl {label}', f'{label}:', f'.incbin "image", {offset}'])
    if target == 'arm64':
        opts = ['-dynamiclib']
    else:
        opts = ['-shared', '-nostdlib', '-Wl,-z,now']
        asm.append('.section .note.GNU-stack,"",@progbits')
    subprocess.run(
        ['cc', *opts, '-x', 'assembler', '-', '-o', str(lib)],
        cwd=folder,
        input='\n'.join(asm) + '\n',
        text=True,
        check=True,
    )
    handle = C.CDLL(str(lib))
    fn = getattr(handle, symbol)
    where = C.cast(fn, C.c_void_p).value
    if C.string_at(where - offset, len(image)) != image:
        raise ValueError('runtime instruction bytes differ from audited .text')
    fn.argtypes = [C.c_char_p, C.c_uint64, C.c_char_p, C.c_uint64]
    fn.restype = C.c_uint64

    def call(given: bytes, proof: bytes) -> int:
        if len(given) > MAX_SLICE or len(proof) > MAX_SLICE:
            raise ValueError('input slice exceeds declared 1 MiB contract bound')
        g_buf = C.create_string_buffer(given, max(1, len(given)))
        p_buf = C.create_string_buffer(proof, max(1, len(proof)))
        return int(fn(g_buf, len(given), p_buf, len(proof)))

    call._handle = handle  # keep loaded library alive
    call.image_bytes = len(image)
    call.binary_b32 = verdict['binary_b32']
    return call


def _parse_int_tok(tok):
    neg = tok.startswith('-')
    body = tok[1:] if neg else tok
    if body.startswith('0x') and len(body) > 2:
        val = int(body[2:], 16)
    else:
        val = int(body, 10)
    return -val if neg else val


def _expand_sparse_row(ws):
    """Expand sparse `CONST [COL:COEF ...]` tokens to dense `r K c0 c1 ...` text."""
    k = _parse_int_tok(ws[0])
    terms = []
    top = -1
    for tok in ws[1:]:
        ci, cv = tok.split(':', 1)
        idx, val = int(ci, 10), _parse_int_tok(cv)
        if val != 0:
            terms.append((idx, val))
            if idx > top:
                top = idx
    if top < 0:
        return f'r {k}'
    dense = [0] * (top + 1)
    for idx, val in terms:
        dense[idx] = val
    return 'r ' + str(k) + ' ' + ' '.join(str(x) for x in dense)


def extract_groups(obj_bytes):
    """Extract all arithmetic refutation groups from an object's embedded proof,
    supporting both sparse `d`/`q` proofs and standalone dense `r+ s* q` groups."""
    evidence = File.of(obj_bytes).proof
    groups = []
    row_dict = []
    cur_r, cur_s = [], []
    in_arith = False
    for raw_line in evidence.decode('ascii').splitlines():
        ws = raw_line.split()
        if not ws:
            continue
        tag = ws[0]
        if tag == 'for':
            row_dict = []
            cur_r, cur_s, in_arith = [], [], False
        elif tag == 'd':
            row_dict.append(_expand_sparse_row(ws[1:]))
            cur_r, cur_s, in_arith = [], [], False
        elif tag in ('q', 'qdead') and len(ws) >= 2:
            args = ws[1:]
            if '|' in args:
                p = args.index('|')
                rids = [int(x, 10) for x in args[:p]]
                stoks = args[p + 1 :]
                s_lines = ['s ' + ' '.join(stoks[m : m + 5]) for m in range(0, len(stoks), 5)]
            else:
                rids = [int(x, 10) for x in args]
                nr = len(rids)
                s_lines = [
                    f's {0 if m == 0 else nr + m - 1} 1 {m + 1} 1 1'
                    for m in range(max(0, nr - 1))
                ]
            r_lines = [row_dict[i] for i in rids]
            given = ('\n'.join(r_lines) + '\n').encode('ascii')
            proof = ('\n'.join(r_lines + s_lines + ['q']) + '\n').encode('ascii')
            groups.append((given, proof, r_lines, s_lines))
            cur_r, cur_s, in_arith = [], [], False
        elif tag == 'r':
            if in_arith and cur_s:
                cur_r, cur_s = [], []
            in_arith = True
            cur_r.append(raw_line)
        elif tag == 's' and in_arith:
            cur_s.append(raw_line)
        elif tag == 'q' and in_arith and cur_r:
            given = ('\n'.join(cur_r) + '\n').encode('ascii')
            proof = ('\n'.join(cur_r + cur_s + ['q']) + '\n').encode('ascii')
            groups.append((given, proof, list(cur_r), list(cur_s)))
            cur_r, cur_s = [], []
            in_arith = False
        else:
            cur_r, cur_s = [], []
            in_arith = False
    return groups


def in_declared_domain(given: bytes, proof: bytes, r_lines, s_lines) -> bool:
    """Explicitly check the 1 MiB / 256-row / (-2^126, +2^126) declared domain,
    including every intermediate product, sum, and quotient during step evaluation."""
    if len(given) > MAX_SLICE or len(proof) > MAX_SLICE:
        return False
    if len(r_lines) + len(s_lines) > MAX_ROWS:
        return False
    try:
        rows = []
        for line in r_lines:
            vals = [_parse_int_tok(tok) for tok in line.split()[1:]]
            if not vals or any(abs(v) >= B126 for v in vals):
                return False
            rows.append(vals)
        for line in s_lines:
            toks = [int(tok, 10) for tok in line.split()[1:]]
            if len(toks) != 5:
                return False
            i, a, j, b, d = toks
            if not (0 <= i < len(rows) and 0 <= j < len(rows)):
                return False
            if not (0 < a < B126 and 0 < b < B126 and 0 < d < B126):
                return False
            ri, rj = rows[i], rows[j]
            width = max(len(ri), len(rj))
            out = []
            for c in range(width):
                vi = ri[c] if c < len(ri) else 0
                vj = rj[c] if c < len(rj) else 0
                mi = a * vi
                mj = b * vj
                sm = mi + mj
                q = sm // d
                if abs(mi) >= B126 or abs(mj) >= B126 or abs(sm) >= B126 or abs(q) >= B126:
                    return False
                out.append(q)
            rows.append(out)
    except ValueError:
        return False
    return True


def shadow_object(call, obj_path: Path, *, check_missing_premise=True):
    """Audit obj_path with both existing verifiers and shadow-check every embedded group."""
    raw = obj_path.read_bytes()
    cid = ode_canon.blake3_b32(delivered.contract_of(raw))
    verdict = ode_audit.audit_binary(str(obj_path), contract=cid, verifier='both')
    if (verdict['verdict'] != 'shown' or
            not all(verdict['verifiers'][v]['ok'] for v in ('lean', 'rust'))):
        raise ValueError(f"{obj_path}: baseline dual audit did not return shown: {verdict['errors']}")
    groups = extract_groups(raw)
    stats = {
        'object': str(obj_path),
        'groups': len(groups),
        'in_domain': 0,
        'out_of_domain': 0,
        'out_of_domain_refused': 0,
        'agreed': 0,
        'disagreed': 0,
        'missing_premise_checked': 0,
        'missing_premise_refused': 0,
    }
    for given, proof, r_lines, s_lines in groups:
        if not in_declared_domain(given, proof, r_lines, s_lines):
            stats['out_of_domain'] += 1
            if len(given) <= MAX_SLICE and len(proof) <= MAX_SLICE:
                if call(given, proof) == 0:
                    stats['out_of_domain_refused'] += 1
                else:
                    stats['disagreed'] += 1
            continue
        stats['in_domain'] += 1
        got = call(given, proof)
        if got == 1:
            stats['agreed'] += 1
        else:
            stats['disagreed'] += 1
            continue
        if check_missing_premise:
            # Drop the first distinct premise row while keeping `proof` byte-for-byte identical.
            drop = r_lines[0]
            reduced = [ln for ln in r_lines if ln != drop]
            reduced_given = ('\n'.join(reduced) + ('\n' if reduced else '')).encode('ascii')
            stats['missing_premise_checked'] += 1
            if call(reduced_given, proof) == 0:
                stats['missing_premise_refused'] += 1
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verifier_obj', type=Path, help='audited refute_check object for this host')
    parser.add_argument('targets', nargs='+', type=Path, help='real Ode objects to shadow-check')
    parser.add_argument('--no-missing-premise', action='store_true')
    args = parser.parse_args()
    target = platform_target()
    with TemporaryDirectory() as d:
        call = load_verified(Path(d), args.verifier_obj.read_bytes(), target)
        totals = {
            'objects': 0,
            'groups': 0,
            'in_domain': 0,
            'out_of_domain': 0,
            'out_of_domain_refused': 0,
            'agreed': 0,
            'disagreed': 0,
            'missing_premise_checked': 0,
            'missing_premise_refused': 0,
        }
        for path in args.targets:
            st = shadow_object(call, path, check_missing_premise=not args.no_missing_premise)
            totals['objects'] += 1
            for k in ('groups', 'in_domain', 'out_of_domain', 'out_of_domain_refused',
                      'agreed', 'disagreed', 'missing_premise_checked', 'missing_premise_refused'):
                totals[k] += st[k]
        print(
            f"shadow {target} verifier={call.binary_b32} text={call.image_bytes}B: "
            f"objects={totals['objects']} groups={totals['groups']} "
            f"in_domain={totals['in_domain']} agreed={totals['agreed']} "
            f"out_of_domain_refused={totals['out_of_domain_refused']}/{totals['out_of_domain']} "
            f"disagreed={totals['disagreed']} "
            f"missing_premise_refused={totals['missing_premise_refused']}/{totals['missing_premise_checked']}"
        )
        if (totals['disagreed'] != 0 or
                totals['missing_premise_refused'] != totals['missing_premise_checked']):
            sys.exit(1)


if __name__ == '__main__':
    main()
