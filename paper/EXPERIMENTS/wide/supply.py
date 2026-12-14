"""Build the supplier's unit objects. No caller code or proof is here.

This is the private stage of the wider experiment. Use the same
instructions, definitions and ordinary proof steps with and without
the four checks. A partial set of objects is not a delivery.
"""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE),str(HERE.parent),str(ROOT/'lang')]
from commission import WIDE
from session_order import CID, PARAMETERS, SYMBOL, commission
from session_supply import OPS, TARGETS, audit, put, read, statement


def laws(k):
    """One divisor throughout. Each check starts from the entry state."""
    def cut(e):
        return f'(bin % {e} (num {k}))'

    def check(left, right, steps):
        return f'check 0\nfact (bin == {left} {right})\n'+steps

    first = '(call initial (name x))'
    old = cut('(name s)')
    new = f'(call absorb {old} (name b))'
    return {
        'A': check(f'(call answer {first})', '(name x)', 't open\nt open 1\n'),
        'B': check(cut(first), first, 't open\n'),
        'C': check(f'(call answer {new})', f'(bin ^ (call answer {old}) (name b))',
                   't open\nt open\nt open 2\n'),
        'D': check(cut(new), new, 't open\n'),
    }


def issue(source, arch, start_k, feed_k, folder):
    import odec, ode_canon, ode_unified
    parsed = ode_unified.parse_unified(read(source).decode(), str(source), target=arch)
    full, _ = ode_unified.extract_spec(parsed, target_key=arch, include_calling=True)
    outside = commission()
    canon = ode_canon.canonicalize_file(str(source), 'entry', arch)
    assert canon['canonical'] == outside and canon['contract_id'] == CID
    defs = '\n\n'.join(parsed['spec_defs'][1:])+'\n'
    names = [line.split(' = ')[0].split()[1:] for line in statement.definitions(defs)]
    assert names == [[fn,*args] for fn, args in PARAMETERS]
    bound = ode_canon.bind_symbol(outside, SYMBOL)
    actual = statement.ode.with_proof(bound, defs+'\n'+WIDE)
    author = statement.ode.Spec(full)
    assert list(author.contracts) == [*OPS,'entry']
    assert all(actual.contracts[n] == author.contracts[n] for n in OPS)
    assert actual.contracts[SYMBOL] == author.contracts['entry']
    assert statement.definitions(full) == statement.definitions(bound+'\n'+defs)
    # Only the mismatch control gives the two roles different divisors.
    checks = {'start': laws(start_k), 'feed': laws(feed_k)}
    folder.mkdir()
    for tag in ('base','laws'):
        (folder/tag).mkdir()
    for name in (*OPS,'entry'):
        symbol = SYMBOL if name == 'entry' else name
        fn = odec.compile_info(str(source), name, symbol=symbol, target=arch, parsed=parsed)
        assert fn['places'] == {symbol:''}
        code = fn['elf']
        if name == 'entry':
            code = audit.append_elf_section(code, '.ode.ocl', outside.encode())
        for tag in ('base','laws'):
            proof = f'for {symbol}\n'
            if name == 'entry':
                proof += 't open 0\n'*3+'t open 3\nt open 4\nt carry 0\n'
                proof = audit.format_proof_bundle([symbol], defs, proof)
            else:
                if tag == 'laws' and name in checks:
                    for key in {'start':'AB', 'feed':'CD'}[name]:
                        proof += checks[name][key]
                proof += 't open 0\n'
            obj = audit.append_elf_section(code, audit.PROOF_SECTION, proof.encode())
            put(folder/tag/(name+'.o'),obj)


def verify(folder):
    import ode_canon
    entry = audit.parse_elf64(read(folder/'entry.o'))
    order, defs, _ = audit.split_proof_bundle(audit.embedded_proof(entry))
    assert order == [SYMBOL]
    full = ode_canon.bind_symbol(commission(), SYMBOL)+'\n'+defs+'\n'+WIDE
    units = [(folder/(name+'.o'),name) for name in OPS]
    with TemporaryDirectory() as tmp:
        st, pf = Path(tmp)/'three.statement', Path(tmp)/'three.proof'
        rows = statement.statement(full, [(str(path),name) for path,name in units])
        statement.write_records(st, rows)
        put(pf, b''.join(audit.read_proof(path) for path,_ in units))
        job = [statement.table_for(st), st, pf]
        results = [subprocess.run([*cmd, *job], text=True, capture_output=True)
                   for cmd in ([audit._find_odeverify()], audit._find_verify2())]
        assert all(not r.returncode and not r.stderr and r.stdout.startswith('shown')
                   for r in results), results


if __name__ == '__main__':
    if sys.flags.optimize or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise RuntimeError('run with assertions and ODE_PROOF_CACHE=0')
    start_k, feed_k = map(int, sys.argv[1:])
    assert all(0 < n <= 65536 for n in (start_k,feed_k))
    for arch in TARGETS:
        work = ROOT/'out'/arch
        issue(ROOT/'service.ode', arch, start_k, feed_k, work)
        for tag in ('base','laws'):
            verify(work/tag)
            print(arch, tag, 'three operations: shown', flush=True)
