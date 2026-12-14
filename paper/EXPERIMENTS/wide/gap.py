"""Give the same operations with and without the proof about bit 8.

This producer gets its own source, the commission and tools. Each set
of four object files still needs the client's object before delivery.
"""
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from supply import (CID, OPS, PARAMETERS, ROOT, SYMBOL, TARGETS, WIDE, audit,
                    commission, put, read, statement, verify)


MAPS = ('future', 'reached')


def project(z, kind):
    """Clear bit 8. To keep just the two bands that calls can reach,
    also discard all but the low bit of the quotient.
    """
    assert kind in MAPS
    high = f'(bin / {z} (num 512))'
    if kind == 'reached':
        high = f'(bin % {high} (num 2))'
    return f'(bin + (bin % {z} (num 256)) (bin * (num 512) {high}))'


def laws(kind):
    def check(left, right, steps):
        return f'check 0\nfact (bin == {left} {right})\n'+steps

    first = '(call initial (name x))'
    old = project('(name s)', kind)
    new = f'(call absorb {old} (name b))'
    return {
        'A': check(f'(call answer {first})', '(name x)', 't open\nt open 1\n'),
        'B': check(project(first, kind), first, 't open\n'),
        'C': check(f'(call answer {new})', f'(bin ^ (call answer {old}) (name b))',
                   't open\nt open\nt open 2\n'),
        'D': check(project(new, kind), new, 't open\n'),
    }


def issue(source, arch, folder):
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

    checks = {'base': {}}
    for kind in MAPS:
        facts = laws(kind)
        checks[kind] = {'start':facts['A']+facts['B'], 'feed':facts['C']+facts['D']}
    folder.mkdir()
    for tag in checks:
        (folder/tag).mkdir()
    for name in (*OPS,'entry'):
        symbol = SYMBOL if name == 'entry' else name
        fn = odec.compile_info(str(source), name, symbol=symbol, target=arch, parsed=parsed)
        assert fn['places'] == {symbol:''}
        code = fn['elf']
        if name == 'entry':
            code = audit.append_elf_section(code, '.ode.ocl', outside.encode())
        for tag, extra in checks.items():
            proof = f'for {symbol}\n'
            if name == 'entry':
                proof += 't open 0\n'*3+'t open 3\nt open 4\nt carry 0\n'
                proof = audit.format_proof_bundle([symbol], defs, proof)
            else:
                proof += extra.get(name, '')+'t open 0\n'
            obj = audit.append_elf_section(code, audit.PROOF_SECTION, proof.encode())
            put(folder/tag/(name+'.o'), obj)


if __name__ == '__main__':
    if sys.flags.optimize or os.environ.get('ODE_PROOF_CACHE') != '0':
        raise RuntimeError('run with assertions and ODE_PROOF_CACHE=0')
    for arch in TARGETS:
        work = ROOT/'out'/arch
        issue(ROOT/'service.ode', arch, work)
        for tag in ('base', *MAPS):
            verify(work/tag)
            print(arch, tag, 'three operations: shown', flush=True)
