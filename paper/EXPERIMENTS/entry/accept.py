"""Look for the two checksum laws at entry in an audited object.

    ODE_PROOF_CACHE=0 python3 -IB accept.py ARCH CONTRACT_ID LIBRARY.o

Reuse the earlier envelope and signature tests, not the earlier question
about a sample calculation. Missing evidence does not disprove the law.
"""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'receipt'))
from receive import (CLIENT, LOCAL_NAMES, ROOT, audit, declarations, layout,
                     ode_canon, require, statement)
from session_order import CID


def accept(arch, cid, data):
    require(os.environ.get('ODE_PROOF_CACHE') == '0', 'set ODE_PROOF_CACHE=0')
    require(arch in CLIENT, 'expected x86_64 or arm64')
    with TemporaryDirectory() as folder:
        work = Path(folder)
        obj = work/'library.o'
        with obj.open('xb') as f:
            f.write(data)
        r = audit.audit_binary(str(obj), expect_contract=cid, verifier='both')
        require(r['verdict'] == 'shown', 'application audit: '+'; '.join(r['errors']))
        engines = r['verifiers']
        require(set(engines) == {'odeverify','verify2'} and
                all(v['ok'] and v['returncode'] == 0 for v in engines.values()), 'audit incomplete')
        target, abi = ('arm64','AAPCS64') if arch == 'arm64' else ('x86-64','SysV AMD64')
        require(r['target'] == target and r['abi'].startswith(abi), 'different target or ABI')
        export = ode_canon.ode_symbol(cid)
        require(r['contract_b32'] == cid == CID and r['symbol'] == export and
                r['binary_b32'] == ode_canon.blake3_b32(data), 'different application')

        elf = audit.parse_elf64(data)
        sizes = layout(elf, arch, export)
        evidence = audit.embedded_proof(elf)
        order, local, records = audit.split_proof_bundle(evidence)
        require(len(evidence) == r['proof_bytes'] and order == [*LOCAL_NAMES,export],
                'different verification order')
        declarations(local)
        require(records.count(b'\nfor client\nfor ') == 1, 'different caller records')

        # The same definitions and raw records go to the additional decision.
        bound = ode_canon.bind_symbol(r['canonical_ocl'], export)+'\n'+local
        rows = statement.statement(bound, [(str(obj), name) for name in order])
        require([s[3:] for s in rows if s.startswith('fn ')] == order, 'different call order')
        count = sum(s.startswith('i ') for s in rows)
        cover = r['coverage']
        require(cover['functions'] == 5 and cover['local_helpers'] == 4 and
                cover['instructions'] == count and cover['code_bytes'] == cover['text_bytes'],
                'different coverage')
        statement.write_records(work/'job.statement', rows)
        with (work/'job.records').open('xb') as f:
            f.write(records)
        engine = HERE/'.lake/build/bin/entry-law'
        p = subprocess.run([engine, ROOT, arch, *map(str,sizes)], cwd=work,
                           text=True, capture_output=True)
        outcomes = {0: 'entry laws: shown\n', 2: 'entry laws: no proof found\n'}
        require(not p.stderr and p.stdout == outcomes.get(p.returncode),
                p.stderr.strip() or 'entry decision stopped')
        print('application: shown', arch, cid, r['binary_b32'], count, 'instructions')
        print(p.stdout, end='')
        return p.returncode


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('usage: accept.py ARCH CONTRACT_ID LIBRARY.o')
    try:
        with open(sys.argv[3], 'rb') as f:
            data = f.read()
        result = accept(sys.argv[1], sys.argv[2], data)
    except (ValueError, OSError, SystemExit) as error:
        print('stopped:', error, file=sys.stderr)
        result = 3
    raise SystemExit(result)
