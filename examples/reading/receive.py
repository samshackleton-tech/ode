"""Verify a supplier's proof against a chosen order and an independent meaning.

    python3 -I -B examples/reading/receive.py x86_64 cancel_pair=library.o

Build both verifiers and SoundTop first. The recipient needs no producer
source, discovery step or execution of the submitted code. Each file is
one independent delivery, even when several fulfill the same order.
"""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CORE = ROOT/'proof-core'
sys.path[:0] = [str(ROOT/'lang'), str(CORE)]
import ode_audit
import ode_canon
import statement

ORDERS = {
    'line_end': 'vbzoc5kr5f5kvpzpfdvdpp6ro4z5fihtjz63kz5atoeolvtu5wja',
    'decimal_word': 'degdjywjpuw42pied7ir3pgbolaks4ma6ygwly7c3klhuryw625q',
    'hex_chunk': 'gqokojo2wr4uvm4kgmpqotuv4gm57xbsvtqjx2taqsy7lwk7saoa',
    'contract_spelling': 'o6q62zfujxdom2yfnt2zg57rfayv6c3vp6lyapkxmjjig4ve4h7q',
    'cancel_pair': 'aynl6az2hmfwmiogtasmtavkwgrad67v2nq6y5hqjpxowtw25vta',
    'blake3_block': {
        'x86_64': 'gmea4ewtuecss5n6wg4ma6n7k7afftljzj5jd4megepzhwxkq53a',
        'arm64': 'uupg6t5g2mm3elt5v4no4dnxnk6fs3kkowr7i2ul7tv5bswo376a',
    },
}


def build():
    """Use the hash library's mathematical compression theorem, not its code."""
    checks = ROOT/'blake3-accord'/'checks'
    for src in (checks/'AccordBlake.lean', checks/'Schedule.lean',
                checks/'AccordCompression.lean', HERE/'BlockOrder.lean'):
        target = CORE/'.lake/build/lib/lean'/src.with_suffix('.olean').name
        subprocess.run(['lake','env','lean','-R',src.parent,'-o',target,src],cwd=CORE,check=True)


def decode(task, snapshot, arch, folder):
    """Audit both readers, then decode that very snapshot for the theorem."""
    obj = folder/'received.o'
    obj.write_bytes(snapshot)
    order_id = ORDERS[task]
    cid = order_id[arch] if isinstance(order_id,dict) else order_id
    result = ode_audit.audit_binary(str(obj), expect_contract=cid, verifier='both')
    if (result['verdict']!='shown' or result['target']!=arch.replace('_','-') or
            not all(result['verifiers'][v]['ok'] for v in ('odeverify','verify2'))):
        raise ValueError(f"not the selected {task} on {arch}: {result['errors']}")
    elf = ode_audit.parse_elf64(snapshot)
    claim, = elf['by_name']['.accord']
    entry = ode_canon.accord_symbol(cid)
    contract = ode_canon.bind_symbol(claim['body'].decode(),entry)
    order, local, evidence = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    if order is None:  # A single entry has just its proof records.
        order = [entry]
    if not order or order[-1]!=entry:
        raise ValueError('expected the entry after its helpers')
    rows = statement.statement(contract+'\n'+local, [(str(obj),name) for name in order])
    return rows, order, evidence, result['binary_b32']


def controls(rows, order, evidence):
    """Vary each equation of the starting orders, the stack allowance,
    then the proof records. A straight-line proof can be just its header.
    """
    for i,row in enumerate(rows):
        if row.startswith('def f') and row.split()[1][1:].isdigit():
            variant = rows.copy()
            variant[i] = row.split(' = ')[0]+' = (num 0)'
            yield variant, evidence, 'different equations'
    variant = rows.copy()
    i = max(i for i,x in enumerate(rows) if x.startswith('stack '))
    variant[i] = 'stack '+str(int(rows[i].split()[1])+1)
    yield variant, evidence, 'different contract'
    headers = ''.join(f'for {name}\n' for name in order).encode()
    bad = evidence+b't spurious\n' if headers==evidence else headers
    yield rows, bad, 'different proof'


def check_dependencies(lines):
    """Check the kernel's dependency report on the exported statements."""
    expected = {x.split()[-1] for x in (HERE/'Reading.lean').read_text().splitlines()
                if x.startswith('#print axioms ')}
    found = set()
    for line in lines:
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
        if hit:
            if set(hit[2].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
                raise ValueError('additional assumption in '+hit[1])
            found.add(hit[1])
    if 'Reading.certify' not in expected or 'Reading.receive' not in expected or found != expected:
        raise ValueError('incomplete Lean dependency report')


def receive(arch, objects, folder, *, test=False):
    jobs, expected, accepted, tables = [], [], [], set()
    for task,path in objects:
        rows, order, proof, digest = decode(task,path.read_bytes(),arch,folder)
        tables.add(statement.table_of(rows))
        cases = [(rows, proof, task+' matches')]
        if test:
            cases.extend(controls(rows,order,proof))
        for records,evidence,outcome in cases:
            stmt = folder/f'{len(jobs)}.statement'
            items = folder/f'{len(jobs)}.records'
            statement.write_records(stmt,records)
            items.write_bytes(evidence)
            jobs.append('\t'.join([task,order[-1],str(stmt),str(items)]))
            expected.append(outcome)
        accepted.append((task,digest))
    table, = tables
    manifest = folder/'jobs'
    manifest.write_text('\n'.join(jobs)+'\n')
    cmd = ['lake','env','lean','--run',HERE/'Reading.lean',table,arch,manifest]
    result = subprocess.run(cmd,cwd=CORE,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    # Lean prints the dependencies of the theorems before running main.
    lines = result.stdout.splitlines()
    if result.returncode!=int(test) or lines[-len(expected):]!=expected:
        raise ValueError(f'{arch}: expected the chosen answers and controls:\n{result.stdout}')
    check_dependencies(lines[:-len(expected)])
    return accepted, len(expected)-len(accepted)


def parse(text):
    task,sep,path = text.partition('=')
    if task not in ORDERS or not sep or not path:
        raise argparse.ArgumentTypeError('give ORDER=FILE with one of: '+', '.join(ORDERS))
    return task,Path(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('arch',choices=['x86_64','arm64'])
    parser.add_argument('objects',nargs='+',type=parse,metavar='ORDER=FILE')
    parser.add_argument('--controls',action='store_true',help='run negative controls on the starting objects')
    args = parser.parse_args()
    build()
    with TemporaryDirectory() as d:
        receipts, stops = receive(args.arch,args.objects,Path(d),test=args.controls)
        for task,digest in receipts:
            print(f'{args.arch} {task} {digest}: shown')
        if stops:
            print(f'{stops} changes refused')


if __name__=='__main__':
    main()
