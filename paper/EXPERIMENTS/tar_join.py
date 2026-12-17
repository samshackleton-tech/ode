"""Assembly step of the tar test. Inputs: eight caller objects and one supplier object.

The test copies this file beside the audit installation and ode_lib.py. No
compiler, source, proof cache, prover, or conditional verifier is installed
there. This fixed example is not a new library interface or receipt mode.
"""
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'lang'))
import ode_audit as audit
import ode_canon as canon
import ode_lib
import statement

WANT = 'x5w2xjlt3kjw3tmt5qzxhsze7nvglwyqtv4mli5ptea2ogoqwcjq'
NEED = 'tqfrxxysncl3l5i5id43g47bl4fv2ixhyvlskmcl7dvfhlmbvi6q'
ENTRY = canon.ode_symbol(WANT)
IMPORT = canon.ode_symbol(NEED)
# Reserve h0 for the field scan. Caller symbols use final names from the start.
CLIENT = [f'h{i}' for i in range(1, 8)] + [ENTRY]


def part(blob, name):
    sec, = audit.parse_elf64(blob)['by_name'][name]
    return sec['body']


def snapshot(units):
    """Recover the equations and all caller records from the very bytes to be joined."""
    order = part(units[-1], '.ode.ocl')
    if canon.blake3_b32(order) != WANT:
        raise ValueError('different entry contract')
    _, helpers, _ = audit.split_proof_bundle(part(units[-1], '.ode.proof'))
    spec = canon.bind_symbol(order.decode(), ENTRY) + '\n' + helpers
    if canon.canonicalize(spec, 'h0')['contract_id'] != NEED:
        raise ValueError('different premise')
    blocks = audit._unit_proofs(units)
    if list(blocks) != CLIENT:
        raise ValueError('incomplete caller evidence')
    records = statement.record_text(line for name in CLIENT for line in ['for '+name, *blocks[name]])
    return spec, records.encode()


def supply(data, target, spec):
    """Bind just the single C function specified here; no private functions or local definitions."""
    if audit.parse_elf64(data)['target'] != target:
        raise ValueError('different machine')
    promise = canon.canonicalize(spec, 'h0')
    if part(data, '.ode.ocl') != promise['canonical'].encode():
        raise ValueError('different supplier contract')
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp)/'supplier.o'
        obj.write_bytes(data)
        checked = audit.audit_binary(obj, expect_contract=NEED, verifier='both')
    if checked['verdict'] != 'shown' or checked['binary_b32'] != canon.blake3_b32(data):
        raise ValueError('supplier audit failed')
    order, local, proof = audit.split_proof_bundle(part(data, '.ode.proof'))
    if order or local or checked['coverage']['functions'] != 1:
        raise ValueError('expected a single function')

    # Its one specification function and slice parameter have different
    # local names in the client's vocabulary. Require a reversible mapping.
    names = promise['glossary']
    if {n for n in names if '.' not in n} != {'contract', 'a0', 'f0'}:
        raise ValueError('expected one slice and one specification function')

    def rename(lines, old, new, f, g, x, y):
        return list(canon.remap_proof_lines(lines, {old: new}, {f: g}, old, {x: y, x+'_len': y+'_len'}))

    before = statement.records(proof)
    bound = rename(before, IMPORT, 'h0', 'f0', names['f0'], 'a0', names['a0'])
    if rename(bound, 'h0', IMPORT, names['f0'], 'f0', names['a0'], 'a0') != before:
        raise ValueError('ambiguous binding')
    unit = audit.merge_elf_objects([data], target, {IMPORT: 'h0'}, 'h0')
    return audit.append_elf_section(unit, audit.PROOF_SECTION, statement.record_text(bound).encode())


def join(client, supplier, output):
    units = [(client/(name+'.o')).read_bytes() for name in CLIENT]
    spec, saved = snapshot(units)
    target = audit.parse_elf64(units[-1])['target']
    unit = supply(supplier.read_bytes(), target, spec)
    search = {}
    result = audit.pack_bundle([unit, *units], ['h0', *CLIENT], ENTRY, spec, output,
                               verifier='both', search=search)
    if result['verdict'] != 'shown' or result['contract_b32'] != WANT or search:
        raise ValueError(f"composition failed: {result['errors']}")
    data = output.read_bytes()
    order, _, records = audit.split_proof_bundle(part(data, '.ode.proof'))
    if order != ['h0', *CLIENT] or not records.endswith(saved):
        raise ValueError('caller proof changed')
    # Compare each function at its new offset; padding and placement can differ.
    offsets = {s['name']:s['value'] for s in audit.parse_elf64(data)['symbols'] if s['shndx']}
    text = part(data, '.text')
    for sym, component in zip(order, [unit, *units], strict=True):
        start = offsets[sym]
        if not text.startswith(part(component, '.text'), start):
            raise ValueError('function bytes changed: '+sym)


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit('Use tar_delivery.py for this test.')
    join(*map(Path, sys.argv[1:]))
