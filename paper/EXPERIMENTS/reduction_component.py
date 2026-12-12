"""Build and audit the separate reduction component, then test on matching hardware.

    python3 paper/EXPERIMENTS/reduction_component.py build ORIGINAL_SOURCE OUT
    python3 paper/EXPERIMENTS/reduction_component.py native OUT x86_64
    python3 paper/EXPERIMENTS/reduction_component.py native OUT arm64

The original source and its import are the inputs identified in the
carry-link study. No change to the full submission or its enrolled contract.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

from carry_link import OLD_ID, attempt, capture, link_words, saved_pair
from contract_evidence import HERE, audit, check, ode_canon, read, save
from ladder_argument import lines, verify_prefix
from swap_carrier import crossed
import prove

CID = 'j5iofpyr4qvod63qy4hnfog4ne525hsk42gvhqc4bs5ulnzgqm3q'
SYMBOL = 'ode_' + CID
MATH = 'ksbbulf42ifnm3aji2pgx5woxjgknn4ioeox3on6yaubn7itlauq'
SOURCE = 'tzpcdr54mt6vhyof2kt3fbkgsbzblbqskfy6krd2yuynx57aq5qa'
OBJECTS = {'x86_64': 'hs6qhhka5dxtiyxhzlx6iwqtfuvfvxqmjppnij3ax6iionv2pyha',
           'arm64': 'p4f6qeqt3gwvuwe4hnyl57njdkwqvvdanohhde5f7ws7epi6qb3q'}
PROOFS = {'x86_64': '88db359d36b7efb9502abd38f9d5893bdf3986b60c5baf7ff4bb07e4aecee8e1',
          'arm64': '14e215d2b35acebe8628266e119de4a01fabd85b07b9464da0c17d4883e0f0d8'}


def part(src, start, end):
    assert src.count(start) == src.count(end) == 1 and src.index(start) < src.index(end)
    return src[src.index(start):src.index(end)]


def extract(path, out):
    unit, module = [s.decode() for s in saved_pair(path)]
    math = (part(module, 'spec fn pack_w(', 'spec fn fold2_w(') +
            part(module, 'spec fn red_pack(', 'spec fn norm_step('))
    assert ode_canon.blake3_b32(math.encode()) == MATH
    save(out/'math.ode', math)
    header, body = part(unit, 'fn red(', 'fn norm_tail(').split('\n{\n', 1)
    source = (f'use spec = "{MATH}"\n\n' + part(unit, 'const B:', 'struct Partial ') +
              part(unit, 'fn fold(', 'fn refold(') + part(unit, 'fn pack_limbs(', 'fn red(') +
              'extern "C" ' + header + '\n    stack(256)\n{\n' + body)
    assert ode_canon.blake3_b32(source.encode()) == SOURCE
    path = out/'red.ode'
    save(path, source)
    return path


def audited(obj, proof, arch, *, cid=CID, objects=OBJECTS, functions=3, width=48):
    # The object digest comes from the audit. Compute the proof digest
    # from the very bytes supplied, not a later file of the same name.
    evidence = read(proof)
    with TemporaryDirectory() as td:
        copy = Path(td)/'red.proof'
        with copy.open('wb') as f:
            f.write(evidence)
        report = check(obj, copy, cid)
    assert report['binary_b32'] == objects[arch] and report['proof_bytes'] == len(evidence)
    assert report['target'] == {'x86_64': 'x86-64', 'arm64': 'arm64'}[arch]
    assert report['abi'].startswith({'x86_64': 'SysV AMD64', 'arm64': 'AAPCS64'}[arch])
    assert report['obligations']['stack'] == '256' and report['obligations']['trace'] == 'nothing'
    c = report['coverage']
    assert c['functions'] == functions and c['code_bytes'] == c['text_bytes']
    signature = f'contract (a0: &out align(8) [u8; 32], a1: &align(8) [u8; {width}])'
    assert signature in report['canonical_ocl'], 'different input extent for native trial'
    print(arch, 'both shown', c['instructions'], 'instructions', c['code_bytes'], 'bytes',
          len(evidence), 'proof bytes', ode_canon.blake3_b32(evidence), flush=True)
    return sha256(evidence).hexdigest()


def controls(folder, canon, obj, order, helpers, head, body, first):
    def reject(label, definitions, decisions, site):
        pf = folder/(label+'.proof')
        save(pf, audit.format_proof_bundle(order, definitions, lines(head + decisions)))
        r = check(obj, pf, CID, {'odeverify': 'a proof of arithmetic is expected',
                                 'verify2': 'expected arithmetic proof for negated goal'})
        reasons = r['verifiers']
        assert reasons['odeverify']['output'].strip().endswith('in ' + site)
        assert reasons['verify2']['output'].strip().endswith(f'(in `{site}`)')
        print(label, 'rejected at', site)

    wrong = body.copy()
    assert wrong[first].startswith('t held ') and wrong[first+1].startswith('t held ')
    wrong[first] = wrong[first+1]
    assert wrong != body
    reject('other-limb', helpers, wrong, SYMBOL)
    # In the local helper's carry promise, replace the outer quotient by
    # a remainder. Neither the object nor the export's .ocl changes.
    names = {v: k for k, v in canon['glossary'].items() if '.' not in k}
    before, after = ['else { ' + names['spec.' + op] + '(s4 +' for op in ('c51', 'r51')]
    assert helpers.count(before) == 1 and before not in canon['canonical']
    reject('other-promise', helpers.replace(before, after), body, 'h0')


def build(src, out, arch, canon):
    folder = out/arch
    folder.mkdir()
    history = capture(src, folder, entry='red', arch=arch, symbol=SYMBOL, expected=CID)
    save(folder/'search.json', json.dumps(history))
    obj, st = folder/'x.o', folder/'red.statement'
    frozen = read(obj), read(st)
    head = read(folder/'header').decode().splitlines()
    order = [l[4:] for l in head if l.startswith('for ')]
    assert order == ['h0', 'h1', SYMBOL] and head[-1] == 'for ' + SYMBOL
    combined = read(folder/'combined').decode()
    bound = ode_canon.bind_symbol(canon['canonical'], SYMBOL) + '\n'
    assert combined.startswith(bound)
    helpers = combined[len(bound):]
    assert lines(prove.statement(combined, [(str(obj), name) for name in order])).encode() == frozen[1]
    verify_prefix(st, SYMBOL, head[:-1], folder/'prior.proof', 'shown')
    with attempt(st, head, 'export') as s:
        first = link_words(s)
    save(folder/'export.body', lines(s.body))
    pf = folder/'red.proof'
    original = audit.format_proof_bundle(order, helpers, lines(head + s.body))
    save(pf, original)
    audited(obj, pf, arch)
    crossed(obj, pf, OLD_ID)
    controls(folder, canon, obj, order, helpers, head, s.body, first)
    other, generated = folder/'again.o', folder/'generated.proof'
    report = audit.pack_verified(str(src), str(other), str(generated), existing_bundle_proof=str(pf),
                                 fn_name='red', target=arch, c_abi=True, verifier='both')
    assert report['verdict'] == 'shown' and report['proof'] == str(pf) and not generated.exists()
    assert (read(other), read(st)) == frozen and read(obj) == frozen[0] and read(pf) == original.encode()
    return s.body


def correspondence(left, right):
    """Compare completed evidence only. This is not a method of discovery."""
    columns = {}
    for x, y in zip(left, right, strict=True):
        if not x.startswith('r '):
            assert x == y
            continue
        assert y.startswith('r ')
        a, b = prove.parse_row(x[2:]), prove.parse_row(y[2:])
        assert a.k == b.k
        for (v, k), (w, m) in zip(a.c, b.c, strict=True):
            previous = columns.setdefault(v, w)
            assert k == m and previous == w
        assert 'r ' + prove.row_text({columns[v]: k for v, k in a.c}, a.k) == y
    assert columns and len(columns) == len(set(columns.values()))
    print(len(columns), 'distinct columns; all other records identical')


def vectors():
    p = 2**255 - 19
    xs = [0, 1, 2, p-2, p-1, *range(p, 2**255)]
    xs += [2**(51*k) + d for k in range(1, 5) for d in (-20, -19, -18, -1, 0, 1)]
    xs += [int.from_bytes(sha256(f'reduction:{i}'.encode()).digest(), 'little') % 2**255
           for i in range(80)]
    assert len(xs) == len(set(xs)) == 128
    for x in xs:
        assert 0 <= x < 2**255
        limbs = [(x >> (51*i)) % 2**51 for i in range(5)]
        # Independent oracle: one integer remainder, no carry chain.
        words = [((x % p) >> (64*i)) % 2**64 for i in range(4)]
        yield limbs, words


def harness(cid=CID, sixth=range(8)):
    # Use the same loader as the registered native X25519 tests, with the
    # C type of this two-argument export. The runner supplies the entry.
    if sixth is None:
        cases = list(vectors())
        words, total = 5, 128
    else:
        assert len(sixth) == len(set(sixth)) == 8 and all(0 <= x < 2**64 for x in sixth)
        cases = [(a + [c], b) for a, b in vectors() for c in sixth]
        words, total = 6, 1024
    assert len(cases) == total and all(len(a) == words and len(b) == 4 for a, b in cases)
    src = read(HERE/'tasks/x25519_native.c').decode()
    loader = part(src, '#ifdef NATIVE_JIT_BIN\n#include <errno.h>', '\n#else\nextern void ode_')
    def array(xs):
        return '{' + ','.join(f'UINT64_C({n})' for n in xs) + '}'
    data = ',\n'.join('{' + array(a) + ',' + array(b) + '}' for a, b in cases)
    template = r'''#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef void (*red_fn)(uint64_t *, const uint64_t *);
LOADER
#else
extern void SYMBOL(uint64_t *, const uint64_t *);
#endif
enum { WORDS = INPUT_WORDS, TOTAL = CASE_COUNT };
static const struct { uint64_t input[WORDS], answer[4]; } cases[] = {
VECTORS
};
int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) return 2;
    red_fn f = load_jit(argv[1], argv[2]);
#else
    red_fn f = SYMBOL;
#endif
    size_t count = 0;
    for (size_t i = 0; i < sizeof(cases)/sizeof(cases[0]); ++i) {
        uint64_t in[WORDS], out[6];
        memcpy(in, cases[i].input, sizeof(in));
        out[0] = UINT64_C(0x8181818181818181);
        out[5] = ~out[0];
        for (int j = 0; j < 4; ++j) out[1+j] = ~cases[i].answer[j];
        f(out+1, in);
        if (memcmp(in, cases[i].input, sizeof(in)) || out[0] != UINT64_C(0x8181818181818181) ||
            out[5] != ~out[0] || memcmp(out+1, cases[i].answer, sizeof(cases[i].answer))) {
            fprintf(stderr, "reduction mismatch at case %zu\n", count);
            return 1;
        }
        ++count;
    }
    printf("NATIVE_PASS %zu/%d\n", count, TOTAL);
    return count == TOTAL ? 0 : 1;
}
'''
    return (template.replace('SYMBOL', 'ode_' + cid).replace('VECTORS', data)
            .replace('INPUT_WORDS', str(words)).replace('CASE_COUNT', str(total))
            .replace('LOADER', loader.replace('x25519_fn', 'red_fn')))


def native(directory, arch, *, cid=CID, objects=OBJECTS, proofs=PROOFS, sixth=range(8), functions=3):
    from run_suite import run_native_test
    # Audit the same private bytes that the runner will receive.
    with TemporaryDirectory() as td:
        temp = Path(td)
        obj = temp/'x.o'
        shutil.copyfile(directory/arch/'x.o', obj)
        digest = audited(obj, directory/arch/'red.proof', arch, cid=cid, objects=objects,
                         functions=functions, width=40 if sixth is None else 48)
        assert digest == proofs[arch], 'different certificate for native trial'
        print('object SHA-256', sha256(read(obj)).hexdigest(), 'proof SHA-256', digest, flush=True)
        test = temp/'reduce.c'
        save(test, harness(cid, sixth))
        task = dict(native_harness=str(test), expected_contract_id=cid)
        status, note = run_native_test(obj, task, arch, None)
        total = 128 if sixth is None else 1024
        assert status == 'pass' and note == f'NATIVE_PASS {total}/{total}', (status, note)
        print(note)


if __name__ == '__main__':
    if sys.flags.optimize or any(k.startswith('ODE_PROVE_') for k in os.environ):
        raise SystemExit('Use standard budgets and Python assertions')
    os.environ['ODE_PROOF_CACHE'] = '0'
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    make = sub.add_parser('build')
    make.add_argument('source', type=Path)
    make.add_argument('out', type=Path)
    test = sub.add_parser('native')
    test.add_argument('out', type=Path)
    test.add_argument('arch', choices=OBJECTS)
    args = parser.parse_args()
    if args.command == 'native':
        native(args.out.resolve(), args.arch)
    else:
        with TemporaryDirectory() as td:
            # Publish copies for inspection. Compile the pinned pair.
            src = extract(args.source, Path(td))
            shutil.copytree(td, args.out)
            expected = {a: ode_canon.canonicalize_file(str(src), 'red', a) for a in OBJECTS}
            assert all(c['contract_id'] == CID for c in expected.values())
            print('expected', CID, flush=True)
            bodies = [build(src, args.out, a, expected[a]) for a in OBJECTS]
            correspondence(*bodies)
