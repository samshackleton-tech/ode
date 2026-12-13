"""A new producer supplies evidence for two calls to the receiver.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/bit_receivers.py DELIVERIES NEW_DIRECTORY

Use the saved bit_delivery.py results and build the Lean imports through
BitDelivery and BitPromise. Keep changed bindings out of the native harness.
"""
from collections import Counter
from hashlib import sha256
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from bit_client import ENTRY, FROZEN, IDS, NAMES, PAIRS, contracts, manifest, roles, wrong
import bit_delivery as original
from contract_evidence import audit, lean_replay, ode_canon, prove, read, require_assertions, save, statement
from delivery import audited, install, put, recipient

# Pin the actual objects of the previous controls, not just their code bytes.
CONTROLS = 'c3515388059bdf8643ed876d92cd0ba14a265e25624e7246ce3b9e7d031faf16'
EARLIER = '6a26972f8bf36bea6ec76b76c0ae64c10f4804f71a9a50ac587c05e7f9cc0535'
EVIDENCE = 'e0cdb88c310e52f3245d059f906794b6368f3791ddccdef0f4a4903f9411c616'
PAIRS_SHOWN = tuple(f'{s}{r}' for s, r in PAIRS if not wrong(s, r))
CASES = ('00', '02', '22')
SIDES = ('receiver', 'sender')
START = ('for '+ENTRY+'\n').encode()


def column(i):
    return prove.klin.sym(f'v{i:05d}')


def deduction(tree):
    """Number the given rows and additions. A pair adds two rows; a third
    component multiplies the second. proof_text divides out common factors."""
    rows, sums = {}, {}

    def collect(node):
        if isinstance(node, tuple):
            a, b, k = (*node, 1) if len(node) == 2 else node
            collect(a)
            collect(b)
            sums[node] = a, b, k
        else:
            rows[node] = dict(node.c), node.k

    collect(tree)
    index = {r: i for i, r in enumerate((*rows, *sums))}
    steps = [(index[a], 1, index[b], k) for a, b, k in sums.values()]
    return prove.proof_text((list(rows.values()), steps))


def call(kind, a, b, offset, bound):
    """Given 0 ≤ a ≤ 1, show the three rows 1-b, a-b, b-a, all nonnegative."""
    if kind == 'bit':
        return (bound, a-b), a-b, b-a
    assert kind in (0, 2)
    d = 2 if kind == 0 else 4
    q, u = column(offset), column(offset+1)
    division = a+d-1-q.scale(d)-u
    high = division, u                 # a+d-1-dq
    low = -division, d-1-u             # dq-a
    cap = high, bound                  # 1-q
    down = high, a, d-1                # a-q
    up = low, bound, d-1               # q-a
    if kind == 2:
        return (cap, q-b), (down, q-b), (up, b-q)

    # Receiver 0 takes q modulo 2. Show that the quotient p is zero.
    p, v = column(offset+2), column(offset+3)
    parity = q-p.scale(2)-v
    nonnegative = (-parity, 1-v), (low, a)    # p >= 0
    nonpositive = (parity, v), cap            # -p >= 0
    down = down, (parity, nonnegative, 2)     # a-v
    up = up, (-parity, nonpositive, 2)         # v-a
    return (1-v, v-b), (down, v-b), (up, b-v)


def argument(arch, kind):
    # The verifier numbers a fresh register bank per call. Division adds a quotient
    # and a remainder, even when the contract uses only one of them.
    width, arg = (32, 0) if arch == 'arm64' else (16, 7)
    extra = {'bit': 0, 0: 4, 2: 2}[kind]
    y_at, z_at = width+1, 2*width+1+extra
    x, y, z = map(column, (arg, y_at, z_at))
    cap, xy, yx = call(kind, x, y, y_at+width, 1-x)
    _, yz, zy = call(kind, y, z, z_at+width, cap)
    limit = 2 if kind == 'bit' else 4
    return (deduction((cap, y-limit)) + deduction(((xy, yz), z-x-1))
            + deduction(((yx, zy), x-z-1)))


def split(proof):
    assert proof.count(START) == 1
    at = proof.index(START)
    return proof[:at], proof[at:]


def prepare(saved, stage):
    """Reproduce the controls, with exactly the original relocation change."""
    texts = contracts()
    previous = stage/'previous'
    original.pin(saved, previous)
    changed = []
    for arch in FROZEN:
        for label in PAIRS_SHOWN:
            folder = stage/arch/label
            folder.mkdir(parents=True)
            src = previous/arch/label/'echo'
            obj, proof = original.pair(src)
            keys = roles(*map(int, label))
            order, local, raw = audit.split_proof_bundle(proof)
            assert order == [NAMES[k] for k in keys]
            assert local == '\n'.join(ode_canon.bind_symbol(texts[k], NAMES[k]) for k in keys[:2])
            spec = ode_canon.bind_symbol(texts['id'], ENTRY)+'\n'+local
            rows = statement.statement(spec, [(str(src.with_suffix('.o')), n) for n in order])
            statement.write_records(folder/'echo.statement', rows)
            put(folder/'raw.proof', raw)
            for slot, side in enumerate(SIDES):
                original.redirect(folder/side, obj, slot, spec, order, rows)
                changed.append(folder/(side+'.o'))
    assert manifest(stage, changed) == CONTROLS
    original.pin(previous)


def produce(stage, out):
    """No compiler or search. The new argument begins at the caller header."""
    out.mkdir(parents=True)
    for arch in FROZEN:
        for label in CASES:
            folder = stage/arch/label
            prefix, old = split(read(stage/'previous'/arch/label/'echo.proof'))
            direct = START + statement.record_text(argument(arch, int(label[1]))).encode()
            assert direct != old
            original.store(out/arch/label/'receiver', read(folder/'receiver.o'), prefix+direct)
        put(out/arch/'bit.proof', START + statement.record_text(argument(arch, 'bit')).encode())


def receipt(stage, out):
    """Compare both supplier sections exactly. Count rows only in Dave's part."""
    paths = []
    arguments = {}
    for arch in FROZEN:
        bit = out/arch/'bit.proof'
        paths.append(bit)
        terms = read(bit)
        assert terms.startswith(START)
        put(stage/arch/'bit.proof', terms)
        arguments[arch, 'bit'] = terms
        for label in CASES:
            path = out/arch/label/'receiver'
            files = path.with_suffix('.o'), path.with_suffix('.proof')
            paths.extend(files)
            obj, proof = original.pair(path)
            folder = stage/arch/label
            assert obj == read(folder/'receiver.o')
            prefix, old = split(read(stage/'previous'/arch/label/'echo.proof'))
            before, direct = split(proof)
            assert before == prefix and old != direct
            _, _, raw = audit.split_proof_bundle(proof)
            assert raw == split(read(folder/'raw.proof'))[0]+direct
            put(folder/'full.proof', raw)
            arguments[arch, label] = direct
            audited(*files, arch, IDS['id'], 3)
        assert arguments[arch, '02'] == arguments[arch, '22']
    assert manifest(out, paths) == EVIDENCE
    for (arch, label), section in arguments.items():
        lines = statement.records(section)
        assert lines[0] == 'for '+ENTRY
        counts = Counter(line.split()[0] for line in lines[1:])
        print(arch, label, len(section), 'bytes', dict(counts))
        assert set(counts) == {'r', 's', 'q'} and counts['q'] == 3
    return arguments


def compare(stage, arguments, work):
    """Keep the two supplier contracts and their proof sections in every crossing."""
    cases = Counter()
    controls = Counter()
    cid = IDS['id']
    for arch in FROZEN:
        for label in PAIRS_SHOWN:
            old = read(stage/'previous'/arch/label/'echo.proof')
            prefix, _ = split(old)
            for side in SIDES:
                obj = read(stage/arch/label/(side+'.o'))
                cases[recipient(work, arch, obj, old, cid, original.ARITH)] += 1
                for (target, source), section in arguments.items():
                    yes = (target == arch and side == 'receiver' and label in CASES and
                           source in CASES and source[1] == label[1])
                    expect = None if yes else original.ARITH
                    cases[recipient(work, arch, obj, prefix+section, cid, expect)] += 1
                if side != 'receiver' or label not in CASES:
                    continue
                proof = prefix+arguments[arch, label]
                controls[recipient(work, arch, obj, None, cid)] += 1
                sender = 's'+label[0]
                controls[recipient(work, arch, obj, proof, IDS[sender], 'contract hash mismatch')] += 1
                # The complete delivery still needs the sender's proof, even now.
                leaf = read(stage/'previous'/arch/sender/'leaf.proof')
                assert proof.count(leaf) == 1
                missing = NAMES[sender], 'no proof section', 'no proof section'
                controls[recipient(work, arch, obj, proof.replace(leaf, b''), cid, missing)] += 1
    assert cases == dict(shown=10, proof=314), cases
    assert controls == dict(usage=6, binding=6, proof=6), controls
    print('crossings', dict(cases), 'controls', dict(controls))


def replay(saved, stage):
    """Compare every return and ordered trace with the earlier model runs."""
    log = read(saved/'binding.log')
    assert sha256(log).hexdigest() == EARLIER
    expected = [f"'BitReceivers.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in ('prepare', 'sufficient', 'evidenced', 'impossible')]
    for line in log.decode().splitlines():
        what, path, *_ = line.split()
        if what in ('runs', 'wrong') and path.count('/') == 2:
            expected.append(line)
            if what == 'runs':
                _, label, side = path.split('/')
                status = 'both' if side == 'receiver' and label in CASES else 'neither'
                expected.append(status+' '+path)
    answer = lean_replay('BitReceivers', stage, *NAMES.values())
    if answer.returncode:
        print(answer.stdout, answer.stderr, file=sys.stderr)
        answer.check_returncode()
    assert answer.stdout.splitlines() == expected, answer.stdout
    return answer.stdout


def study(saved, out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    with TemporaryDirectory() as tmp:
        stage, work = Path(tmp)/'lab', Path(tmp)/'audit'
        prepare(saved, stage)
        produce(stage, out)
        args = receipt(stage, out)
        install(work)
        compare(stage, args, work)
        log = replay(saved, stage)
        save(out/'binding.log', log)
        print(log, end='')
    original.pin(saved)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    study(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
