"""Three claims about the same rounding instructions. Model and audit only.

    ODE_PROOF_CACHE=0 python3 paper/EXPERIMENTS/count_wrap.py REFERENCE NEW_DIRECTORY

Use the reference selected for count_client.py. The wrong pair is a
negative control. This driver has no hardware execution path.
"""
from collections import Counter
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory

from bit_client import manifest
from bit_delivery import leaf, pair, store
from contract_evidence import (compile_object, lean_replay, ode_canon, read,
                               require_assertions, save, text)
import count_client as client
from count_index import prepare
from delivery import install, produce, recipient

LIMIT = 2**64
PAIRS = '3ed5a4c3d49a1637248e635f5460c1b77cc17699a60bb64a6fd5163a5ecfa1d8'
# Word sum on the full domain; mathematical sum below the first failure.
IDS = {
    64: ('olssazd6ii5yammtvdocuis3aovh5k2yp3pfpqqpuge4vpkdorja',
         '6vfghsxi77orkj56ddmzvujfhwfudbthbidolozkysbfpkfrhhra'),
    1024: ('eqtrbphpribhgr5lpmgascisxrympeykf7rspawtwzsg7ymkglzq',
           'fbwamlo4jlv7wgazogmzbt7mjoxjmbwt3zmyddslncfun7jfdksa'),
}
SOURCE = '''extern "C" fn round(n: {arg}) -> u64
    ensures result == (if n == 0 {{ 1 }} else {{ (n {op} {bias}) >> {shift} }})
    stack(16)
{{
    let sum: u64 = n +% {bias}
    let units: u64 = sum >> {shift}
    let one: u64 = 1
    return select(n == 0, one, units)
}}
'''


def claims(d, original):
    word, short = IDS[d]
    arg = f'u64<0..{LIMIT-d+1}>'
    texts = {'word': (word, original.replace(' + ', ' +% ')),
             'short': (short, original.replace('a0: u64)', f'a0: {arg})')),
             'wrong': (client.IDS[d][1], original)}
    for cid, claim in texts.values():
        assert ode_canon.is_canonical(claim) and ode_canon.blake3_b32(claim.encode()) == cid
    return texts


def make(d, arch, folder, texts):
    def source(arg, op):
        return SOURCE.format(arg=arg, op=op, bias=d-1, shift=d.bit_length()-1)

    for name, body in [('word', source('u64', '+%')), ('short', source(f'u64<0..{LIMIT-d+1}>', '+'))]:
        store(folder/name/'leaf', *produce(arch, *texts[name], 'round', body))
    # Compile the same body with the intended claim. Give it the word
    # proof addressed to the new symbol. No search for this control.
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'round.ode'
        save(path, source('u64', '+'))
        want = texts['wrong'][0]
        obj = compile_object(path, arch, want, 'round')
        old = read(folder/'word/leaf.proof')
        store(folder/'wrong/leaf', read(obj), old.replace(texts['word'][0].encode(), want.encode(), 1))


def compare(tools, d, arch, folder, texts):
    """Check every claim independently. Cross both proofs after their headers."""
    sections, bodies = {}, set()
    for key, (cid, _) in texts.items():
        path = folder/key/'leaf'
        bodies.add(text(path.with_suffix('.o')))
        header, body = read(path.with_suffix('.proof')).split(b'\n', 1)
        assert header.decode() == 'for '+ode_canon.ode_symbol(cid)
        sections[key] = body
    assert len(bodies) == 1
    assert sections['wrong'] == sections['word'] == b't wrap\n'+sections['short']
    for key, (cid, claim) in texts.items():
        path = folder/key/'leaf'
        symbol = ode_canon.ode_symbol(cid)
        other = texts['word' if key == 'wrong' else 'wrong'][0]
        reason = (symbol, 'need entail', 'proof ended early') if key == 'wrong' else None
        yield from leaf(tools, path, arch, cid, claim, other, expect=reason)
        if key == 'short':
            alternate = sections['word']
            why = symbol, 'live or dead is expected', 'expected `live`/`dead`'
        else:
            alternate = sections['short']
            why = symbol, 'a proof of arithmetic is expected', 'expected arithmetic proof'
        obj, _ = pair(path)
        yield recipient(tools, arch, obj, f'for {symbol}\n'.encode()+alternate, cid, why)


def replay(folder):
    names = [ode_canon.ode_symbol(cid) for d in IDS for cid in (client.IDS[d][1], *IDS[d])]
    p = lean_replay('CountWrap', folder, *names)
    if p.returncode:
        print(p.stdout, p.stderr, file=sys.stderr)
        p.check_returncode()
    expected = []
    for name in ('reading', 'answer', 'pre', 'rename', 'outcomes', 'smaller', 'threshold', 'excludes', 'classify'):
        axioms = 'propext, Quot.sound' if name == 'pre' else 'propext, Classical.choice, Quot.sound'
        expected.append(f"'CountWrap.{name}' depends on axioms: [{axioms}]")
    for arch in client.ARCHES:
        for d in IDS:
            expected.append(f'wrong {arch} {d} from {LIMIT-d+1} to {LIMIT-1}: {d-1} zeros instead of {LIMIT//d}')
    assert p.stdout.splitlines() == expected, p.stdout
    return p.stdout


def build(out):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0', 'use ODE_PROOF_CACHE=0'
    out.mkdir(parents=True)
    counts = Counter()
    with TemporaryDirectory() as tmp:
        tools = Path(tmp)
        install(tools)
        for d, (_, original) in client.contracts().items():
            texts = claims(d, original)
            for arch in client.ARCHES:
                folder = out/arch/str(d)
                make(d, arch, folder, texts)
                counts.update(compare(tools, d, arch, folder, texts))
    assert counts == dict(shown=8, usage=12, binding=12, proof=28), counts
    print('controls', dict(counts))
    files = [p for p in out.rglob('*') if p.suffix in ('.o', '.proof')]
    assert manifest(out, files) == PAIRS
    print(replay(out), end='')
    assert manifest(out, files) == PAIRS


if __name__ == '__main__':
    require_assertions()
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    prepare(Path(sys.argv[1]))
    build(Path(sys.argv[2]).resolve())
