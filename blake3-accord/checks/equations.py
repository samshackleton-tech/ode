"""Reconstruct buyer contracts from other orders. No code or proof inputs."""
from pathlib import Path
import sys

CRATE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CRATE.parent/'lang'))
from ode_compose import compose


# Each ID selects a closed set of equations. A reference to f0 selects
# one mathematical function within that set, not the exported machine code.
BLOCK = 'gmea4ewtuecss5n6wg4ma6n7k7afftljzj5jd4megepzhwxkq53a'
GROUP = 'f4c572mluueki6a6ebcvmfm3bg4oi7sqcbqhxsldun2agv4d6jaa'
DIGEST = 'daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa'
NODES = '2slptvkkldlusvkvj7mz4j62kpujlyi5k42ot4poyzqkbra2niqa'
PACKED = 'xrewo4opliyvgnccjix3rrjgnff7yvlbrn5pup2atqpt2nc5gggq'
BLOCKS = 'g5gs63ht7q6wujcyvfp25jeugr6jzfwiqgierfvi53mkqivtylqa'
PAIR32 = 'c3dixb7rpgmrgmawgykiziapvimiymtnligb5xybqgf67glnkwra'
PAIR64 = 'dxy5oarvz7ljfqmrg4mkntzdagyp7fe6j6ps2am5htpbgtxy56ia'
WIDE_DOMAIN = 'heyzky4uy7tfwni52di4weofeekvg5uya56hg2v6hvjdzr6gddwa'
ARM_DOMAIN = 'e3rwcd3g6dpbyd7ijwjthwgqkfcfasgkiqofw5csq2yj72r7snma'


def orders(read):
    # Same arithmetic, different processor promises. Keep the byte ABI.
    for target, feature in [('x86_64', 'needs(avx512)'), ('arm64', '')]:
        block = f'''contract (out: &out [u8;64], cv: &[u8;32], data: &[u8;64], t: u64, ctl: u64) {{
    ensures out == bytes_of(compress(words(cv), words(data), counter(t), counter(ctl)))
    {feature} stack(0)
}}'''
        yield target, compose(block, {'compress': (BLOCK, 'f0')}, read)

    # This reference brings the recursive tree, its leaves and its
    # compression equations, but no requirement for an Arm library.
    digest = '''contract (out: &out [u8;32], msg: &[u8]) {
    ensures out == bytes_of(hash(msg))
    needs(avx) stack(18432)
}'''
    yield 'x86_64', compose(digest, {'hash': (DIGEST, 'f0')}, read)

    # The chosen GROUP equation consumes word columns. Specify the
    # layout, padding, counters and truncation of the six byte interfaces.
    pack = '''spec fn blocks(key: &[u8;32], data: &[u8], ct: &[u32;32], flags:nat, n:nat) -> [u32;256]
    requires data.len == 64*n, n <= 16
{
    let h = words(key)
    let x = words(data)
    let init = [h[i/16] for i in 0..128]
    let m = [if k/16 < n { x[n*(k%16) + k/16] } else { 0 } for k in 0..256]
    let control = [if k < 32 { ct[k] } else if k < 48 { u32(n*4) } else { u32(flags) } for k in 0..64]
    group(init, m, control)
}
'''
    for width in (16, 32):
        answer = f'''spec fn result_words(key:&[u8;32], data:&[u8], ct:&[u32;32], flags:nat, n:nat) -> [u32;{4*width}]
    requires data.len == 64*n, n <= 16
{{
    let all = blocks(key, data, ct, flags, n)
    [all[16 * (k % {width//4}) + k/{width//4}] for k in 0..{4*width}]
}}
'''
        for size in (16, 32, 64):
            claim = f'''contract (out:&out [u8;{16*width}], key:&[u8;32], data:&[u8;{16*size}], ct:&[u32;32], f:u32) {{
    ensures out == bytes_of(result_words(key, data, ct, f, {size//4}))
    needs(avx512) stack({320 if size == 64 else 0})
}}'''
            yield 'x86_64', compose(pack + answer + claim, {'group': (GROUP, 'f0')}, read)

    # Each half takes 16 low words followed by the corresponding high
    # words. Use the 16-message result twice, in the original order.
    for size, width, source in [(16, 16, NODES), (32, 32, PACKED), (64, 32, BLOCKS)]:
        half = 16 * size
        words = 16 * width // 4
        both = f'''spec fn step(k:&[u8;32], data:&[u8;{2*half}], ct:&[u32;64], flags:nat) -> [u32;{2*words}] {{
    let first = [ct[i/16*32 + i%16] for i in 0..32]
    let second = [ct[i/16*32 + i%16 + 16] for i in 0..32]
    let a = group(k, data[0..{half}], first, flags, {size//4})
    let b = group(k, data[{half}..{2*half}], second, flags, {size//4})
    [if j < {words} {{ a[j] }} else {{ b[j-{words}] }} for j in 0..{2*words}]
}}
contract (out:&out [u8;{32*width}], k:&[u8;32], data:&[u8;{2*half}], ct:&[u32;64], f:u32) {{
    ensures out == bytes_of(step(k, data, ct, f))
    needs(avx512) stack({2*half})
}}'''
        yield 'x86_64', compose(both, {'group': (source, 'f0')}, read)

    # Four words from each eight-word result, not the first half of the batch.
    for length, source in [(1024, PAIR32), (2048, PAIR64)]:
        cropped = f'''spec fn prefixes(k:&[u8;32], data:&[u8;{length}], ct:&[u32;64], flags:nat) -> [u32;128] {{
    let all = pair(k, data, ct, flags)
    [all[8 * (i / 4) + i % 4] for i in 0..128]
}}
contract (out:&out [u8;512], k:&[u8;32], data:&[u8;{length}], ct:&[u32;64], f:u32) {{
    ensures out == bytes_of(prefixes(k, data, ct, f))
    needs(avx512) stack({length+1152})
}}'''
        yield 'x86_64', compose(cropped, {'pair': (source, 'f0')}, read)

    # Reuse the eight-block step of the keyed tree, without a parent
    # calculation. Every message starts at zero and has its own root.
    chunks = '''spec fn messages(k:&[u8;32], m:&[u8;32768], f:nat) -> [u32;256] {
    let key = words(k)
    let iv = [key[j/16%8] for j in 0..256]
    let zero = [0 for j in 0..64]
    let a = eight(iv, m[0..32256], zero, f+1, f, f)
    let b = eight(a, m[512..32768], zero, f, f, f+10)
    [b[128*(i/8%2) + 16*(i%8) + reverse(i/16)] for i in 0..256]
}
contract (out:&out [u8;1024], k:&[u8;32], m:&[u8;32768], f:u32) {
    requires f <= 64
    ensures out == bytes_of(messages(k, m, f))
    needs(avx512) stack(3584)
}'''
    yield 'x86_64', compose(chunks, {'eight': (WIDE_DOMAIN, 'f23'), 'reverse': (WIDE_DOMAIN, 'f11')}, read)

    # One reference, used twice. The first result must supply the second
    # key. No knowledge of the supplier's stack layout enters the order.
    for target, feature, domain in (
        ('arm64', '', ARM_DOMAIN),
        ('x86_64', 'needs(avx)', 'e3aj3ydfj5edvyaobphtk2bzppxmgcnq5dau3eirsy4m6qck6pdq'),
        ('x86_64', 'needs(avx512)', WIDE_DOMAIN),
    ):
        claim = f'''spec fn derive(s:&[u8], m:&[u8]) -> [u32;8] {{
    let v = [1779033703, 3144134277, 1013904242, 2773480762,
             1359893119, 2600822924, 528734635, 1541459225]
    let k = hash(bytes_of(v), s, 32)
    hash(bytes_of(k), m, 64)
}}
contract (out:&out [u8;32], s:&[u8], m:&[u8]) {{
    ensures out == bytes_of(derive(s, m))
    {feature} stack(18688)
}}'''
        yield target, compose(claim, {'hash': (domain, 'f0')}, read)


def check():
    root = CRATE/'kernels'/'orders'
    def read(cid):
        target = 'arm64' if cid in (DIGEST, ARM_DOMAIN) else 'x86_64'
        return (root/target/(cid+'.ocl')).read_bytes()
    found = set()
    for arch, order in orders(read):
        cid = order['contract_id']
        if order['canonical'].encode() != (root/arch/(cid+'.ocl')).read_bytes():
            raise ValueError(f'contract bytes differ: {cid}')
        found.add(cid)
        print(arch, cid)
    if len(found) != 18:
        raise ValueError('expected eighteen distinct orders')
    print('Eighteen contracts match byte for byte.')


if __name__ == '__main__':
    check()
