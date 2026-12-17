"""Build or receive a sealed archive. Only checked, complete objects reach Rust."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'lang'))
import ode_audit
import ode_canon
import ode_link

# These are the caller's contracts. Neither the producer nor an archive
# chooses the function or ABI of a Rust call.
BLOCK = {
    'x86_64': 'gmea4ewtuecss5n6wg4ma6n7k7afftljzj5jd4megepzhwxkq53a',
    'arm64': 'uupg6t5g2mm3elt5v4no4dnxnk6fs3kkowr7i2ul7tv5bswo376a',
}
DIGEST = {
    'x86_64': 'h4pjnulk2ahmvfeic2erniurqfgparkuj7ug5mymkhwe7iknnusq',
    'arm64': 'daiughpi65ohva33fdlnqarfbcxlaklwamnktwj2luhloiuf6usa',
}
DOMAIN = {
    'x86_64': 'e3aj3ydfj5edvyaobphtk2bzppxmgcnq5dau3eirsy4m6qck6pdq',
    'arm64': 'e3rwcd3g6dpbyd7ijwjthwgqkfcfasgkiqofw5csq2yj72r7snma',
}
DERIVE = {
    'x86_64': 'mox4epydv43qudwyxbpz4be7sxiel2j4ousu62wtqz5embbf47gq',
    'arm64': 'fyirdeayqyx6y6kkjaxy57sg26bfniuphbkiljwocal4gcsigtha',
}
PACKED = {
    'bs5ctfhs2sp22oim7h7ahm4jayczgac35slnl6j6bqhkapjsx2sq': 'packed16',
    'xrewo4opliyvgnccjix3rrjgnff7yvlbrn5pup2atqpt2nc5gggq': 'packed32',
    'g5gs63ht7q6wujcyvfp25jeugr6jzfwiqgierfvi53mkqivtylqa': 'packed64',
    '2slptvkkldlusvkvj7mz4j62kpujlyi5k42ot4poyzqkbra2niqa': 'nodes16',
    'juqw6wt4ojffuqgmcd2eqdwth6ti6gzb3udvbro72hxvloyncxsa': 'nodes32',
    'wiqouh6o7igorqnmqpgdzzmxe2qmyq54btbyeslppykprxjaiaca': 'nodes64',
    'reqg2qebs55qi6ktbj2nwcuktamzbhakcnt5igd4chxkhgb5w74a': 'nodes16x2',
    'c3dixb7rpgmrgmawgykiziapvimiymtnligb5xybqgf67glnkwra': 'packed32x2',
    '6slclyjmkz37uxdphxxsrowvnqke2vj342f7w3ki7ypf37x6g7ia': 'nodes32x2',
    'dxy5oarvz7ljfqmrg4mkntzdagyp7fe6j6ps2am5htpbgtxy56ia': 'packed64x2',
    '44thmh3pwoe3olqns3eurwlqivzzneikcsnuye7tkgkto42uyr6a': 'nodes64x2',
}


def bindings_for(arch):
    block = 'dst: *mut u8, cv: *const u8, msg: *const u8, ctr: u64, control: u64'
    matrix = 'dst: *mut u8, src: *const u8'
    digest = 'dst: *mut u8, src: *const u8, size: usize'
    domain = 'dst: *mut u8, key: *const u8, src: *const u8, size: usize, mode: u64'
    derive = 'dst: *mut u8, context: *const u8, n: usize, material: *const u8, size: usize'
    entries = {BLOCK[arch]: ('block', block), DIGEST[arch]: ('digest', digest),
               DOMAIN[arch]: ('domain', domain), DERIVE[arch]: ('derive', derive)}
    if arch == 'x86_64':
        entries.update({
            'b4rqx4zeyi7vn3xwg7yd4rvbgfmzyxglpcjzjpncgqo5ao6khiga': ('digest16', digest),
            'heyzky4uy7tfwni52di4weofeekvg5uya56hg2v6hvjdzr6gddwa': ('domain16', domain),
            '4zp57tzstzxsqaqs3h4g6hrpa6pir65jyjvoillvexuva5rbumva': ('derive16', derive),
            '3566wernaazozkppmncm6uaye3ltttvipostemtp5urtngpzg7ha':
                ('chunks32', 'dst: *mut u8, key: *const u8, data: *const u8, mode: u64'),
            'gw5gsievoxk5m4giy2czmea5bafjsogddcaelxch6dz5trpkozja': ('fast', block),
            'f4c572mluueki6a6ebcvmfm3bg4oi7sqcbqhxsldun2agv4d6jaa':
                ('parallel', 'dst: *mut u32, cv: *const u32, msg: *const u32, meta: *const u32'),
            'tqehesxors3iryyv5uvu5r7ox36o7zqmktthngeq4dlnfh7qdzla': ('transpose', matrix),
            '34hb3zlizz7biurnjxlyv6q7442miiwqhk43sag374qqtiy7r3ja': ('stripes', matrix),
        })
        packed = 'dst: *mut u8, key: *const u8, data: *const u8, ct: *const u32, flags: u64'
        entries.update((cid, (name, packed)) for cid, name in PACKED.items())
    return entries


def receive(out, arch):
    needs = ode_link.orders(HERE/'orders'/arch)
    if 'BLAKE3_ACCORD_ARCHIVE' in os.environ:
        data = Path(os.environ['BLAKE3_ACCORD_ARCHIVE']).read_bytes()
    else:
        objects = []
        with TemporaryDirectory(dir=out) as tmp:
            for cid, (name, _) in bindings_for(arch).items():
                module = {
                    'block': 'block', 'digest': 'digest', 'digest16': 'digest',
                    'domain': 'domain', 'domain16': 'domain', 'derive': 'derive', 'derive16': 'derive',
                    'nodes16x2': 'chains', 'packed32x2': 'pairs', 'nodes32x2': 'pairs',
                    'packed64x2': 'blocks', 'nodes64x2': 'blocks', 'chunks32': 'rows',
                }.get(name, 'packed' if cid in PACKED else 'wide')
                source = HERE / (module + '.ode')
                product = Path(tmp) / (name + '.o')
                r = ode_audit.pack_verified(str(source), str(product), fn_name=name, target=arch,
                                            c_abi=True, stores=[str(ROOT/'std'), str(HERE)], verifier='both')
                if r['verdict'] != 'shown' or r['contract_b32'] != cid:
                    raise ValueError(f'{name}: expected {cid}, got {r["contract_b32"]}: {r["errors"]}')
                objects.append(product.read_bytes())
        data = ode_link.archive(objects)
    result = ode_link.audit(data, needs, verifier='both')
    if result['verdict'] != 'shown' or result['target'] != arch.replace('_', '-'):
        raise ValueError(f"kernel receipt for {arch} failed: {result['errors']}")
    units = {}
    bindings = bindings_for(arch)
    for row, raw in zip(result['members'], ode_link.members(data), strict=True):
        if row['binary_b32'] != ode_canon.blake3_b32(raw):
            raise ValueError('kernel differs from its receipt')
        cid = row['contract_b32']
        name, _ = bindings[cid]
        # Only the column buffers are Rust word arrays. Byte slices can
        # start anywhere, including the output of an XOF fill after a seek.
        expected = {f'a{i}': 4 for i in range(4)} if name == 'parallel' else {}
        if cid in PACKED:
            expected = {'a3': 4}  # low and high counter columns
        duties = row['obligations']
        if duties['alignments'] != expected:
            raise ValueError(f'{name}: kernel alignment differs from the Rust buffers')
        family = name.removesuffix('16')
        if family in ('digest', 'domain', 'derive', 'chunks32'):
            wide = name.endswith('16') or family == 'chunks32'
            features = [] if arch == 'arm64' else ['avx512' if wide else 'avx']
            stack, trace = {'digest': ('18432', 'a1.len'), 'domain': ('18432', 'a2.len'),
                            'derive': ('18688', 'a1.len, a2.len'), 'chunks32': ('3584', 'nothing')}[family]
            requires = ['a3 <= 64'] if family in ('domain', 'chunks32') else []
            requires.append('disjoint(a0, a1, 1)')
            if family != 'digest':
                requires.append('disjoint(a0, a2, 1)')
            if (duties['stack'] != stack or duties['needs'] != features or duties['trace'] != trace
                    or duties['requires'] != requires):
                raise ValueError(f'{name}: digest contract differs from the Rust call')
        units[cid] = raw
    (out/'kernels.a').write_bytes(data)
    return units


def layouts(images):
    """Share a complete image when it also starts its caller's image.
    A supplier with different bytes needs a separate placement, not a new proof.
    """
    groups = {name: [name] for name in images}
    for inner, outer in [('domain', 'derive'), ('domain16', 'derive16'),
                         ('packed32x2', 'nodes32x2'), ('packed64x2', 'nodes64x2')]:
        if inner in images and outer in images and images[outer][0].startswith(images[inner][0]):
            groups[outer].extend(groups.pop(inner))
    return groups


def placement(out, system, images):
    apple = system == 'macos'
    if any(c in str(out) for c in ('"', '\\', '\r', '\n')):
        raise ValueError('expected a plain path for the native library')
    # The evidence archive is part of the Rust object, not executable code.
    lines = ['.section __DATA_CONST,__ode' if apple else '.pushsection .ode.objects,"",%progbits',
             f'.incbin "{out}/kernels.a"', '.text' if apple else '.popsection']
    for name, members in layouts(images).items():
        data, _, primary = images[name]
        if not apple:
            lines.append(f'.pushsection .text.{primary},"ax",%progbits')
        lines.append('.p2align 6')
        if apple:
            lines.append(f'_image_{primary}:')
        cursor = 0
        for member in sorted(members, key=lambda key: images[key][1]):
            code, pos, symbol = images[member]
            if pos != cursor:
                lines.append(f'.incbin "{out}/{name}.text", {cursor}, {pos-cursor}')
                cursor = pos
            if apple:
                lines += [f'.globl _{symbol}', f'.private_extern _{symbol}']
                if pos:
                    lines.append(f'.alt_entry _{symbol}')
                lines.append(f'_{symbol}:')
            else:
                lines += [f'.globl {symbol}', f'.hidden {symbol}', f'.type {symbol},%function',
                          f'.size {symbol},{len(code)-pos}', f'{symbol}:']
        lines.append(f'.incbin "{out}/{name}.text", {cursor}, {len(data)-cursor}')
        if not apple:
            lines.append('.popsection')
    return 'core::arch::global_asm!(r#"\n'+'\n'.join(lines)+'\n"#, options(raw));'


def install(out, arch, system, units):
    expected = bindings_for(arch)
    if expected.keys() != units.keys():
        raise ValueError('the Rust bindings and kernel contracts differ')
    bindings, images = [], {}
    for cid, (name, signature) in expected.items():
        symbol = ode_canon.ode_symbol(cid)
        raw = units[cid]
        text, start = ode_link.local_text(raw, symbol)
        image = out/(name+'.text')
        image.write_bytes(text)
        images[name] = (text, start, symbol)
        bindings.append(f'unsafe extern "C" {{ #[link_name="{symbol}"] pub(super) fn {name}({signature}); }}')
        bindings.append(f'''
#[cfg(test)]
#[test]
fn linked_{name}() {{
    let expected = include_bytes!(concat!(env!("OUT_DIR"), "/{name}.text"));
    let base = ({name} as *const u8).wrapping_sub({start});
    // SAFETY: the supported hosts map this whole text section in readable
    // executable memory, including the local functions before the entry.
    let actual = unsafe {{ core::slice::from_raw_parts(base, expected.len()) }};
    assert_eq!(actual, expected);
}}
''')
    bindings.append(placement(out, system, images))
    (out/'bindings.rs').write_text('\n'.join(bindings)+'\n')


if __name__ == '__main__':
    out = Path(os.environ['OUT_DIR'])
    arch = os.environ['CARGO_CFG_TARGET_ARCH'].replace('aarch64', 'arm64')
    system = os.environ['CARGO_CFG_TARGET_OS']
    if (arch,system) not in (('x86_64','linux'), ('arm64','linux'), ('arm64','macos')):
        raise SystemExit('supported kernels: x86-64 Linux with AVX, AArch64 Linux or macOS')
    install(out, arch, system, receive(out, arch))
