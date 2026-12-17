"""Build or receive a sealed archive. Only checked, complete objects reach Rust."""
import os
from pathlib import Path
import subprocess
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


def bindings_for(arch):
    block = 'dst: *mut u8, cv: *const u8, msg: *const u8, ctr: u64, control: u64'
    matrix = 'dst: *mut u8, src: *const u8'
    entries = {BLOCK[arch]: ('block', block)}
    if arch == 'x86_64':
        entries.update({
            'gw5gsievoxk5m4giy2czmea5bafjsogddcaelxch6dz5trpkozja': ('fast', block),
            'f4c572mluueki6a6ebcvmfm3bg4oi7sqcbqhxsldun2agv4d6jaa':
                ('parallel', 'dst: *mut u32, cv: *const u32, msg: *const u32, meta: *const u32'),
            'tqehesxors3iryyv5uvu5r7ox36o7zqmktthngeq4dlnfh7qdzla': ('transpose', matrix),
            '34hb3zlizz7biurnjxlyv6q7442miiwqhk43sag374qqtiy7r3ja': ('stripes', matrix),
        })
    return entries


def receive(out, arch):
    needs = ode_link.orders(HERE/'orders'/arch)
    if 'BLAKE3_ACCORD_ARCHIVE' in os.environ:
        data = Path(os.environ['BLAKE3_ACCORD_ARCHIVE']).read_bytes()
    else:
        objects = []
        with TemporaryDirectory(dir=out) as tmp:
            for cid, (name, _) in bindings_for(arch).items():
                source = HERE / ('block.ode' if name == 'block' else 'wide.ode')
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
        expected = {f'a{i}':4 for i in range(4)} if name == 'parallel' else {}
        if row['obligations']['alignments'] != expected:
            raise ValueError(f'{name}: kernel alignment differs from the Rust buffers')
        units[cid] = raw
    (out/'kernels.a').write_bytes(data)
    return units


def install(out, arch, system, units):
    expected = bindings_for(arch)
    if expected.keys() != units.keys():
        raise ValueError('the Rust bindings and kernel contracts differ')
    bindings, objects = [], []
    for cid, (name, signature) in expected.items():
        symbol = ode_canon.ode_symbol(cid)
        raw = units[cid]
        elf = ode_audit.parse_elf64(raw)
        text, = elf['by_name']['.text']
        exports = [s for s in elf['symbols'] if s['name'] == symbol]
        if (len(exports) != 1 or exports[0]['value'] != 0 or exports[0]['size'] != text['size'] or
                any(s['size'] and s['type'] in (ode_audit.SHT_RELA, ode_audit.SHT_REL) for s in elf['sections'])):
            raise ValueError('expected one leaf function without relocations')
        obj = out/(name+'.o')
        obj.write_bytes(raw)
        objects.append(obj)
        bindings.append(f'unsafe extern "C" {{ #[link_name="{symbol}"] pub(super) fn {name}({signature}); }}')
        bindings.append(f'''
#[cfg(test)]
#[test]
fn linked_{name}() {{
    let obj = include_bytes!(concat!(env!("OUT_DIR"), "/{name}.o"));
    let expected = &obj[{text['offset']}..][..{text['size']}];
    // SAFETY: the audited symbol spans this whole function. The supported
    // hosts map ordinary native code in readable executable memory.
    let actual = unsafe {{ core::slice::from_raw_parts({name} as *const u8, expected.len()) }};
    assert_eq!(actual, expected);
}}
''')
        if system == 'macos':
            # The Apple linker takes Mach-O, not ELF. Place the exact .text
            # bytes, with no instruction generation or branch patching, and
            # retain the complete original ELF for inspection in the rlib.
            if arch != 'arm64' or any(c in str(obj) for c in ('"', '\\', '\r', '\n')):
                raise ValueError('expected a plain path for the Apple Silicon object')
            if len(objects) == 1:
                bindings.append(f'''core::arch::global_asm!(r#"
.section __DATA_CONST,__ode
.incbin "{out/'kernels.a'}"
.text
"#, options(raw));''')
            bindings.append(f'''core::arch::global_asm!(r#"
.text
.p2align 6
.globl _{symbol}
.private_extern _{symbol}
_{symbol}:
.incbin "{obj}", {text['offset']}, {text['size']}
"#, options(raw));''')
    if system == 'linux':
        # Index a fresh archive for the system linker. The member bytes
        # including both Ode sections must survive exactly.
        with TemporaryDirectory(dir=out) as tmp:
            lib = Path(tmp)/'libaccord.a'
            subprocess.run(['ar', 'crsD', lib, *objects], check=True)
            for obj in objects:
                if subprocess.check_output(['ar', 'p', lib, obj.name]) != obj.read_bytes():
                    raise ValueError('archive member changed')
            lib.replace(out/lib.name)
        print('cargo:rustc-link-search=native='+str(out))
        print('cargo:rustc-link-lib=static=accord')
    (out/'bindings.rs').write_text('\n'.join(bindings)+'\n')


if __name__ == '__main__':
    out = Path(os.environ['OUT_DIR'])
    arch = os.environ['CARGO_CFG_TARGET_ARCH'].replace('aarch64', 'arm64')
    system = os.environ['CARGO_CFG_TARGET_OS']
    if (arch,system) not in (('x86_64','linux'), ('arm64','linux'), ('arm64','macos')):
        raise SystemExit('supported kernels: x86-64 Linux with AVX, AArch64 Linux or macOS')
    install(out, arch, system, receive(out, arch))
