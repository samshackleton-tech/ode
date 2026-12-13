"""Test only the four complete choices from the session binding experiment.

Give the path to one received object, its target and the intended offer.
The digest selects a test input. It is not needed to audit a contract.
"""
from hashlib import sha256
import os
from pathlib import Path
import platform
import sys
from tempfile import TemporaryDirectory

from contract_evidence import HERE, audit, lean_replay, read, require_assertions, save
from contract_first import relocations
from delivery import install, put, recipient
from reduction_component import part
from run_suite import run_native_test
from session_link import inventory, stage_job
from session_order import CID, SYMBOL, commission

# The four libraries selected after the model replay on both hosts.
DIGEST = {
    ('arm64','direct'): '474a33749a75a560461f3514603c9525c87609d8f90c62991272eaacb07426ec',
    ('arm64','flip'): 'd157a6d421d6ea493c7fcf95c783d5e5420e4d0ba0d92efec0e368ce853cacf6',
    ('x86_64','direct'): 'f490d46b1acdad3335be3c61430a38e0f38315ec02c1f06249c49c66144d61b7',
    ('x86_64','flip'): 'a44e3d8951184235470c3dc968887422a26f2cd6dae74ebf9e9a37b75946fcf9',
}

HARNESS = r'''#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t (*client_fn)(uint64_t, uint64_t, uint64_t);
LOADER
#else
extern uint64_t SYMBOL(uint64_t, uint64_t, uint64_t);
#endif

static const uint8_t original[] = {TEXT_BYTES};
static const struct { uint32_t at, target; } branches[] = {BRANCHES};

/* Inspect the result of loading. Compare every ordinary byte, including
   padding. Read each resolved branch back as a destination relative to
   the start of the section, independently of how it was relocated. */
static int matches(const uint8_t *code) {
    size_t first = 0;
    for (size_t i = 0; i < sizeof branches / sizeof branches[0]; ++i) {
        size_t at = branches[i].at;
        if (at < first || at + 4 > sizeof original) return 0;
        if (memcmp(code + first, original + first, at - first)) return 0;
#ifdef __aarch64__
        uint32_t inst, before;
        memcpy(&inst, code + at, 4);
        memcpy(&before, original + at, 4);
        if ((inst & 0xfc000000u) != before) return 0;
        int64_t words = inst & 0x03ffffffu;
        if (words >= (1 << 25)) words -= (1 << 26);
        int64_t target = (int64_t)at + 4 * words;
#else
        int32_t distance;
        memcpy(&distance, code + at, 4);
        int64_t target = (int64_t)at + 4 + distance;
#endif
        if (target != branches[i].target) return 0;
        first = at + 4;
    }
    return memcmp(code + first, original + first, sizeof original - first) == 0;
}

int main(int argc, char **argv) {
#ifdef NATIVE_JIT_BIN
    if (argc != 3) return 2;
    client_fn call = load_jit(argv[1], argv[2]);
#else
    (void)argc; (void)argv;
    client_fn call = SYMBOL;
#endif
    const uint8_t *code = (const uint8_t *)(uintptr_t)call;
    if (!matches(code)) { fprintf(stderr, "different loaded code\n"); return 3; }
    /* A data copy only. No changed code runs. */
    uint8_t copy[sizeof original];
    memcpy(copy, code, sizeof copy);
    for (size_t i = 0; i < sizeof copy; ++i) {
        for (uint32_t bit = 1; bit < 256; bit *= 2) {
            copy[i] ^= bit;
            if (matches(copy)) return 4;
            copy[i] ^= bit;
        }
    }
    if (!matches(copy)) return 5;
    uint32_t count = 0;
    for (uint64_t a = 0; a < 256; ++a)
        for (uint64_t b = 0; b < 256; ++b)
            for (uint64_t c = 0; c < 256; ++c) {
                uint64_t reply = call(a, b, c);
                if (reply != (a ^ b ^ c)) {
                    fprintf(stderr, "case %u: got %" PRIu64 "\n", count, reply);
                    return 6;
                }
                ++count;
            }
    printf("NATIVE_PASS %u triples %zu bytes %zu changes\n", count, sizeof copy, 8 * sizeof copy);
    return 0;
}
'''


def inspect(data, arch, choice):
    require_assertions()
    assert sha256(data).hexdigest() == DIGEST[arch, choice]
    elf = audit.parse_elf64(data)
    ocl, = elf['by_name']['.ode.ocl']
    assert ocl['body'] == commission().encode()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        install(work)
        assert recipient(work, arch, data, CID) == 'shown'
        inventory(work)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/arch).mkdir()
        label = '0000' if choice == 'direct' else '1111'
        stage_job(root/arch, label, data)
        r = lean_replay('SessionImage', root, arch, choice)
        if r.returncode or r.stderr:
            raise RuntimeError(r.stdout+r.stderr)
        result, = [s for s in r.stdout.splitlines() if s.startswith(arch+' ')]
        assert result.startswith(f'{arch} {label} verdict true selected true zero 0 steps ')
        print(result)
    return elf


def harness(elf, arch):
    code, = elf['by_name']['.text']
    original = code['body']
    offsets = {s['name']: s['value'] for s in elf['symbols'] if s['name']}
    assert offsets == {SYMBOL: 0, 'start': 16, 'feed': 32, 'readout': 48, 'client': 64}
    refs = relocations(elf)
    assert [r[3] for r in refs] == ['client', 'start', 'feed', 'feed', 'readout']
    if arch == 'arm64':
        assert [r[1:3] for r in refs] == [(282,0)] + [(283,0)]*4
    else:
        assert [r[1:3] for r in refs] == [(4,-4)]*5
    table = ','.join('{%d,%d}' % (pos, offsets[n]) for pos,_,_,n in refs)
    # Use the same loader as the other native tests. Its only change
    # here is the name of the function pointer type.
    src = read(HERE/'tasks/x25519_native.c').decode()
    loader = part(src, '#ifdef NATIVE_JIT_BIN\n#include <errno.h>', '\n#else\nextern void ode_')
    loader = loader.replace('x25519_fn', 'client_fn')
    body = HARNESS.replace('LOADER', loader).replace('SYMBOL', SYMBOL)
    return (body.replace('BRANCHES', table).replace('TEXT_BYTES', ','.join(map(str, original))),
            len(original))


def trial(path, arch, choice):
    require_assertions()
    assert os.environ.get('ODE_PROOF_CACHE') == '0'
    assert (platform.system(), platform.machine()) == {
        'x86_64': ('Linux','x86_64'), 'arm64': ('Darwin','arm64')}[arch]
    data = read(path)
    elf = inspect(data, arch, choice)
    code, size = harness(elf, arch)
    with TemporaryDirectory() as tmp:
        obj, driver = Path(tmp)/'input.o', Path(tmp)/'trial.c'
        put(obj, data)
        save(driver, code)
        task = dict(native_harness=str(driver), expected_contract_id=CID)
        status, note = run_native_test(obj, task, arch, None)
        expected = f'NATIVE_PASS {256**3} triples {size} bytes {8*size} changes'
        assert status == 'pass' and note == expected, note
        assert read(obj) == data
        print(arch, choice, DIGEST[arch, choice], note)


if __name__ == '__main__':
    if len(sys.argv) != 4 or tuple(sys.argv[2:]) not in DIGEST:
        raise SystemExit('usage: session_run.py OBJECT {x86_64,arm64} {direct,flip}')
    trial(Path(sys.argv[1]), *sys.argv[2:])
