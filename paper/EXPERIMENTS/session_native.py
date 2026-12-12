"""Compile the native checksum test client before making its suppliers.

    python3 paper/EXPERIMENTS/session_native.py NEW_DIRECTORY

Run only on locally built test images of the three audited leaf operations.
The external driver and loader are tests, not part of the Lean theorem.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from contract_evidence import HERE, read, require_assertions, save
from reduction_component import part

STRIDE = 256
SOURCE = r'''#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
LOADER
#endif

typedef void (*start_fn)(uint8_t *);
typedef void (*feed_fn)(uint8_t *, const uint8_t *, uint64_t);
typedef uint64_t (*query_fn)(const uint8_t *);
static start_fn start;
static feed_fn feed;
static query_fn query;
static uint8_t cells[4];
static int live;
static uint32_t starts, feeds, queries;

static void guard(void) {
    if (cells[0] != 0x19 || cells[3] != 0x76) exit(3);
}
static void reset(void) {
    cells[0] = 0x19; cells[1] = 0x55; cells[2] = 0xaa; cells[3] = 0x76;
    live = 1;
    start(cells+live);
    guard();
    if (cells[2] != 0xaa) exit(4);
    ++starts;
}
static void send_byte(uint32_t x) {
    int next = 3-live;
    uint8_t old = cells[live];
    feed(cells+next, cells+live, x);
    guard();
    if (cells[live] != old) exit(5);
    live = next;
    ++feeds;
}
static uint32_t ask(uint32_t expected) {
    uint8_t saved[4];
    memcpy(saved, cells, sizeof cells);
    uint64_t got = query(cells+live);
    if (memcmp(saved, cells, sizeof cells)) exit(6);
    if (got != expected) {
        fprintf(stderr, "query %u: expected %u, got %" PRIu64 "\n", queries, expected, got);
        exit(7);
    }
    ++queries;
    return (uint32_t)got;
}
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    uint8_t *text = load_jit(argv[1], "0");
    start = (start_fn)text;
    feed = (feed_fn)(text+STRIDE);
    query = (query_fn)(text+2*STRIDE);
    reset(); ask(0); ask(0);
    for (uint32_t a = 0; a < 256; ++a) {
        reset(); send_byte(a); ask(a); ask(a);
        for (uint32_t b = 0; b < 256; ++b) {
            reset(); send_byte(a);
            if (b & 1) ask(a);
            send_byte(b); ask(a ^ b); ask(a ^ b);
        }
    }
    for (uint32_t a = 0; a < 256; ++a) {
        reset();
        uint32_t x = a;
        send_byte(x);
        for (uint32_t k = 8; k; --k) {
            uint32_t b = (ask(x)+k) % 256;
            send_byte(b); x ^= b;
        }
        ask(x);
    }
    printf("sessions %u feeds %u queries %u\n", starts, feeds, queries);
    return 0;
}
'''


def driver():
    # Reuse the registered cross-platform test loader. Only its result
    # type changes: the caller here selects three fixed entry offsets.
    text = read(HERE/'tasks/x25519_native.c').decode()
    loader = part(text, '#ifdef NATIVE_JIT_BIN\n#include <errno.h>', '\n#else\nextern void ode_')
    assert loader.count('x25519_fn') == 2
    return SOURCE.replace('LOADER', loader.replace('x25519_fn', 'uint8_t *')).replace('STRIDE', str(STRIDE))


def build(out):
    require_assertions()
    out.mkdir(parents=True)
    save(out/'client.c', driver())
    subprocess.run(['cc', '-std=gnu11', '-Wall', '-Wextra', '-Werror', '-O2', '-DNATIVE_JIT_BIN',
                    '-c', 'client.c', '-o', 'client.o'], cwd=out, check=True)
    subprocess.run(['cc', 'client.o', '-o', 'trial'], cwd=out, check=True)
    for n in ('client.c', 'client.o', 'trial'):
        print(n, sha256(read(out/n)).hexdigest())


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: session_native.py NEW_DIRECTORY')
    build(Path(sys.argv[1]).resolve())
