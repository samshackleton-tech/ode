"""Freeze the native test of a live checksum handover.

    python3 paper/EXPERIMENTS/relay_native.py NEW_DIRECTORY

The caller sees two indices and five offsets. It does not know what
encoding, if any, the implementation at each index uses.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from contract_evidence import read, require_assertions, save
import session_native

SLOT = 128
CALLER = r'''
static uint8_t *code;
static uint32_t current, from[2], moves[2][2];
static void use(uint32_t index) {
    current = index;
    start = (start_fn)(code + index*SLOT);
    feed = (feed_fn)(code + 2*SLOT);
    query = (query_fn)(code + (3+index)*SLOT);
}
static uint8_t capture(void) {
    uint8_t saved[4];
    memcpy(saved, cells, sizeof cells);
    uint64_t got = query(cells+live);
    if (memcmp(saved, cells, sizeof cells) || got > 255) exit(6);
    ++queries;
    return (uint8_t)got;
}
static uint8_t ask(uint32_t expected) {
    uint8_t got = capture();
    if (got != expected) exit(7);
    return got;
}
// Only the old result goes into the new feed. Compare it with the test
// expectation after the move. Do not reset or refill either cell by hand.
static uint8_t transfer(uint32_t index) {
    uint8_t payload = capture();
    ++from[live-1];
    ++moves[current][index];
    use(index);
    uint8_t other = cells[2];
    live = 1;
    start(cells+live);
    guard();
    if (cells[2] != other) exit(8);
    ++starts;
    send_byte(payload);
    return payload;
}
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    code = load_jit(argv[1], "0");
    for (uint32_t i = 0; i < 2; ++i) {
        use(i); reset();
        if (transfer(1-i) != 0 || transfer(i) != 0) return 9;
        ask(0); ask(0);
        for (uint32_t a = 0; a < 256; ++a) {
            for (uint32_t b = 0; b < 256; ++b) {
                use(i); reset(); send_byte(a);
                if (transfer(1-i) != a) return 10;
                ask(a); send_byte(b);
                if (transfer(i) != (a ^ b)) return 11;
                ask(a ^ b); ask(a ^ b);
            }
            use(i); reset(); send_byte(a);
            uint32_t x = a;
            for (uint32_t k = 8; k; --k) {
                uint32_t j = ask(x) & 1;
                if (transfer(j) != x) return 12;
                uint32_t b = (ask(x)+k) % 256;
                send_byte(b);
                x ^= b;
            }
            ask(x);
        }
    }
    printf("starts %u feeds %u queries %u from %u %u moves %u %u %u %u\n",
           starts, feeds, queries, from[0], from[1],
           moves[0][0], moves[0][1], moves[1][0], moves[1][1]);
    return 0;
}
'''


def driver():
    # Keep the earlier loader, cell guards, reset and feed verbatim.
    base = session_native.driver()
    stop = 'static uint32_t ask('
    assert base.count(stop) == 1
    return base[:base.index(stop)] + CALLER.replace('SLOT', str(SLOT))


def build(out):
    require_assertions()
    out.mkdir(parents=True)
    save(out/'client.c', driver())
    subprocess.run(['cc', '-std=gnu11', '-Wall', '-Wextra', '-Werror', '-O2', '-DNATIVE_JIT_BIN',
                    'client.c', '-o', 'trial'], cwd=out, check=True)
    for name in ('client.c', 'trial'):
        print(name, sha256(read(out/name)).hexdigest())


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: relay_native.py NEW_DIRECTORY')
    build(Path(sys.argv[1]).resolve())
