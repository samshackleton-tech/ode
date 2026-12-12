"""Compare the Lean state transitions with Python's strict UTF-8 decoder.

    python3 paper/EXPERIMENTS/utf8_controls.py TRANSCRIPT

The proofs in Utf8Transfer.lean do not depend on the executable tests.
"""
from itertools import product
from pathlib import Path
import re
import sys

PHASES = ('ready', 'failed', 'one', 'two', 'three', 'e0', 'ed', 'f0', 'f4')
EXAMPLES = ('', '80', 'c2', 'e1', 'f1', 'e0', 'ed', 'f0', 'f4')
SUFFIXES = [bytes.fromhex(s) for s in ('', '80', '8080', '808080', 'a080', 'a08080')]


def valid(data):
    try:
        data.decode('utf-8', errors='strict')
    except UnicodeDecodeError:
        return False
    return True


def replies(data):
    return ''.join('1' if valid(data+z) else '0' for z in SUFFIXES)


def read_table(lines):
    with Path(__file__).with_name('Utf8Transfer.lean').open(encoding='utf-8') as src:
        names = re.findall(r'^#print axioms (Utf8\.\w+)$', src.read(), re.M)
    assert len(set(names)) == len(names) == 12
    for name in names:
        line = next(lines).strip()
        assert line.startswith(f"'{name}' depends on axioms: "), line
        assert line.endswith(('[propext]', '[propext, Classical.choice, Quot.sound]')), line
    table, observed = [], []
    for key, example, line in zip(PHASES, EXAMPLES, lines, strict=True):
        tag, word, bits, digits = line.split()
        assert tag == 'Utf8.Phase.'+key
        data = b'' if word == '-' else bytes(map(int, word.split(',')))
        assert data.hex() == example and bits == replies(data), (key, data, bits)
        assert re.fullmatch(r'[0-8]{256}', digits), key
        table.append(list(map(int, digits)))
        observed.append(bits)
    assert len(set(observed)) == len(PHASES)
    # Every row has a different signature. So these tests identify the
    # successor, not merely whether it is accepting at the moment.
    for i, (example, row) in enumerate(zip(EXAMPLES, table, strict=True)):
        for b, successor in enumerate(row):
            data = bytes.fromhex(example)+bytes([b])
            assert observed[successor] == replies(data), (i, b, successor)
    return table


def exercise(table):
    def accepts(data):
        i = 0
        for b in data:
            i = table[i][b]
        return i == 0

    # Include the whole length-two domain. Two further widths exercise
    # every combination of leader and second byte at a character boundary.
    cases = 0
    for a, b in product(range(256), repeat=2):
        for extra in range(3):
            data = bytes([a, b])+b'\x80'*extra
            assert accepts(data) == valid(data), data
            cases += 1
    total = 0
    for i in range(0x110000):
        if 0xd800 <= i <= 0xdfff:
            continue
        assert accepts(chr(i).encode('utf-8')), i
        total += 1
    assert total == 1112064
    print('transitions', len(table)*256, 'replies per transition', len(SUFFIXES),
          'boundary cases', cases, 'scalar encodings', total)


if __name__ == '__main__':
    if sys.flags.optimize:
        raise RuntimeError('Checking experimental evidence requires Python assertions')
    if len(sys.argv) != 2:
        raise SystemExit('usage: utf8_controls.py TRANSCRIPT')
    with open(sys.argv[1], encoding='utf-8') as f:
        exercise(read_table(f))
