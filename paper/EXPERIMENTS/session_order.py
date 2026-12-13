"""The commission shared with each producer. No instructions or evidence.

The three mathematical definitions follow f0, in this order and with
these parameters. All names in LOCAL belong to one composition. The
obligations about a shared relation and one choice of library are in
prereg-session-caller.md, not extra rules of the contract reader.
"""
from pathlib import Path
import re

CID = 'ejzvjlh4x5fsyg63eghg42yezyy3brnxoun2nopcdvpt7uzqwroq'
SYMBOL = 'ode_' + CID
PARAMETERS = (('initial', ('x',)), ('absorb', ('s', 'b')), ('answer', ('s',)))
LOCAL = '''contract start(x: u64<0..256>) -> u64<0..256> {
    ensures result == initial(x)
    stack(0)
}

contract feed(s: u64<0..256>, b: u64<0..256>) -> u64<0..256> {
    ensures result == absorb(s, b)
    stack(0)
}

contract readout(s: u64<0..256>) -> u64<0..256> {
    ensures result == answer(s)
    stack(0)
}

contract client(a: u64<0..256>, b: u64<0..256>, c: u64<0..256>) -> u64<0..256> {
    ensures result == answer(absorb(absorb(initial(a), b), c))
    stack(32)
}
'''


def commission():
    path = Path(__file__).with_name('prereg-session-caller.md')
    with path.open('rb') as f:
        text, = re.findall(rb'```ocl\n(.*?)```', f.read(), re.S)
    return text.decode('utf-8')
