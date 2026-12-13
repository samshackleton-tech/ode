"""The larger role declarations, with no implementation or proof."""
from session_order import LOCAL


def widen(text):
    """Only the storage input of feed and readout, and the storage
    result of start and feed, have a new range.
    """
    text = text.replace('s: u64<0..256>', 's: u64<0..65536>')
    for expr in ('initial(x)', 'absorb(s, b)'):
        tail = ' {\n    ensures result == '+expr
        text = text.replace('-> u64<0..256>'+tail, '-> u64<0..65536>'+tail)
    return text


WIDE = widen(LOCAL)
