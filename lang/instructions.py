#!/usr/bin/env python3
"""The instructions of a function, each as the table of its machine writes it: what `accord-verify-lean --read FILE` and `accord-verify-rust --read FILE` say too.

The prover, the estimates of costs and the tests read files by this. No verdict comes from it.

    python3 lang/instructions.py FILE [FUNCTION]        lists them
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(ROOT / "core"), str(ROOT / "arm64")]
import decode
import table
import word
from delivered import File

ARM_WAYS = word.ways(table.read(word.TABLE))


class Unread(ValueError):
    """The bytes are no instruction of the table, or a call and what the file says of calls do not fit together."""


def instructions(target, function):
    """[(where it is, where it ends, the instruction, the feature that a processor needs for it, or None)] of a `delivered.Function`."""
    code, calls, rows, at = function.code, dict(function.calls), [], 0
    read = _arm64 if target == "arm64" else _x86
    while at < len(code):
        got = read(code, at, calls)
        if got is None:
            raise Unread(f"`{function.name}` at byte {at}: {code[at:at + 6].hex(' ')} is no instruction of the table, or a call or a jump of nobody knows what")
        size, text, need = got
        rows.append((at, at + size, text, need))
        at += size
    if calls:
        raise Unread(f"`{function.name}` at byte {min(calls)}: the file names a function that is called here, and here is no call")
    return rows


def _x86(code, at, calls):
    if code[at] == 0xE9 and at + 1 in calls:                    # a jump to another function: the file names it
        return (5, f".jmp {calls.pop(at + 1)}", None) if code[at + 1:at + 5] == bytes(4) else None
    try: got = decode.decode_with_need(code, at, at, calls.pop)
    except KeyError: return None                                # a call, and the file names nobody
    return None if got and "0x-" in got[1] else got             # (a jump to before the function)


def _arm64(code, at, calls):
    here = code[at:at + 4]
    got = word.decode(ARM_WAYS, here)
    if got is None: return None
    row, bind = got
    way = next(w for w in ARM_WAYS if w.row is row and word.encode(w, bind) == here)
    if way.late:
        kind, to = way.late
        if row.name in ("b", "bl") and at in calls and bind[to] == 0: bind[to] = calls.pop(at)
        elif kind == "call" or at + bind[to] < 0: return None
        else: bind[to] += at
    return 4, word.written(row, bind), way.need


def lines(rows):
    """As lines of a statement."""
    return [f"i {at} {end} " + (f"needs={need} " if need else "") + text for at, end, text, need in rows]


def main(path, *names):
    file = File.of(Path(path).read_bytes())
    for f in file.functions:
        if not names or f.name in names: print(f"fn {f.name}", *lines(instructions(file.target, f)), sep="\n")


if __name__ == "__main__":
    main(*sys.argv[1:])
