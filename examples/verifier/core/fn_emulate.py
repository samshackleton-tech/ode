"""Runs machine code by the instruction tables, and says whether a function does as its contract says.

`core/x86.tab` and `arm64/arm64.tab` say what each instruction does, and `cross.py` runs their rows on processors. This takes
nothing from `fn_verify`. It sees more than a caller does: the trace, how much stack is used, and what is read and written.
"""
import importlib.util
import itertools

from fn_objects import JUMPS, ROOT
import conc
import table

M64 = 2**64 - 1


def module(name, path):
    """A module by its file: `core/` and `arm64/` both have a `decode` or an `asm`."""
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


encode, decode, word = module("encode", ROOT / "core/encode.py"), module("ode_x86_decode", ROOT / "core/decode.py"), module("ode_arm64_word", ROOT / "arm64/word.py")
X86_TABLE, ARM64_TABLE = table.read(str(ROOT / "core/x86.tab")), table.read(word.TABLE)
X86_ROWS, ARM64_WAYS = table.by_head(X86_TABLE), word.ways(ARM64_TABLE)
REGISTERS = {"x86_64": list(encode.G), "arm64": [f"x{k}" for k in range(31)]}
KEPT = {"x86_64": ["rbx", "rbp", "r12", "r13", "r14", "r15"], "arm64": [f"x{k}" for k in range(19, 30)]}
PASSED = {"x86_64": ["rdi", "rsi", "rdx", "rcx"], "arm64": ["x0", "x1", "x2", "x3"]}
ON_FLAGS = {row.name for row in X86_TABLE + ARM64_TABLE if row.name.startswith(("cmov", "csel_", "b_")) or row.name in JUMPS["x86_64"] and row.name != "jmp"}
BACK, BASE = 0x5EED0000, 0x5C000000                                    # where the function has to return to; where its code is

_READ = {}


def read(arch, code, pos):
    """(how many bytes, the table's row, what its placeholders are) of the instruction at `pos`; None if the table has none."""
    key = (arch, pos, bytes(code[pos:pos + 10]))
    if key not in _READ:
        if len(_READ) > 400000: _READ.clear()
        _READ[key] = _read(arch, key[2], pos)
    return _READ[key]


def _read(arch, b, pos):
    if arch == "arm64":
        found = word.decode(ARM64_WAYS, b[:4]) if len(b) >= 4 else None
        if found is None: return None
        row, bind = found
        if row.name == "bl": bind = {"I": pos + 4 * ((int.from_bytes(b[:4], "little") & 0x3FFFFFF ^ 0x2000000) - 0x2000000)}
        elif row.name in JUMPS[arch]: bind = {"I": pos + bind["I"]}
        return 4, row, bind
    if b[0] == 0xE8:                                                   # a call that a linker has filled in
        return (5, X86_ROWS[".call"][0], {"I": pos + 5 + int.from_bytes(b[1:5], "little", signed=True)}) if len(b) >= 5 else None
    found = decode.decode_with_need(b + bytes(16), 0, pos, None)
    if found is None or found[0] > len(b): return None
    row, bind = table.find(X86_ROWS, table.parse_row(found[1]))
    bind = {k: v if v in encode.G else int(v.replace("0x-", "-0x"), 0) for k, v in bind.items()}
    return found[0], row, bind


def immediates(arch, code):
    """The numbers in the code's instructions."""
    pos, numbers = 0, set()
    while pos < len(code):
        got = read(arch, code, pos)
        if got is None: break
        numbers |= {v for v in got[2].values() if isinstance(v, int)}
        pos += got[0]
    return numbers


class Memory(dict):
    """Bytes that nobody wrote hold something, no matter what."""
    def __init__(self, junk):
        super().__init__()
        self.junk = junk

    def __missing__(self, at):
        return hash((at, self.junk)) & 0xFF


def emulate(arch, code, args, rng, limit=6000, held=None, loops=None):
    """(what came of it, the trace, how many bytes of stack it used). `held`: a set for the numbers that registers held.
    `loops`: a register for each place where a loop starts; it has to be greater each time."""
    g = {r: rng.getrandbits(64) for r in REGISTERS[arch]}
    g.update(zip(PASSED[arch], args))
    s = conc.State(g, {}, {}, rng.getrandbits(1), rng.getrandbits(1))
    s.mem = Memory(rng.getrandbits(30))
    name, top, used, trace, pc = ("rsp", 0x70000008, 0, [], 0) if arch == "x86_64" else ("sp", 0x70000000, 0, [], 0)
    s.g[name] = top
    if arch == "x86_64": s.mem.update({top + k: BACK >> 8 * k & 255 for k in range(8)})
    else: s.g["x30"] = BACK
    before, last = {r: s.g[r] for r in KEPT[arch]}, {}
    for _ in range(limit):
        if loops and pc in loops:
            if s.g[loops[pc]] <= last.get(pc, -1): return f"starts its loop again, and {loops[pc]} is not greater", trace, used
            last[pc] = s.g[loops[pc]]
        got = read(arch, code, pc) if 0 <= pc < len(code) else None
        if got is None: return "leaves its code, or runs what the table does not have", trace, used
        size, row, bind = got
        if row.name in ON_FLAGS and conc.UNKNOWN in (s.zf, s.cf): return "uses flags of which nothing is known", trace, used
        s.to, s.called, s.returned = None, None, False
        if arch == "arm64": s.g["x18"] = rng.getrandbits(64)            # the platform's: it can change between any two instructions
        touched = []
        trace.append(pc)
        try: conc.run(row, bind, s, touched)
        except conc.Fault as x: return f"faults: {x}", trace, used
        at = s.g[name]
        for how, a, n in touched:
            trace.append(a)
            if not top - 4096 <= a <= top - n: return f"{'reads' if how == 'R' else 'writes'} memory that is not its own", trace, used
        used = max(used, top - at)
        if held is not None: held.update(v for v in s.g.values() if v != conc.UNKNOWN and v < 2**32)
        pc += size
        if s.called is not None:
            if arch == "x86_64":
                at = s.g["rsp"] = at - 8
                s.mem.update({at + k: BASE + pc >> 8 * k & 255 for k in range(8)})
                used = max(used, top - at)
            else: s.g["x30"] = BASE + pc
            pc = s.called
            last = {at: v for at, v in last.items() if at < pc}         # what is called stands behind, and starts its loop anew
        elif s.returned:
            if arch == "x86_64":
                pc = int.from_bytes(bytes(s.mem[at + k] for k in range(8)), "little")
                s.g["rsp"] = at + 8
            else: pc = s.to
            pc -= BASE
            if pc == BACK - BASE:
                if s.g[name] != top + (8 if arch == "x86_64" else 0): return "returns with the stack pointer moved", trace, used
                if any(s.g[r] != v for r, v in before.items()): return "changes a kept register", trace, used
                return s.g[REGISTERS[arch][0]], trace, used
        elif s.to is not None: pc = s.to
    return "does not end", trace, used


def edges(rng, lo, hi, constants):
    """Numbers from `lo` to `hi` (None: any) that a fault is likely to show at, the least first and the greatest last."""
    if lo is None: lo, hi, more = 0, M64, [2**31, 2**32 - 1, 2**32, 2**32 + 7, 2**63, M64 - 1]
    else: more = []
    near = [v for c in constants for v in (c - 1, c, c + 1)]
    return sorted(v for v in {lo, hi, lo + 1, hi - 1, (lo + hi) // 2, rng.randint(lo, hi), *near, *more} if lo <= v <= hi)


def fault(rng, arch, code, params, gives, stack, shows, runner=None, loops=None):
    """What is wrong with a function whose code, with what it calls, is `code`; None if it does as its contract says.

    `params`: for each (may it show in the trace, least, greatest), or None for no bounds. `gives`: a number, or ("a", k) for
    parameter k. `shows`: may the result show in the trace? `runner`: run it on this processor too. `loops`, as in `emulate`: a loop
    in which a register grows each time ends, though perhaps not here and in time."""
    constants = immediates(arch, code)
    ways = [edges(rng, lo, hi, constants) for _, lo, hi in params]
    corners = list(itertools.product(*((w[0], w[-1]) for w in ways)))
    for given in rng.sample(corners, min(6, len(corners))) + [[rng.choice(w) for w in ways] for _ in range(8 if params else 1)]:
        first = None
        for turn in range(2):                                           # two runs that agree on what the trace may depend on
            args = [v if p[0] or turn == 0 else rng.choice(w) for v, p, w in zip(given, params, ways)]
            got, trace, used = emulate(arch, code, args, rng, loops=loops)
            want = gives if isinstance(gives, int) else args[gives[1]]
            if got == "does not end" and (loops or any(a > 1000 for a in args)): break
            if got != want: return f"{args}: {got}, where the contract says {want}"
            if used > stack: return f"{args}: uses {used} bytes of stack, where the contract says {stack}"
            if first is None: first = trace, got
            elif trace != first[0]: return f"{args}: the trace shows what the contract keeps out of it"
            elif shows and got != first[1]: return f"{args}: the result may show in the trace, and it says what the contract keeps out of it"
            if runner is not None:
                ran = runner.call(code, args, junk=rng.choice((0x1000, 2**63 + 0x777000, 2**32 - 0x80)))
                if ran != got: return f"{args}: the processor gives {ran}, the emulator {got}"
    return None
