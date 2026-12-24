#!/usr/bin/env python3
"""`fn_code` against the instruction tables. What it takes for an operation is an instruction of the table, of that length, and
does what the operation says.

The tables (`core/x86.tab`, `arm64/arm64.tab`) say what each instruction does, and `cross.py` runs their rows on processors.
Here every opcode and ModRM byte is tried on x86-64, and on AArch64 every form of the table with each of its bits changed.

    python3 examples/verifier/core/test_fn_code.py
"""
import ctypes
import random
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fn_emulate import ARM64_WAYS, M64, X86_ROWS, decode, encode, word  # noqa: E402
from fn_cases import A, X  # noqa: E402
from fn_objects import Runner, assemble, probe  # noqa: E402
import conc  # noqa: E402
import table  # noqa: E402

CONDITIONS = "e ne b ae a be"
X86_FORMS = set("add64_rr add64_ri sub64_rr sub64_ri and64_rr or64_rr xor64_same xor64_rr cmp64_rr cmp64_ri mov64_rr mov64_ri push pop call ret jmp nop".split()
               + [f"{kind}{c}{end}" for c in CONDITIONS.split() for kind, end in (("cmov", "64_rr"), ("j", ""))])
ARM64_FORMS = set("mov_rr mov_ri add_rrr sub_rrr add_rri sub_rri orr_rrr and_rrr eor_rrr add_sp sub_sp ldr64_sp str64_sp cmp_rr cmp_ri b bl ret nop".split()
                 + [f"{kind}_{c}" for c in "eq ne hs lo hi ls".split() for kind in ("csel", "b")])
PROBE = f"""use fs = "fn_code_spec.ode"
use fc = "fn_code.ode"
spec fn at(w: u64, pos: nat, arm: nat) -> u64 {{
    if arm == 0 {{ fs.x86_ins(w, pos) }} else {{ fs.arm64_ins(w % 4294967296, pos) }}
}}
extern "C" fn probe(w: vartime u64, pos: vartime u64 in 0..65536, arm: vartime u64 in 0..2) -> vartime u64
    ensures result == at(w, pos, arm)
    stack(1024)
{{
    if arm == 0 {{ return fc.x86_ins_fn(w, pos) }}
    return fc.arm64_ins_fn(w & 4294967295, pos)
}}
"""


def named(op, x, y, z):
    """The registers that the operation names."""
    if op in (6, 7, 8, 27, 28): return {x, y, z}
    if op == 9: return {x, y, z // 256}
    if op in (3, 10, 25, 26): return {x, y}
    return {x} if op in (1, 12, 13, 14, 15, 24) else set()


def holds(c, zf, cf):
    return bool([None, zf, not zf, cf, cf or zf, not (cf or zf), not cf][c])


def does(op, x, y, z, g, sp, zf, cf, mem):
    """What `fn_code_spec.ode` says of the operation, on numbers: registers, stack pointer, flags (None: nothing is known of
    them), the memory written, and where it goes on (None: at the next instruction)."""
    g, wrote, flags, to = list(g), {}, (zf, cf), None
    load = lambda at: int.from_bytes(bytes(mem[at + k] for k in range(8)), "little")
    if op == 1: g[x] = z
    elif op == 3: g[x] = g[y]
    elif op in (6, 7, 8, 25, 26, 27, 28):
        b = z if op in (25, 26) else g[z]
        g[x] = {6: g[y] ^ b, 7: g[y] & b, 8: g[y] | b, 25: g[y] + b, 26: g[y] - b, 27: g[y] + b, 28: g[y] - b}[op] & M64
        flags = None
    elif op == 9: g[x] = g[y] if holds(z % 256, zf, cf) else g[z // 256]
    elif op in (10, 24):
        b = g[y] if op == 10 else z
        flags = (int(g[x] == b), int(g[x] < b))
    elif op == 12: sp -= 8; wrote[sp] = g[x]
    elif op == 13: g[x] = load(sp); sp += 8
    elif op == 14: wrote[sp + 8 * y] = g[x]
    elif op == 15: g[x] = load(sp + 8 * y)
    elif op == 16: sp -= 8 * x; flags = None
    elif op == 17: sp += 8 * x; flags = None
    elif op == 18: to = "return"
    elif op == 20: to = z if holds(x, zf, cf) else None
    elif op == 22: to = z
    elif op == 23: to = "call"; flags = None
    elif op != 29: raise AssertionError(f"operation {op}")
    return g, sp, flags, wrote, to


class FnCode(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.TemporaryDirectory(prefix="ode_fn_code_")
        cls.runner = Runner(cls.td.name)
        cls.ins = ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64)(probe(cls.runner, PROBE))
        cls.rng = random.Random(7)
        cls.seen = {}

    @classmethod
    def tearDownClass(cls):
        cls.td.cleanup()

    def agree(self, got, row, bind, registers, modelled, sp_name, pos):
        """The operation `got` and the table's row do the same to random registers, flags and memory."""
        op, x, y, z = got // 16 % 256, got // 2**12 % 256, got // 2**20 % 256, got // 2**28
        where = f"{row.name} {bind} as {op, x, y, z}"
        if sp_name in modelled: self.assertNotIn(modelled.index(sp_name), named(op, x, y, z), where)    # what the stack pointer holds is not kept there
        for zf, cf in ((0, 0), (1, 0), (0, 1)):
            state = {r: self.rng.choice((self.rng.getrandbits(64), self.rng.getrandbits(7))) for r in registers} | {sp_name: 0x7000}
            if zf and op in (10, 24): state[modelled[x]] = state[modelled[y]] if op == 10 else z        # equal, one time in three
            mem = {0x7000 + k: self.rng.getrandbits(8) for k in range(-600, 600)}
            s = conc.State(state, {}, mem, zf, cf)
            conc.run(row, bind, s)
            g, sp, flags, wrote, to = does(op, x, y, z, [state[r] for r in modelled], 0x7000, zf, cf, mem)
            want = state | dict(zip(modelled, g)) | {sp_name: sp}
            if to == "call" and row.effect[0][2:]: want[row.effect[0][2]] = conc.UNKNOWN              # `bl` writes x30
            self.assertEqual(s.g, want, where)
            for at, v in wrote.items(): mem.update({at + k: v >> 8 * k & 255 for k in range(8)})
            self.assertEqual(s.mem, mem, where)
            if flags is not None: self.assertEqual((s.zf, s.cf), flags, where)
            went = "call" if s.called is not None else "return" if s.returned else None
            if went is None and s.to is not None:
                aim = s.to - 2**64 if s.to >= 2**63 else s.to
                went = (aim if sp_name == "rsp" else pos + aim)
                if went < 0: went = 2**32 - 1
            self.assertEqual(to, went, where)
        self.seen[row.name] = self.seen.get(row.name, 0) + 1

    def test_x86_64(self):
        self.seen.clear()
        names = encode.G
        numbers = (0, 1, 8, 127, 128, 255, 256, 264, 2**31 - 1, 2**31, 2**32 - 1, 0x1234567)
        heads = [bytes([a, b]) for a in range(256) for b in range(256)]
        heads += [bytes([r, a, b]) for r in range(0x40, 0x50) for a in range(256) for b in range(256)]
        heads += [bytes([r, 0x0F, a, b]) for r in range(0x48, 0x50) for a in range(256) for b in range(256)]
        taken = set()
        for head in heads:
            for n in (0, self.rng.choice(numbers)):
                size = self.ins(int.from_bytes(head + n.to_bytes(4, "little"), "little"), 300, 0) % 16
                if size:
                    taken.add(head[:size])
                    break
        done = 0
        for head in sorted(taken):
            for n in numbers:
                code = (head + n.to_bytes(4, "little") + bytes(8))[:8]
                pos = self.rng.choice((0, 100, 900))
                got = self.ins(int.from_bytes(code, "little"), pos, 0)
                if not got: continue
                found = decode.decode(code + bytes(8), 0, pos, lambda kind, field, end: ("0x0",) * 4)
                self.assertIsNotNone(found, f"{code.hex()} is not in the table")
                self.assertEqual(got % 16, found[0], code.hex())
                row, bind = table.find(X86_ROWS, table.parse_row(found[1]))
                self.agree(got, row, {k: v if v in names else int(v.replace("0x-", "-0x"), 0) for k, v in bind.items()}, names, names, "rsp", pos)
                done += 1
        print(f"\nx86-64: {len(heads)} beginnings, {done} instructions taken, of {len(self.seen)} rows: {' '.join(sorted(self.seen))}")
        self.assertEqual(set(self.seen), X86_FORMS)
        others = [r for r in names if r != "rsp"]
        lines = [f"{op} {d}, {s}" for op in ("mov", "add", "sub", "and", "or", "xor", "cmp", *(f"cmov{c}" for c in CONDITIONS.split())) for d in others for s in others]
        lines += [f"{op} {d}, {n}" for op in ("mov", "add", "sub", "cmp") for d in others for n in numbers if n < 2**31]
        lines += [f"{op} {r}" for op in ("push", "pop") for r in others] + [f"{op} rsp, {8 * n}" for op in ("add", "sub") for n in range(1, 33)]
        near, far = (5).to_bytes(1, "little"), (500).to_bytes(4, "little")
        lines += [bytes([0x70 + c]) + near for c in range(2, 8)] + [bytes([0x0F, 0x80 + c]) + far for c in range(2, 8)] + [b"\xeb" + near, b"\xe9" + far, b"\xe8" + bytes(4), b"\xc3", b"\x90"]
        self.taken(X, lines)

    def taken(self, arch, lines):
        """Each of these is taken: bytes, or a line, in the bytes that Ode's assembler writes for it."""
        for line in lines:
            code = line if isinstance(line, bytes) else assemble(arch, line)
            self.assertEqual(self.ins(int.from_bytes(code, "little"), 0, int(arch == A)) % 16, len(code), line)

    def test_arm64(self):
        self.seen.clear()
        registers = [f"x{k}" for k in range(31)]
        modelled = [r for r in registers if r != "x18"]                  # x18 is the platform's
        words = {self.rng.getrandbits(32) for _ in range(200000)}
        for way in ARM64_WAYS:
            for _ in range(120):
                w = way.value | sum((self.rng.choice((0, 1, 2, 3, 14, 15, 30, 31, self.rng.getrandbits(26))) & (1 << n) - 1) << at for at, n in way.fields.values())
                words |= {w} | {w ^ 1 << k for k in range(32)}
        done = 0
        for w in sorted(words):
            pos = self.rng.choice((0, 100, 900))
            got = self.ins(w, pos, 1)
            if not got: continue
            found = word.decode(ARM64_WAYS, w.to_bytes(4, "little"))
            self.assertIsNotNone(found, f"{w:08x} is not in the table")
            self.assertEqual(got % 16, 4)
            self.assertNotIn("x18", found[1].values())
            self.agree(got, *found, registers, registers, "sp", pos)
            done += 1
        print(f"\nAArch64: {len(words)} words, {done} taken, of {len(self.seen)} rows: {' '.join(sorted(self.seen))}")
        self.assertEqual(set(self.seen), ARM64_FORMS)
        few = lambda: self.rng.sample(modelled, 5)
        lines = [f"{op} {d}, {n}, {m}" for op in ("add", "sub", "and", "orr", "eor") for d in modelled for n in modelled for m in few()]
        lines += [f"{op} {d}, {n}" for op in ("mov", "cmp") for d in modelled for n in modelled] + [f"mov {d}, {n}" for d in modelled for n in (0, 1, 255, 65535)]
        lines += [f"{op} {d}, {n}, {v}" for op in ("add", "sub") for d in modelled for n in modelled for v in (0, 1, 4095)] + [f"cmp {n}, {v}" for n in modelled for v in (0, 1, 4095)]
        lines += [f"{op} {r}, [sp, {8 * k}]" for op in ("str", "ldr") for r in modelled for k in range(32)] + [f"{op} sp, sp, {16 * n}" for op in ("add", "sub") for n in range(1, 17)]
        lines += [f"csel {d}, {n}, {m}, {c}" for d in modelled for n in modelled for m in few() for c in "eq ne hs lo hi ls".split()]
        lines += [(0x54000000 | 5 << 5 | c).to_bytes(4, "little") for c in (0, 1, 2, 3, 8, 9)] + [w.to_bytes(4, "little") for w in (0x14000005, 0x94000000, 0xD65F03C0, 0xD503201F)]
        self.taken(A, lines)


if __name__ == "__main__":
    unittest.main(verbosity=2)
