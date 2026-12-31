#!/usr/bin/env python3
"""What the states of the Rust verifier claim is so of runs of the code.

`accord-verify-lean` has a theorem: at every instruction, what its state says is so of the machine. `accord-verify-rust` has none, so the same is tested here.
A statement's functions are run by `core/conc.py`, which was compared with processors, from inputs that meet their contracts. Then the Rust
verifier takes the statement and its proof, and everything that its states claim is compared with the runs (`verify2-rs/src/claims.rs`).

A run is given twice, the second time with other values for what is kept out of the trace: then the two must differ only where the verifier
has a mark. And of a function that it accepts, each run must end as the contract says.

The programs: one for each instruction of the two tables; one for each rule that these do not come to; and the same with one random change
in the statement or the proof. Of all of them both verifiers must say the same. And of what memory holds, false programs that are right but
for one thing."""
import functools, hashlib, itertools, os, random, re, shutil, subprocess, sys, tempfile, unittest
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
for folder in ("core", "lang", "proof-core"):
    sys.path.insert(0, str(HERE.parent / folder))
import conc, ode_audit, statement, table
from test_framed_output_loops import GOOD, _program, _statement_and_proof

LEAN = HERE / ".lake" / "build" / "bin" / "accord-verify-lean"
RUST = HERE / "verify2-rs" / "target" / "release" / "accord-verify-rust"
CARGO = shutil.which("cargo") or shutil.which("cargo", path=os.path.expanduser("~/.cargo/bin"))

X86 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
ARM = [f"x{i}" if i != 4 else "sp" for i in range(31)] + ["x4"]                  # each by its number in the verifiers
ARGS = {False: "rdi rsi rdx rcx r8 r9".split(), True: [f"x{i}" for i in range(8)]}
MOST = 4000                                                                       # instructions in a run
SP, CALLER = 0x70000000, 0x400000                                                  # the stack pointer at entry, and where the function returns to


@functools.cache
def rows(arm):
    return table.by_head(table.read(HERE.parent / "arm64/arm64.tab") if arm else table.read())


@functools.cache
def instruction(text, arm):
    """The row of an instruction as a statement has it, and what its letters stand for."""
    row, bind = table.find(rows(arm), table.parse_row(text))
    def value(k, v):
        if k in table.REGISTERS: return v.lstrip(".")
        return int(v, 0) if re.fullmatch(r"-?(0x[0-9a-fA-F]+|\d+)", v) else v     # (else the name of a called function)
    return row, {k: value(k, v) if isinstance(v, str) else v for k, v in bind.items()}


class Function:
    """What a statement says of a function: its code, its arguments, and what it requires."""
    def __init__(self, name):
        self.name, self.arm, self.code, self.args, self.lines = name, False, {}, [], []
        self.range, self.linpre, self.rbelow, self.hidden, self.stack = {}, [], [], set(), 0

    def _add_lin(self, row):
        c = row.get("", 0)
        vs = [(x, k) for x, k in row.items() if x != "" and k != 0]
        if len(vs) == 1:
            x, k = vs[0]
            lo, hi = self.range.get(x, (0, 1 << 64))
            self.range[x] = (max(lo, -(c // k)), hi) if k > 0 else (lo, min(hi, c // -k + 1))
        self.linpre.append([str(c), *[t for x, k in vs for t in (x, str(k))]])

    def _add_ask(self, e):
        def lin(t):
            if t[:1] == ["num"] and len(t) == 2: return {"": int(t[1], 0)}
            if t[:1] == ["name"] and len(t) == 2: return {t[1]: 1}
            if t[:1] == ["call"] and t[1:2] == ["len"] and len(t) == 3 and t[2][:1] == ["name"]:
                nm = t[2][1]
                for a_nm, kind, ln_tok in self.args:
                    if a_nm == nm and kind == "bytes":
                        return {"": int(ln_tok, 0)} if ln_tok.isdigit() else {ln_tok: 1}
            if t[:1] == ["bin"] and len(t) == 4:
                op = t[1]
                if op in ("+", "-"):
                    la, lb = lin(t[2]), lin(t[3])
                    if la is None or lb is None: return None
                    if op == "-":
                        self._add_lin({k: la.get(k, 0) - lb.get(k, 0) for k in la.keys() | lb.keys()})
                    sgn = 1 if op == "+" else -1
                    return {k: la.get(k, 0) + sgn * lb.get(k, 0) for k in la.keys() | lb.keys()}
                if op == "*":
                    if t[2][:1] == ["num"] and (lb := lin(t[3])) is not None:
                        m = int(t[2][1], 0)
                        return {k: m * v for k, v in lb.items()}
                    if t[3][:1] == ["num"] and (la := lin(t[2])) is not None:
                        m = int(t[3][1], 0)
                        return {k: m * v for k, v in la.items()}
            return None

        if e[:1] != ["bin"] or len(e) != 4: return
        _, op, lhs, rhs = e
        if op == "&&":
            self._add_ask(lhs); self._add_ask(rhs); return
        if op in ("<", "<=") and rhs[:1] == ["num"]:
            most = int(rhs[1], 0) + (op == "<=")
            if lhs[:1] == ["index"] and len(lhs) == 3 and lhs[1][:1] == ["name"] and lhs[2][:1] == ["num"]:
                self.rbelow.append((lhs[1][1], str(lhs[2][1]), "1", str(most))); return
            if lhs[:1] == ["call"] and len(lhs) == 4 and lhs[1] in (".u16", ".u32", ".u64") and lhs[2][:1] == ["name"] and lhs[3][:1] == ["num"]:
                sz = {".u16": "2", ".u32": "4", ".u64": "8"}[lhs[1]]
                self.rbelow.append((lhs[2][1], str(lhs[3][1]), sz, str(most))); return
        la, lb = lin(lhs), lin(rhs)
        if la is None or lb is None: return
        diff = {k: la.get(k, 0) - lb.get(k, 0) for k in la.keys() | lb.keys()}
        neg = {k: -v for k, v in diff.items()}
        if op == ">=": self._add_lin(diff)
        elif op == ">": self._add_lin({**diff, "": diff.get("", 0) - 1})
        elif op == "<=": self._add_lin(neg)
        elif op == "<": self._add_lin({**neg, "": neg.get("", 0) - 1})
        elif op == "==": self._add_lin(diff); self._add_lin(neg)

    def say(self, line):
        head, *rest = line.split()
        if head == "machine": self.arm = rest == ["arm64"]
        elif head == "i":
            at, after, *text = line.split(" ")[1:]
            self.code[int(at, 0)] = int(after, 0), " ".join(text[text[0].startswith("needs="):])
        elif head == "arg": self.args.append((rest[0], rest[1], rest[2] if rest[2:] else None))
        elif head == "ask":
            for form in statement.parse_forms(line.split(" ", 1)[1]):
                self._add_ask(form)
        elif head == "hidden": self.hidden.add(rest[0])
        elif head == "stack": self.stack = int(rest[0], 0)
        self.lines.append([head, *rest])

    def of(self, head):
        if head == "linpre": return self.linpre
        if head == "rbelow": return self.rbelow
        return [rest for h, *rest in self.lines if h == head]


def functions(statement):
    out = []
    for line in statement:
        if line.startswith("fn "): out.append(Function(line.split()[1]))
        elif out and line and not line.startswith(("def ", "assume ")): out[-1].say(line)
    return out


def numbers(fn, rng, given=None):
    """The arguments that are numbers, so that the contract's inequalities hold; `given`: these values, but for what is kept out of the trace
    (the length of an array never is)."""
    lengths = {k for _, kind, k in fn.args if kind == "bytes" and not k.isdigit()}
    for _ in range(300):
        out = {}
        for x, kind, _ in fn.args:
            if kind != "number": continue
            lo, hi = fn.range.get(x, (0, 1 << 64))
            if lo >= hi: return None
            small = min(hi, lo + 70)
            ways = [lambda: rng.randrange(lo, small)] if x in lengths else [lambda: rng.randrange(lo, small), lambda: rng.randrange(lo, small), lambda: rng.randrange(lo, hi),
                                                                         lambda: rng.choice((lo, hi - 1)), lambda: rng.randrange(lo, min(hi, lo + (1 << 32)))]
            out[x] = given[x] if given and (x not in fn.hidden or x in lengths) else rng.choice(ways)()
        ok = all(int(c, 0) + sum(int(k, 0) * out.get(x, 0) for x, k in zip(more[::2], more[1::2])) >= 0 for c, *more in fn.of("linpre")
                 if all(x in out for x in more[::2]))
        if ok: return out
    return None


def start(fn, rng, given=None):
    """(registers, memory, flags, vectors, numbers, places of the arrays) at entry, as the contract requires; or None. `given`: what another
    run has begun with. Then what the trace may depend on is the same, `Contract.traceAgree`, and nothing else is."""
    names = ARM if fn.arm else X86
    ns = numbers(fn, rng, given and given[4])
    if ns is None: return None
    regs = {r: rng.getrandbits(64) for r in names}
    where, mem, sp = dict(given[5]) if given else {}, {}, SP - (0 if fn.arm else 8)
    frame = fn.stack                                                                # `Contract.stackAt`
    for linear, (step, x, sub, div) in [(h == "stacklin", rest) for h, *rest in fn.lines if h in ("stacklin", "stackbits")]:
        units = max(ns[x] - int(sub, 0), 0) // int(div, 0)
        frame += int(step, 0) * (units if linear else units.bit_length())
    if frame > 1 << 20: return None                                                 # (`FRAME` in `claims.rs`)
    mem.update((sp - frame + k, rng.getrandbits(8)) for k in range(frame))
    order = next(iter(fn.of("argregs")), ARGS[fn.arm])
    at = 0x100000
    for (x, kind, k), r in zip(fn.args, order):
        if kind == "number": regs[r] = ns[x]; continue
        n = ns[k] if kind == "bytes" and not k.isdigit() else int(k, 0)
        step = max([int(a, 0) for y, a in fn.of("align") if y == x] + [1])
        if x not in where:
            where[x] = (at + 63) // 64 * 64 + rng.randrange(0, 4) * step
            where[x] = (where[x] + step - 1) // step * step
            at = where[x] + n + 64
        style = rng.randrange(4)
        body = bytearray(rng.getrandbits(8) if style else rng.choice((0, 1, 255)) for _ in range(n))
        for y, off, size, most in fn.of("rbelow"):
            if y == x: body[int(off, 0):int(off, 0) + int(size, 0)] = rng.randrange(int(most, 0)).to_bytes(int(size, 0), "little")
        if any(y == x and int.from_bytes(body[int(off, 0):int(off, 0) + int(size, 0)], "little") >= int(most, 0) for y, off, size, most in fn.of("rbelow")):
            return None                                                             # (two that overlap)
        same = given and x not in fn.hidden and kind != "out"
        for i in range(n): mem[where[x] + i] = given[1][where[x] + i] if same else body[i]
        regs[r] = where[x]
    regs[names[4]] = sp
    if fn.arm: regs["x30"] = CALLER
    else: mem.update((sp + k, b) for k, b in enumerate(CALLER.to_bytes(8, "little")))
    vec = {i: tuple(rng.getrandbits(32) for _ in range(16)) for i in range(32)}
    return regs, mem, (rng.randrange(2), rng.randrange(2)), vec, ns, where


def run(code, fn, first):
    """The lines of a run of `fn`: the machine before each of its own instructions, and when it has come back, with all that the run has shown
    of itself. What a called function does is one step. None: it is too long."""
    regs, mem, (zf, cf), vec, *_ = first
    s = conc.State(regs, vec, mem, zf, cf, {m: (0,) * 16 for m in range(8)})
    names, sp = (ARM, "sp") if fn.arm else (X86, "rsp")
    out, was, back, name, pc = [f"run {fn.name}"], {}, [], fn.name, 0
    changed, size, shown = set(mem), len(mem), hashlib.sha256()
    inside = True

    def moment():
        nonlocal was, changed
        out.append(f"at {pc} {s.zf} {s.cf}")
        now = {("r", k): f"{s.g[r]:x}" for k, r in enumerate(names)}
        now |= {("x", i): " ".join(w if w == table.UNKNOWN else f"{w:x}" for w in (s.x[i] if i < 32 else s.k[i - 32])) for i in range(40)}
        out.extend(f"{kind} {k} {v}" for (kind, k), v in now.items() if was.get((kind, k)) != v)
        was, begin, places = now, 0, sorted(changed)
        for k, a in enumerate(places):                                              # what was written to, in stretches
            if k + 1 == len(places) or places[k + 1] != a + 1:
                out.append(f"m {places[begin]:x} {bytes(s.mem[b] for b in places[begin:k + 1]).hex()}")
                begin = k + 1
        changed = set()

    for _ in range(MOST):
        if inside and not back: moment()
        after, text = code[name].code[pc]
        row, bind = instruction(text, fn.arm)
        s.to, s.called, s.returned, touched = None, None, False, []
        conc.run(row, bind, s, touched)
        shown.update(repr((name, pc, touched)).encode())
        changed |= {a + k for kind, a, n in touched if kind == "W" for k in range(n)}
        if s.called is not None:
            back.append((name, after))
            if fn.arm: s.g["x30"] = after
            else:
                s.g[sp] -= 8
                s.mem.update((s.g[sp] + k, b) for k, b in enumerate(after.to_bytes(8, "little")))
                changed |= {s.g[sp] + k for k in range(8)}
            name, pc = s.called, 0
        elif s.returned:
            to = s.g["x30"] if fn.arm else int.from_bytes(bytes(s.mem[s.g[sp] + k] for k in range(8)), "little")
            if to != (back[-1][1] if back else CALLER): raise conc.Fault("a return to another place")
            if not fn.arm: s.g[sp] += 8
            if not back:
                moment()
                return out + [f"end {shown.hexdigest()[:16]}"]
            name, pc = back.pop()
        elif isinstance(s.to, str): name, pc, inside = s.to, 0, inside and bool(back)    # a tail call: this function's own part ends
        else: pc = after if s.to is None else s.to
        if len(s.mem) != size: raise conc.Fault("memory that it was not given")
    return None


def runs(statement, seed, pairs=3):
    """The runs of all functions of a statement, as `claims.rs` reads them."""
    fns = functions(statement)
    code, out = {f.name: f for f in fns}, []
    for fn in fns:
        rng, made = random.Random(f"{seed} {fn.name}"), 0
        for _ in range(4 * pairs):
            if made == pairs: break
            one = start(fn, rng)
            other = one and start(fn, rng, one)
            if other is None: continue
            try: two = run(code, fn, one), run(code, fn, other)
            except (conc.Fault, KeyError) as why:                                    # (a program that is refused may do anything)
                out.append(f"fault {fn.name} {type(why).__name__}: {why}")
                continue
            if None in two: continue
            out += two[0] + two[1]
            made += 1
    return "".join(line + "\n" for line in out)


def judged(cases):
    """For each case (a statement, its proof, its runs; each a text): whether `accord-verify-lean` accepts it, whether `accord-verify-rust` does, and the
    first thing that the states of `accord-verify-rust` claim and that is not so of a run."""
    def accepts(n):
        r = subprocess.run([LEAN, "--statement", f"{folder}/{n}.statement", f"{folder}/{n}.proof"], capture_output=True, text=True)
        if r.returncode not in (0, 1): raise AssertionError(f"{LEAN.name} ended with {r.returncode}: {r.stdout}{r.stderr}\n{cases[n][0]}\n{cases[n][1]}")
        return r.returncode == 0
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(os.cpu_count()) as pool:
        for n, case in enumerate(cases):
            for what, text in zip(("statement", "proof", "runs"), case): Path(folder, f"{n}.{what}").write_text(text, encoding="utf-8")
        lean = pool.map(accepts, range(len(cases)))
        env = dict(os.environ, ODE_CLAIMS=folder, PATH=os.path.dirname(CARGO) + os.pathsep + os.environ["PATH"])
        r = subprocess.run([CARGO, "test", "--locked", "--offline", "--", "--nocapture"], cwd=HERE / "verify2-rs", env=env, capture_output=True, text=True)
        said = {int(n): (verdict, why) for verdict, n, why in re.findall(r"(?m)^(so|FALSE) (\d+) (.*)$", r.stdout)}
        lean = list(lean)
    if r.returncode != 0 or len(said) != len(cases): raise AssertionError(r.stdout[-3000:] + r.stderr[-3000:])
    out = []
    for n, accepts in enumerate(lean):
        verdict, why = said[n]
        out.append((accepts, not re.search(r"\bnot (shown|read)\b", why), why if verdict == "FALSE" else None))
    return out


# ---- Programs for every row of a table: a few instructions picked at random, and then the one that the row is about

HELD = {False: "rax r8 r9 r10 r11".split(), True: "x8 x9 x10 x11 x13 x14 x15".split()}          # registers that hold numbers
AT = {False: "rdi rsi rdx rcx".split(), True: "x0 x1 x2 x3".split()}                             # words to read, words to write, bytes to read, bytes to write
ARRAYS = ["arg a0 bytes 256", "arg a1 out 256", "arg a2 bytes 64", "arg a3 out 64", "align a0 64", "align a1 64"]
FRAME, FRAME_AT = {False: 328, True: 320}, "x12"                                                    # its size; the register that holds where it is, on AArch64
WRAPS = re.compile(r"add64|sub64|mul64|shl64")
NOT_HERE = {"call", "ret", "syscall", "bl", "svc0", "add_sp", "sub_sp"}                           # (in every program, or in others; the system: `exec.rs`)


@functools.cache
def _others(arm):
    """How the two comparisons of a table with a processor pick an instance of a row, and the feature that a row needs."""
    import importlib.util
    folder = HERE.parent / ("arm64" if arm else "core")
    sys.path.append(str(folder))
    spec = importlib.util.spec_from_file_location(f"cross_{folder.name}", folder / "cross.py")
    cross = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cross)
    way = __import__("word").Way if arm else __import__("encode").Way
    return cross, {r.name: way(r, r.bytes[0]).need for r in table.read(HERE.parent / "arm64/arm64.tab" if arm else HERE.parent / "core/x86.tab")}


def _memory(effect):
    """(name, stored or loaded) of each access to memory in an effect."""
    def loads(e): return ([(e[1], False)] if e[1] in table.SIZES else []) + [x for a in e[2] for x in loads(a)] if e[0] == "call" else []
    out = []
    for st in effect:
        if st[0] == "set": out += loads(st[2]) + ([(st[1][1], True)] if st[1][0] == "call" else [])
        elif st[0] == "touch": out.append(("mem8", False))
    return out


class Lines:
    """A program that is being written: its instructions, each a row and what its letters are."""
    def __init__(self, arm, rng, arrays=ARRAYS):
        self.arm, self.rng, self.out, self.pushed, self.arrays = arm, rng, [], 0, arrays
        self.row = {r.name: r for rs in rows(arm).values() for r in rs}
        a, s = HELD[arm], AT[arm]
        if arm:
            self.put("sub_sp", I=FRAME[arm]); self.put("add_of_sp", D=FRAME_AT, I=0)
            for k, r in enumerate(a[:4]): self.put("ldr64", D=r, B=s[0], N=8 * rng.randrange(32))
            self.put("ldr32", D=a[4], B=s[0], N=4 * rng.randrange(64)); self.put("ldrb", D=a[5], B=s[2], N=rng.randrange(64)); self.put("mov_ri", D=a[6], I=rng.getrandbits(16))
            for x in range(6): self.put("ldr128", X=x, B=s[0], N=16 * rng.randrange(16))
            for k in range(4): self.put("str64", S=a[k], B=FRAME_AT, N=8 * k)
            self.put("strb", S=a[5], B=FRAME_AT, N=48); self.put("str128", X=0, B=FRAME_AT, N=64); self.put("str128", X=1, B=FRAME_AT, N=80)
        else:
            self.put("sub64_ri", D="rsp", I=FRAME[arm])
            for k, r in enumerate(a[:2]): self.put("mov64_rm", D=r, B=s[0], N=8 * rng.randrange(32))
            self.put("mov32_rm", D=a[2], B=s[0], N=4 * rng.randrange(64)); self.put("movzx8_rm", D=a[3], B=s[2], N=rng.randrange(64)); self.put("mov64_ri", D=a[4], I=rng.getrandbits(40))
            for x in range(5): self.put("loadu128", X=x, B=s[0], N=16 * rng.randrange(16))
            for x in range(16, 20): self.put("load512", X=x, B=s[0], N=64 * rng.randrange(4))
            for k in range(4): self.put("mov64_mr", B="rsp", N=8 * k, S=a[k])
            self.put("mov8_mr", B="rsp", N=48, S=a[3]); self.put("storeu128", B="rsp", N=64, X=0); self.put("store512", B="rsp", N=128, X=16)
        self.set_up = len(self.out)

    def put(self, name, **bind):
        self.out.append((self.row[name], bind))

    def pick(self, row):
        """An instance of the row, with what it needs before it: arrays and frame where it reads and writes, flags that are known."""
        arm, rng = self.arm, self.rng
        cross, _ = _others(arm)
        bind, reads = dict(cross.instance(row, rng)[0]), {n for st in row.effect for n in re.findall(r"\b(?:zf|cf|nzf|ncf|hi|nhi)\b", str(st[2] if st[0] in ("set", "jump") else ""))}
        text = " ".join(table.tokens(row.row))
        for h in "DSP":
            if h in bind: bind[h] = rng.choice(HELD[arm])
        wide = "zmm" in row.asm
        for h in table.VECTORS:
            if h in bind: bind[h] = rng.randrange(16, 20) if wide else rng.randrange(5)
        if "M" in bind and row.name != "pcmpud512": self.put("pcmpud512", M=bind["M"], X=17, Y=rng.randrange(16, 20))
        if row.name == "pshufb128":                                                      # (the verifiers follow a shuffle that turns each word by whole bytes)
            k = rng.choice((1, 2, 3)); order = bytes(4 * w + (i + k) % 4 for w in range(4) for i in range(4))
            for part, x in ((order[:8], 5), (order[8:], 6)):
                self.put("mov64_ri", D="r10", I=int.from_bytes(part, "little")); self.put("movq128", X=x, S="r10")
            self.put("unpcklqdq", X=5, Y=5, Z=6); bind["Z"] = 5
        if row.name == "pblendw128": bind["I"] = sum(3 << 2 * k for k in range(4) if rng.randrange(2))      # (and a blend of whole words)
        for name, stored in _memory(row.effect)[:1]:
            n = table.SIZES[name]
            total = 32 if row.name == "stnp128" else 16 if row.name == "stnp64" else n
            place = AT[arm][(1 if stored else 0) if n > 1 else (3 if stored else 2)] if rng.randrange(2) or "a" in name[3:] or wide and stored and rng.randrange(2) else None
            size, step = (256 if n > 1 else 64), (n if "a" in name[3:] else 4 if n >= 4 and not arm else n)
            if place is None:                                                              # the frame: where a number, a byte, words are
                base = {1: 48, 2: 2 * rng.randrange(16), 4: 64, 8: 8 * rng.randrange(4), 16: 64 + 16 * rng.randrange(2), 64: 128}[n]
                base = base if not stored else step * rng.randrange((FRAME[arm] - total) // step)
                place, at = (FRAME_AT if arm else "rsp"), base + self.pushed
            else: at = step * rng.randrange((size - total) // step + 1) if "N" in bind or not arm else 0
            if "B" in bind: bind["B"] = place
            elif arm and place != FRAME_AT: return None
            if "N" in bind: bind["N"] = at
            elif arm and at: return None
            if re.search(r"\[B64 \+ S64", row.asm):                                       # an index: a number that is known
                k = 4 * rng.randrange(at // 4 + 1)
                self.put("mov32_ri", D=bind["S"], I=k); bind["N"] = at - k
        if "B" in bind and not _memory(row.effect): bind["B"] = rng.choice(AT[arm] + HELD[arm][:2])      # (`lea`)
        if reads and row.name[:1] != ".":
            a, b = rng.sample(HELD[arm], 2)
            self.put("cmp_rr", S=a, P=b) if arm else self.put("cmp64_rr", D=a, S=b)
        if row.name == "pop" and not self.pushed: self.put("push", P=HELD[arm][0]); self.pushed += 8
        self.out.append((row, bind))
        if row.name in ("push", "pop"): self.pushed += 8 if row.name == "push" else -8
        if any(st[0] == "jump" for st in row.effect):                                    # over one instruction
            bind["I"] = len(self.out) + 1
            a = HELD[arm]
            self.put("add_rri", D=a[0], S=a[1], I=1) if arm else self.put("mov64_rr", D=a[0], S=a[1])
        return bind

    def statement(self):
        arm = self.arm
        for _ in range(self.pushed // 8): self.put("pop", P=HELD[arm][1])
        self.put("add_sp", I=FRAME[arm]) if arm else self.put("add64_ri", D="rsp", I=FRAME[arm])
        self.put("ret")
        needs, lines, wraps = _others(arm)[1], [], []
        for k, (row, bind) in enumerate(self.out):
            bind = {**bind, "I": 4 * bind["I"]} if any(st[0] == "jump" for st in row.effect) else bind
            def one(m):
                t = m.group(0)
                if t[:1] == "." and t[1:] in table.REGISTERS and t[1:] in bind: return "." + bind[t[1:]]
                return str(bind[t]) if t in bind and t not in table.REGISTERS else t
            need = needs[row.name]
            lines.append(f"i {4 * k} {4 * k + 4} " + (f"needs={need} " if need else "") + re.sub(r"[^\s()]+", one, row.row))
            if WRAPS.search(row.text): wraps.append(f"wrap +{4 * k:#x}")
        have = {needs[row.name] for row, _ in self.out} - {None}
        return ["fn f"] + ["machine arm64"] * arm + lines + self.arrays + [f"needs {w}" for w in sorted(have)] + ["stack 512"], "\n".join(wraps)


def proved(statement, sites):
    """The proof that the prover finds that this function does nothing that it may not; none where a rule takes no such instruction."""
    import prove, ode
    with tempfile.TemporaryDirectory() as folder:
        s, p = os.path.join(folder, "s"), os.path.join(folder, "p")
        prove.write_records(s, statement)
        try: return prove._prove_one_function("f", sites, s, p, [], (), prove.EFFORTS, ode.Spec(""), prove.REGISTERS_ARM if "machine arm64" in statement else prove.REGISTERS)[0]
        except SystemExit as stop: return str(stop)


def of_row(job):
    """Programs for a row: (its name, the statements with their proofs, why the last one was none)."""
    arm, name, count = job
    rng, out, why = random.Random(f"{arm} {name}"), [], ""
    row = next(r for rs in rows(arm).values() for r in rs if r.name == name)
    easy = [r for rs in rows(arm).values() for r in rs if r.name not in NOT_HERE and not any(st[0] in ("jump", "nothing", "touch") for st in r.effect) and "select" not in r.text]
    for _ in range(40):
        if len(out) == count: break
        lines = Lines(arm, rng)
        if any(lines.pick(r) is None for r in [rng.choice(easy) for _ in range(rng.randrange(3))] + [row]): continue
        text, sites = lines.statement()
        proof = proved(text, sites)
        if isinstance(proof, str): why = proof; continue
        out.append((text, proof))
    return name, out, why


# ---- Programs that write and read memory at places close together, in all sizes, so that a store lies over a part of an older one

def of_memory(job):
    """Such a program: its statement and proof. What it reads of the array given only to read, or the bytes, must not show in the trace."""
    arm, n = job
    rng = random.Random(f"memory {arm} {n}")
    cross, needs = _others(arm)
    of_size = {(size, stored): [r for rs in rows(arm).values() for r in rs if r.effect[0][0] == "set" and {"B", "N"} <= set(table.tokens(r.row)) and "S64 +" not in r.asm
                                and [(name, st) for name, st in _memory(r.effect)] == [(f"mem{8 * size}", stored)] and "cmp" not in r.name]
               for size in (1, 2, 4, 8, 16) for stored in (False, True)}
    for _ in range(40):
        lines = Lines(arm, rng, [a.replace("a1 out", "a1 inout") for a in ARRAYS] + [f"hidden {rng.choice(('a0', 'a2'))}"])
        place, base = (FRAME_AT if arm else "rsp", rng.choice((0, 64))) if rng.randrange(2) else (AT[arm][1], 0)
        for k in range(16):
            size = rng.choice((1, 2, 4, 8, 16))
            row = rng.choice(of_size[size, rng.randrange(5) < 2])
            bind = dict(cross.instance(row, rng)[0], B=place, N=base + (size if arm else min(size, 4)) * rng.randrange((32 - size) // (size if arm else min(size, 4)) + 1))
            for h in "DS": bind.update({h: rng.choice(HELD[arm])} if h in bind else {})
            for h in table.VECTORS: bind.update({h: rng.randrange(5)} if h in bind else {})
            lines.put(row.name, **bind)
        text, sites = lines.statement()
        proof = proved(text, sites)
        if not isinstance(proof, str): return text, proof
    raise AssertionError(f"no program of memory: {proof}")


# ---- Programs that come to one rule each

HELPERS = """
record Pair { x: u64 in 0..16, y: u64 in 0..16 }
record Tag { n: u64, t: u64 in 0..100 }
record Mark { n: u8 in 0..10, u: u8 in 0..20, v: u8 in 0..30 }
record Sums { n: u64, sum: u64 }
record Fill { len: u64 in 0..65, seen: u64 }
record Less { len: u64 in 0..64, seen: u64 }
record Wide { len: u64, seen: u64 }
spec fn as_x(v: u64) -> u64 { v % 16 }
spec fn nth(j: nat, k: nat) -> nat { 3 * j + k }
spec fn rest(n: nat, k: nat) -> nat decreases k { if k == 0 { n } else { rest(n, k - 1) / 16 } }
spec fn digit(j: nat, n: nat) -> u8 { rest(n, 7 - j) % 16 }
spec fn flip(a: [4]u32) -> [4]u32 { [a[i] ^ 1 for i in 0..4] }
spec fn head(a: []u8) -> nat { a[0] }
spec fn put_head(a: []u8, s: [8]u8) -> [8]u8 { s with [0: a[0]] }
spec fn put_low(s: [8]u8, k: u64) -> [8]u8 { s with [0: k % 256] }
spec fn first8(a: []u8) -> [8]u8 { [a[i] for i in 0..8] }
spec fn padded(a: []u8) -> [8]u8 { [if i < 4 { a[i] } else { 0 } for i in 0..8] }
spec fn nought(a: []u8) -> nat { let t = first8(a)
  0 * t[0] }
spec fn ones(a: [8]u8, n: nat) -> [8]u8 decreases n { if n == 0 { a } else { ones(a, n - 1) with [n - 1: 1] } }
spec fn big(j: nat, k: nat) -> nat { 1000 * (3 * j + k) }
spec fn remainders(k: nat) -> [16]u8 { [(k + i) % 256 for i in 0..16] }
spec fn sum(a: []u8, i: nat, acc: nat) -> nat decreases a.len - i { if i >= a.len { acc } else { sum(a, i + 1, acc + a[i]) } }
spec fn sum4(a: [4]u8, i: nat, acc: nat) -> nat decreases 4 - i { if i >= 4 { acc } else { sum4(a, i + 1, acc + a[i]) } }
spec fn four_of(x: u64, k: u64) -> [4]u8 { if x == 0 { [1, 2, 3, 4] } else { let a = k % 256
  [a, 4, 5, 6] } }
spec fn same(a: [8]u8) -> [8]u8 { a }
spec fn shifted(a: []u8, k: u64) -> [2]u32 { let b = a[1..a.len]
  let c = a[0..8]
  [u32(b[k]), u32(c[k])] }
spec fn words_of_part(a: []u8) -> [2]u32 { let b = a[4..a.len]
  words(b[0..8]) }
spec fn either_of(a: [4]u16, k: u64) -> [4]u16 { if k == 0 { a } else { if k == 1 { [1, 2, 3, 4] } else { [u16(a[3 - j]) for j in 0..4] } } }
spec fn crossed(l: [2]u8, x: u64) -> [2]u8 { [l[1], u8((l[0] + x) % 256)] }
spec fn crossed_words(l: [2]u32) -> [2]u32 { [l[1] ^ 1, l[0] +% l[1]] }
spec fn first_two(l: [4]u8) -> [2]u8 { [l[0], l[1]] }
spec fn middle(a: [8]u8) -> [2]u8 { let t = [a[4], a[5], a[6], a[7]]
  first_two(t) }
spec fn digits() -> [5]u8 { [3, 1, 4, 1, 5] }
spec fn masked(a: [8]u8, k: u8) -> [8]u8 { [a[j] ^ k for j in 0..8] }
spec fn rolled8(a: [8]u8) -> [8]u8 { [a[7 - j] ^ 1 for j in 0..8] }
spec fn rolled_end(a: [8]u8) -> [4]u8 {
    let r = rolled8(a)
    r[4..8]
}
spec fn turned_round(a: [4]u8) -> [4]u8 { [a[3 - j] for j in 0..4] }
spec fn turned_often(a: [4]u8, n: nat) -> [4]u8 decreases n { if n == 0 { a } else { turned_round(turned_often(a, n - 1)) } }
spec fn stir(x: u32, y: u32) -> u32 { let s = x +% y
  s ^ (s >>> 7) }
spec fn stirred(a: [8]u32, b: [8]u32) -> [8]u32 { [stir(a[i], b[i]) for i in 0..8] }
spec fn sum32(a: [8]u32, i: nat, acc: nat) -> nat decreases 8 - i { if i >= 8 { acc } else { sum32(a, i + 1, acc + a[i]) } }
spec fn swapped(a: [4]u32) -> [4]u32 { a with [1: a[0] ^ a[1], 3: 7] }
spec fn inner(a: [8]u32) -> [4]u32 { let b = a[2..8]
  let c = b[1..5]
  [c[i] +% 1 for i in 0..4] }
spec fn part_of_part(a: []u8) -> [4]u32 { let b = a[4..a.len]
  words(b[0..16]) }
spec fn lengths(a: []u8, w: [4]u32) -> [4]u32 { let b = a[1..a.len]
  [u32(a.len), u32(b.len), u32(w.len), u32(a[0..8].len)] }
spec fn lens(a: []u8) -> [4]u32 { [u32(a.len) for i in 0..4] }
spec fn high_of(j: nat, k: nat) -> nat { 2147483648 + 3 * j + k }
spec fn high_mod32(j: nat, k: nat) -> u32 { high_of(j, k) % 4294967296 }
spec fn high_mod31(j: nat, k: nat) -> u32 { high_of(j, k) % 2147483648 }

fn make_pair(out o: Pair, v: u64 in 0..16)
    ensures o.x == as_x(v), o.y == v
{ o.x := v
  o.y := v }
fn read_pair(p: Pair) -> u64
    ensures result == p.x + p.y
{ return p.x + p.y }
fn do_flip(out o: [4]u32, a: [4]u32)
    ensures o == flip(a)
{ unroll i in 0..4 { o[i] := a[i] ^ 1 } }
spec fn cycled(b: [4]u32, r: u32) -> [4]u32 { [b[1] ^ r, b[2], b[3], b[0]] }
fn choose(x: u32, y: u32, z: u32) -> u32
    ensures result == (x & y) ^ (~x & z)
{ return (x & y) ^ (~x & z) }
fn cycle_by(mut b: [4]u32, r: u32)
    ensures b == cycled(old(b), r)
{ let x = b[0]
  b[0] := b[1] ^ r
  b[1] := b[2]
  b[2] := b[3]
  b[3] := x }
fn cycle_into(out o: [4]u32, a: [4]u32, r: u32)
    ensures o == cycled(a, r)
{ o[0] := a[1] ^ r
  o[1] := a[2]
  o[2] := a[3]
  o[3] := a[0] }
fn flip_it(mut o: [4]u32)
    ensures o == flip(old(o))
{ unroll i in 0..4 { o[i] := o[i] ^ 1 } }
fn first(a: []vartime u8) -> vartime u64
    requires a.len >= 1, a.len < 100
    ensures result == head(a)
{ return a[0] }
fn first_to(mut s: [8]vartime u8, a: []vartime u8)
    requires a.len >= 1, a.len < 100
    ensures s == put_head(a, old(s))
{ s[0] := a[0] }
fn low_to(mut s: [8]vartime u8, k: vartime u64)
    ensures s == put_low(old(s), k)
{ s[0] := k & 255 }
fn total(a: []vartime u8) -> vartime u64
    requires a.len <= 100
    ensures result == sum(a, 0, 0)
{ var acc: u64 := 0
  for i in 0..a.len invariant sum(a, 0, 0) == sum(a, i, acc), acc <= 255 * i { acc := acc + a[i] }
  return acc }
fn ends(a: [16]vartime u8) -> vartime u64
    ensures result == a[0] + a[15]
{ return a[0] + a[15] }
fn ends8(a: []vartime u8, n: vartime u64) -> vartime u64
    requires a.len == n, n == 8
    ensures result == a[0] + a[7]
{ return a[0] + a[7] }
fn four(out o: [4]u8, x: vartime u64, k: u64)
    ensures o == four_of(x, k)
{ if x == 0 { o[0] := 1
    o[1] := 2
    o[2] := 3
    o[3] := 4 }
  else { o[0] := k & 255
    o[1] := 4
    o[2] := 5
    o[3] := 6 } }
fn bytes(out o: [16]u8, k: vartime u64 in 0..100)
    ensures o == [nth(i, k) for i in 0..16]
{ for i in 0..16 invariant o[0..i] == [nth(j, k) for j in 0..16][0..i] { o[i] := (3 * i + k) } }
fn eight(out o: [8]u32, k: vartime u64 in 0..100)
    ensures o == [nth(i, k) for i in 0..8]
{ for i in 0..8 invariant o[0..i] == [nth(j, k) for j in 0..8][0..i] { o[i] := (3 * i + k) } }
fn large(out o: [8]u32, k: vartime u64 in 0..100)
    ensures o == [big(i, k) for i in 0..8]
{ for i in 0..8 invariant o[0..i] == [big(j, k) for j in 0..8][0..i] { o[i] := (3 * i + k) * 1000 } }
fn high(out o: [8]u32, k: vartime u64 in 0..100)
    ensures o == [high_of(i, k) for i in 0..8]
{ for i in 0..8 invariant o[0..i] == [high_of(j, k) for j in 0..8][0..i] { o[i] := 2147483648 + 3 * i + k } }
fn fill_lens(out o: [4]u32, a: []vartime u8)
    requires a.len < 100
    ensures o == lens(a)
{ unroll i in 0..4 { o[i] := a.len } }
fn one_of(a: [8]vartime u32, i: vartime u64 in 0..8) -> vartime u64
    ensures result == a[i]
{ return a[i] }
fn put2(out o: [2]u8, a: u8, b: u8)
    ensures o == [a, b]
{ o[0] := a
  o[1] := b }
fn put_by_place(out o: [2]u8, a: u8, b: u8)
    ensures o == [if i == 0 { a } else { b } for i in 0..2]
{ o[0] := a
  o[1] := b }
spec fn numbered(base: nat) -> [32]u8 { le_bytes(8, [base + j for j in 0..4]) }
spec fn sum_upto(a: [4]u32, n: nat) -> u32 decreases n { if n == 0 { 0 } else { sum_upto(a, n - 1) +% a[n - 1] } }
spec fn lowered(k: nat, n: nat) -> nat decreases n { if n == 0 { k } else { let m = lowered(k, n - 1)
  if m > 1 { m - 1 } else { m } } }
record Tally { s: u32, n: u8 }
spec fn sum_of(a: [4]u32) -> u32 { a[0] +% a[1] +% a[2] +% a[3] }
spec fn counted(k: u32) -> [4]u32 { [k +% j for j in 0..4] }
spec fn word_of(a: [4]u32, i: nat) -> u32 { a[i] }
fn count4(out o: [4]u32, k: u32)
    ensures o == counted(k)
{ unroll i in 0..4 { o[i] := k +% i } }
fn add4(a: [4]u32) -> u32
    ensures result == sum_of(a)
{ return a[0] +% a[1] +% a[2] +% a[3] }
fn put_words(out o: [4]u32, a: u32, b: u32)
    ensures o == [a, b, 3, a]
{ o[0] := a
  o[1] := b
  o[2] := 3
  o[3] := a }
fn copy8(out o: [8]u8, a: [8]u8)
    ensures o == a
{ o.u64(0) := a.u64(0) }
fn over8(mut b: [8]u8, a: [8]u8)
    ensures b == a
{ b.u64(0) := a.u64(0) }
fn copy4(out o: [4]u8, a: [4]u8)
    ensures o == a
{ o.u32(0) := a.u32(0) }
spec fn either_way(b: [8]u8, k: u8) -> [8]u8 { if k == 0 { [b[j] ^ 1 for j in 0..8] } else { b with [0: k] } }
spec fn mixed(a: [4]u32, k: [4]u32) -> [4]u32 { [a[1] ^ k[0], a[2] +% k[1], a[3], a[0]] }
spec fn mixed_often(a: [4]u32, k: [4]u32, n: nat) -> [4]u32 decreases n { if n == 0 { a } else { mixed(mixed_often(a, k, n - 1), k) } }
fn mix4(mut b: [4]u32, k: [4]u32)
    ensures b == mixed(old(b), k)
{ let x = b[0]
  b[0] := b[1] ^ k[0]
  b[1] := b[2] +% k[1]
  b[2] := b[3]
  b[3] := x }
fn turn4(mut b: [4]u8)
    ensures b == turned_round(old(b))
{ let x = b[0]
  let y = b[1]
  b[0] := b[3]
  b[1] := b[2]
  b[2] := y
  b[3] := x }
fn fill8(out o: [8]u8, c: u8)
    ensures o == [c for j in 0..8]
{ unroll i in 0..8 { o[i] := c } }
fn begun(out b: Fill, n: u64 in 0..65)
    ensures b.len == n, b.seen == 0
{ b.len := n
  b.seen := 0 }
fn emptied(mut b: Fill)
    ensures b.len == 0, b.seen == old(b).seen
{ b.len := 0 }
fn filled(b: Fill) -> u64 in 0..65
    ensures result == b.len
{ return b.len }
fn mark(out o: Mark, a: u8 in 0..10)
    ensures o.n == a, o.u == 3, o.v == 4
{ o.n := a
  o.u := 3
  o.v := 4 }
fn mark_rest(out o: Mark, n: u64 in 0..10, k: vartime u64 in 0..20)
    ensures o.n == rest(n, k), o.u == 3, o.v == 4
{ var v: u64 := n
  for i in 0..k invariant v == rest(n, i), v <= 9 { v := v >> 4 }
  o.n := v
  o.u := 3
  o.v := 4 }
spec fn fixed4() -> [4]u8 { [3, 1, 4, 1] }
fn read_mark(x: Mark) -> u64
    ensures result == x.n + x.u + x.v
{ return x.n + x.u + x.v }
fn pick_byte(a: [8]vartime u8, i: vartime u64 in 0..8) -> vartime u64
    ensures result == a[i]
{ return a[i] }
fn fill_by(out o: [8]u8, k: vartime u64 in 0..100)
    ensures o == [nth(i, k) for i in 0..8]
{ for i in 0..8 invariant o[0..i] == [nth(j, k) for j in 0..8][0..i] { o[i] := 3 * i + k } }
fn fill_u16(out o: [4]u16, a: u16, b: u16)
    ensures o == [a, b, 3, a]
{ o[0] := a
  o[1] := b
  o[2] := 3
  o[3] := a }
fn fill_u32(out o: [4]u32, k: u32)
    ensures o == [k +% j for j in 0..4]
{ unroll i in 0..4 { o[i] := k +% i } }
fn inc2(out o: [2]u32, x: u32)
    ensures o == [x +% 1, x]
{ o[0] := x +% 1
  o[1] := x }
""" + "".join(f"""spec fn passed{w}(a: [4]u{w}) -> [4]u{w} {{ [a[1], a[2], a[3], a[0] ^ a[1]] }}
spec fn passed_often{w}(a: [4]u{w}, n: nat) -> [4]u{w} decreases n {{ if n == 0 {{ a }} else {{ passed{w}(passed_often{w}(a, n - 1)) }} }}
spec fn sevens{w}(a: [8]u{w}, n: nat) -> [8]u{w} decreases n {{ if n == 0 {{ a }} else {{ sevens{w}(a, n - 1) with [n - 1: 7] }} }}
spec fn with_seven{w}(a: [8]u{w}, i: nat) -> [8]u{w} {{ a with [i: 7] }}
fn put_seven{w}(mut a: [8]u{w}, i: vartime u64 in 0..8)
    ensures a == with_seven{w}(old(a), i)
{{ a[i] := 7 }}
""" for w in (8, 16, 64)) + """
spec fn two16(a: [16]u64) -> [16]u64 {
    let b0 = a[0] +% a[1]
    let b1 = a[1] +% a[2]
    let b2 = a[2] +% a[3]
    let b3 = a[3] +% a[4]
    let b4 = a[4] +% a[5]
    let b5 = a[5] +% a[6]
    let b6 = a[6] +% a[7]
    let b7 = a[7] +% a[8]
    let b8 = a[8] +% a[9]
    let b9 = a[9] +% a[10]
    let b10 = a[10] +% a[11]
    let b11 = a[11] +% a[12]
    let b12 = a[12] +% a[13]
    let b13 = a[13] +% a[14]
    let b14 = a[14] +% a[15]
    let b15 = a[15] +% a[0]
    [b0 ^ b1, b1 ^ b2, b2 ^ b3, b3 ^ b4, b4 ^ b5, b5 ^ b6, b6 ^ b7, b7 ^ b8,
     b8 ^ b9, b9 ^ b10, b10 ^ b11, b11 ^ b12, b12 ^ b13, b13 ^ b14, b14 ^ b15, b15 ^ b0]
}
spec fn g64(q: [4]u64, x: u64, y: u64) -> [4]u64 {
    let a1 = q[0] +% q[1] +% x
    let d1 = q[3] ^ a1
    let c1 = q[2] +% d1
    let b1 = q[1] ^ c1
    let a2 = a1 +% b1 +% y
    let d2 = d1 ^ a2
    let c2 = c1 +% d2
    let b2 = b1 ^ c2
    [a2, b2, c2, d2]
}
spec fn round64(v: [16]u64, m: [16]u64) -> [16]u64 {
    let c0 = g64([v[0], v[4], v[8],  v[12]], m[0],  m[1])
    let c1 = g64([v[1], v[5], v[9],  v[13]], m[2],  m[3])
    let c2 = g64([v[2], v[6], v[10], v[14]], m[4],  m[5])
    let c3 = g64([v[3], v[7], v[11], v[15]], m[6],  m[7])
    let d0 = g64([c0[0], c1[1], c2[2], c3[3]], m[8],  m[9])
    let d1 = g64([c1[0], c2[1], c3[2], c0[3]], m[10], m[11])
    let d2 = g64([c2[0], c3[1], c0[2], c1[3]], m[12], m[13])
    let d3 = g64([c3[0], c0[1], c1[2], c2[3]], m[14], m[15])
    [d0[0], d1[0], d2[0], d3[0], d3[1], d0[1], d1[1], d2[1], d2[2], d3[2], d0[2], d1[2], d1[3], d2[3], d3[3], d0[3]]
}
spec fn rounds64(v: [16]u64, m: [16]u64, n: nat) -> [16]u64 decreases n { if n == 0 { v } else { round64(rounds64(v, m, n - 1), m) } }
record Tag4 { t: u8 in 0..10, u: u8 in 0..20, v: u8 in 0..30, w: u8 in 0..40 }
fn sum_tag4(x: Tag4) -> u64 ensures result == x.t + x.u + x.v + x.w { return x.t + x.u + x.v + x.w }
record TagMix { t: u8 in 0..10, u: u8 in 0..20, n: u64 in 0..1000 }
fn sum_tagmix(x: TagMix) -> u64 ensures result == x.t + x.u + x.n { return x.t + x.u + x.n }
fn read_words_u64(a: [4]u32) -> u64 ensures result == u64(a[0]) + u64(a[3]) { return u64(a[0]) + u64(a[3]) }
record Head { n: u64, a: u32, b: u32 }
spec fn head_words(h: Head) -> [4]u32 { [u32(u64(h.n)), u32(u64(h.n) >> 32), h.a, h.b ^ 1] }
fn put_head_words(out o: [4]u32, h: Head) ensures o == head_words(h)
{ o[0] := u32(h.n)
  o[1] := u32(h.n >> 32)
  o[2] := h.a
  o[3] := h.b ^ 1 }
spec fn clamp_pair(x: u64) -> [2]u8 { let v = if x < 100 { x } else { 99 }; [u8(v), 1] }
fn do_clamp_pair(out o: [2]u8, x: u64) ensures o == clamp_pair(x) { o[0] := u8(select(x < 100, x, 99)); o[1] := 1 }
spec fn bit_pair(x: u64) -> [2]u8 { [if x < 10 { 1 } else { 0 }, 2] }
fn do_bit_pair(out o: [2]u8, x: u64) ensures o == bit_pair(x) { o[0] := u8(select(x < 10, 1, 0)); o[1] := 2 }
spec fn b2g(q: [4]u64, x: u64, y: u64) -> [4]u64 {
    let a1 = q[0] +% q[1] +% x
    let d1 = (q[3] ^ a1) >>> 32
    let c1 = q[2] +% d1
    let b1 = (q[1] ^ c1) >>> 24
    let a2 = a1 +% b1 +% y
    let d2 = (d1 ^ a2) >>> 16
    let c2 = c1 +% d2
    let b2 = (b1 ^ c2) >>> 63
    [a2, b2, c2, d2]
}
spec fn sum_slice4(a: []u8) -> u64 { if a.len >= 4 { a[0] + a[1] + a[2] + a[3] } else { 0 } }
fn call_sum_slice4(a: []u8) -> u64 requires a.len == 4 ensures result == sum_slice4(a) { return a[0] + a[1] + a[2] + a[3] }
spec fn choose_rec(a: [4]u8, k: nat) -> [4]u8 { if k == 0 { turned_often(a, 1) } else { turned_often(a, 2) } }
spec fn copy_lit4(h: [4]u8) -> [4]u8 { [h[0], h[1], h[2], h[3]] }
spec fn chosen_lit4(a: [4]u8, k: nat) -> [4]u8 { copy_lit4(choose_rec(a, k)) }
fn do_turned_n(out o: [4]u8, a: [4]u8, n: vartime u64 in 0..8) ensures o == turned_often(a, n) {
    var t: [4]u8
    unroll i in 0..4 { t[i] := a[i] }
    for i in 0..n invariant t == turned_often(a, i) { turn4(t) }
    copy4(out o, t)
}
fn half4(out o: [2]u8, b: [4]u8, off: vartime u64 in 0..3) ensures o == b[off..off + 2] {
    for i in 0..2 invariant o[0..i] == b[off..off + 2][0..i] { o[i] := b[off + i] }
}
fn do_choose_rec(out o: [4]u8, a: [4]u8, k: vartime u64) ensures o == choose_rec(a, k) {
    if k == 0 { do_turned_n(out o, a, 1) } else { do_turned_n(out o, a, 2) }
}
fn do_copy_lit4(out o: [4]u8, h: [4]u8) ensures o == copy_lit4(h) {
    o[0] := h[0]
    o[1] := h[1]
    o[2] := h[2]
    o[3] := h[3]
}
fn do_chosen_lit4(out o: [4]u8, a: [4]u8, k: vartime u64) ensures o == chosen_lit4(a, k) {
    var t: [4]u8
    do_choose_rec(out t, a, k)
    do_copy_lit4(out o, t)
}
spec fn words_to_bytes16(w: [4]u32) -> [16]u8 { [bytes_of(w)[j] for j in 0..16] }
spec fn mixed_bytes16(a: [4]u32, k: [4]u32) -> [16]u8 { words_to_bytes16(mixed_often(a, k, 2)) }
spec fn xor1_bytes16(b: [16]u8) -> [16]u8 { [b[j] ^ 1 for j in 0..16] }
spec fn mixed_bytes16_xor1(a: [4]u32, k: [4]u32) -> [16]u8 {
    let b = mixed_bytes16(a, k)
    xor1_bytes16(b)
}
fn do_words_to_bytes16(out o: [16]u8, w: [4]u32) ensures o == words_to_bytes16(w) {
    unroll i in 0..4 { o.u32(4 * i) := w[i] }
}
fn do_mixed_bytes16(out o: [16]u8, a: [4]u32, k: [4]u32) ensures o == mixed_bytes16(a, k) {
    var t: [4]u32 align(8)
    unroll i in 0..4 { t[i] := a[i] }
    for i in 0..2 invariant t == mixed_often(a, k, i) { mix4(t, k) }
    do_words_to_bytes16(out o, t)
}
fn do_xor1_bytes16(out o: [16]u8, b: [16]u8) ensures o == xor1_bytes16(b) {
    for i in 0..16 invariant o[0..i] == xor1_bytes16(b)[0..i] { o[i] := b[i] ^ 1 }
}
spec fn flip2_a(a: [4]u8) -> [4]u8 { [a[0] ^ 1, a[1] ^ 2, a[2] ^ 3, a[3] ^ 4] }
spec fn flip2_b(a: [4]u8) -> [4]u8 { [a[3], a[2], a[1], a[0]] }
spec fn flip2_ab(a: [4]u8) -> [4]u8 { flip2_b(flip2_a(a)) }
spec fn flip2_c(a: [4]u8) -> [4]u8 { flip2_a(flip2_ab(a)) }
fn do_flip2_a(out o: [4]u8, a: [4]u8) ensures o == flip2_a(a) { o[0] := a[0] ^ 1; o[1] := a[1] ^ 2; o[2] := a[2] ^ 3; o[3] := a[3] ^ 4 }
fn do_flip2_b(out o: [4]u8, a: [4]u8) ensures o == flip2_b(a) { o[0] := a[3]; o[1] := a[2]; o[2] := a[1]; o[3] := a[0] }
fn do_flip2_ab(out o: [4]u8, a: [4]u8) ensures o == flip2_ab(a) { var t: [4]u8; do_flip2_a(out t, a); do_flip2_b(out o, t) }
fn do_flip2_c(out o: [4]u8, a: [4]u8) ensures o == flip2_c(a) { var t: [4]u8; do_flip2_ab(out t, a); do_flip2_a(out o, t) }
spec fn le32_16(b: [16]u8, off: nat) -> u32 {
    u32(b[off]) | (u32(b[off + 1]) << 8) | (u32(b[off + 2]) << 16) | (u32(b[off + 3]) << 24)
}
spec fn words4_of(b: [16]u8) -> [4]u32 { [le32_16(b, 0), le32_16(b, 4), le32_16(b, 8), le32_16(b, 12)] }
"""
TWO, BITS = "a: u64, b: u64", "requires a <= 1, b <= 1\n"
BY_FACTS = {1: "requires a <= 1, b <= 1, a + b >= 2", 0: "requires a <= 1, b >= 1, a + b <= 1"}          # what `a` is, only arithmetic says
PLACE = "mut b: [16]vartime u8, i: vartime u64, k: vartime u64, j: vartime u64"
PROGRAMS = {  # what the function is given, its contract, its body
    "a record by calls": ("v: u64 in 0..16", "-> u64 ensures result == as_x(v) + v", "var t: Pair\n make_pair(out t, v)\n return read_pair(t)"),
    "words by calls": ("out p: [4]u32, a: [4]u32", "ensures p == flip(flip(a))", "var t: [4]u32\n do_flip(out t, a)\n do_flip(p, t)"),
    "words changed twice": ("mut o: [4]u32", "ensures o == flip(flip(old(o)))", "flip_it(o)\n flip_it(o)"),
    "words written, then read by a call": ("mut o: [4]u32, out p: [4]u32, a: [4]u32", "ensures o == flip(a), p == flip(flip(a))",
                                           "unroll i in 0..4 { o[i] := a[i] ^ 1 }\n do_flip(p, o)"),
    "bytes written, then read by a call": ("mut o: [16]vartime u8", "-> vartime u64 ensures result == 5 + old(o)[15], o == old(o) with [0: 5]", "o[0] := 5\n return ends(o)"),
    "a part of a slice, by arithmetic": ("mut s: [8]vartime u8, a: []vartime u8, k: vartime u64",
                                         "requires a.len >= 10, a.len < 100, k <= 5, k >= 5 ensures s == put_head(a[5..a.len], old(s))", "first_to(s, a[k..a.len])"),
    "the whole slice, by arithmetic": ("a: []vartime u8, k: vartime u64, m: vartime u64", "-> vartime u64 requires a.len <= 100, k <= m, m <= 0 ensures result == sum(a, 0, 0)",
                                       "return total(a[k..a.len])"),
    "a part of a part": ("a: []vartime u8", "-> vartime u64 requires a.len >= 10, a.len < 100 ensures result == head(a[2..a.len][1..a.len - 3])", "return first(a[3..a.len - 1])"),
    "eight bytes of a slice": ("a: []vartime u8", "-> vartime u64 requires a.len == 32 ensures result == a[8] + a[15]", "return ends8(a[8..16], 8)"),
    "the same change, by arithmetic": ("mut s: [8]vartime u8, k: vartime u64, m: vartime u64, j: vartime u64",
                                       "requires j <= m, m <= k, k <= j ensures s == put_low(old(s), j)", "low_to(s, k)"),
    "a list by cases, by a call": ("out o: [4]u8, x: vartime u64, k: u64", "ensures o == four_of(x, k)", "four(o, x, k)"),
    "a list by cases": ("out o: [2]u8, x: vartime u64", "ensures o == if x == 0 { [1, 2] } else { [3, 4] }", "if x == 0 { o[0] := 1\n o[1] := 2 } else { o[0] := 3\n o[1] := 4 }"),
    "before the changed place": (PLACE, "-> vartime u64 requires j < k, k < i, i < 16 ensures result == old(b)[j], b == old(b) with [i: 1]", "b[i] := 1\n return b[j]"),
    "after the changed place": (PLACE, "-> vartime u64 requires i < k, k < j, j < 16 ensures result == old(b)[j], b == old(b) with [i: 1]", "b[i] := 1\n return b[j]"),
    "at the changed place": (PLACE, "-> vartime u64 requires i <= k, k <= j, j <= i, i < 16 ensures result == 1, b == old(b) with [i: 1]", "b[i] := 1\n return b[j]"),
    "a word of what a call has filled": ("k: vartime u64 in 0..100, i: vartime u64 in 0..8", "-> vartime u64 ensures result == nth(i, k)", "var t: [8]u32\n eight(out t, k)\n return one_of(t, i)"),
    "a word of its own": ("k: vartime u64 in 0..100", "-> vartime u64 ensures result == nth(1, k)", "var t: [8]u32\n eight(out t, k)\n return t[1]"),
    "four bytes at once": ("k: vartime u64 in 0..100", "-> vartime u64 ensures result == nth(4, k) + 256 * nth(5, k) + 65536 * nth(6, k) + 16777216 * nth(7, k)",
                           "var t: [16]u8\n bytes(out t, k)\n return t.u32(4)"),
    "words copied eight bytes at a time": ("out o: [4]u32, a: [4]u32", "ensures o == a", "var t: [2]u64\n t[0] := a.u64(0)\n t[1] := a.u64(8)\n let v = t.u32x4(0)\n o.u32x4(0) := v"),
    "a register and a slot with marks beside the result": ("out o: [4]u32, a: [4]u32", "-> u64 ensures o == a, result <= 7", """var t: [4]u32\n var r: u64 := 3
        frame(x86_64) var s: u64 := 1\n unroll i in 0..4 { t[i] := a[i] }
        for i in 0..4 invariant r <= 7 { s := t[1]\n r := r }
        s := 5\n unroll i in 0..4 { o[i] := t[i] }\n return r"""),
    "numbers bit by bit": ("out o: [6]u32, x: u64, y: u64", "ensures o == [u32((x | y) % M), u32((x & y) % M), u32((x ^ y) % M), u32((x | 0) % M), u32(x & 255), u32((x ^ x) % M)]".replace("M", "0x100000000"),
                           "o[0] := u32(x | y)\n o[1] := u32(x & y)\n o[2] := u32(x ^ y)\n o[3] := u32(x)\n o[4] := u32(x & 255)\n o[5] := 0"),
    "words bit by bit": ("out o: [3]u32, x: u32", "ensures o == [(x & 0xff) | 0x100, x & 0, x ^ 0]", "o[0] := (x & 0xff) | 0x100\n o[1] := 0\n o[2] := x"),
    "words with some replaced": ("out o: [4]u32, a: [4]u32", "ensures o == swapped(a)", "o[0] := a[0]\n o[1] := a[0] ^ a[1]\n o[2] := a[2]\n o[3] := 7"),
    "a part of a part of words": ("out o: [4]u32, a: [8]u32", "ensures o == inner(a)", "unroll i in 0..4 { o[i] := a[i + 3] +% 1 }"),
    "the words of a part": ("out o: [4]u32, a: []u8", "requires a.len >= 20, a.len < 1000 ensures o == words(a[4..20])", "o.u32x4(0) := a.u32x4(4)"),
    "the words of a part of a part": ("out o: [4]u32, a: []u8", "requires a.len >= 20, a.len < 1000 ensures o == part_of_part(a)", "o.u32x4(0) := a.u32x4(4)"),
    "the words of a part of an array": ("out o: [4]u32, a: [32]u8", "ensures o == words(a[4..20])", "o.u32x4(0) := a.u32x4(4)"),
    "the words of a list": ("out o: [4]u32, a: [32]u8", f"ensures o == words([{', '.join(f'a[{k}]' for k in range(4, 20))}])", "o.u32x4(0) := a.u32x4(4)"),
    "lengths": ("out o: [4]u32, a: []u8, w: [4]u32", "requires a.len >= 20, a.len < 1000 ensures o == lengths(a, w)", "o[0] := u32(a.len)\n o[1] := u32(a.len - 1)\n o[2] := 4\n o[3] := 8"),
    "what may show, of a list": ("a: [4]u8", "-> u64 reveal sum4([a[i] for i in 0..4], 0, 0) ensures result == sum4(a, 0, 0)", "return a[0] + a[1] + a[2] + a[3]"),
    "one of two numbers": (f"{TWO}, x: u64, y: u64", "-> u64 ensures result == if a < b { x } else { y }", "return select(a < b, x, y)"),
    # A condition is a bit where the path does not decide it.
    "not the one, and the other": (TWO, "-> u64 ensures result == if a % 2 == 0 && b % 2 == 1 { 1 } else { 0 }", "return ((a & 1) ^ 1) & (b & 1)"),
    "one of the two": (TWO, "-> u64 ensures result == if a % 2 == 1 || b % 2 == 1 { 1 } else { 0 }", "return (a & 1) | (b & 1)"),
    "a bit, or 0": (TWO, "-> u64 ensures result == if a % 2 == 1 { b % 2 } else { 0 }", "return (a & 1) & (b & 1)"),
    "0, or a bit": (TWO, "-> u64 ensures result == if a % 2 == 1 { 0 } else { b % 2 }", "return ((a & 1) ^ 1) & (b & 1)"),
    "1, or a bit": (TWO, "-> u64 ensures result == if a % 2 == 1 { 1 } else { b % 2 }", "return (a & 1) | (b & 1)"),
    "a bit, or 1": (TWO, "-> u64 ensures result == if a % 2 == 1 { b % 2 } else { 1 }", "return ((a & 1) ^ 1) | (b & 1)"),
    "a condition, or true": (TWO, f"-> u64 {BITS} ensures result == if (if a == 1 {{ b == 1 }} else {{ true }}) {{ 1 }} else {{ 0 }}", "return (a ^ 1) | b"),
    "false, or a condition": (TWO, f"-> u64 {BITS} ensures result == if (if a == 1 {{ false }} else {{ b == 1 }}) {{ 1 }} else {{ 0 }}", "return (a ^ 1) & b"),
    "a changed array by a bit": ("mut s: [8]vartime u8, a: vartime u64", "ensures s == if a % 2 == 1 { old(s) with [0: 1] } else { old(s) }", "let x = a & 1\n if x == 1 { s[0] := 1 }"),
    **{f"a bit that arithmetic makes {v}": ("a: vartime u64, b: vartime u64, c: u64", f"-> u64 {BY_FACTS[v]} ensures result == if a == {v} {{ c }} else {{ 7 }}", "return c") for v in (0, 1)},
    **{f"a condition chosen by a bit that arithmetic makes {v}": ("a: vartime u64, b: vartime u64, c: u64, d: u64",
       f"-> u64 {BY_FACTS[v]}, c <= 1, d <= 1 ensures result == if (if a == 1 {{ c == 1 }} else {{ d == 1 }}) {{ 1 }} else {{ 0 }}", f"return {'dc'[v]}") for v in (0, 1)},
    **{f"a changed array by a bit that arithmetic makes {v}": ("mut s: [8]vartime u8, a: vartime u64, b: vartime u64",
       f"{BY_FACTS[v]} ensures s == if a == {v} {{ old(s) with [0: 1] }} else {{ old(s) }}", "s[0] := 1") for v in (0, 1)},
}

FILLED = "k: vartime u64 in 0..100"
WORDS = "out o: [8]u32, a: [8]u32, b: [8]u32"


def by_loop(given, each, does, wrong):
    """A loop that writes the elements `each` of `j`, and one that writes something else."""
    return given, f"ensures o == [{each} for j in 0..8]", f"for i in 0..8 invariant o[0..i] == [{each} for j in 0..8][0..i] {{ o[i] := {does} }}", (f"o[i] := {does}", f"o[i] := {wrong}")


MEMORY = {  # the same for what memory holds, and a change that makes a false program of it
    "a narrower store over a wider one": ("x: u64, y: u32, z: u64 in 0..256", "-> u64 ensures result == (y / 65536) % 256",
        "var t: [16]u8\n t.u64(0) := x\n t.u32(2) := y\n t[3] := z\n return t[4]", ("return t[4]", "return t[6]")),
    "half of a number": ("x: u64", "-> u64 ensures result == (x / 0x100000000) % 0x100000000", "var t: [2]u64\n t[0] := x\n t[1] := 0\n return t.u32(4)", ("t.u32(4)", "t.u32(0)")),
    "a number over a part of what a call has filled": (FILLED, "-> vartime u64 ensures result == nth(9, k)", "var t: [16]u8\n bytes(out t, k)\n t.u64(0) := 7\n return t[9]", ("t.u64(0)", "t.u64(8)")),
    "a call over what was there": (FILLED, "-> vartime u64 ensures result == nth(1, k)", "var t: [16]u8\n t[1] := 9\n bytes(out t, k)\n t[0] := 3\n return t[1]", ("t[0] := 3", "t[1] := 200")),
    "a store somewhere after the bytes read": (f"i: vartime u64 in 4..9, x: vartime u64, {FILLED}", "-> vartime u64 ensures result == nth(0, k) + 256 * nth(1, k) + 65536",
        "var t: [16]vartime u8\n bytes(out t, k)\n t[2] := 1\n t[3] := 0\n t.u32(4) := 7\n t.u64(i) := x\n return t.u32(0)", ("in 4..9", "in 0..9")),
    "read where a store went": (f"i: vartime u64 in 0..8, x: u64, {FILLED}", "-> u64 ensures result == x", "var t: [16]u8\n bytes(out t, k)\n t.u64(i) := x\n return t.u64(i)", ("return t.u64(i)", "return t.u64(i + 1)")),
    "of two places the first is written": (f"i: vartime u64 in 0..16, j: vartime u64 in 0..16, {FILLED}", "-> vartime u64 requires i < j ensures result == nth(j, k)",
        "var t: [16]vartime u8\n bytes(out t, k)\n t[i] := 7\n return t[j]", ("i < j", "i <= j")),
    "two places that are one": (f"i: vartime u64 in 0..16, j: vartime u64 in 0..16, {FILLED}", "-> vartime u64 requires i == j ensures result == 7",
        "var t: [16]vartime u8\n bytes(out t, k)\n t[i] := 7\n return t[j]", ("i == j", "i <= j")),
    "one element of an output changed": (f"out o: [16]u8, i: vartime u64 in 0..16, {FILLED}", "ensures o == [if j == i { 9 } else { nth(j, k) % 256 } for j in 0..16]", "bytes(out o, k)\n o[i] := 9", ("o[i] := 9", "o[i] := 8")),
    "a head and a tail put on what a call has filled": (f"out o: [16]u8, n: u64 in 0..65536, {FILLED}",
        "ensures o == [if i == 0 { 128 } else if i < 12 { nth(i, k) % 256 } else if i == 12 { n % 256 } else if i == 13 { (n / 256) % 256 } else { 0 } for i in 0..16]",
        "bytes(out o, k)\n o[0] := 128\n o.u32(12) := n", ("o.u32(12)", "o.u32(11)")),
    "an output written over itself": ("out o: [8]u8, a: [8]u8", "ensures o == [if i < 4 { a[i] } else { a[i - 4] } for i in 0..8]", "o.u32(4) := a.u32(4)\n o.u32(0) := a.u32(0)\n o.u32(4) := a.u32(0)", ("\n o.u32(4) := a.u32(0)", "")),
    "words moved by one": ("out o: [4]u32, a: [8]u32", "ensures o == [a[1], a[2], a[3], a[4]]", "var t: [8]u32\n t.u32x4(0) := a.u32x4(0)\n t.u32x4(16) := a.u32x4(16)\n o.u32x4(0) := t.u32x4(4)", ("t.u32x4(4)", "t.u32x4(8)")),
    "a word replaced in a vector": ("out o: [4]u32, a: [4]u32", "ensures o == [a[0], a[1], 5, a[3]]", "var t: [4]u32\n t.u32x4(0) := a.u32x4(0)\n t[2] := 5\n o.u32x4(0) := t.u32x4(0)", ("t[2] := 5", "t[1] := 5")),
    "one arm writes beside what is read": (f"a: vartime u64, {FILLED}", "-> vartime u64 ensures result == nth(1, k)", "var t: [16]vartime u8\n bytes(out t, k)\n if a != 0 { t[0] := 5 }\n return t[1]", ("t[0] := 5", "t[1] := 5")),
    "both arms write the same": (f"a: vartime u64, {FILLED}", "-> vartime u64 ensures result == 9",
        "var t: [16]vartime u8\n if a == 0 { bytes(out t, k)\n t.u32(8) := 9\n t.u32(0) := 7\n t.u32(4) := 8\n t.u32(12) := 10 } else { t.u32(0) := 7\n t.u32(4) := 8\n t.u32(8) := 9\n t.u32(12) := 10 }\n"
        " join invariant k < 100\n return t.u32(8)", ("t.u32(8) := 9\n t.u32(0) := 7", "t.u32(8) := 8\n t.u32(0) := 7")),
    "a value under bytes put into it, on both paths": ("a: []vartime u8, mut s: [2]vartime u8", "-> vartime u64 requires a.len == 1 ensures s == old(s) with [0: a[0], 0: 1, 1: 2], result == 3",
        "if a.len == 1 { s[0] := a[0]\n s[0] := 1\n s[1] := 2 } else { s[0] := a[0]\n s[0] := 1\n s[1] := 2 }\n join invariant a.len <= 1\n return 3",
        ("a.len == 1 ensures", "a.len <= 1 ensures")),
    "a loop beside a changed output": (f"out o: [16]u8, n: vartime u64 in 0..1000, {FILLED}", "-> vartime u64 ensures o == [if i == 3 { 4 } else { nth(i, k) % 256 } for i in 0..16], result == n",
        "bytes(out o, k)\n o[3] := 4\n var c: vartime u64 := 0\n for i in 0..n invariant c == i { c := c + 1 }\n return c", ("{ c := c + 1 }", "{ c := c + 1\n o[3] := 5 }")),
    "a list written at a counter of its own": (f"out o: [4]u64, {FILLED}", "ensures o == [nth(j, k) % 1000 for j in 0..4]",
        "var r: vartime u64 := 0\n for at in 0..32 step 8 invariant at == r * 8, r <= 4, o[0..r] == [nth(j, k) % 1000 for j in 0..4][0..r] { o.u64(at) := 3 * r + k\n r := r + 1 }", ("3 * r + k", "3 * r + k + r")),
    "a part of a list that has no value as a whole": ("a: []vartime u8, out b: [8]vartime u8", "-> vartime u64 requires a.len == 4 ensures b == padded(a), result == 0",
        "for i in 0..4 invariant b[0..i] == first8(a)[0..i] { b[i] := a[i] }\n unroll i in 4..8 { b[i] := 0 }\n return 0", ("result == 0", "result == nought(a)")),
    "a part of what a definition gives": ("out o: [4]u8, a: [8]u8", "ensures o == rolled8(a)[2..6]", "unroll i in 0..4 { o[i] := a[5 - i] ^ 1 }", ("[2..6]", "[1..5]")),
    "a part of what a definition gives, under a name": ("out o: [4]u8, a: [8]u8", "ensures o == rolled_end(a)", "unroll i in 0..4 { o[i] := a[3 - i] ^ 1 }", ("a[3 - i]", "a[i]")),
    "a part of a part": ("out o: [4]u8, a: [8]u8", "ensures o == rolled8(a)[2..8][1..5]", "unroll i in 0..4 { o[i] := a[4 - i] ^ 1 }", ("[1..5]", "[2..6]")),
    "a part given to a definition": ("out o: [4]u8, a: [8]u8", "ensures o == turned_round(rolled8(a)[0..4])", "unroll i in 0..4 { o[i] := a[4 + i] ^ 1 }", ("[0..4]", "[4..8]")),
    "a part of what a definition that uses itself gives": ("out o: [2]u8, a: [4]u8, n: vartime u64 in 0..8", "ensures o == turned_often(a, n)[1..3]",
        "var t: [4]u8\n do_turned_n(out t, a, n)\n o[0] := t[1]\n o[1] := t[2]", ("[1..3]", "[0..2]")),
    "a place changed in what a definition gives": ("out o: [8]u8, a: [8]u8", "ensures o == rolled8(a) with [3: 7]", "unroll i in 0..8 { o[i] := a[7 - i] ^ 1 }\n o[3] := 7", ("[3: 7]", "[4: 7]")),
    "a part of what has a place changed": ("out o: [4]u8, a: [8]u8", "ensures o == (rolled8(a) with [3: 7])[2..6]", "unroll i in 0..4 { o[i] := a[5 - i] ^ 1 }\n o[1] := 7", ("[3: 7]", "[4: 7]")),
    "a byte beneath a changed place that is not known": ("a: [8]vartime u8, k: vartime u64 in 0..8", "-> vartime u64 requires k <= 4 ensures result == (rolled8(a) with [k: 7])[5]", "return a[2] ^ 1", ("k <= 4", "k <= 5")),
    "a number beside a changed place": ("a: [8]u8", "-> u64 ensures result == (rolled8(a) with [3: 7]).u32(4)",
        "return (a[3] ^ 1) + 256 * (a[2] ^ 1) + 65536 * (a[1] ^ 1) + 16777216 * (a[0] ^ 1)", ("[3: 7]", "[5: 7]")),
    "a number over a changed place": ("a: [8]u8", "-> u64 ensures result == (rolled8(a) with [3: 7]).u32(0)",
        "return (a[7] ^ 1) + 256 * (a[6] ^ 1) + 65536 * (a[5] ^ 1) + 16777216 * 7", ("[3: 7]", "[2: 7]")),
    "two changed places over what a definition gives": ("out o: [8]u8, a: [8]u8", "ensures o == rolled8(a) with [3: 7, 3: 8, 0: 1]", "unroll i in 1..8 { o[i] := a[7 - i] ^ 1 }\n o[3] := 8\n o[0] := 1", ("3: 7, 3: 8", "3: 8, 3: 7")),
    "a part of an array with a place changed": ("out o: [2]u8, a: [4]u8, n: vartime u64 in 0..8", "ensures o == (turned_often(a, n) with [1: 7])[0..2]",
        "var t: [4]u8\n do_turned_n(out t, a, n)\n o[0] := t[0]\n o[1] := 7", ("[1: 7]", "[2: 7]")),
    "a part that a call copies": ("out o: [2]u8, a: [4]u8, n: vartime u64 in 0..8", "ensures o == turned_often(a, n)[2..4]",
        "var t: [4]u8\n do_turned_n(out t, a, n)\n half4(out o, t, 2)", ("[2..4]", "[1..3]")),
    "a byte that is all of a number": ("x: u64 in 0..256", "-> u64 ensures result == x", "var t: [8]u8\n t.u64(0) := x\n return t[0]", ("in 0..256", "in 0..257")),
    "a place that arithmetic keeps within the array": (f"i: vartime u64, j: vartime u64, {FILLED}", "-> vartime u64 requires i <= j, j + 1 <= 16 ensures result == nth(i, k)",
        "var t: [16]vartime u8\n bytes(out t, k)\n return t[i]", ("j + 1 <= 16", "j <= 16")),
    "an array changed in place by a loop": ("mut b: [8]vartime u8, n: vartime u64 in 0..9", "ensures b == ones(old(b), n)", "for i in 0..n invariant b == ones(old(b), i) { b[i] := 1 }", ("b[i] := 1", "b[i] := 2")),
    "an element read beside its place": (FILLED, "-> vartime u64 ensures result == nth(1, k)", "var t: [8]u32\n eight(out t, k)\n return t.u32(4)", ("t.u32(4)", "t.u32(6)")),
    "a call given the first half of an array": ("a: []vartime u8, out b: [4]u32", "requires a.len == 8 ensures b == lens(a)", "fill_lens(out b, a)",
        ("fill_lens(out b, a)", "fill_lens(out b, a[0..4])")),
    "words read past the end of what was given": ("a: []u8", "-> u64 requires a.len >= 16, a.len < 100 ensures result == 0", "var t: [4]u32\n t.u32x4(0) := a.u32x4(0)\n return 0",
        ("a.len >= 16", "a.len >= 15")),
    "words of the second of two runs of bytes": ("out o: [4]u32, f: [16]u8, a: []u8, b: []u8", "requires a.len < 100, b.len >= 16, b.len < 100 ensures o == words(b[0..16])",
        "o.u32x4(0) := b.u32x4(0)", ("ensures o == words(b[0..16])", "ensures o == words(f)")),
    "elements that two definitions give, above 2^31": (f"out o: [8]u32, {FILLED}", "ensures o == [high_mod32(i, k) for i in 0..8]", "high(out o, k)", ("high_mod32(i, k)", "high_mod31(i, k)")),
    # What a loop, or a place where branches meet, says of a range of an array.
    "a local array filled by a loop": (f"i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [8]vartime u64\n for i in 0..8 invariant t[0..i] == [nth(j, k) for j in 0..i] { t[i] := 3 * i + k }\n return t[i]", ("for i in 0..8", "for i in 0..7")),
    "a branch on what a loop has filled": (FILLED, "-> vartime u64 ensures result == if nth(5, k) < 50 { 1 } else { 0 }",
        "var t: [8]vartime u32\n for i in 0..8 invariant t[0..i] == [nth(j, k) for j in 0..8][0..i] { t[i] := 3 * i + k }\n if t[5] < 50 { return 1 }\n return 0", ("t[5] < 50", "t[4] < 50")),
    "an output filled from its end": (f"out o: [8]u8, {FILLED}", "ensures o == [nth(j, k) % 256 for j in 0..8]",
        "var i: vartime u64 := 8\n while i > 0 invariant i <= 8, o[i..8] == [nth(j, k) % 256 for j in 0..8][i..8] decreases i { i := i - 1\n o[i] := 3 * i + k }", ("while i > 0", "while i > 1")),
    "a local array filled from its end": (f"i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [8]vartime u32\n var n: vartime u64 := 8\n while n > 0 invariant n <= 8, t[n..8] == [nth(j, k) for j in n..8] decreases n { n := n - 1\n t[n] := 3 * n + k }\n return t[i]",
        ("t[n] := 3 * n + k", "t[n] := 3 * n + k + (n >> 2)")),
    "an array changed in place, what is done and what is still to do": (f"i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 ensures result == (7 * (nth(i, k) % 256)) % 256",
        "var t: [8]vartime u8\n for i in 0..8 invariant t[0..i] == [nth(j, k) % 256 for j in 0..8][0..i] { t[i] := 3 * i + k }\n"
        " for i in 0..8 invariant t[0..i] == [(7 * (nth(j, k) % 256)) % 256 for j in 0..8][0..i], t[i..8] == [nth(j, k) % 256 for j in 0..8][i..8] { t[i] := 7 * t[i] }\n return t[i]",
        ("t[i] := 7 * t[i]", "t[i] := 7 * t[7 - i]")),
    "two arrays filled by one loop": ("i: vartime u64 in 0..16", "-> vartime u64 ensures result == nth(i, 5) + nth(i, 9)",
        "var x: [16]vartime u32\n var y: [16]vartime u8\n for i in 0..16 invariant x[0..i] == [nth(j, 5) for j in 0..16][0..i], y[0..i] == [nth(j, 9) % 256 for j in 0..16][0..i] { x[i] := 3 * i + 5\n y[i] := 3 * i + 9 }\n"
        " return x[i] + y[i]", ("y[i] := 3 * i + 9", "y[i] := 3 * i + 9\n x[i] := 3 * i + 6")),
    "a loop that ends before the array does": (f"n: vartime u64 in 0..9, i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 requires i < n ensures result == nth(i, k)",
        "var t: [8]vartime u32\n for i in 0..n invariant t[0..i] == [nth(j, k) for j in 0..8][0..i] { t[i] := 3 * i + k }\n return t[i]", ("requires i < n", "requires i <= n")),
    "an array beside the one that a loop fills": (f"i: vartime u64 in 0..16, {FILLED}", "-> vartime u64 ensures result == nth(i, k) + nth(2, k)",
        "var s: [16]vartime u8\n var t: [8]vartime u32\n bytes(out s, k)\n for i in 0..8 invariant t[0..i] == [nth(j, k) for j in 0..8][0..i] { t[i] := 3 * i + k }\n return s[i] + t[2]", ("t[i] := 3 * i + k }", "t[i] := 3 * i + k\n s[i] := 0 }")),
    "a loop in a loop": (f"i: vartime u64 in 0..4, {FILLED}", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [4]vartime u64\n for i in 0..4 invariant t[0..i] == [nth(j, k) for j in 0..4][0..i] { var c: vartime u64 := k\n"
        " for n in 0..3 invariant c == k + n, t[0..i] == [nth(j, k) for j in 0..4][0..i] { c := c + 1 }\n t[i] := c + 3 * i - 3 }\n return t[i]", ("{ c := c + 1 }", "{ c := c + 1\n t[0] := c }")),
    "an array filled with one number": ("i: vartime u64 in 0..32", "-> vartime u64 ensures result == 7", "var t: [32]vartime u8\n for i in 0..32 invariant t[0..i] == [7 for j in 0..i] { t[i] := 7 }\n return t[i]",
        ("t[i] := 7 }", "t[i] := 7 + (i >> 4) }")),
    "an array copied by a loop": ("a: [8]vartime u8, i: vartime u64 in 0..8", "-> vartime u64 ensures result == a[i]",
        "var t: [8]vartime u8\n for i in 0..8 invariant t[0..i] == [a[j] for j in 0..8][0..i] { t[i] := a[i] }\n return t[i]", ("t[i] := a[i]", "t[i] := a[7 - i]")),
    "a half of an element that a loop has written": (f"i: vartime u64 in 0..4, {FILLED}", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [4]vartime u64\n for i in 0..4 invariant t[0..i] == [nth(j, k) + 0x500000000 for j in 0..4][0..i] { t[i] := 3 * i + k + 0x500000000 }\n return t.u32(8 * i)", ("t.u32(8 * i)", "t.u32(8 * i + 4)")),
    "digits from the last to the first": ("out o: [8]u8, n: vartime u64 in 0..4294967296", "-> vartime u64 ensures o == [digit(j, n) for j in 0..8], result == if digit(0, n) == 0 { 1 } else { 0 }",
        "var t: [8]vartime u8\n var i: vartime u64 := 8\n var m: vartime u64 := n\n while i > 0 invariant i <= 8, m == rest(n, 8 - i), t[i..8] == [digit(j, n) for j in 0..8][i..8] decreases i { i := i - 1\n t[i] := m & 15\n m := m >> 4 }\n"
        " for j in 0..8 invariant o[0..j] == [digit(j, n) for j in 0..8][0..j] { o[j] := t[j] }\n if t[0] == 0 { return 1 }\n return 0", ("m := m >> 4", "m := m >> 3")),
    "a loop that clears the middle of a block": ("out b: [64]u8, n: u64 in 0..65536", "ensures b == [if j == 0 { 128 } else { if j == 56 { n % 256 } else { if j == 57 { (n / 256) % 256 } else { 0 } } } for j in 0..64]",
        "for i in 1..56 invariant b[1..i] == [0 for j in 1..i] { b[i] := 0 }\n b[0] := 128\n b.u64(56) := n", ("b[0] := 128", "b[1] := 128")),
    "a range of which both ends are variables": (f"a: vartime u64 in 0..8, n: vartime u64 in 0..9, i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 requires a <= n, a <= i, i < n ensures result == nth(i, k)",
        "var t: [8]vartime u32\n for i in a..n invariant t[a..i] == [nth(j, k) for j in 0..8][a..i] { t[i] := 3 * i + k }\n return t[i]", ("requires a <= n, a <= i, i < n", "requires a <= n, a <= i + 1, i < n")),
    "an array filled from both its ends": (f"i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [8]vartime u32\n for i in 0..4 invariant t[0..i] == [nth(j, k) for j in 0..8][0..i], t[8 - i..8] == [nth(j, k) for j in 0..8][8 - i..8] { t[i] := 3 * i + k\n t[7 - i] := 21 - 3 * i + k }\n"
        " if i < 4 { return t[i] }\n return t[i]", ("21 - 3 * i + k", "20 - 3 * i + k")),
    "an element that a loop has written, in a sum": ("k: vartime u64", "-> vartime u64 ensures result == (k + 5) % 256 + 1",
        "var t: [16]vartime u8\n for i in 0..16 invariant t[0..i] == remainders(k)[0..i] { t[i] := (k +% i) & 255 }\n return t[5] + 1", ("return t[5]", "return t[6]")),
    "a loop that changes one byte, and the bytes that stay": (f"n: vartime u64 in 1..1000, {FILLED}", "-> vartime u64 ensures result == nth(5, k) + nth(1, k)",
        "var t: [16]vartime u8\n bytes(out t, k)\n for i in 0..n invariant t[0..4] == [nth(j, k) % 256 for j in 0..16][0..4], t[5..16] == [nth(j, k) % 256 for j in 0..16][5..16] { t[4] := i & 255 }\n return t[5] + t[1]",
        ("t[4] := i & 255", "t[1] := i & 255")),
    "both arms fill an array, each in its own way": (f"a: vartime u64, i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [8]vartime u32\n if a == 0 { eight(out t, k) } else { for i in 0..8 invariant t[0..i] == [nth(j, k) for j in 0..8][0..i] { t[i] := 3 * i + k } }\n join invariant t == [nth(j, k) for j in 0..8]\n return t[i]",
        ("{ t[i] := 3 * i + k }", "{ t[i] := 3 * i + k + (i >> 2) }")),
    "an either-or of what a loop changes": ("k: u64 in 1..3", "-> u64 ensures result <= 2",
        "frame(x86_64) var s: u64 := k\n for i in 0..4 invariant s == 1 || s == 2 { s := 3 - s }\n return s", ("s := 3 - s", "s := 4 - s")),
}
MEMORY |= {  # Loops over arrays of words.
    "words added": by_loop(WORDS, "a[j] +% b[j]", "a[i] +% b[i]", "a[i] -% b[i]"),
    "words bit by bit, in a loop": by_loop(WORDS, "((a[j] ^ b[j]) | (a[j] & 255)) -% (a[j] & b[j])", "((a[i] ^ b[i]) | (a[i] & 255)) -% (a[i] & b[i])", "((a[i] | b[i]) | (a[i] & 255)) -% (a[i] & b[i])"),
    "words turned and moved": by_loop(WORDS, "(a[j] >>> 7) +% (b[j] >> 3)", "(a[i] >>> 7) +% (b[i] >> 3)", "(a[i] >>> 7) +% (b[i] >>> 3)"),
    "words from the last to the first, and one word for all": by_loop(WORDS, "a[7 - j] ^ b[2]", "a[7 - i] ^ b[2]", "a[7 - i] ^ b[3]"),
    "one word everywhere": by_loop("out o: [8]u32, x: u32", "x", "x", "x & 255"),
    "words of bytes": by_loop("out o: [8]u32, a: [8]u8", "a[j]", "u32(a[i])", "u32(a[7 - i])"),
    "words of numbers": by_loop("out o: [8]u32, a: [8]u64", "u32(a[j] % 4294967296)", "u32(a[i] & 4294967295)", "u32(a[i] >> 32)"),
    "numbers of words": by_loop("out o: [8]u64, a: [8]u32", "u64(a[j]) + 1", "u64(a[i]) + 1", "u64(a[i] +% 1)"),
    "low halves of words": by_loop("out o: [8]u16, a: [8]u32", "u16(a[j] & 65535)", "u16(a[i] & 65535)", "u16(a[i] >> 16)"),
    "words by a definition": (WORDS, "ensures o == stirred(a, b)", "for i in 0..8 invariant o[0..i] == stirred(a, b)[0..i] { let s = a[i] +% b[i]\n o[i] := s ^ (s >>> 7) }", ("s >>> 7", "s >>> 8")),
    "words by way of an array of its own": (WORDS, "ensures o == [stir(a[j], b[j]) +% 1 for j in 0..8]",
        "var t: [8]u32\n for i in 0..8 invariant t[0..i] == [stir(a[j], b[j]) for j in 0..8][0..i] { let s = a[i] +% b[i]\n t[i] := s ^ (s >>> 7) }\n"
        " for i in 0..8 invariant o[0..i] == [stir(a[j], b[j]) +% 1 for j in 0..8][0..i] { o[i] := t[i] +% 1 }", ("o[i] := t[i] +% 1", "o[i] := t[i ^ 1] +% 1")),
    "each word beside the one before it": (WORDS, "ensures o == [if j == 0 { a[0] } else { a[j - 1] } for j in 0..8]",
        "o[0] := a[0]\n for i in 1..8 invariant o[0..i] == [if j == 0 { a[0] } else { a[j - 1] } for j in 0..8][0..i] { o[i] := a[i - 1] }", ("o[i] := a[i - 1]", "o[i] := a[i]")),
    "words of a part of the bytes": ("out o: [8]u32, a: []u8", "requires a.len >= 36, a.len < 100 ensures o == [words(a[4..36])[j] ^ 1 for j in 0..8]",
        "for i in 0..8 invariant o[0..i] == [words(a[4..36])[j] ^ 1 for j in 0..8][0..i] { o[i] := a.u32(4 * i + 4) ^ 1 }", ("a.u32(4 * i + 4)", "a.u32(4 * i)")),
    "words copied, and a loop after that": ("out o: [4]u32, a: [4]u32, n: vartime u64", "ensures o == a", "unroll i in 0..4 { o[i] := a[i] }\n for i in 0..n invariant o == [a[j] for j in 0..4] { }",
        ("o[i] := a[i]", "o[i] := a[0]")),
    "words of one array or of another": ("out o: [4]u32, a: [4]u32, b: [4]u32, c: vartime u64", "ensures o == if c == 0 { a } else { b }",
        "for i in 0..4 invariant o[0..i] == [if c == 0 { a[j] } else { b[j] } for j in 0..4][0..i] { if c == 0 { o[i] := a[i] } else { o[i] := b[i] } }",
        ("else { o[i] := b[i] }", "else { o[i] := a[i] }")),
    "the sum of words": ("a: [8]u32", "-> u64 ensures result == sum32(a, 0, 0)", "var s: u64 := 0\n for i in 0..8 invariant sum32(a, 0, 0) == sum32(a, i, s), s <= 4294967295 * i { s := s + a[i] }\n return s",
        ("s := s + a[i]", "s := s + a[0]")),
}
MEMORY |= {  # A function that changes or fills an array of words is given a number of 32 bits too.
    "a word handed on, and a number": ("mut b: [4]u32, c: u32", "ensures b == cycled(cycled(old(b), c), 7)", "cycle_by(b, c)\n cycle_by(b, 7)", ("cycle_by(b, 7)", "cycle_by(b, 8)")),
    "a word of an array handed on": ("mut b: [4]u32, k: [2]u32", "ensures b == cycled(old(b), k[0])", "cycle_by(b, k[0])", ("cycle_by(b, k[0])", "cycle_by(b, k[1])")),
    "a word made of two handed on": ("mut b: [4]u32, k: [2]u32", "ensures b == cycled(cycled(old(b), k[0] ^ k[1]), k[0] +% k[1])", "cycle_by(b, k[0] ^ k[1])\n cycle_by(b, k[1] +% k[0])", ("k[1] +% k[0]", "k[1] +% k[1]")),
    "a word handed on, and an array filled": ("out o: [4]u32, a: [4]u32, c: u32", "ensures o == cycled(a, c)", "cycle_into(out o, a, c)", ("(out o, a, c)", "(out o, a, c +% 1)")),
}
MEMORY |= {  # A number of 32 bits that a function has returned is stored among words.
    "what a function has returned, beside a word that was given": ("out o: [2]u32, k: [4]u32", "ensures o == [(k[0] & k[1]) ^ (~k[0] & k[2]), k[3]]", "let a = choose(k[0], k[1], k[2])\n o[0] := a\n o[1] := k[3]", ("(k[0], k[1], k[2])", "(k[0], k[2], k[1])")),
    "what a function has returned, in place": ("mut b: [4]u32", "ensures b == [((old(b)[0] & old(b)[1]) ^ (~old(b)[0] & old(b)[2])) +% old(b)[3], old(b)[0], old(b)[1], old(b)[2]]",
        "let a = choose(b[0], b[1], b[2])\n let x = a +% b[3]\n b[3] := b[2]\n b[2] := b[1]\n b[1] := b[0]\n b[0] := x", ("a +% b[3]", "a +% b[2]")),
}
MEMORY |= {  # What stands in the frame beside an array of words that a loop changes: a register that is given back at the return.
    "beside words that a loop changes": ("out o: [4]u32, a: [4]u32, k: u32, l: u32, m: u32, n: u32", "ensures o == [flip(a)[0] +% k +% m, flip(a)[1] +% l +% n, flip(a)[2] +% k +% n, flip(a)[3] +% l +% m]",
        "var t: [4]u32\n let b = k +% m\n let c = l +% n\n let d = k +% n\n let e = l +% m\n unroll i in 0..4 { t[i] := k }\n"
        " for i in 0..4 invariant t[0..i] == flip(a)[0..i] { t[i] := a[i] ^ 1 }\n o[0] := t[0] +% b\n o[1] := t[1] +% c\n o[2] := t[2] +% d\n o[3] := t[3] +% e", ("a[i] ^ 1", "a[0] ^ 1")),
}
MEMORY |= {  # An array that another one, or a part of it, is a copy of.
    "a copy": ("out o: [8]u8, a: [8]u8", "ensures o == a", "o.u64(0) := a.u64(0)", ("a.u64(0)", "a.u64(0) ^ 256")),
    "a copy of numbers, the last first": ("out o: [2]u64, a: [2]u64", "ensures o == a", "o[1] := a[1]\n o[0] := a[0]", ("o[0] := a[0]", "o[0] := a[1]")),
    "a copy of a part": ("out o: [8]u8, a: []u8", "requires a.len >= 12, a.len < 100 ensures o == a[4..12]", "o.u64(0) := a.u64(4)", ("a.u64(4)", "a.u64(3)")),
    "the words of a part": ("out o: [2]u32, a: [16]u8", "ensures o == words(a[4..12])", "o[0] := a.u32(4)\n o[1] := a.u32(8)", ("a.u32(8)", "a.u32(7)")),
    "a copy into an array that is changed in place": ("mut b: [8]u8, a: [16]u8", "ensures b == a[8..16]", "b.u32(4) := a.u32(12)\n b.u32(0) := a.u32(8)", ("a.u32(12)", "a.u32(11)")),
    "an array that is as it was": ("mut b: [8]u8, k: vartime u64 in 0..8", "ensures b == old(b)", "let x = b[k]\n b[k] := x", ("b[k] := x", "b[k] := x ^ 1")),
    "a copy by way of an array of its own": ("out o: [16]u8, a: [16]u8", "ensures o == a", "var t: [16]u8\n t.u64(0) := a.u64(8)\n t.u64(8) := a.u64(0)\n o.u64(8) := t.u64(0)\n o.u64(0) := t.u64(8)",
        ("o.u64(0) := t.u64(8)", "o.u64(0) := t.u64(0)")),
    "a copy on each of two paths": ("out o: [8]u8, a: [8]u8, k: vartime u64 in 0..2", "ensures o == a", "if k == 0 { o.u64(0) := a.u64(0) } else { o.u32(4) := a.u32(4)\n o.u32(0) := a.u32(0) }",
        ("o.u32(0) := a.u32(0) }", "o.u32(0) := a.u32(1) }")),
    "a copy in a loop": ("out o: [8]u8, a: [8]u8", "ensures o == a", "for i in 0..8 invariant o[0..i] == same(a)[0..i] { o[i] := a[i] }", ("o[i] := a[i]", "o[i] := a[0]")),
    "words that are given as their bytes": ("out o: [2]u32, x: u32", "ensures o == [x >>> 7 for j in 0..2]", "let z = x >>> 7\n o[0] := z\n o[1] := z", ("o[1] := z", "o[1] := x")),
}
MEMORY |= {  # A list that is written out, or comes after a `let` or an `if`.
    "numbers written out": ("out o: [4]u32, a: []u8, k: vartime u64", "requires a.len >= 20, a.len < 100, k < a.len ensures o == [u32(a[2]), u32(a[k]), 7, u32(a[2]) + u32(a[3])]",
        "o[0] := a[2]\n o[1] := a[k]\n o[2] := 7\n o[3] := a[2] + a[3]", ("o[1] := a[k]", "o[1] := a[2]")),
    "numbers of parts that have names": ("out o: [2]u32, a: []u8, k: vartime u64", "requires a.len >= 20, a.len < 100, k < 8 ensures o == shifted(a, k)", "o[0] := a[k + 1]\n o[1] := a[k]", ("o[0] := a[k + 1]", "o[0] := a[k]")),
    "the words of bytes written out": ("out o: [2]u32, a: [16]u8", "ensures o == words([a[4], a[5], a[6], a[7], a[8], a[9], a[10], a[11]])", "o[0] := a.u32(4)\n o[1] := a.u32(8)", ("a.u32(8)", "a.u32(7)")),
    "the words of a part of a part": ("out o: [2]u32, a: []u8", "requires a.len >= 20, a.len < 100 ensures o == words_of_part(a)", "o[0] := a.u32(4)\n o[1] := a.u32(8)", ("a.u32(8)", "a.u32(7)")),
    "one list of three, by a number": ("out o: [4]u16, a: [4]u16, k: vartime u64", "ensures o == either_of(a, k)",
        "if k == 0 { o.u64(0) := a.u64(0) } else { if k == 1 { o.u64(0) := 0x0004000300020001 } else { unroll i in 0..4 { o[i] := a[3 - i] } } }", ("a[3 - i]", "a[i]")),
    "a list written out, and a definition of it": ("out o: [2]u8, a: [8]u8, x: u64 in 0..10", "ensures o == crossed([a[3], a[4]], x)", "o[0] := a[4]\n o[1] := (a[3] + x) & 255", ("(a[3] + x)", "(a[4] + x)")),
    "words written out, and a definition of them": ("out o: [2]u32, a: [2]u32, x: u32", "ensures o == crossed_words([a[1], x])", "o[0] := x ^ 1\n o[1] := a[1] +% x", ("a[1] +% x", "a[0] +% x")),
    "a list written out that has a name": ("out o: [2]u8, a: [8]u8", "ensures o == middle(a)", "o[0] := a[4]\n o[1] := a[5]", ("o[1] := a[5]", "o[1] := a[6]")),
    "the length of a list written out": ("k: vartime u64 in 0..10", "-> u64 ensures result == k + digits().len", "return k + 5", ("return k + 5", "return k + 4")),
}
MEMORY |= {  # What a called function has filled, or changed, for its caller.
    "numbers written out, by a call": ("a: u8", "-> u8 ensures result == a", "var t: [2]u8\n put2(out t, a, 5)\n return t[0]", ("return t[0]", "return t[1]")),
    "numbers by their places, by a call": ("a: u8", "-> u8 ensures result == a", "var t: [2]u8\n put_by_place(out t, a, 5)\n return t[0]", ("return t[0]", "return t[1]")),
    "larger numbers written out, by a call": ("a: u32, b: u32", "-> u64 ensures result == u64(b) + 3", "var t: [4]u32\n put_words(out t, a, b)\n return u64(t[1]) + u64(t[2])", ("u64(t[1])", "u64(t[0])")),
    "a copy by a call": ("out o: [8]u8, a: [8]u8, b: [8]u8", "ensures o == a", "copy8(out o, a)", ("copy8(out o, a)", "copy8(out o, b)")),
    "a copy of what a call has copied": ("out o: [8]u8, a: [8]u8", "ensures o == a", "var t: [8]u8\n copy8(out t, a)\n o.u64(0) := t.u64(0)", ("t.u64(0)", "t.u64(0) ^ 1")),
    "copies by calls, one of the other": ("out o: [8]u8, a: [8]u8, b: [8]u8", "ensures o == a", "var t: [8]u8\n var u: [8]u8\n copy8(out t, a)\n copy8(out u, t)\n copy8(out o, u)", ("copy8(out u, t)", "copy8(out u, b)")),
    "an array that a call makes the same as another one": ("mut b: [8]u8, a: [8]u8, c: [8]u8", "ensures b == a", "over8(b, a)", ("over8(b, a)", "over8(b, c)")),
    "a record filled by a call": ("a: u8 in 0..10", "-> u64 in 0..10 ensures result == a", "var t: Mark\n mark(out t, a)\n return t.n", ("return t.n", "return t.u")),
    "a field of which a call says only by its type how large it is": ("n: u64 in 0..10, k: vartime u64 in 0..20", "-> u64 in 0..10 ensures result == rest(n, k)", "var t: Mark\n mark_rest(out t, n, k)\n return t.n",
        ("-> u64 in 0..10", "-> u64 in 0..9")),
}
MEMORY |= {  # An array changed in place, by the list that it becomes.
    "one number put everywhere": ("mut b: [8]u8, c: u8", "ensures b == [c for j in 0..8]", "unroll i in 0..8 { b[i] := c }", ("b[i] := c", "b[i] := c & 254")),
    "every element changed by itself": ("mut b: [8]u8, k: u8", "ensures b == masked(old(b), k)", "unroll i in 0..8 { b[i] := b[i] ^ k }", ("b[i] ^ k", "b[0] ^ k")),
    "an array turned round": ("mut b: [4]u8", "ensures b == turned_round(old(b))", "let x = b[0]\n let y = b[1]\n b[0] := b[3]\n b[1] := b[2]\n b[2] := y\n b[3] := x", ("b[2] := y", "b[2] := b[1]")),
    "what it becomes, written out": ("mut b: [3]u8, k: u8", "ensures b == [k, 2, 3]", "b[0] := k\n b[1] := 2\n b[2] := 3", ("b[2] := 3", "b[1] := 3")),
    "eight bytes at a time": ("mut b: [16]u8", "ensures b == [0 for j in 0..16]", "b.u64(0) := 0\n b.u64(8) := 0", ("b.u64(8) := 0", "b.u64(7) := 0")),
    "filled by a call, and read": ("mut b: [8]u8, c: u8, d: u8", "-> u64 ensures b == [c for j in 0..8], result == c", "fill8(out b, c)\n return b[3]", ("fill8(out b, c)", "fill8(out b, d)")),
    "filled by the function that is gone to at the end": ("mut b: [8]u8, c: u8, d: u8", "ensures b == [c for j in 0..8]", "return fill8(out b, c)", ("fill8(out b, c)", "fill8(out b, d)")),
    "changed by the function that is gone to at the end": ("mut b: [8]u8, a: [8]u8, c: [8]u8", "ensures b == a", "return over8(b, a)", ("over8(b, a)", "over8(b, c)")),
    "filled by one call, then changed by another": ("mut b: [8]u8, a: [8]u8, c: u8", "-> u64 ensures b == a, result == c", "fill8(out b, c)\n let x = b[2]\n over8(b, a)\n return x", ("let x = b[2]\n over8(b, a)", "over8(b, a)\n let x = b[2]")),
    "every element, by what the array held": ("mut b: [8]u8, k: u8", "ensures b == [old(b)[j] ^ k for j in 0..8]", "unroll i in 0..8 { b[i] := b[i] ^ k }", ("b[i] ^ k", "b[0] ^ k")),
    "a sum and a count": ("mut s: Sums, x: u64", "ensures s.n == (old(s).n + 1) % 0x10000000000000000, s.sum == (old(s).sum + x) % 0x10000000000000000", "s.n := s.n +% 1\n s.sum := s.sum +% x", ("s.sum +% x", "s.sum +% 1")),
    "what was there is given back": ("mut b: [2]u8", "-> u64 ensures result == old(b)[0], b == [0, old(b)[1]]", "let x = b[0]\n b[0] := 0\n return x", ("let x = b[0]\n b[0] := 0", "b[0] := 0\n let x = b[0]")),
    "whether it was three": ("mut b: [2]u8", "-> bool ensures result == (old(b)[0] == 3), b == [3, old(b)[1]]", "let x = b[0]\n b[0] := 3\n return x == 3", ("return x == 3", "return x == 2")),
    "larger numbers, each in place of the other": ("mut s: [2]u64", "ensures s == [old(s)[1], old(s)[0]]", "let x = s[0]\n s[0] := s[1]\n s[1] := x", ("let x = s[0]\n s[0] := s[1]", "s[0] := s[1]\n let x = s[0]")),
    "two arrays, each in place of the other": ("mut a: [2]u8, mut b: [2]u8", "ensures a == old(b), b == [old(a)[0], old(a)[1]]", "let x = a[0]\n let y = a[1]\n a[0] := b[0]\n a[1] := b[1]\n b[0] := x\n b[1] := y", ("b[1] := y", "b[1] := x")),
    "a record in place that a call fills": ("mut m: Mark, a: u8 in 0..10", "ensures m.n == a, m.u == 3, m.v == 4", "mark(out m, a)", ("mark(out m, a)", "mark(out m, 1)")),
}
MEMORY |= {  # A list made thing by thing as a value: handed on to a call, or indexed by its text.
    "a list without a name, given to a function": ("k: vartime u64 in 0..100, i: vartime u64 in 0..8", "-> vartime u64 ensures result == nth(i, k)",
        "var t: [8]u8\n fill_by(out t, k)\n return pick_byte(t, i)", ("pick_byte(t, i)", "pick_byte(t, 0)")),
    "a record filled by a call and given on": ("a: u8 in 0..10", "-> u64 ensures result == a + 7",
        "var t: Mark\n mark(out t, a)\n return read_mark(t)", ("mark(out t, a)", "mark(out t, 0)")),
    "a thing of a list written out in a definition": ("k: vartime u64 in 0..1", "-> u64 ensures result == fixed4()[2] + k",
        "return 4 + k", ("return 4 + k", "return 3 + k")),
    "a number read from a list of wider elements": ("a: u16, b: u16", "-> u64 ensures result == u64(b) + 3",
        "var t: [4]u16\n fill_u16(out t, a, b)\n return u64(t[1]) + u64(t[2])", ("u64(t[2])", "u64(t[0])")),
    "a word from a list that a call has filled": ("k: u32, i: vartime u64 in 0..4", "-> u32 ensures result == u32(k +% i)",
        "var t: [4]u32\n fill_u32(out t, k)\n return t[i]", ("return t[i]", "return t[0]")),
    "words filled by a call, then handed on to sum": ("k: u32", "-> u32 ensures result == k +% (k +% 1) +% (k +% 2) +% (k +% 3)",
        "var t: [4]u32\n fill_u32(out t, k)\n return add4(t)", ("fill_u32(out t, k)", "fill_u32(out t, k +% 1)")),
    "two words filled by a call": ("out o: [2]u32, k: [2]u32", "ensures o == [k[0] +% 1, k[0]]",
        "inc2(out o, k[0])", ("inc2(out o, k[0])", "inc2(out o, k[1])")),
}
MEMORY |= {  # A loop, or a place where branches meet, may say of an array any list: another array, a part of it, or one made or written out there.
    f"{what}, of {w} bits each": program for w in (8, 16, 32, 64) for what, program in {
        "copied one by one": (f"out o: [4]u{w}, a: [4]u{w}", "ensures o == a", "for i in 0..4 invariant o[0..i] == a[0..i] { o[i] := a[i] }", ("o[i] := a[i]", "o[i] := a[0]")),
        "changed in place, from the first on": (f"mut a: [4]u{w}, k: u{w}", "ensures a == [old(a)[j] ^ k for j in 0..4]",
            "for i in 0..4 invariant a[0..i] == [old(a)[j] ^ k for j in 0..i], a[i..4] == old(a)[i..4] { a[i] := a[i] ^ k }", ("a[i] ^ k", "a[0] ^ k")),
        "changed in place, all said at once": (f"mut a: [4]u{w}", "ensures a == [old(a)[j] ^ 1 for j in 0..4]",
            "for i in 0..4 invariant a == [if j < i { old(a)[j] ^ 1 } else { old(a)[j] } for j in 0..4] { a[i] := a[i] ^ 1 }", ("a[i] ^ 1", "a[i] ^ 2"))}.items()
} | {
    "one step again and again, in place": ("mut b: [4]u8", "ensures b == turned_often(old(b), 7)", "for i in 0..7 invariant b == turned_often(old(b), i) { turn4(b) }", ("in 0..7 invariant", "in 0..6 invariant")),
    "one step again and again, in an array of its own": ("out o: [4]u8, a: [4]u8", "ensures o == turned_often(a, 7)",
        "var t: [4]u8\n unroll i in 0..4 { t[i] := a[i] }\n for i in 0..7 invariant t == turned_often(a, i) { turn4(t) }\n copy4(out o, t)", ("in 0..7 invariant", "in 0..6 invariant")),
    "all of it as it was, and then one byte changed": ("mut b: [8]u8, k: u8, n: vartime u64", "ensures b == old(b) with [4: k]", "for i in 0..n invariant b == old(b) { }\n b[4] := k", ("b[4] := k", "b[5] := k")),
    "a part of a longer array": ("out o: [4]u8, a: [8]u8", "ensures o == a[0..4]", "for i in 0..4 invariant o[0..i] == a[0..i] { o[i] := a[i] }", ("o[i] := a[i]", "o[i] := a[i + 4]")),
    "changed in place, and what it holds then may show": ("mut b: [8]vartime u8, k: vartime u8", "-> u64 ensures b == [old(b)[j] ^ k for j in 0..8], result == if (old(b)[0] ^ k) == 0 { 1 } else { 0 }",
        "for i in 0..8 invariant b[0..i] == [old(b)[j] ^ k for j in 0..i], b[i..8] == old(b)[i..8] { b[i] := b[i] ^ k }\n if b[0] == 0 { return 1 }\n return 0", ("k: vartime u8", "k: u8")),
    "eight bytes at a step": ("out o: [32]u8, k: u64 in 0..1000", "ensures o == numbered(k)", "for at in 0..32 step 8 invariant o[0..at] == numbered(k)[0..at] { o.u64(at) := k + (at >> 3) }", ("(at >> 3)", "(at >> 4)")),
    "a list written out, where branches meet": ("out o: [2]u8, c: vartime u64, d: u8", "ensures o == [d, 2]", "if c == 0 { o[0] := d\n o[1] := 2 } else { o[1] := 2\n o[0] := d }\n join invariant o == [d, 2]", ("o[1] := 2 }", "o[1] := 3 }")),
    "another array, where branches meet": ("out o: [8]u8, a: [8]u8, c: vartime u64", "ensures o == a", "if c == 0 { o.u64(0) := a.u64(0) } else { unroll i in 0..8 { o[i] := a[i] } }\n join invariant o == a", ("o.u64(0) := a.u64(0)", "o.u64(0) := a.u64(0) ^ 1")),
}
MIX = "let x = b[0]\n b[0] := b[1] ^ k[0]\n b[1] := b[2] +% k[1]\n b[2] := b[3]\n b[3] := x"
MEMORY |= {  # One step again and again, in an array of words.
    "words mixed again and again, in place": ("mut b: [4]u32, k: [4]u32", "ensures b == mixed_often(old(b), k, 7)", "for i in 0..7 invariant b == mixed_often(old(b), k, i) { mix4(b, k) }", ("in 0..7 invariant", "in 0..6 invariant")),
    "words mixed again and again, in an array of its own": ("out o: [4]u32, a: [4]u32, k: [4]u32", "ensures o == mixed_often(a, k, 7)",
        "var t: [4]u32\n unroll i in 0..4 { t[i] := a[i] }\n for i in 0..7 invariant t == mixed_often(a, k, i) { mix4(t, k) }\n unroll i in 0..4 { o[i] := t[i] }", ("t[i] := a[i]", "t[i] := a[3 - i]")),
    "words mixed again and again, without a call": ("mut b: [4]u32, k: [4]u32", "ensures b == mixed_often(old(b), k, 7)", f"for i in 0..7 invariant b == mixed_often(old(b), k, i) {{ {MIX} }}", ("+% k[1]", "+% k[2]")),
    "words mixed again and again, and what they are then may show": ("mut b: [4]vartime u32, k: [4]vartime u32", "-> vartime u64 ensures b == mixed_often(old(b), k, 7), result == 1",
        f"for i in 0..7 invariant b == mixed_often(old(b), k, i) {{ {MIX} }}\n if b[0] == 0 {{ return 1 }}\n return 1", ("k: [4]vartime u32", "k: [4]u32")),
    "one word of what rounds over an input word array give": ("a: [4]u32, k: [4]u32", "-> u32 requires aligned(k, 4) ensures result == mixed_often(a, k, 5)[0]",
        "var t: [4]u32\n unroll i in 0..4 { t[i] := a[i] }\n for i in 0..5 invariant t == mixed_often(a, k, i) { mix4(t, k) }\n return t[0]", ("return t[0]", "return t[1]")),
}
MEMORY |= {  # One value that is a list in the end, where the array was changed by single stores.
    f"one step again and again, in place and without a call, of {w} bits each": (f"mut b: [4]u{w}", f"ensures b == passed_often{w}(old(b), 5)",
        f"for i in 0..5 invariant b == passed_often{w}(old(b), i) {{ let x = b[0]\n let y = b[1]\n b[0] := y\n b[1] := b[2]\n b[2] := b[3]\n b[3] := x ^ y }}", ("b[3] := x ^ y", "b[3] := x"))
    for w in (8, 16, 64)
} | {
    f"one element after another put by a call, of {w} bits each": (f"mut b: [8]u{w}, n: vartime u64 in 0..9", f"ensures b == sevens{w}(old(b), n)",
        f"for i in 0..n invariant b == sevens{w}(old(b), i) {{ put_seven{w}(b, i) }}", (f"put_seven{w}(b, i)", f"put_seven{w}(b, 0)"))
    for w in (8, 16, 64)
} | {
    "one step again and again, without a call, in an array of its own": ("out o: [4]u8, a: [4]u8", "ensures o == passed_often8(a, 5)",
        "var t: [4]u8\n unroll i in 0..4 { t[i] := a[i] }\n for i in 0..5 invariant t == passed_often8(a, i) { let x = t[0]\n let y = t[1]\n t[0] := y\n t[1] := t[2]\n t[2] := t[3]\n t[3] := x ^ y }\n copy4(out o, t)",
        ("t[3] := x ^ y", "t[3] := y")),
    "a list in one case, and one byte changed in the other": ("mut b: [8]u8, k: vartime u8, n: vartime u64", "ensures b == either_way(old(b), k)",
        "if k == 0 { unroll i in 0..8 { b[i] := b[i] ^ 1 } } else { b[0] := k }\n for i in 0..n invariant b == either_way(old(b), k) { }", ("b[i] ^ 1", "b[i] ^ k")),
}
MEMORY |= {  # Wide stores into a changed array stay whole pieces instead of splitting into bytes.
    "two rounds of sixteen 64-bit words via a list-returning helper": (
        "mut v: [16]u64, m: [16]u64", "ensures v == rounds64(old(v), m, 2)",
        "for i in 0..2 invariant v == rounds64(old(v), m, i) {\n{ var a: u64 := v[0]\n var b: u64 := v[4]\n var c: u64 := v[8]\n var d: u64 := v[12]\n a := a +% b +% m[0]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[1]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[0] := a\n v[4] := b\n v[8] := c\n v[12] := d }\n{ var a: u64 := v[1]\n var b: u64 := v[5]\n var c: u64 := v[9]\n var d: u64 := v[13]\n a := a +% b +% m[2]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[3]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[1] := a\n v[5] := b\n v[9] := c\n v[13] := d }\n{ var a: u64 := v[2]\n var b: u64 := v[6]\n var c: u64 := v[10]\n var d: u64 := v[14]\n a := a +% b +% m[4]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[5]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[2] := a\n v[6] := b\n v[10] := c\n v[14] := d }\n{ var a: u64 := v[3]\n var b: u64 := v[7]\n var c: u64 := v[11]\n var d: u64 := v[15]\n a := a +% b +% m[6]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[7]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[3] := a\n v[7] := b\n v[11] := c\n v[15] := d }\n{ var a: u64 := v[0]\n var b: u64 := v[5]\n var c: u64 := v[10]\n var d: u64 := v[15]\n a := a +% b +% m[8]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[9]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[0] := a\n v[5] := b\n v[10] := c\n v[15] := d }\n{ var a: u64 := v[1]\n var b: u64 := v[6]\n var c: u64 := v[11]\n var d: u64 := v[12]\n a := a +% b +% m[10]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[11]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[1] := a\n v[6] := b\n v[11] := c\n v[12] := d }\n{ var a: u64 := v[2]\n var b: u64 := v[7]\n var c: u64 := v[8]\n var d: u64 := v[13]\n a := a +% b +% m[12]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[13]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[2] := a\n v[7] := b\n v[8] := c\n v[13] := d }\n{ var a: u64 := v[3]\n var b: u64 := v[4]\n var c: u64 := v[9]\n var d: u64 := v[14]\n a := a +% b +% m[14]\n d := d ^ a\n c := c +% d\n b := b ^ c\n a := a +% b +% m[15]\n d := d ^ a\n c := c +% d\n b := b ^ c\n v[3] := a\n v[4] := b\n v[9] := c\n v[14] := d }\n}",
        ("in 0..2 invariant", "in 0..1 invariant")),
    "sixteen 64-bit elements changed twice in place": (
        "mut a: [16]u64", "ensures a == two16(old(a))",
        "let t0 = a[0]\n" + "\n".join(f"a[{i}] := a[{i}] +% a[{i + 1}]" for i in range(15)) + "\na[15] := a[15] +% t0\n"
        "let u0 = a[0]\n" + "\n".join(f"a[{i}] := a[{i}] ^ a[{i + 1}]" for i in range(15)) + "\na[15] := a[15] ^ u0",
        ("a[15] ^ u0", "a[15] ^ t0")),
    "a 64-bit number turned right": (
        "out o: [7]u64, x: u64",
        "ensures o == [x >>> 0, x >>> 1, x >>> 16, x >>> 24, x >>> 32, x >>> 63, x >>> 64]",
        "o[0] := x >>> 0\n o[1] := x >>> 1\n o[2] := x >>> 16\n o[3] := x >>> 24\n o[4] := x >>> 32\n o[5] := x >>> 63\n o[6] := x >>> 64",
        ("o[5] := x >>> 63", "o[5] := x >>> 62")),
    "a BLAKE2b quarter-round": (
        "mut q: [4]u64, x: u64, y: u64",
        "ensures q == b2g(old(q), x, y)",
        "var a: u64 := q[0]\n var b: u64 := q[1]\n var c: u64 := q[2]\n var d: u64 := q[3]\n"
        " a := a +% b +% x\n d := (d ^ a) >>> 32\n c := c +% d\n b := (b ^ c) >>> 24\n"
        " a := a +% b +% y\n d := (d ^ a) >>> 16\n c := c +% d\n b := (b ^ c) >>> 63\n"
        " q[0] := a\n q[1] := b\n q[2] := c\n q[3] := d",
        (">>> 16", ">>> 15")),
}
MEMORY |= {  # The words of an array that is changed in place, as they were at entry, or of one that a called function has filled.
    "a word as it was": ("mut a: [4]u32, i: vartime u64 in 0..4", "-> u32 ensures result == old(a)[i], a == old(a)", "return a[i]", ("return a[i]", "return a[3 - i]")),
    "two words as they were, one beside the other": ("mut a: [4]u32, i: vartime u64 in 0..3", "-> u32 ensures result == old(a)[i] ^ old(a)[i + 1], a == old(a)", "return a[i] ^ a[i + 1]", ("a[i + 1]", "a[i]")),
    "a word as it was, by a definition": ("mut a: [4]u32, i: vartime u64 in 0..4", "-> u32 ensures result == word_of(old(a), i), a == old(a)", "return a[i]", ("return a[i]", "return a[i] ^ 1")),
    "the sum of the words as they were": ("mut a: [4]u32", "-> u32 ensures result == sum_of(old(a)), a == old(a)", "return a[0] +% a[1] +% a[2] +% a[3]", ("+% a[3]", "+% a[2]")),
    "words that a call has changed, added to words that were given": ("mut o: [4]u32, a: [4]u32", "ensures o == [flip(old(o))[j] +% a[j] for j in 0..4]", "flip_it(o)\n unroll i in 0..4 { o[i] := o[i] +% a[i] }", ("+% a[i]", "+% a[0]")),
    "the sum of words that a call has written": ("k: u32", "-> u32 ensures result == sum_of(counted(k))", "var t: [4]u32\n count4(out t, k)\n return add4(t)", ("count4(out t, k)", "count4(out t, k +% 1)")),
}
MEMORY |= {  # A number that a loop changes keeps the range of its type, and nothing has to say so.
    "words added up": ("a: [4]u32", "-> u32 ensures result == sum_upto(a, 4)", "var s: u32 := 0\n for i in 0..4 invariant s == sum_upto(a, i) { s := s +% a[i] }\n return s", ("s +% a[i]", "s +% a[0]")),
    "words added up, and cleared": ("mut a: [4]u32", "-> u32 ensures result == sum_upto(old(a), 4), a == [0 for j in 0..4]",
        "var s: u32 := 0\n for i in 0..4 invariant s == sum_upto(old(a), i) { s := s +% a[i] }\n unroll i in 0..4 { a[i] := 0 }\n return s", ("s +% a[i]", "s +% a[0]")),
    "words added up in a field of a record": ("a: [4]u32", "-> u32 ensures result == sum_upto(a, 4)", "var t: Tally\n for i in 0..4 invariant t.s == sum_upto(a, i) { t.s := t.s +% a[i] }\n return t.s", ("return t.s", "return u32(t.n)")),
    "a number from one bound to another": ("k: vartime u64 in 1..9", "-> vartime u64 in 1..9 ensures result == lowered(k, 8)",
        "var n: vartime u64 in 1..9 := k\n for i in 0..8 invariant n == lowered(k, i) { if n > 1 { n := n - 1 } }\n return n", ("if n > 1 {", "if n > 2 {")),
}
MEMORY |= {  # The range of a field, in the type of a record that is changed in place: it is so at entry, and has to be so at the return.
    "in its range at entry": ("mut b: Fill", "-> u64 in 0..65 ensures result == old(b).len, b == old(b)", "return b.len", ("-> u64 in 0..65", "-> u64 in 0..64")),
    "in its range at the return": ("mut b: Fill", "ensures b.len == if old(b).len < 64 { old(b).len + 1 } else { 0 }, b.seen == old(b).seen", "let n = b.len\n b.len := select(n < 64, n + 1, 0)", ("mut b: Fill", "mut b: Less")),
    "in the range that a called function asks for": ("mut b: Fill", "-> u64 ensures result == old(b).len, b.len == 0, b.seen == old(b).seen", "let n = filled(b)\n emptied(b)\n return n", ("mut b: Fill", "mut b: Wide")),
    "in the range that a called function promises": ("n: u64 in 0..65", "-> u64 in 0..65 ensures result == 0", "var b: Fill\n begun(out b, n)\n emptied(b)\n return b.len", ("emptied(b)\n return b.len", "let x = b.len\n emptied(b)\n return x")),
    "in a range that the contract states": ("mut s: Sums", "requires s.n < 1000 ensures s.n == old(s).n + 1, s.sum == old(s).sum, s.n < 1001", "s.n := s.n + 1", ("s.n < 1001", "s.n < 1000")),
    "a byte record filled field by field, handed to a call": ("a: u64 in 0..10, b: u64 in 0..20", "-> u64 ensures result == a + b + 7",
        "var x: Tag4\n x.t := a\n x.u := b\n x.v := 3\n x.w := 4\n return sum_tag4(x)", ("x.w := 4", "x.w := 5")),
    "a mixed-width record with padding, handed to a call": ("a: u64 in 0..10, b: u64 in 0..20, n: u64 in 0..1000", "-> u64 ensures result == a + b + n",
        "var x: TagMix\n x.t := a\n x.u := b\n x.n := n\n return sum_tagmix(x)", ("x.n := n", "x.n := a")),
    "a word array filled with 64-bit stores, handed to a call": ("x: u64, y: u64", "-> u64 ensures result == x % 4294967296 + y / 4294967296",
        "var t: [4]u32\n t.u64(0) := x\n t.u64(8) := y\n return read_words_u64(t)", ("t.u64(8) := y", "t.u64(8) := x")),
    "low and high words of counters through a frame call": ("x: u64, y: u64", "-> u64 ensures result == u64(u32(u64(x))) + u64(u32(u64(y) >> 32))",
        "var t: [4]u32\n t.u64(0) := x\n t.u64(8) := y\n return read_words_u64(t)", ("t.u64(8) := y", "t.u64(8) := x")),
    "a counter incremented and split into low and high words": ("x: u64 in 0..1000",
        "-> u64 ensures result == u64(u32(u64(x) + 1)) + u64(u32((u64(x) + 1) >> 32)) + u64(u64(x))",
        "return ((x + 1) & 0xffffffff) + ((x + 1) >> 32) + x", ("((x + 1) >> 32) + x", "((x + 1) >> 32) + 1")),
    "a boolean choice with false and true branches as a condition": ("a: u64",
        "-> u64 requires a <= 1 ensures result == if (if a == 1 { false } else { true }) { 1 } else { 0 }",
        "return a ^ 1", ("return a ^ 1", "return a")),
    "a boolean choice with true and true branches as a condition": ("a: u64",
        "-> u64 requires a <= 1 ensures result == if (if a == 1 { true } else { true }) { 1 } else { 0 }",
        "return 1", ("return 1", "return 0")),
    "a boolean choice with false and false branches as a condition": ("a: u64",
        "-> u64 requires a <= 1 ensures result == if (if a == 1 { false } else { false }) { 1 } else { 0 }",
        "return 0", ("return 0", "return 1")),
    "words written from a record by a call": ("out o: [4]u32, n: u64, a: u32, b: u32",
        "ensures o == [u32(u64(n)), u32(u64(n) >> 32), a, b ^ 1]",
        "var h: Head\n h.n := n\n h.a := a\n h.b := b\n put_head_words(o, h)", ("h.b := b", "h.b := a")),
    "a call whose list definition selects on data": ("out o: [2]u8, x: u64, y: u64",
        "ensures o == clamp_pair(x)", "do_clamp_pair(out o, x)", ("do_clamp_pair(out o, x)", "do_clamp_pair(out o, y)")),
    "a call whose written list contains a choice": ("out o: [2]u8, x: u64, y: u64",
        "ensures o == bit_pair(x)", "do_bit_pair(out o, x)", ("do_bit_pair(out o, x)", "do_bit_pair(out o, y)")),
    "a frame array handed to a slice parameter": ("a: u8, b: u8, c: u8, d: u8",
        "-> u64 ensures result == a + b + c + d",
        "var t: [4]u8\n t[0] := a\n t[1] := b\n t[2] := c\n t[3] := d\n return call_sum_slice4(t)",
        ("t[3] := d", "t[3] := c")),
    "a mutable array handed to a slice parameter": ("mut a: [4]u8",
        "-> u64 ensures result == old(a)[0] + old(a)[1] + old(a)[2] + old(a)[3], a == old(a)",
        "return call_sum_slice4(a)", ("return call_sum_slice4(a)", "a[0] := 0\n return call_sum_slice4(a)")),
    "a call whose list definition takes a branching helper": ("out o: [4]u8, a: [4]u8, k: vartime u64",
        "ensures o == chosen_lit4(a, k)",
        "var u: [4]u8\n do_chosen_lit4(out u, a, k)\n copy4(out o, u)",
        ("do_chosen_lit4(out u, a, k)", "do_chosen_lit4(out u, a, k +% 1)")),
    "a let binding an array definition over words": ("out o: [16]u8, a: [4]u32, k: [4]u32",
        "ensures o == mixed_bytes16_xor1(a, k)",
        "var b: [16]u8 align(8)\n do_mixed_bytes16(out b, a, k)\n do_xor1_bytes16(out o, b)",
        ("do_mixed_bytes16(out b, a, k)", "do_mixed_bytes16(out b, k, a)")),
    "a call whose list definition composes non-written list helpers": ("out o: [4]u8, a: [4]u8",
        "ensures o == flip2_c(flip2_c(a))",
        "var t: [4]u8\n do_flip2_c(out t, a)\n do_flip2_c(out o, t)",
        ("do_flip2_c(out o, t)", "do_flip2_c(out o, a)")),
    "byte-packed u32 frame array passed to a word-array callee": ("out o: [16]u8, b: [16]u8, k: [4]u32",
        "ensures o == mixed_bytes16(words4_of(b), k)",
        "var w: [4]u32 align(8)\n unroll i in 0..4 { w[i] := u32(b[i * 4]) | (u32(b[i * 4 + 1]) << 8) | (u32(b[i * 4 + 2]) << 16) | (u32(b[i * 4 + 3]) << 24) }\n do_mixed_bytes16(out o, w, k)",
        ("b[i * 4 + 3]", "b[i * 4 + 2]")),
}
PROGRAMS |= {name: parts for name, (*parts, _) in MEMORY.items()} | {
    "a large element at a place that is no number": (f"i: vartime u64 in 0..8, {FILLED}", "-> vartime u64 ensures result == big(i, k)", "var t: [8]u32\n large(out t, k)\n return t[i]"),
    "what each path has filled from a number of its own": ("a: vartime u64, v: vartime u64, w: vartime u64, x: vartime u64", "-> vartime u64 ensures result == x % 64",
        "var t: [16]vartime u8\n if a == 0 { bytes(out t, v & 63) } else { bytes(out t, w & 63) }\n join invariant a <= a\n return x & 63")}


def source_of(given, contract, body):
    # A number that a caller gives is a `u64`: a narrower one gets its range, and is used at its width.
    narrow = re.findall(r"(\w+): (?:vartime )?(u8|u16|u32)\b", given)
    given = re.sub(r"(?<=: )(vartime )?u(8|16|32)\b( in\b)?", lambda m: f"{m[1] or ''}u64" + (m[3] or f" in 0..{2 ** int(m[2])}"), given)
    for name, width in narrow: contract, body = (re.sub(rf"(?<![\w.]){name}(?!\w)", f"{width}({name})", text) for text in (contract, body))
    nds = " needs(x86_64: avx)" if "u32x4" in body and "needs(" not in contract else ""
    stk = "" if "stack(" in contract else " stack(128)"
    return HELPERS + f'extern "C" fn f({given}) {contract}{nds}{stk}\n{{ {body} }}\n'


def of_source(job):
    """A program for one processor, which both verifiers accept: its statement and proof."""
    source, name, arch = job
    return _statement_and_proof(source, name, arch)


def asked(verifier, statement, proof):
    """Whether a verifier shows this question, and what it says."""
    with tempfile.TemporaryDirectory() as folder:
        files = [Path(folder, what) for what in ("statement", "proof")]
        for path, lines in zip(files, (statement, proof)): path.write_text("\n".join(lines) + "\n")
        r = subprocess.run([verifier, "--statement", *files], capture_output=True, text=True)
    return r.returncode == 0, r.stdout + r.stderr


def of_twin(job):
    """What both verifiers say of a false program: of its own (the prover found no proof, or this is its proof), and with the proof of the right one."""
    name, arch = job
    *right, (old, new) = MEMORY[name]
    assert any(old in part for part in right), (name, old)
    (_, proof), said, real = of_source((source_of(*right), "f", arch)), [], statement.statement
    with patch.dict(os.environ, ODE_PREFILTER="0"), patch.object(statement, "statement", lambda *a, **k: said.append(real(*a, **k)) or said[-1]):
        try: return of_source((source_of(*(part.replace(old, new) for part in right)), "f", arch))
        except (SystemExit, ode_audit.PackProofError): pass
    names = iter([l for l in said[0] if l.startswith("fn ")])
    proof = [f"for {next(names)[3:]}" if l.startswith("for ") else l for l in proof]
    return [verifier.name for verifier in (LEAN, RUST) if asked(verifier, said[0], proof)[0]]


# ---- One random change: what a mistake or an attacker hands to a verifier

NUMBER = re.compile(r"(?<![\w.])-?(?:0x[0-9a-f]+|\d+)(?![\w.])")
REGISTER = re.compile(r"\.(?:r[a-ds]x|r[sbd][pi]|r\d+|x\d+|sp|xzr)\b")
OPERATORS = "+ - * / % & | ^ == < <=".split()


def _another_number(text, rng):
    places = list(NUMBER.finditer(text))
    if not places: return text
    m = rng.choice(places)
    v = int(m[0], 0)
    w = rng.choice((v + 1, v - 1, v + 4, v - 4, v + 8, v - 8, v + 16, v - 16, 2 * v, 0, v ^ 1, v ^ 8, v + 256, 1))
    return text[:m.start()] + str(w if v < 0 else max(w, 0)) + text[m.end():]


def _another_instruction(lines, code, k, arm, rng):
    """Another number, register or operation at line `k`; nothing there; or the instruction of another line, by itself or in exchange."""
    def parts(line):
        w = line.split(" ")
        n = 3 + w[3].startswith("needs=")
        return w[:3], w[3:n], " ".join(w[n:])
    place, need, row = parts(lines[k])
    how = rng.randrange(6)
    if how == 0: row = _another_number(row, rng)
    elif how == 1 and REGISTER.search(row):
        m, others = rng.choice(list(REGISTER.finditer(row))), REGISTER.findall(" ".join(lines[c] for c in code))
        row = row[:m.start()] + rng.choice(others) + row[m.end():]
    elif how == 2: row = " ".join([rng.choice(sorted(rows(arm)))] + row.split(" ")[1:])
    elif how == 3: row = ".nop"
    else:
        c = rng.choice(code)
        there, its_need, its_row = parts(lines[c])
        if how == 5: lines[c] = " ".join(there + need + [row])
        need, row = its_need, its_row
    lines[k] = " ".join(place + need + [row])


def changed(job):
    """A statement, a proof and runs with one change; the texts as they were where the change was none."""
    (statement, proof, given), seed = job
    rng, lines, arm = random.Random(seed), statement.split("\n")[:-1], "\nmachine arm64\n" in statement
    if rng.randrange(4) == 0:                                                         # of the proof
        steps = proof.split("\n")[:-1]
        k, how = rng.randrange(len(steps)), rng.randrange(5)
        if how == 0: del steps[k]
        elif how == 1: steps.insert(k, rng.choice(steps))
        elif how == 2: del steps[k + 1:]
        else: steps[k] = _another_number(steps[k], rng)
        return statement, "".join(l + "\n" for l in steps), given
    code = [k for k, l in enumerate(lines) if l.startswith("i ")]
    rest = [k for k, l in enumerate(lines) if not l.startswith(("i ", "fn ", "machine "))]
    if rng.randrange(3): _another_instruction(lines, code, rng.choice(code), arm, rng)
    else:                                                                             # of the contract
        k, how = rng.choice(rest), rng.randrange(4)
        operators = list(re.finditer(r"\(bin (\S+) ", lines[k]))
        if how == 0: del lines[k]
        elif how == 1 and operators:
            m = rng.choice(operators)
            lines[k] = lines[k][:m.start(1)] + rng.choice(OPERATORS) + lines[k][m.end(1):]
        elif how == 2 and lines[k].startswith("keeps"): lines[k] += " " + rng.choice(ARM if arm else X86)
        else: lines[k] = _another_number(lines[k], rng)
    new = "".join(l + "\n" for l in lines)
    try: made = runs(lines, seed, 2)
    except Exception: made = ""                                                        # (it says nothing that can be run: only the verdicts are compared)
    return new, proof, made if len(made) < 400000 else ""


def _with_runs(job):
    (statement, proof), seed = job
    return *("".join(l + "\n" for l in text) for text in (statement, proof)), runs(statement, seed)


@unittest.skipUnless(CARGO, "cargo, which builds the Rust verifier, is not installed")
class TestClaims(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sources = [(source_of(*parts), "f") for parts in PROGRAMS.values()]
        sources += [(_program(*parts), "both") for parts in GOOD.values()]
        with ProcessPoolExecutor() as pool:
            made = pool.map(of_source, [(*source, arch) for source in sources for arch in ("x86_64", "arm64")])
            every = [(arm, r.name, 1) for arm in (False, True) for rs in rows(arm).values() for r in rs if r.name not in NOT_HERE]
            of_rows = list(pool.map(of_row, every, chunksize=2))
            cls.none = {(arm, name): why for (arm, *_), (name, out, why) in zip(every, of_rows) if not out}
            pairs = [pair for _, out, _ in of_rows for pair in out] + list(pool.map(of_memory, [(arm, n) for arm in (False, True) for n in range(40)])) + list(made)
            cls.cases = list(pool.map(_with_runs, [(pair, n) for n, pair in enumerate(pairs)], chunksize=4))

    def test_what_the_states_claim_is_so(self):
        """Of a program for each instruction and for each rule, and of the same with one change: there both verifiers give the same answer."""
        self.assertEqual(self.none, {}, "no program for these instructions")
        for statement, _, given in self.cases:
            for f in functions(statement.split("\n")): self.assertIn(f"run {f.name}\n", given, statement)
        with ProcessPoolExecutor() as pool: others = list(pool.map(changed, [(case, f"{n} {k}") for n, case in enumerate(self.cases) for k in range(6)], chunksize=8))
        cases, taken = self.cases + others, 0
        for n, (case, (lean, rust, why)) in enumerate(zip(cases, judged(cases))):
            with self.subTest(n):
                self.assertIsNone(why, case[0])
                self.assertEqual(lean, rust, case[0] + "\n" + case[1])
                self.assertTrue(lean or n >= len(self.cases), case[0])
            taken += n >= len(self.cases) and lean
        self.assertTrue(len(others) // 10 < taken < len(others) * 9 // 10, f"{taken} of {len(others)} changed programs accepted")

    def test_a_false_twin_is_refused(self):
        """What is not so of memory has no proof, and the proof of the program that is right but for that is none of it either."""
        jobs = [(name, arch) for name in MEMORY for arch in ("x86_64", "arm64")]
        with ProcessPoolExecutor() as pool:
            for job, accepted in zip(jobs, pool.map(of_twin, jobs)):
                with self.subTest(job): self.assertEqual(accepted, [])

    def test_an_element_that_does_not_fit(self):
        """A contract may come from elsewhere, and speak of an element that its array cannot hold: an exact sum, where the code stores what is left of it. The front
        end refuses to write such a contract, so its check is left out here. The verifiers show it of no code; and where the sum always fits, they do (but
        of `u32`, whose exact sums they do not follow)."""
        jobs = [((f"spec fn changed(a: [4]u{w}) -> [4]u{w} {{ {text.format(element)} }}\n"
                  f'extern "C" fn f(mut a: [4]u{w}) ensures a == changed(old(a)) stack(0) {{ let x: u{w} = a[1]\n let y: u{w} = a[2]\n a[1] := {"7" if text.endswith("[1: 7]") else code} }}\n', "f", arch), fits)
                for w in (8, 16, 32, 64) for arch in ("x86_64", "arm64") for text in ("a with [1: {}]", "let c = a with [1: {}]\n c with [1: 7]", "[a[0], {}, a[2], a[3]]")
                for element, code, fits in (("a[1] + a[2]", "x +% y", False), ("a[1] / 2 + a[2] / 2", "(x >> 1) +% (y >> 1)", True)) if (w, fits) != (32, True)]
        with patch("ode_fit.check"), patch.dict(os.environ, ODE_PREFILTER="0"):
            for job, fits in jobs:
                with self.subTest(job[0], arch=job[2]):
                    if fits: of_source(job)
                    else: self.assertRaises((SystemExit, ode_audit.PackProofError), of_source, job)

    def test_a_list_not_as_long_as_its_range(self):
        """A statement that promises a list for more bytes than the list has, or for fewer, is refused by both, with the proof of the one that
        is right."""
        for arch in ("x86_64", "arm64"):
            stmt, proof = of_source((source_of("out o: [4]u8", "ensures o == [1, 2, 3, 4]", "o[0] := 1\n o[1] := 2\n o[2] := 3\n o[3] := 4"), "f", arch))
            short = [l.replace(" (num 4))", ")") if l.startswith("ensures ") else l for l in stmt]
            narrow = [l.replace("(num 0) (num 4) (list", "(num 0) (num 3) (list") if l.startswith("ensures ") else l for l in stmt]
            self.assertTrue(short != stmt and narrow != stmt)
            for (lines, shown), verifier in itertools.product(((stmt, True), (short, False), (narrow, False)), (LEAN, RUST)):
                with self.subTest(arch, verifier=verifier.name, shown=shown):
                    is_shown, said = asked(verifier, lines, proof)
                    self.assertEqual(is_shown, shown, said)

    def test_how_deep_a_list_is_followed(self):
        """Through a hundred definitions, `let`s and `if`s one behind another, and no more, in both."""
        for arch in ("x86_64", "arm64"):
            stmt, proof = of_source(("spec fn turned(a: [4]u8) -> [4]u8 { [u8(a[3 - j]) for j in 0..4] }\n"
                                     'extern "C" fn f(out o: [4]u8, a: [4]u8) ensures o == turned(a) stack(0) { unroll i in 0..4 { o[i] := a[3 - i] } }\n', "f", arch))
            at = next(n for n, line in enumerate(stmt) if re.match(r"^def f\d+ a0 = ", line))
            root_fn = stmt[at].split()[1]
            for more, shown in ((98, True), (99, False)):
                names = [root_fn, *(f"behind{k}" for k in range(more))]
                chain = [f"def {name} a0 = (call {behind} (name a0))" for name, behind in zip(names, names[1:])] + [stmt[at].replace(f"def {root_fn} ", f"def {names[-1]} ")]
                for verifier in (LEAN, RUST):
                    with self.subTest(arch, verifier=verifier.name, more=more):
                        is_shown, said = asked(verifier, [*stmt[:at], *chain, *stmt[at + 1:]], proof)
                        self.assertEqual(is_shown, shown, said)
                        if not shown: self.assertIn("a list defined deeper than this verifier follows", said)

    def test_what_a_loop_may_not_say_of_an_array(self):
        """The proof of a loop that fills an array in the frame names it by where it begins, and says from which of its bytes to before which. Another place,
        bytes that the list has not, a part of an element, or what may not show, is refused by both."""
        filled = "k: {}u64 in 0..100, i: vartime u64 in 0..8", "-> u64 ensures result == nth(i, k)", "var t: [8]{}u32\n for i in 0..8 invariant t[0..i] == [nth(j, k) for j in 0..i] {{ t[i] := 3 * i + k }}\n return t[i]"
        for word in ("vartime ", ""):
            given, contract, body = filled; stmt, proof = of_source((source_of(given.format(word), contract, body.format(word)), "f", "x86_64"))
            at = next(n for n, l in enumerate(proof) if l.startswith("array "))
            start, zero, i, said, quiet = re.fullmatch(r"array (-\d+) (\(num 0\)) (\(bin \* \(name \w+\) \(num 4\)\)) (\(call .*\))( quiet)?", proof[at]).groups(); start = int(start)
            self.assertEqual(bool(quiet), bool(word), proof[at])
            def says(at=start, lo=zero, hi=i, quiet=quiet or ""): return f"array {at} {lo} {hi} {said}{quiet}"
            marked, sums, within = "holds may depend on values kept out of the trace", "arithmetic", "its elements are of 4 bytes"
            for line, why in ((says(), None), (says(quiet=""), None), (says(quiet=" quiet"), None if word else marked), (says(start + 4), ""), (says(start - 4), ""), (says(-16), ""),
                              (says(8), "no part of the frame"), (says(-8192), "no part of the frame"), (says("result"), "no part of the frame"), (says(lo=f"(bin - {i} (num 4))"), sums), (says(hi="(num 36)"), sums),
                              (says(lo="(num 36)", hi="(num 36)"), sums), (says(lo="(num 4)"), ""), (says(lo=i, hi=zero), ""), (says(lo="(num 2)"), within), (says(hi=f"(bin + {i} (num 2))"), within)):
                with self.subTest(word or "hidden", line=line):
                    for verifier in (LEAN, RUST):
                        is_shown, said = asked(verifier, stmt, [*proof[:at], line, *proof[at + 1:]])
                        self.assertEqual(is_shown, why is None, said)
                        if why: self.assertIn(why, said)

    def test_what_is_not_so_is_told(self):
        """A run where an instruction has made something else: of a register, a lane of a vector register, a byte of memory, a flag, or in the end
        of what the run has shown."""
        rng, told = random.Random(1), []
        made = {"r": r"(?m)^r \d+ ([0-9a-f]+)$", "x": r"(?m)^x \d+ ([0-9a-f]+) ", "m": r"(?m)^m [0-9a-f]+ ([0-9a-f]{2})", "at": r"(?m)^at \d+ ([01]) ", "end": r"(?m)^end ([0-9a-f]+)$"}
        for value in made.values():
            for statement, proof, given in self.cases:
                begin, end = rng.choice([m.span() for m in re.finditer(r"(?ms)^run .*?^end \w+$", given)])
                second = given.index("\nat ", given.index("\nat ", begin) + 1) + 1            # (at the first moment there is only what the function is given)
                places = list(re.compile(value).finditer(given, second, end))
                if not places: continue
                m = rng.choice(places)
                told.append((value, (statement, proof, given[:m.start(1)] + f"{int(m[1], 16) ^ 1:0{len(m[1])}x}" + given[m.end(1):])))
        noticed = [why is not None for *_, why in judged([case for _, case in told])]
        for kind, value in made.items():
            of_kind = [yes for (v, _), yes in zip(told, noticed) if v == value]
            self.assertGreater(10 * sum(of_kind), (2 if kind == "at" else 9) * len(of_kind), kind)      # (of flags most states say nothing)


if __name__ == "__main__":
    unittest.main()
