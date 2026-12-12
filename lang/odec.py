#!/usr/bin/env python3
"""odec: inspect an Ode 2.0 function or write its relocatable object.

    python3 odec.py SOURCE.ode NAME                   print assembly
    python3 odec.py SOURCE.ode NAME OUT.o             write an ELF object
    python3 odec.py SOURCE.ode NAME --map             list offsets and instructions
    python3 odec.py SOURCE.ode NAME --places [ENTRY]  print proof annotations at those offsets
    python3 odec.py SOURCE.ode --all FOLDER           write one object per function

Use ode_tool.py pack to deliver an object with its contract and proof.
The front end stages inline functions and lowers high-level code before assembly.
The instruction table encodes the selected target's instructions. Labels locate
proof annotations without adding instructions to the object.
"""
import importlib.util, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
G64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
G32 = "eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d".split()
G16 = "ax cx dx bx sp bp si di r8w r9w r10w r11w r12w r13w r14w r15w".split()
G8 = "al cl dl bl spl bpl sil dil r8b r9b r10b r11b r12b r13b r14b r15b".split()
REGISTERS = set(G64)
TARGETS = ("x86_64", "arm64")
# Map each register spelling to the whole register it names or is part of.
WHOLE = {n: G64[i] for names in (G64, G32, G16, G8, ("ah", "ch", "dh", "bh")) for i, n in enumerate(names)}
WHOLE.update({f"{p}mm{i}": f"zmm{i}" for p in "xyz" for i in range(32)})
WHOLE.update({f"k{i}": f"k{i}" for i in range(8)})
GENERAL = {r: size for names, size in ((G64, 8), (G32, 4), (G16, 2), (G8, 1)) for r in names}        # the general registers, and the bytes of each

ARM_G64 = [f"x{i}" for i in range(31)]
ARM_G32 = [f"w{i}" for i in range(31)]
ARM_WHOLE = {f"x{i}": f"x{i}" for i in range(31)}
ARM_WHOLE.update({f"w{i}": f"x{i}" for i in range(31)})
ARM_WHOLE.update({"sp": "sp", "wsp": "sp", "xzr": "xzr", "wzr": "xzr"})
ARM_WHOLE.update({f"{p}{i}": f"v{i}" for p in "vq" for i in range(32)})
ARM_GENERAL = {r: 8 for r in ARM_G64}
ARM_GENERAL.update({r: 4 for r in ARM_G32})

RESERVED_COMMON = {"frame", "budget", "if", "else", "loop", "while", "break", "continue"}
RESERVED_X86 = {"byte", "word", "dword", "qword", "xmmword", "ymmword", "zmmword", "ptr", "rip"}
RESERVED = RESERVED_COMMON | RESERVED_X86                             # kept for callers importing RESERVED


def _reserved_for(target):
    return RESERVED_COMMON if target == "arm64" else RESERVED


def _reserved_err(what, name, target):
    if target != "arm64" and name in RESERVED_X86:
        return (f"{what} cannot be named `{name}` on x86-64 "
                f"(reserved for memory operands like `byte ptr [...]`; use `p` or `buf` instead)")
    return f"{what} cannot be named `{name}`"
BRANCH_X86 = {"eq": "je", "ne": "jne", "ult": "jb", "uge": "jae", "ugt": "ja", "ule": "jbe"}
BRANCH_ARM = {"eq": "b.eq", "ne": "b.ne", "ult": "b.lo", "uge": "b.hs", "ugt": "b.hi", "ule": "b.ls"}
INVERT_COND = {"eq": "ne", "ne": "eq", "ult": "uge", "uge": "ult"}
COND_ALIAS = {"lo": "ult", "cc": "ult", "hs": "uge", "cs": "uge"}
SIZES = {1: "byte", 4: "dword", 8: "qword"}                        # what one `mov` moves, as memory is written in an operand
KINDS = {"byte": 1, "u32": 4, "u64": 8, "cv": 32, "block": 64}     # what a field of a frame holds, and the bytes of one
BUDGET_KEYS = {
    "max_bytes", "max_icache_lines", "max_frame_bytes", "max_loop_cycles",
    "max_line_splits", "max_page_crossings", "max_stlf_partial", "max_alias_4k",
}


def budget_of(src, start_n, body):
    """Advisory performance/layout budgets declared inside a function (`budget { max_bytes 64 ... }`).
    Emits zero bytes in the object; checked by ode_tool.py."""
    out = {}
    for ln, raw in body:
        s = raw.split("//")[0].strip()
        if not s: continue
        m = re.fullmatch(r"(\w+)\s*(?:[:=]\s*|\s+)(.+)", s)
        if not m: stop(src, ln, f"a budget line is `KEY NUMBER`, not `{s}`")
        key, val_s = m.group(1), m.group(2).strip()
        if key not in BUDGET_KEYS:
            stop(src, ln, f"`{key}` is no budget key ({', '.join(sorted(BUDGET_KEYS))})")
        v = number(val_s)
        if v is None or v < 0: stop(src, ln, f"budget `{key}` takes a nonnegative whole number, not `{val_s}`")
        if key in out: stop(src, ln, f"budget `{key}` is listed twice")
        out[key] = v
    return out


def target_spec(target):
    if target == "arm64":
        return ARM_WHOLE, ARM_GENERAL, set(ARM_G64) | {"sp"}, "sp"
    return WHOLE, GENERAL, set(G64), "rsp"


def read_source(src):
    with open(src) as f:
        return f.read()


def stop(src, n, msg):
    raise SystemExit(f"{src}: line {n}: {msg}")


def number(text):
    """The value of a constant, whole numbers with + - * and brackets; None where the text is not one."""
    tokens, at = re.findall(r"0[xX][0-9a-fA-F_]+|\d[\d_]*|[-+*()]|\S+", text), [0]
    def peek(): return tokens[at[0]] if at[0] < len(tokens) else None
    def take(): at[0] += 1; return tokens[at[0] - 1]
    def atom():
        t = take() if peek() is not None else ""
        if t == "(":
            v = total()
            if peek() != ")": raise ValueError(text)
            take(); return v
        if t in ("-", "+"): return -atom() if t == "-" else atom()
        if re.fullmatch(r"0[xX][0-9a-fA-F_]+|\d[\d_]*", t): return int(t.replace("_", ""), 0)
        raise ValueError(text)
    def product():
        v = atom()
        while peek() == "*": take(); v *= atom()
        return v
    def total():
        v = product()
        while peek() in ("+", "-"): v = v + product() if take() == "+" else v - product()
        return v
    try:
        v = total()
        return v if peek() is None else None
    except ValueError: return None


def frame_of(src, n, body, taken, target="x86_64"):
    """A frame as (its size, {field: (the bytes before it, how many it holds, the bytes of one)}): the fields
    lie in the order written, the first at the stack pointer. `taken`: the names the function has already."""
    whole, _, _, _ = target_spec(target)
    fields, size = {}, 0
    for k, line in body:
        f = line.split("//")[0].strip()
        if not f: continue
        m = re.fullmatch(r"(\w+)\s*:\s*(.+)", f)
        if not m: stop(src, k, f"a field of a frame is `NAME: COUNT * KIND` or `NAME: BYTES`, not `{f}`")
        name, what = m.groups()
        if name in whole or name in _reserved_for(target): stop(src, k, _reserved_err("a field", name, target))
        if name in fields or name in taken: stop(src, k, f"`{name}` is a name already")
        m = re.fullmatch(r"(.+)\*\s*([A-Za-z_]\w*)", what)
        count, kind = (number(m.group(1)), m.group(2)) if m else (number(what), "byte")
        if kind not in KINDS: stop(src, k, f"`{kind}` is no kind of a field ({', '.join(KINDS)})")
        if count is None or count < 1: stop(src, k, f"a field holds a count of things, one or more: not `{what.strip()}`")
        fields[name] = (size, count, KINDS[kind]); size += count * KINDS[kind]
    if not fields: stop(src, n, "a frame with no field")
    return size, fields


def source(text, src="the source", target=None, parsed=None, stores=()):
    """The selected assembly view. Staging has already expanded the inline functions."""
    import ode_unified
    if parsed is None:
        parsed = ode_unified.parse_unified(text, src, stores=stores, target=target)
    arch, u_data, _, u_fns = ode_unified.target_source_view(parsed, target, src)
    return arch, u_data, {}, u_fns


_ASM_MODS = {}


def _asm_mod(target):
    if target not in _ASM_MODS:
        folder = "arm64" if target == "arm64" else "core"
        path = os.path.join(HERE, "..", folder, "asm.py")
        spec = importlib.util.spec_from_file_location(f"_ode_asm_{target}", path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _ASM_MODS[target] = mod
    return _ASM_MODS[target]


def expand(src, fn, numbered, notes=None, typed_lines=None, target="x86_64", meta=None, contract_params=None):
    """Expand assembly blocks in source order. Record annotations at the index of
    the next instruction; the assembler gives that instruction its byte offset."""
    whole, general, g64_addr, sp_name = target_spec(target)
    g64_gprs = {r for r, sz in general.items() if sz == 8 and r != sp_name}
    branch_map = BRANCH_ARM if target == "arm64" else BRANCH_X86
    jmp_op = "b" if target == "arm64" else "jmp"
    out, ctrl_seq, names, frame, budget = [], [0], {}, [None], [None]          # (names: the registers' names; frame: (size, fields); budget: {key: int})

    def branch_op(cond, n, invert=False):
        c = COND_ALIAS.get(cond, cond)
        if c not in INVERT_COND:
            stop(src, n, f"unknown condition `{cond}` (supported: eq, ne, ult/lo, uge/hs)")
        return branch_map[INVERT_COND[c] if invert else c]

    def emit(n, asm_line, typed_line):
        out.append(asm_line)
        if typed_lines is not None: typed_lines.append((n, typed_line))

    _PLACE_KW = {"if", "then", "else", "and", "or", "not", "len", "true", "false", "mod", "in", "for", "let"}
    _PLACE_ID_RE = re.compile(r"(?<![.\w])([A-Za-z_]\w*)(?![.\w]|\s*\()")

    def expand_place_block(body_lines, what="place"):
        """Expand a `place { ... }` block: resolve `reg` aliases in `name`/`keep`/`lane` and `frame` fields
        in `cell`, accept optional commas in `keep`, and auto-bind any `reg` alias or 64-bit hardware GPR
        referenced directly in `fact`/`decreases`/`wrote` so boilerplate `name x = reg` lines are optional.
        A name is given once, and a register or a stack slot one name (both verifiers refuse a place or a
        check that does otherwise; here the line is said)."""
        cparams = set(contract_params) if contract_params is not None else set()
        explicit_names = {}   # var_name -> hw_reg
        reg_to_name = {}      # hw_reg -> var_name
        slot_to_name = {}     # offset -> var_name
        rewritten = []

        for ln, raw in body_lines:
            line = raw.split("//")[0].strip()
            if not line:
                continue
            m = re.fullmatch(r"name\s+(\w+)\s*=\s*(\w+)", line)
            if m:
                vname, rhs = m.group(1), m.group(2)
                reg = names.get(rhs, rhs)
                hw = whole.get(reg, reg)
                if vname in explicit_names: stop(src, ln, f"a {what} gives the name `{vname}` twice")
                if hw in reg_to_name: stop(src, ln, f"a {what} gives register `{hw}` two names (`{reg_to_name[hw]}` and `{vname}`)")
                explicit_names[vname] = hw
                reg_to_name[hw] = vname
                rewritten.append((ln, f"name {vname} = {reg}"))
                continue
            m = re.fullmatch(r"slot\s+(\w+)\s*=\s*(-?\d+)", line)
            if m:
                vname, off_s = m.group(1), m.group(2)
                if vname in explicit_names: stop(src, ln, f"a {what} gives the name `{vname}` twice")
                if int(off_s) in slot_to_name: stop(src, ln, f"a {what} gives stack slot {int(off_s)} two names (`{slot_to_name[int(off_s)]}` and `{vname}`)")
                explicit_names[vname] = None
                slot_to_name[int(off_s)] = vname
                rewritten.append((ln, f"slot {vname} = {off_s}"))
                continue
            m = re.fullmatch(r"keep_slot\s+(.+)", line)
            if m:
                raw_toks = [t for t in re.split(r"[\s,]+", m.group(1).strip()) if t]
                rewritten.append((ln, "keep_slot " + " ".join(raw_toks)))
                continue
            m = re.fullmatch(r"keep_vec\s+(.+)", line)
            if m:
                raw_toks = [t for t in re.split(r"[\s,]+", m.group(1).strip()) if t]
                toks = [names.get(t, t) for t in raw_toks]
                rewritten.append((ln, "keep_vec " + " ".join(toks)))
                continue
            m = re.fullmatch(r"keep\s+(.+)", line)
            if m:
                raw_toks = [t for t in re.split(r"[\s,]+", m.group(1).strip()) if t]
                toks = [whole.get(names.get(t, t), names.get(t, t)) for t in raw_toks]
                rewritten.append((ln, "keep " + " ".join(toks)))
                continue
            m = re.fullmatch(r"lane\s+(\w+):\s*(.+)", line)
            if m and m.group(1) in names:
                rewritten.append((ln, f"lane {names[m.group(1)]}: {m.group(2)}"))
                continue
            m = re.fullmatch(r"cell\s+(\w+)(?:\[([^\]]+)\])?:\s*(.+)", line)
            if m and frame[0] is not None and m.group(1) in frame[0][1]:
                fname, slot_s, rest = m.group(1), m.group(2), m.group(3)
                before, count, one = frame[0][1][fname]
                idx = 0 if slot_s is None else number(slot_s)
                if idx is None or not 0 <= idx < count:
                    stop(src, ln, f"place cell `{fname}[{slot_s}]` is out of range (0 to {count - 1})")
                off = before + idx * one
                rewritten.append((ln, f"cell [{sp_name} + {off}]: {rest}"))
                continue
            rewritten.append((ln, line))

        auto_names = []

        def bind_expr(expr):
            def _sub(mm):
                tok = mm.group(1)
                if tok in explicit_names or tok in cparams or tok in _PLACE_KW:
                    return tok
                hw = None
                if contract_params is not None and tok in names:
                    cand = whole.get(names[tok], names[tok])
                    if cand in g64_gprs:
                        hw = cand
                elif tok in g64_gprs:
                    hw = tok
                if hw is None:
                    return tok
                if hw in reg_to_name:
                    return reg_to_name[hw]
                reg_to_name[hw] = tok
                explicit_names[tok] = hw
                auto_names.append(f"name {tok} = {hw}")
                return tok
            return _PLACE_ID_RE.sub(_sub, expr)

        final_lines = []
        for _, line in rewritten:
            m = re.fullmatch(r"(fact|decreases)\s+(.+)", line)
            if m:
                final_lines.append(f"{m.group(1)} {bind_expr(m.group(2))}")
                continue
            m = re.fullmatch(r"(wrote\s+\w+)(\[[^\]]+\]\s*=\s*.+)", line)
            if m:
                final_lines.append(m.group(1) + bind_expr(m.group(2)))
                continue
            final_lines.append(line)
        return auto_names + final_lines

    def field(name, n):
        if frame[0] is None or name not in frame[0][1]: stop(src, n, f"`{name}` is no field of the function's frame")
        return frame[0][1][name]

    def address(text, n):
        """An address of `:=`, a register (or two on x86-64) and a number, with the number worked out."""
        terms, depth, cur, sign = [], 0, "", 1
        for ch in text + "+":
            if ch in "+-" and depth == 0:
                if cur.strip(): terms.append((sign, cur.strip())); sign = 1
                if ch == "-": sign = -sign
                cur = ""
            else: depth += ch == "("; depth -= ch == ")"; cur += ch
        regs, total = [], 0
        for sign, term in terms:
            if term in g64_addr and sign == 1: regs.append(term)
            elif number(term) is not None: total += sign * number(term)
            else: stop(src, n, f"an address of `:=` is a register (or two) and a number: not `[{text.strip()}]`")
        if target == "arm64":
            if len(regs) != 1 or total < 0:
                stop(src, n, f"on arm64 an address of `:=` is one base register and a nonnegative offset: not `[{text.strip()}]`")
            return f"{regs[0]}, {total}"
        if not 1 <= len(regs) <= 2: stop(src, n, f"an address of `:=` is a register (or two) and a number: not `[{text.strip()}]`")
        return " + ".join(regs) + (f" + {total}" if total >= 0 else f" - {-total}")

    def operand(text, n):
        """A side of `:=`, as (what it is, how the assembler is given it, its bytes where it has a size)."""
        t = text.strip()
        if t in general: return "register", t, general[t]
        if t in whole: stop(src, n, f"`:=` is one move or load/store: `{t}` is moved by an instruction that the coder names")
        if number(t) is not None: return "number", str(number(t)), None
        m = re.fullmatch(r"(byte|dword|qword|u32|u64)\s*\[(.*)\]", t)
        if m:
            w = {"byte": "byte", "u32": "dword", "dword": "dword", "u64": "qword", "qword": "qword"}[m.group(1)]
            sz = {v: k for k, v in SIZES.items()}[w]
            if target == "arm64":
                if sz not in (4, 8): stop(src, n, f"on arm64 `:=` moves 4 or 8 bytes of memory (`u32`/`dword` or `u64`/`qword`), not `{m.group(1)}`")
                return "memory", f"[{address(m.group(2), n)}]", sz
            return "memory", f"{w} ptr [{address(m.group(2), n)}]", sz
        m = re.fullmatch(r"&\s*(\w+)", t)
        if m:
            off = field(m.group(1), n)[0]
            return "address", (f"{sp_name}, {off}" if target == "arm64" else f"[rsp + {off}]"), 8
        m = re.fullmatch(r"(\w+)(?:\.(\w+))?\[(.*)\]", t)
        if m:
            name, view, slot = m.groups()
            before, count, one = field(name, n)
            if view is not None:
                if view not in KINDS: stop(src, n, f"`{view}` is no kind of a field ({', '.join(KINDS)})")
                if count * one % KINDS[view]: stop(src, n, f"`{name}` has {count * one} bytes: not a whole count of {view}")
                count, one = count * one // KINDS[view], KINDS[view]
            i = number(slot)
            if i is None: stop(src, n, f"a slot is a number: not `{slot.strip()}`")
            if not 0 <= i < count: stop(src, n, f"`{t}`: the slots of `{name + ('.' + view if view else '')}` are 0 to {count - 1}")
            allowed = (4, 8) if target == "arm64" else tuple(SIZES)
            if one not in allowed:
                words = "4 or 8" if target == "arm64" else "1, 4 or 8"
                stop(src, n, f"`:=` moves {words} bytes, and a slot of `{name}` has {one}: take it as `{name}.u64[I]`, or name the instruction")
            off = before + i * one
            return "memory", (f"[{sp_name}, {off}]" if target == "arm64" else f"{SIZES[one]} ptr [rsp + {off}]"), one
        stop(src, n, f"`{t}` is nothing that `:=` moves: a general register, a number, `qword [ADDRESS]`, a slot of the frame or `&FIELD`")

    def store(s, n, typed):
        """`DST := SRC` as the one instruction it is (`typed`: the line before a name was replaced by its register)."""
        left, right = s.split(":=", 1)
        (a, dst, into), (b, src_, of) = operand(left, n), operand(right, n)
        if into is not None and of is not None and into != of:
            was = [side.strip() for side in typed.split(":=", 1)]
            stop(src, n, f"`:=` moves as many bytes as both sides have: `{was[0]}` has {into} and `{was[1]}` has {of}")
        if target == "arm64":
            if (a, b) == ("register", "address"): return f"add {dst}, {src_}"
            if (a, b) in (("register", "register"), ("register", "number")): return f"mov {dst}, {src_}"
            if (a, b) == ("register", "memory"): return f"ldr {dst}, {src_}"
            if (a, b) == ("memory", "register"): return f"str {src_}, {dst}"
            stop(src, n, f"on arm64 `:=` is one `mov`, `ldr`, `str`, or `add` (no store of an immediate to memory): not `{s}`")
        if (a, b) == ("register", "address"): return f"lea {dst}, {src_}"
        if (a, b) in (("register", "register"), ("register", "number"), ("register", "memory"), ("memory", "register"), ("memory", "number")): return f"mov {dst}, {src_}"
        stop(src, n, f"`:=` is one `mov`: into a register from a register, a number or memory, or into memory from a register or a number; not `{s}`")

    def block_end(lines, start):
        depth, j = 1, start
        while depth:
            if j == len(lines): stop(src, lines[start - 1][0], "the `}` that ends this is missing")
            s = lines[j][1].split("//")[0].strip()
            if s.startswith("}"):
                depth -= 1
                if depth == 0:
                    return lines[start:j], j + 1, s, lines[j][0]
                if s.endswith("{"):
                    depth += 1
            elif s.endswith("{"):
                depth += 1
            j += 1
        return lines[start:j - 1], j, "}", lines[j - 1][0]

    def block(lines, start):
        body, nxt, close_s, close_n = block_end(lines, start)
        if close_s != "}":
            stop(src, close_n, f"expected `}}`, not `{close_s}`")
        return body, nxt

    def run(lines, env, loops):
        """Bind each $index in env. Each enclosing loop supplies a head and end label."""
        i = 0
        while i < len(lines):
            n, s = lines[i][0], lines[i][1].split("//")[0].strip(); i += 1
            if not s:
                continue
            m = re.fullmatch(r"(?:unroll|for)\s+(\w+)\s+in\s+(\d+)\.\.(\d+)(?:\s+step\s+(\d+))?\s*\{", s)
            if m:
                body, i = block(lines, i)
                step = int(m.group(4)) if m.group(4) else 1
                if step <= 0:
                    stop(src, n, "`step` must be positive")
                for k in range(int(m.group(2)), int(m.group(3)), step):
                    run(body, {**env, m.group(1): str(k)}, loops)
                continue
            m = re.fullmatch(r"if\s+(\w+)\s*\{", s)
            if m:
                cond = m.group(1)
                inv = branch_op(cond, n, invert=True)
                then_body, i, close_s, close_n = block_end(lines, i)
                ctrl_seq[0] += 1
                cid = ctrl_seq[0]
                else_lbl = f".Lode_{fn}__if{cid}_else"
                end_lbl = f".Lode_{fn}__if{cid}_end"
                else_body = None
                else_n = close_n
                if re.fullmatch(r"\}\s*else\s*\{", close_s):
                    else_body, i = block(lines, i)
                elif close_s == "}":
                    # Also accept `else {` on the next non-blank line
                    k = i
                    while k < len(lines) and not lines[k][1].split("//")[0].strip():
                        k += 1
                    if k < len(lines) and re.fullmatch(r"else\s*\{", lines[k][1].split("//")[0].strip()):
                        else_n = lines[k][0]
                        else_body, i = block(lines, k + 1)
                else:
                    stop(src, close_n, f"after `if {cond}` expected `}}` or `}} else {{`, not `{close_s}`")
                if else_body is None:
                    emit(n, f"{inv} {end_lbl}", s)
                    run(then_body, env, loops)
                    emit(close_n, f"{end_lbl}:", f"{end_lbl}:")
                else:
                    emit(n, f"{inv} {else_lbl}", s)
                    run(then_body, env, loops)
                    emit(else_n, f"{jmp_op} {end_lbl}", "else")
                    emit(else_n, f"{else_lbl}:", f"{else_lbl}:")
                    run(else_body, env, loops)
                    emit(close_n, f"{end_lbl}:", f"{end_lbl}:")
                continue
            if re.fullmatch(r"else\s*\{", s) or re.fullmatch(r"\}\s*else\s*\{", s):
                stop(src, n, "`else` without a preceding `if`")
            if re.fullmatch(r"loop\s*\{", s):
                body, i, close_s, close_n = block_end(lines, i)
                ctrl_seq[0] += 1
                cid = ctrl_seq[0]
                head_lbl = f".Lode_{fn}__loop{cid}_head"
                end_lbl = f".Lode_{fn}__loop{cid}_end"
                emit(n, f"{head_lbl}:", f"{head_lbl}:")
                run(body, env, loops + [(head_lbl, end_lbl)])
                if close_s == "}":
                    emit(close_n, f"{jmp_op} {head_lbl}", "}")
                else:
                    mw = re.fullmatch(r"\}\s*while\s+(\w+)", close_s)
                    if not mw:
                        stop(src, close_n, f"after `loop` expected `}}` or `}} while COND`, not `{close_s}`")
                    br = branch_op(mw.group(1), close_n, invert=False)
                    emit(close_n, f"{br} {head_lbl}", close_s)
                emit(close_n, f"{end_lbl}:", f"{end_lbl}:")
                continue
            if s == "break":
                if not loops: stop(src, n, "`break` outside a `loop`")
                emit(n, f"{jmp_op} {loops[-1][1]}", s); continue
            m = re.fullmatch(r"break\s+if\s+(\w+)", s)
            if m:
                if not loops: stop(src, n, "`break if` outside a `loop`")
                br = branch_op(m.group(1), n, invert=False)
                emit(n, f"{br} {loops[-1][1]}", s); continue
            if s == "continue":
                if not loops: stop(src, n, "`continue` outside a `loop`")
                emit(n, f"{jmp_op} {loops[-1][0]}", s); continue
            m = re.fullmatch(r"continue\s+if\s+(\w+)", s)
            if m:
                if not loops: stop(src, n, "`continue if` outside a `loop`")
                br = branch_op(m.group(1), n, invert=False)
                emit(n, f"{br} {loops[-1][0]}", s); continue
            if re.match(r"(if|loop|break|continue)\b", s):
                stop(src, n, f"malformed control form `{s}` (use `if COND {{`, `loop {{`, `break [if COND]`, `continue [if COND]`)")
            if s == "wrap":
                if notes is not None: notes.append(("wrap", len(out), None, None, n))
                continue
            if re.fullmatch(r"place\s+\w+\s*\{", s):
                stop(src, n, "`place` takes no label name; write `place { ... }` before the instruction or its label")
            m = re.fullmatch(r'place\s*(?:"(\w+)"\s*)?\{', s)
            if m or re.fullmatch(r"check\s*\{", s):
                what = "place" if m else "check"
                if env: stop(src, n, f"fn {fn}: a {what} inside an unroll block")
                body, i = block(lines, i)
                said = expand_place_block(body, what)
                if notes is not None:
                    notes.append(("at" if m else "check", len(out), m.group(1) if m else None, said, n))
                continue
            if re.fullmatch(r"budget\s*\{", s):
                if env: stop(src, n, f"fn {fn}: a budget inside an unroll block")
                if budget[0] is not None: stop(src, n, f"fn {fn}: a second budget")
                body, i = block(lines, i)
                budget[0] = budget_of(src, n, body); continue
            m = re.fullmatch(r'entry\s+"(\w+)"', s)
            if m:
                if env: stop(src, n, f"fn {fn}: an entry inside an unroll block")
                if notes is not None: notes.append(("entry", len(out), m.group(1)))
                continue
            if re.fullmatch(r"def\s+\w+\s*\(.*\)\s*\{", s): stop(src, n, "`def` is not a form of Ode any more: write an `inline fn`, outside the function")
            if re.match(r"reg\b", s):
                if env: stop(src, n, f"fn {fn}: a name for a register inside an unroll block")
                rest = s[3:].strip()
                parts = [p.strip() for p in rest.split(",") if p.strip()]
                if not parts:
                    stop(src, n, "expected `reg NAME = REGISTER`")
                for part in parts:
                    m = re.fullmatch(r"(\w+)\s*=\s*(\w+)", part)
                    if not m:
                        stop(src, n, f"malformed `reg` declaration `{part}` (expected `reg NAME = REGISTER`)")
                    name, register = m.groups()
                    if register not in whole: stop(src, n, f"`{register}` is no register")
                    if name in whole or name in _reserved_for(target): stop(src, n, _reserved_err("a register", name, target))
                    if name in names or (frame[0] is not None and name in frame[0][1]): stop(src, n, f"`{name}` is a name already")
                    names[name] = register
                continue
            if re.fullmatch(r"frame\s*\{", s):
                if env: stop(src, n, f"fn {fn}: a frame inside an unroll block")
                if frame[0] is not None: stop(src, n, f"fn {fn}: a second frame")
                body, i = block(lines, i)
                frame[0] = frame_of(src, n, body, set(names), target); continue
            for k, v in env.items():
                s = re.sub(r"\$" + k + r"\b", v, s)
            typed = s
            call_op = "bl" if target == "arm64" else "call"
            tail_op = "b" if target == "arm64" else "jmp"
            m = re.fullmatch(rf"({call_op}|{tail_op})\s+(\w+)", s)
            if m and m.group(2) in names:
                stop(src, n, f"`{m.group(2)}` is the name of a register here ({names[m.group(2)]}), and `{m.group(1)}` takes the name a linker knows a function by")
            if names:                # a register's name, wherever an operand has it (never the instruction's own name)
                put = lambda text: re.sub(r"(?<![@#$\w.])(?:" + "|".join(map(re.escape, names)) + r")\b", lambda g: names[g.group(0)], text)
                m = None if ":=" in s else re.match(r"\w+\(|\S+\s+", s)
                s = put(s) if ":=" in s else s[:m.end()] + put(s[m.end():]) if m else s
            if re.search(r"\bframe\.\w+\b", s):
                if frame[0] is None:
                    what = re.search(r"\bframe\.\w+\b", s).group(0)
                    stop(src, n, f"`{what}`, and fn {fn} has said no frame yet")
                def _frame_const(g):
                    key = g.group(1)
                    if key == "size": return str(frame[0][0])
                    if key in frame[0][1]: return str(frame[0][1][key][0])
                    stop(src, n, f"`{key}` is no field of the function's frame (fields: {', '.join(frame[0][1])})")
                s = re.sub(r"\bframe\.(\w+)\b", _frame_const, s)
            if ":=" in s: s = store(s, n, typed)
            m = re.fullmatch(r"(\w+)\((.*)\)", s)
            if m: stop(src, n, f"raw assembly takes instructions, not a use of `{m.group(1)}(...)`")
            if target == "x86_64":
                m = re.fullmatch(r"(call|jmp)\s+(\w+)", s)
                if m and m.group(2) not in REGISTERS: s = f"{m.group(1)} CALL({m.group(2)})"          # a function, by the name a linker knows it by
            s = re.sub(r"@(\w+)", lambda g: f".Lode_{fn}_{g.group(1)}", s)
            ref = re.search(r"#[A-Za-z_]\w*", s)
            if ref:
                stop(src, n, f"`{ref[0]}` names file data; Ode 2.0 has no such declaration")
            s = re.sub(r"\s+", " ", s)
            emit(n, s, typed)

    run(numbered, {}, [])
    if meta is not None:
        meta["regs"] = dict(names)
        meta["frame"] = frame[0]
        meta["budget"] = dict(budget[0] or {})
    return out


def found(src, name, target=None, parsed=None, stores=()):
    """Read instructions and the names used in their annotations from one parse."""
    import ode_unified
    if parsed is None:
        parsed = ode_unified.parse_unified(read_source(src), src, stores=stores, target=target)
    arch, data, _, fns = ode_unified.target_source_view(parsed, target, src)
    got = [(symbol, [(first + k, line) for k, line in enumerate(lines)]) for n, symbol, lines, first in fns if n == name]
    if len(got) != 1: sys.exit(f"{src}: no `fn {name}`")
    params = ode_unified._collect_param_names(parsed["fns_by_name"][name]["params_text"])
    return arch, data, *got[0], params


def assembly(src, name, symbol=None, target=None, stores=()):
    """Display the instructions. Prover annotations are not part of the object."""
    target, _, own, lines, params = found(src, name, target=target, stores=stores)
    symbol = symbol or own
    notes = []
    ins = expand(src, name, lines, notes, target=target, contract_params=params)
    for note in reversed(notes):
        if note[0] == "entry":
            ins[note[1]:note[1]] = [f".global {note[2]}", f"{note[2]}:"]
    # A leading alignment directive belongs before the entry symbols, not
    # after them: padding inside a labelled entry changes the called code.
    alignment = ins.pop(0) if ins and ins[0].startswith(".p2align ") else ".p2align 4"
    if target == "arm64":
        text = ("// Printed by odec.py from " + src.split("/")[-1] + ". Not written or edited by hand.\n"
                ".text\n"
                f".globl {symbol}\n.type {symbol}, %function\n{alignment}\n{symbol}:\n")
        text += "".join((x + "\n") if x.endswith(":") else ("    " + x + "\n") for x in ins)
        text += f".size {symbol}, .-{symbol}\n"
        return text
    text = ("// Printed by odec.py from " + src.split("/")[-1] + ". Not written or edited by hand.\n"
            "#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,\"\",%progbits\n#endif\n"
            "#ifdef __APPLE__\n#define CALL(f) _##f\n#else\n#define CALL(f) f@PLT\n#endif\n"
            ".intel_syntax noprefix\n")
    text += f".text\n.global {symbol}\n.global _{symbol}\n{alignment}\n{symbol}:\n_{symbol}:\n"
    text += "".join((x + "\n") if x.endswith(":") else ("    " + x + "\n") for x in ins)
    return text


def elf(src, name, symbol, expanded, typed, notes, data, where=None, target="x86_64", locs=None):
    """A function's ELF object by the instruction table (`../core/asm.py` or `../arm64/asm.py`). Where the
    assembler refuses, the source line is named: that of the first instruction that the assembler refuses by
    itself, or that jumps to a label the function has not. `typed`: for each of `expanded`, (its line's
    number, the line as typed)."""
    asm_mod = _asm_mod(target)
    try: return asm_mod.build_elf(name, symbol, expanded, notes, data, where, locs=locs)
    except (ValueError, KeyError, IndexError) as e:
        labels = {x[:-1] for x in expanded if x.endswith(":")}
        for x, (n, was) in zip(expanded, typed):
            if x.endswith(":") or x.startswith("."): continue
            try: item = asm_mod.instruction(x)
            except ValueError as why:
                low = was.strip()
                if low == "calling" or low.startswith("calling ") or low.startswith("calling{"):
                    stop(src, n, f"`{was}`: `calling {{ ... }}` goes before the body brace (write `for {target} calling {{ ... }} {{ ... }}`)")
                if low.startswith("place ") and "{" in low:
                    stop(src, n, f"`{was}`: `place` takes no label name — write `place {{ ... }}` directly before the `@label:` line")
                said = str(why)
                stop(src, n, f"`{was}`: " + (said[:-len(x) - 2] if said.endswith(": " + x) else said))
            if item[0] == "jump" and item[2] not in labels:
                is_ext_tail = (
                    ((target == "arm64" and item[1].row.name == "b") or (target != "arm64" and item[1] == "jmp"))
                    and not item[2].startswith(".")
                )
                if not is_ext_tail:
                    label = re.search(r"@\w+", was)
                    stop(src, n, f"`{was}`: the function has no label `{label.group(0) if label else item[2]}`")
        raise SystemExit(f"odec: {src}: fn {name}: {e}") from None


def compile_info(src, name, symbol=None, target=None, parsed=None, stores=()):
    """Compile one function to ELF bytes and return its full metadata (target, symbol, ELF bytes, exact
    pc-to-source line_map, user register names, frame layout, label offsets, and per-entry places text)."""
    target, data, own, lines, cparams = found(src, name, target=target, parsed=parsed, stores=stores)
    sym = symbol or own
    notes, typed, meta = [], [], {}
    expanded = expand(src, name, lines, notes, typed, target=target, meta=meta, contract_params=cparams)
    entries = {sym} | {note[2] for note in notes if note[0] == "entry"}
    for note in notes:
        if note[0] == "at" and note[2] is not None and note[2] not in entries:
            stop(src, note[4], f"fn {name}: a place for `{note[2]}`, which is no entry of the function")
    at_notes = [note for note in notes if note[0] == "at"]
    check_notes = [note for note in notes if note[0] == "check"]
    wrap_notes = [note for note in notes if note[0] == "wrap"]
    non_at = [note for note in notes if note[0] not in ("at", "check", "wrap")]
    elf_notes = (non_at
                 + [("at", note[1], f".Lode_at_{k}") for k, note in enumerate(at_notes)]
                 + [("at", note[1], f".Lode_chk_{k}") for k, note in enumerate(check_notes)]
                 + [("at", note[1], f".Lode_wrap_{k}") for k, note in enumerate(wrap_notes)])
    where, locs = {}, []
    blob = elf(src, name, sym, expanded, typed, elf_notes, data, where=where, target=target, locs=locs)
    base = where[sym]
    starts = {off for off, _, _ in locs}
    for kind, label, sites in (("place", "at", at_notes), ("check", "chk", check_notes)):
        for k, note in enumerate(sites):
            pc = where[f".Lode_{label}_{k}"]
            if pc not in starts or pc < where[note[2] or sym]:
                stop(src, note[4], f"fn {name}: no instruction at this {kind}; put the block before its instruction")
    line_map = []
    for off, blen, idx in locs:
        ln, was = typed[idx]
        line_map.append({
            "pc": off - base,
            "len": blen,
            "file": src,
            "line": ln,
            "typed": was,
            "asm": expanded[idx],
        })
    places_by_entry = {}
    for entry in sorted(entries):
        mine = [(k, note) for k, note in enumerate(at_notes) if (note[2] or sym) == entry]
        parts = []
        if mine:
            parts.append("".join(
                f"place +0x{where[f'.Lode_at_{k}'] - where[entry]:x} {{\n"
                + "".join(f"    {line}\n" for line in note[3]) + "}\n"
                for k, note in mine
            ))
        if check_notes:
            parts.append("".join(
                f"check +0x{where[f'.Lode_chk_{k}'] - where[entry]:x} {{\n"
                + "".join(f"    {line}\n" for line in note[3]) + "}\n"
                for k, note in enumerate(check_notes)
                if where[f'.Lode_chk_{k}'] >= where[entry]
            ))
        if wrap_notes:
            parts.append("".join(
                f"wrap +0x{where[f'.Lode_wrap_{k}'] - where[entry]:x}\n"
                for k in range(len(wrap_notes))
                if where[f'.Lode_wrap_{k}'] >= where[entry]
            ))
        places_by_entry[entry] = "".join(parts)
    frame_info = None
    if meta["frame"] is not None:
        fsize, ffields = meta["frame"]
        frame_info = {
            "size": fsize,
            "fields": [
                {"name": fn_, "offset": off, "count": cnt, "elem": elem, "bytes": cnt * elem}
                for fn_, (off, cnt, elem) in ffields.items()
            ],
        }
    code_bytes = (line_map[-1]["pc"] + line_map[-1]["len"]) if line_map else 0
    return {
        "target": target,
        "name": name,
        "symbol": sym,
        "elf": blob,
        "where": where,
        "line_map": line_map,
        "regs": meta["regs"],
        "frame": frame_info,
        "budget": meta["budget"],
        "pretty_names": dict(parsed.get("pretty_names") or {}) if parsed else {},
        "places": places_by_entry,
        "code_bytes": code_bytes,
    }


def build(src, name, obj, symbol=None, target=None, stores=(), parsed=None):
    """Write a function's ELF object using the instruction table."""
    blob = compile_info(src, name, symbol=symbol, target=target, stores=stores, parsed=parsed)["elf"]
    with open(obj, "wb") as f: f.write(blob)


def places(src, name, entry=None, target=None, stores=()):
    """Use the same byte offsets and proof annotations as the object producer."""
    info = compile_info(src, name, target=target, stores=stores)
    entry = entry or info["symbol"]
    if entry not in info["places"]:
        sys.exit(f"{src}: fn {name} has no entry `{entry}`")
    return info["places"][entry]


def main():
    a = sys.argv[1:]
    if len(a) == 3 and a[1] == "--all":
        os.makedirs(a[2], exist_ok=True)
        import ode_unified
        parsed = ode_unified.parse_unified(read_source(a[0]), a[0])
        names = parsed["fns_by_name"]
        for n in names: build(a[0], n, os.path.join(a[2], n + ".o"), parsed=parsed)
        print(f"{len(names)} functions of {os.path.basename(a[0])}: objects in {a[2]}"); return
    if len(a) in (3, 4) and a[2] == "--places": sys.stdout.write(places(a[0], a[1], *a[3:])); return
    if len(a) == 3 and a[2] == "--map":
        info = compile_info(a[0], a[1])
        for row in info["line_map"]:
            print(f"+0x{row['pc']:04x} ({row['len']:2d} B)  line {row['line']:4d}  {row['typed']:<36s} | {row['asm']}")
        return
    if len(a) == 2: sys.stdout.write(assembly(a[0], a[1])); return
    if len(a) == 3: build(a[0], a[1], a[2]); return
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
