#!/usr/bin/env python3
"""High-Level Ode Phase 1: Lexer, AST, Parser, Unrolling, Constant Folding & Target Tables."""
import re
from dataclasses import dataclass, field


class HLErr(ValueError):
    pass


# ---------------------------------------------------------------------------
# Detection: distinguish High-Level Ode blocks from raw-assembly blocks
# ---------------------------------------------------------------------------

_RAW_ASM_RE = re.compile(
    r"^(?:"
    r"@[A-Za-z_]\w*:|"
    r"reg\s+\w+\s*=|"
    r"frame\s*\{|"
    r"place\s*(?:\"[^\"]*\"\s*)?\{|"
    r"ret\b|"
    r"(?:mov|movzx|lea|cmp|cmov[a-z]+|push|pop|call|jmp|je|jne|jb|jbe|ja|jae|jl|jle|jg|jge|"
    r"ldrb|ldrh|ldr|strb|strh|str|csel|bl|b(?:\.[a-z]+)?|ld1|st1|eor|orr|ushr|rev32|ext|"
    r"vmov[a-z0-9]*|vp[a-z0-9]+|pshuf[a-z]+|pblend[a-z]+|padd[a-z]+|pxor|pand|por|psll[a-z]+|psrl[a-z]+|"
    r"vzeroupper|add|sub|and|or|xor|shl|shr|lsl|lsr|mul|imul)\s+"
    r")"
)

_HL_START_RE = re.compile(
    r"^(?:let\s+|var\s+|stack(?:\s*\([^)]*\))?\s+(?:var|let)\s+|buf\s+|while\s+|return(?:\s|$)|(?:for|unroll)\s+[A-Za-z_]\w*\s+in\s+|join(?:\s|$))"
)

_RAW_IF_CONDS = frozenset({
    "eq", "ne", "lt", "le", "gt", "ge", "lo", "ls", "hi", "hs",
    "ult", "ule", "ugt", "uge", "z", "nz", "b", "be", "a", "ae",
})


def is_hl_body(lines):
    """Return True if `lines` is a High-Level Ode block rather than raw assembly."""
    saw_hl = False
    for raw in lines:
        s = raw.split("//", 1)[0].strip()
        if not s or s in ("{", "}", "break", "continue"):
            continue
        if _HL_START_RE.match(s):
            saw_hl = True
            continue
        if s.startswith("if "):
            m = re.fullmatch(r"if\s+([A-Za-z_]\w*)\s*\{", s)
            if m and m.group(1) in _RAW_IF_CONDS:
                return False
            saw_hl = True
            continue
        if any(op in s for op in (":=", "+=", "-=", "+%=", "-%=", "&=", "|=", "^=", "<<=", ">>=", "select(", ".u16(", ".u32(", ".u64(", ".u32x4(", ".u32x16(")):
            saw_hl = True
            continue
        if re.match(r"^[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)?\s*\(", s):
            saw_hl = True
            continue
        if saw_hl and re.match(r"^place\s*\{", s):
            continue
        if _RAW_ASM_RE.match(s):
            # Ignore HL expressions/multiline maintains lines whose identifier happens to match an
            # assembly mnemonic (`b == spec.f(...)`, `bl = bl - len`, `add + 1`).
            if re.match(r"^[A-Za-z][A-Za-z0-9]*\s+(?:=|==|!=|<=|>=|<|>|&&|\|\|)", s):
                continue
            return False
    return saw_hl


_ASSIGN_OPS = (":=", "+=", "-=", "+%=", "-%=", "&=", "|=", "^=", "<<=", ">>=")
_CAST_TYPE_RE = re.compile(r"[ui](?:8|16|32|64|128|size)|u32x(?:4|16)|number|word")
_ASM_FORMS = {}
# Rows the tables give no written form (the assembler has its own for them): with an operand, and alone.
_CONTROL_WITH_OPERAND = ("call", "bl", "b")
_CONTROL_ALONE = ("ret",)
# What else only a block of instructions holds: a label, the name of a register, the frame.
_ASM_ONLY_RE = re.compile(r"^(?:@[A-Za-z_]\w*:|reg\s+\w+\s*=|frame\s*\{)")
BOTH_KINDS = "a body is all statements of the high-level language or all instructions"


def instruction_word(s):
    """The mnemonic the line `s` begins with, if it reads as an instruction: a word of either machine's
    table (or that word after a dot), then an operand, in a line that assigns nothing; or such a word alone
    where the instruction takes no operand (`ret`). A jump on a flag of AArch64 (`b.eq`) is `b`. Else None."""
    m = re.match(r"^\.?([A-Za-z][A-Za-z0-9]*)(\.[a-z]+)?(?:\s+(\S.*))?$", s)
    if not m or any(op in s for op in _ASSIGN_OPS):
        return None
    word, flag, rest = m.group(1), m.group(2), m.group(3)
    if rest is not None and re.match(r"^(?:=|==|!=|<=|>=|<|>|&&|\|\|)", rest):
        return None
    if flag:
        return word if (word == "b" and rest is not None) else None
    if word not in _ASM_FORMS:
        import odec
        _ASM_FORMS[word] = tuple(f for t in ("x86_64", "arm64") for f in odec._asm_mod(t).forms_for(word))
    forms = _ASM_FORMS[word]
    if rest is None:
        return word if (word in forms or word in _CONTROL_ALONE) else None
    return word if (forms or word in _CONTROL_WITH_OPERAND) else None


def asm_line(s):
    """What the line `s` is, where only a block of instructions holds such a line; else None."""
    if instruction_word(s):
        return "an instruction"
    if _ASM_ONLY_RE.match(s):
        return "a line of a block of instructions"
    return None


def mixed_body(lines):
    """((index, text) of the first line that is a statement of the high-level language, the same of the
    first that only a block of instructions holds) where a body has both; else None."""
    hl = asm = None
    for i, raw in enumerate(lines):
        s = raw.split("//", 1)[0].strip()
        if not s:
            continue
        if hl is None and _HL_START_RE.match(s) and not re.fullmatch(r"unroll\s+\w+\s+in\s+\d+\.\.\d+(?:\s+step\s+\d+)?\s*\{", s):          # (`x := 1` and `unroll i in N..M {` are valid in both)
            hl = (i, s)
        elif asm is None and asm_line(s):
            asm = (i, s)
        if hl is not None and asm is not None:
            return hl, asm
    return None


def asm_in_hl_text(raw):
    """What is said of the line `raw`, which only a block of instructions holds, met in a body of the
    high-level language; None if it is no such line."""
    what = asm_line(raw)
    if what is None:
        return None
    said = f"`{raw}` is {what}, in a body of the high-level language: {BOTH_KINDS}"
    word = instruction_word(raw)
    if word in _IN_PLACE_VEC4:
        ops = [o for o in re.split(r"[,\s]+", raw.split(None, 1)[1]) if o] if len(raw.split(None, 1)) == 2 else []
        # (operands that are all names are taken for the writer's variables: the instruction itself, written
        # with registers, has `.4s` on one at least)
        named = len(ops) == _IN_PLACE_VEC4[word] and all(re.fullmatch(r"[A-Za-z_]\w*", o) for o in ops)
        if not named:
            ops = ["x", "y"] if _IN_PLACE_VEC4[word] == 2 else ["x", "y", "wk" if word in ("sha256h", "sha256h2") else "z"]
        said += f"; as a statement, `{word}` is written `{ops[0]} := {word}({', '.join(ops)})`"
    return said


# ---------------------------------------------------------------------------
# Tokenizer
# ---------------------------------------------------------------------------

_KEYWORDS = frozenset({
    "let", "var", "if", "else", "while", "for",
    "break", "continue", "return", "select",
})

_TWO_THREE_OPS = (
    "+%=", "-%=", "<<=", ">>=", "+=", "-=", "&=", "|=", "^=", ":=",
    "+%", "-%", "*%", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "..",
)


@dataclass
class Tok:
    kind: str    # "id", "num", "op", "kw", "eof"
    val: str
    line: int


def tokenize_hl(lines, first_line, src):
    """Tokenize High-Level Ode lines while preserving exact 1-based source line numbers."""
    toks = []
    for idx, raw in enumerate(lines):
        lno = first_line + idx
        s = raw.split("//", 1)[0]
        i = 0
        n = len(s)
        while i < n:
            ch = s[i]
            if ch.isspace():
                i += 1
                continue
            if ch == "\n":
                i += 1
                continue
            if ch.isdigit():
                j = i
                if s[i:i + 2] in ("0x", "0X"):
                    j += 2
                    while j < n and (s[j] in "0123456789abcdefABCDEF_"):
                        j += 1
                else:
                    while j < n and (s[j].isdigit() or s[j] == "_"):
                        j += 1
                toks.append(Tok("num", s[i:j].replace("_", ""), lno))
                i = j
                continue
            if ch.isalpha() or ch == "_":
                j = i + 1
                while j < n and (s[j].isalnum() or s[j] == "_"):
                    j += 1
                word = s[i:j]
                toks.append(Tok("kw" if word in _KEYWORDS else "id", word, lno))
                i = j
                continue
            matched = None
            for op in _TWO_THREE_OPS:
                if s.startswith(op, i):
                    matched = op
                    break
            if matched is not None:
                toks.append(Tok("op", matched, lno))
                i += len(matched)
                continue
            if ch in "+-*/%&|^!<>()[]{}:;=,.":
                toks.append(Tok("op", ch, lno))
                i += 1
                continue
            raise HLErr(f"{src}: line {lno}: " + (asm_in_hl_text(s.strip()) or f"unexpected character {ch!r}"))
    toks.append(Tok("eof", "", first_line + len(lines)))
    return toks


# ---------------------------------------------------------------------------
# AST Nodes
# ---------------------------------------------------------------------------

@dataclass
class RawReg:
    reg: str
    line: int


@dataclass
class Num:
    val: int
    line: int

@dataclass
class Var:
    name: str
    line: int

@dataclass
class IndexLoad:
    buf: str
    idx: object
    width: str   # "u8", "u16", "u32", "u64", "u32x4", "u32x16"
    line: int

@dataclass
class BinOp:
    op: str      # +, -, *, +%, -%, *%, &, |, ^, <<, >>
    left: object
    right: object
    line: int

@dataclass
class Cmp:
    op: str      # ==, !=, <, <=, >, >=
    left: object
    right: object
    line: int

@dataclass
class BoolOp:
    op: str      # &&, ||
    left: object
    right: object
    line: int

@dataclass
class NotOp:
    expr: object
    line: int

@dataclass
class Select:
    cond: object
    then_e: object
    else_e: object
    line: int

@dataclass
class Call:
    name: str
    args: list
    line: int


def expr_children(e):
    """Yield the direct child expression nodes of an HL expression."""
    if isinstance(e, IndexLoad):
        return (e.idx,)
    if isinstance(e, (BinOp, Cmp, BoolOp)):
        return (e.left, e.right)
    if isinstance(e, NotOp):
        return (e.expr,)
    if isinstance(e, Select):
        return (e.cond, e.then_e, e.else_e)
    if isinstance(e, Call):
        return tuple(e.args)
    return ()


def map_expr(e, fn):
    """Recursively transform an HL expression bottom-up, then apply `fn` to the rebuilt node."""
    if isinstance(e, IndexLoad):
        rebuilt = IndexLoad(e.buf, map_expr(e.idx, fn), e.width, e.line)
    elif isinstance(e, BinOp):
        rebuilt = BinOp(e.op, map_expr(e.left, fn), map_expr(e.right, fn), e.line)
    elif isinstance(e, Cmp):
        rebuilt = Cmp(e.op, map_expr(e.left, fn), map_expr(e.right, fn), e.line)
    elif isinstance(e, BoolOp):
        rebuilt = BoolOp(e.op, map_expr(e.left, fn), map_expr(e.right, fn), e.line)
    elif isinstance(e, NotOp):
        rebuilt = NotOp(map_expr(e.expr, fn), e.line)
    elif isinstance(e, Select):
        rebuilt = Select(map_expr(e.cond, fn), map_expr(e.then_e, fn), map_expr(e.else_e, fn), e.line)
    elif isinstance(e, Call):
        rebuilt = Call(e.name, [map_expr(a, fn) for a in e.args], e.line)
    else:
        rebuilt = e
    return fn(rebuilt)


def _negate_cond(c):
    if isinstance(c, NotOp):
        return c.expr
    if isinstance(c, Cmp):
        inv = {"==": "!=", "!=": "==", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}[c.op]
        return Cmp(inv, c.left, c.right, c.line)
    if isinstance(c, BoolOp):
        op = "||" if c.op == "&&" else "&&"
        return BoolOp(op, _negate_cond(c.left), _negate_cond(c.right), c.line)
    return NotOp(c, getattr(c, "line", 0))


def _replace_reg_var_expr(e, var_loc, old_reg, new_reg):
    def rw(n):
        if isinstance(n, Var) and var_loc.get(n.name) == ("reg", old_reg):
            return RawReg(new_reg, n.line)
        if isinstance(n, RawReg) and n.reg == old_reg:
            return RawReg(new_reg, n.line)
        if isinstance(n, IndexLoad):
            if ((isinstance(n.buf, RawReg) and n.buf.reg == old_reg)
                    or (isinstance(n.buf, str) and var_loc.get(n.buf) == ("reg", old_reg))):
                return IndexLoad(RawReg(new_reg, n.line), n.idx, n.width, n.line)
        return n
    return map_expr(e, rw)

@dataclass
class LetStmt:
    name: str
    ty: str      # "u64", "u32", "u8", "u32x4", "u32x16", or None
    expr: object
    mutable: bool
    line: int
    on_stack: bool = False

@dataclass
class BufStmt:
    name: str
    size: int
    align: int
    line: int

@dataclass
class AssignStmt:
    target: str
    op: str      # :=, +=, -=, +%=, -%=, &=, |=, ^=, <<=, >>=
    expr: object
    line: int

@dataclass
class StoreStmt:
    buf: str
    idx: object
    width: str   # "u8", "u32", "u64", "u32x4", "u32x16"
    expr: object
    line: int

@dataclass
class IfStmt:
    cond: object
    then_body: list
    else_body: list
    line: int

@dataclass
class WhileStmt:
    cond: object
    maintains: list   # list of raw spec strings
    writes: list      # list of (buf, mode, idx_str, rhs_str)
    decreases: str    # raw spec string or None
    body: list
    line: int

@dataclass
class ForStmt:
    var: str
    lo: object
    hi: object
    step: int
    unroll: bool
    maintains: list
    writes: list
    decreases: str
    body: list
    line: int
    on_stack: object = False

@dataclass
class StackDeclStmt:
    names: list       # [var_name, ...]
    on_stack: object  # True or frozenset({"x86_64", ...})
    line: int

@dataclass
class ReturnStmt:
    expr: object      # may be None
    line: int

@dataclass
class BreakStmt:
    line: int

@dataclass
class ContinueStmt:
    line: int

@dataclass
class JoinStmt:
    facts: list
    line: int

@dataclass
class CheckStmt:
    facts: list
    line: int

@dataclass
class ExprStmt:
    expr: object      # e.g. store_u32x4(out, off, v) or helper(...)
    line: int

@dataclass
class BlockStmt:
    body: list        # lexical `{ ... }` block scope (flattened in `_alpha_rename_blocks`)
    line: int


# ---------------------------------------------------------------------------
# Recursive-Descent Parser
# ---------------------------------------------------------------------------

class HLParser:
    def __init__(self, lines, first_line, src):
        self.lines = lines
        self.first_line = first_line
        self.src = src
        self.toks = tokenize_hl(lines, first_line, src)
        self.i = 0
        for k in range(1, len(self.toks) - 1):
            before, t, after = self.toks[k - 1], self.toks[k], self.toks[k + 1]
            # `as` and a type after a value (the cast of another language); a variable may be named `as`
            if (t.kind == "id" and t.val == "as" and after.kind == "id" and _CAST_TYPE_RE.fullmatch(after.val) and after.line == t.line
                    and before.line == t.line and (before.kind in ("id", "num") or before.val in (")", "]"))):
                raise HLErr(
                    f"{src}: line {t.line}: `as {after.val}` is no part of the language: leave it out "
                    f"(a type is said where a variable is bound, `let x: u8 := ...`, and for a function's result, `-> u8`)"
                )

    def cur(self):
        return self.toks[self.i]

    def peek(self, val=None, kind=None):
        t = self.toks[self.i]
        if kind is not None and t.kind != kind:
            return False
        if val is not None and t.val != val:
            return False
        return True

    def take(self, val=None, kind=None):
        t = self.toks[self.i]
        if (kind is not None and t.kind != kind) or (val is not None and t.val != val):
            want = val or kind
            raise HLErr(f"{self.src}: line {t.line}: expected {want!r}, got {t.val or t.kind!r}")
        self.i += 1
        return t

    def maybe(self, val):
        if self.toks[self.i].val == val:
            self.i += 1
            return True
        return False

    def _raw_spec_until(self, stop_words, stop_on_stmt=False):
        """Capture a raw Ode specification expression up to a clause/brace/comma/semicolon or next statement."""
        parts = []
        pdepth = 0
        bdepth = 0
        start_line = self.cur().line
        prev_line = start_line
        stmt_kws = {"let", "var", "buf", "if", "while", "for", "return", "break", "continue", "join", "}"}
        cont_ops = {"==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "/", "%", "&&", "||", "="}
        while not self.peek(kind="eof"):
            t = self.cur()
            if pdepth == 0 and bdepth == 0:
                if t.val in ("{", "}"):
                    break
                if t.val in stop_words and parts:
                    break
                if t.val == "," and "COMMA" in stop_words:
                    break
                if t.val == ";" and "SEMI" in stop_words:
                    break
                if (
                    stop_on_stmt
                    and parts
                    and t.line > prev_line
                    and parts[-1] not in cont_ops
                    and (t.val in stmt_kws or t.kind == "id")
                ):
                    break
            if t.val == "(":
                pdepth += 1
            elif t.val == ")":
                pdepth = max(0, pdepth - 1)
            elif t.val == "[":
                bdepth += 1
            elif t.val == "]":
                bdepth = max(0, bdepth - 1)
            parts.append(t.val)
            prev_line = t.line
            self.i += 1
        if not parts:
            raise HLErr(f"{self.src}: line {start_line}: expected specification expression")
        return _join_spec_tokens(parts)

    def parse_block_stmts(self, until_brace=False):
        stmts = []
        while not self.peek(kind="eof"):
            if until_brace and self.peek("}"):
                break
            if self.maybe(";"):
                continue
            stmts.append(self.parse_stmt())
            self.maybe(";")
        return stmts

    def parse_block(self):
        self.take("{")
        stmts = self.parse_block_stmts(until_brace=True)
        self.take("}")
        return stmts

    def parse_loop_clauses(self):
        maintains = []
        writes = []
        decreases = None
        stop = {"maintains", "writes", "decreases"}
        while self.cur().val in stop:
            head = self.take()
            kw = head.val
            if kw == "maintains":
                while True:
                    expr = self._raw_spec_until(stop | {"COMMA"})
                    maintains.append(expr)
                    if not self.maybe(","):
                        break
            elif kw == "decreases":
                decreases = self._raw_spec_until(stop)
            elif kw == "writes":
                buf_nm = self.take(kind="id").val
                if not self.maybe("["):
                    raise HLErr(
                        f"{self.src}: line {head.line}: malformed `writes` clause after `{buf_nm}` "
                        f"(got `{self.cur().val}`); write `writes {buf_nm}[.. i] = f(args)` "
                        f"or `writes {buf_nm}[lo ..] = f(args)`"
                    )
                if self.maybe(".."):
                    idx_s = self._raw_spec_until({"BRANCH_END", "]"})
                    self.take("]")
                    mode, where = "prefix", f".. {idx_s}"
                else:
                    idx_s = self._raw_spec_until({".."})
                    self.take("..")
                    if not self.peek("]"):
                        bad_hi = self._raw_spec_until({"BRANCH_END", "]"})
                        raise HLErr(
                            f"{self.src}: line {head.line}: `writes` accepts prefix `{buf_nm}[.. hi]` "
                            f"(omit leading `0`) or suffix `{buf_nm}[lo ..]`; fixed slice `{buf_nm}[{idx_s}..{bad_hi}]` "
                            f"is not supported"
                        )
                    self.take("]")
                    mode, where = "suffix", f"{idx_s} .."
                if not self.maybe("="):
                    raise HLErr(
                        f"{self.src}: line {head.line}: malformed `writes` clause — expected `=` after "
                        f"`{buf_nm}[{where}]` (got `{self.cur().val}`); write `writes {buf_nm}[{where}] = f(args)`"
                    )
                # There is one way to write what follows `=`: the use of a definition, which names the whole list.
                use, after = written_list(self._raw_spec_until(stop))
                whole = f"{self.src}: line {head.line}: after `=` a `writes` clause names the whole list by the use of a definition"
                if use is None:
                    raise HLErr(
                        f"{whole}, as the contract's `ensures {buf_nm} = f(args)` does "
                        f"(define `def f(args) {{ [ E for j in 0..N ] }}` for the whole result list, not a prefix slice or inline list): "
                        f"write `writes {buf_nm}[{where}] = f(args)`"
                    )
                if after:
                    raise HLErr(f"{whole}, and nothing after it (where the bytes are is said once, before `=`): "
                                f"write `writes {buf_nm}[{where}] = {use}`")
                writes.append((buf_nm, mode, idx_s, use))
        return maintains, writes, decreases

    def parse_stmt(self):
        t = self.cur()
        if t.val in ("let", "var") or (
            t.val == "stack"
            and (
                (self.i + 1 < len(self.toks) and (
                    self.toks[self.i + 1].val in ("let", "var", "for")
                    or self.toks[self.i + 1].val == "("
                    or (self.toks[self.i + 1].kind == "id" and self.toks[self.i + 1].val not in (":=", "+=", "-="))
                ))
            )
        ):
            on_stack = False
            stack_line = t.line
            if t.val == "stack":
                self.i += 1
                if self.maybe("("):
                    arches = []
                    while True:
                        a = self.take(kind="id").val
                        if a not in ("x86_64", "arm64"):
                            raise HLErr(
                                f"{self.src}: line {t.line}: unknown architecture `{a}` in `stack(...)` "
                                f"(expected `x86_64` or `arm64`)"
                            )
                        arches.append(a)
                        if not self.maybe(","):
                            break
                    self.take(")")
                    on_stack = frozenset(arches)
                else:
                    on_stack = True
                t = self.cur()
                if t.val == "for":
                    self.i += 1
                    vname = self.take(kind="id").val
                    self.take("in")
                    lo = self.parse_expr()
                    self.take("..")
                    hi = self.parse_expr()
                    step = 1
                    if self.maybe("step"):
                        step = int(self.take(kind="num").val, 0)
                        if step <= 0:
                            raise HLErr(f"{self.src}: line {t.line}: `step` must be positive")
                    if self.maybe("unroll"):
                        raise HLErr(f"{self.src}: line {t.line}: `stack` cannot be combined with `unroll`")
                    maintains, writes, decreases = self.parse_loop_clauses()
                    body = self.parse_block()
                    return ForStmt(vname, lo, hi, step, False, maintains, writes, decreases, body, t.line, on_stack=on_stack)
                if t.val not in ("let", "var"):
                    if t.kind == "id":
                        names = [self.take(kind="id").val]
                        while self.maybe(","):
                            names.append(self.take(kind="id").val)
                        if self.cur().val == ":":
                            arch_s = f"({','.join(sorted(on_stack))})" if isinstance(on_stack, frozenset) else ""
                            raise HLErr(
                                f"{self.src}: line {stack_line}: grouped `stack{arch_s} ...` inside a function body "
                                f"lists parameter/variable names without `: type` (write `stack{arch_s} {', '.join(names)}` "
                                f"inside the body, or put `stack{arch_s} {names[-1]}: <type>` in the `fn(...)` parameter list)"
                            )
                        return StackDeclStmt(names, on_stack, stack_line)
                    raise HLErr(
                        f"{self.src}: line {t.line}: expected `var`, `let`, `for`, or variable name(s) after `stack(...)`, "
                        f"got {t.val or t.kind!r}"
                    )
            mutable = (t.val == "var")
            self.i += 1
            nm = self.take(kind="id").val
            ty = None
            if self.maybe(":"):
                ty = self.take().val
                if ty == "number":
                    ty = "u64"
                elif ty not in LOCAL_VALUE_TYPES:
                    if ty.isdigit() and self.cur().val == "bytes":
                        raise HLErr(
                            f"{self.src}: line {t.line}: local byte buffers use `buf {nm}[{ty}]` (with optional `align A`), "
                            f"not `{t.val} {nm}: {ty} bytes`"
                        )
                    if ty in ("i32", "i64", "u16", "i16", "i8", "usize", "bool"):
                        raise HLErr(
                            f"{self.src}: line {t.line}: unknown type `{ty}` "
                            f"(scalar locals are unsigned `u64` / `number`, `u32`, or `u8`; "
                            f"SIMD vectors are `u32x4`, `u32x16`)"
                        )
                    raise HLErr(f"{self.src}: line {t.line}: unknown type `{ty}` (expected u64, number, u32, u8, u32x4, u32x16)")
            if mutable:
                if self.peek("="):
                    raise HLErr(
                        f"{self.src}: line {t.line}: use `:=` to initialize `var {nm}` "
                        f"(in Ode, `:=` initializes/updates mutable state and `=` is for definitions)"
                    )
                if not self.peek(":="):
                    ty_s = f": {ty}" if ty else ": u64"
                    got = self.cur().val or self.cur().kind
                    raise HLErr(
                        f"{self.src}: line {t.line}: `var {nm}` requires an initial value "
                        f"(write `var {nm}{ty_s} := <expr>`, got {got!r})"
                    )
                self.take(":=")
            else:
                if not (self.maybe(":=") or self.maybe("=")):
                    got = self.cur().val or self.cur().kind
                    raise HLErr(
                        f"{self.src}: line {t.line}: `let {nm}` requires an initializer "
                        f"(expected `:=` or `=`, got {got!r})"
                    )
            expr = self.parse_expr()
            if self.cur().val in ("&&", "||"):
                raise HLErr(
                    f"{self.src}: line {self.cur().line}: boolean `{self.cur().val}` cannot be used as a standalone "
                    f"value expression; use it inside `if` / `while`, combine 0/1 comparisons with `&` / `|`, or write `select(...)`"
                )
            return LetStmt(nm, ty, expr, mutable, t.line, on_stack=on_stack)

        if t.val == "buf" and self.toks[self.i + 1].kind == "id" and self.toks[self.i + 2].val == "[":
            self.i += 1
            nm = self.take(kind="id").val
            self.take("[")
            sz = int(self.take(kind="num").val, 0)
            self.take("]")
            align = 16
            if self.maybe("align"):
                align = int(self.take(kind="num").val, 0)
            return BufStmt(nm, sz, align, t.line)

        if t.val == "{":
            self.i += 1
            body = self.parse_block_stmts(until_brace=True)
            self.take("}")
            return BlockStmt(body, t.line)

        if t.val == "if":
            self.i += 1
            cond = self.parse_cond()
            then_b = self.parse_block()
            else_b = []
            if self.maybe("else"):
                if self.peek("if"):
                    else_b = [self.parse_stmt()]
                else:
                    else_b = self.parse_block()
            return IfStmt(cond, then_b, else_b, t.line)

        if t.val == "while":
            self.i += 1
            cond = self.parse_cond()
            maintains, writes, decreases = self.parse_loop_clauses()
            body = self.parse_block()
            return WhileStmt(cond, maintains, writes, decreases, body, t.line)

        if t.val in ("for", "unroll"):
            is_unroll_kw = (t.val == "unroll")
            self.i += 1
            vname = self.take(kind="id").val
            self.take("in")
            lo = self.parse_expr()
            self.take("..")
            hi = self.parse_expr()
            step = 1
            unroll = is_unroll_kw
            if self.maybe("step"):
                step = int(self.take(kind="num").val, 0)
                if step <= 0:
                    raise HLErr(f"{self.src}: line {t.line}: `step` must be positive")
            elif self.cur().kind == "id" and re.fullmatch(r"step\d+", self.cur().val):
                bad_step = self.cur()
                raise HLErr(
                    f"{self.src}: line {bad_step.line}: missing space in `{bad_step.val}` "
                    f"(write `step {bad_step.val[4:]}`)"
                )
            if not is_unroll_kw and self.maybe("unroll"):
                raise HLErr(
                    f"{self.src}: line {t.line}: use `unroll {vname} in ...` "
                    f"instead of `for {vname} in ... unroll`"
                )
            maintains, writes, decreases = self.parse_loop_clauses()
            body = self.parse_block()
            return ForStmt(vname, lo, hi, step, unroll, maintains, writes, decreases, body, t.line)

        if t.val == "return":
            self.i += 1
            if self.peek("}") or self.peek(";") or self.peek(kind="eof"):
                return ReturnStmt(None, t.line)
            ret_e = self.parse_expr()
            if self.cur().val in ("&&", "||"):
                raise HLErr(
                    f"{self.src}: line {self.cur().line}: boolean `{self.cur().val}` cannot be used as a standalone "
                    f"value expression; use it inside `if` / `while`, combine 0/1 comparisons with `&` / `|`, or write `select(...)`"
                )
            return ReturnStmt(ret_e, t.line)

        if t.val == "break":
            self.i += 1
            return BreakStmt(t.line)

        if t.val == "continue":
            self.i += 1
            return ContinueStmt(t.line)

        if t.val == "join":
            self.i += 1
            facts = []
            while self.peek("maintains"):
                self.i += 1
                while True:
                    facts.append(self._raw_spec_until({"maintains", "COMMA", "SEMI"}, stop_on_stmt=True))
                    if not self.maybe(","):
                        break
            return JoinStmt(facts, t.line)

        if t.val == "place" and self.i + 1 < len(self.toks) and self.toks[self.i + 1].val == "{":
            self.i += 2
            facts = []
            while not self.peek("}") and not self.peek(kind="eof"):
                if self.maybe(";"):
                    continue
                if self.maybe("fact") or self.maybe("maintains"):
                    facts.append(self._raw_spec_until({"fact", "maintains", "}", "SEMI"}, stop_on_stmt=False))
                else:
                    fl = self.toks[self.i].line
                    parts = []
                    depth = 0
                    while not self.peek(kind="eof"):
                        cur = self.toks[self.i]
                        if depth == 0 and (cur.val in ("}", ";") or (parts and cur.line != fl)):
                            break
                        if cur.val in ("(", "["):
                            depth += 1
                        elif cur.val in (")", "]"):
                            depth = max(0, depth - 1)
                        parts.append(cur.val)
                        self.i += 1
                    txt = _join_spec_tokens(parts).strip()
                    if txt:
                        facts.append(txt)
                self.maybe(";")
            self.take("}")
            return JoinStmt(facts, t.line)

        # Assignment, store, or call statement
        if t.kind == "id":
            nxt = self.toks[self.i + 1]
            # 1. `out[idx] := expr`
            if nxt.val == "[":
                nm = self.take(kind="id").val
                self.take("[")
                idx_e = self.parse_expr()
                self.take("]")
                self.take(":=")
                val_e = self.parse_expr()
                return StoreStmt(nm, idx_e, "u8", val_e, t.line)
            # 2. `out.u32x4(idx) := expr` / `out.u32x16(idx) := expr` / `out.u32(idx) := expr` / `out.u64(idx) := expr`
            if nxt.val == "." and self.i + 2 < len(self.toks) and self.toks[self.i + 2].val in ("u32", "u64", "u32x4", "u32x16"):
                save = self.i
                nm = self.take(kind="id").val
                self.take(".")
                w = self.take().val
                self.take("(")
                idx_e = self.parse_expr()
                self.take(")")
                if self.maybe(":="):
                    val_e = self.parse_expr()
                    return StoreStmt(nm, idx_e, w, val_e, t.line)
                self.i = save
            # 3. `x op= expr`
            if nxt.val in (":=", "+=", "-=", "+%=", "-%=", "&=", "|=", "^=", "<<=", ">>="):
                nm = self.take(kind="id").val
                op = self.take().val
                val_e = self.parse_expr()
                if self.cur().val in ("&&", "||"):
                    raise HLErr(
                        f"{self.src}: line {self.cur().line}: boolean `{self.cur().val}` cannot be used as a standalone "
                        f"value expression; use it inside `if` / `while`, combine 0/1 comparisons with `&` / `|`, or write `select(...)`"
                    )
                return AssignStmt(nm, op, val_e, t.line)
            if nxt.val == "=":
                raise HLErr(
                    f"{self.src}: line {t.line}: use `:=` to assign `{t.val}` "
                    f"(in Ode, `:=` updates a variable and `=` is for definitions)"
                )
            # 4. Bare function/intrinsic call statement
            first = self.i
            expr = self.parse_expr()
            if isinstance(expr, Call):
                return ExprStmt(expr, t.line)
            if (
                t.kind == "id"
                and t.val.startswith("if")
                and len(t.val) > 2
                and (t.val[2].islower() or t.val[2] == "_")
                and self.cur().val in ("{", "==", "!=", "<", "<=", ">", ">=", "&&", "||")
            ):
                raise HLErr(
                    f"{self.src}: line {t.line}: unexpected `{t.val}` at start of statement "
                    f"(did you mean `if {t.val[2:]} ...`?)"
                )
            raise HLErr(
                self._an_instruction(t)
                or self._a_value_alone(first)
                or f"{self.src}: line {t.line}: unexpected `{t.val}` — expected assignment or call statement"
            )

        if t.val == "select":
            raise HLErr(
                f"{self.src}: line {t.line}: `select(...)` is an expression, not a statement "
                f"(bind it with `let x := select(...)`, `x := select(...)`, or `return select(...)`)"
            )
        if t.val == "(":
            raise HLErr(
                f"{self.src}: line {t.line}: unexpected token '(' at start of statement "
                f"(bind expressions with `let x := (...)` or `return (...)`, and omit outer parentheses around `if`/`while` conditions)"
            )
        raise HLErr(self._an_instruction(t) or f"{self.src}: line {t.line}: unexpected token {t.val!r} at start of statement")

    def _a_value_alone(self, first):
        """What to say where the statement that began at token `first` was a value and nothing else, on one
        line; else None. The value is given as written where it has its line to itself."""
        t, last, nxt = self.toks[first], self.toks[self.i - 1], self.cur()
        if last.line != t.line or not (nxt.val == "}" or nxt.line > t.line):        # (the end of the body is on a later line)
            return None
        said = f"{self.src}: line {t.line}: a value alone is no statement: give it as the result (`return ...`) or bind it (`let x := ...`)"
        if (first == 0 or self.toks[first - 1].line < t.line) and nxt.line > t.line:
            value = self.lines[t.line - self.first_line].split("//", 1)[0].strip()
            said = (f"{self.src}: line {t.line}: `{value}` is a value, and a value alone is no statement: "
                    f"give it as the result (`return {value}`) or bind it (`let x := {value}`)")
        return said

    def _an_instruction(self, t):
        """What to say where the line `t` begins is no statement and only a block of instructions holds it; else None."""
        said = asm_in_hl_text(self.lines[t.line - self.first_line].split("//", 1)[0].strip())
        return f"{self.src}: line {t.line}: {said}" if said else None

    # -- Boolean conditions --
    def parse_cond(self):
        return self._parse_or_cond()

    def _parse_or_cond(self):
        left = self._parse_and_cond()
        while self.maybe("||"):
            ln = self.toks[self.i - 1].line
            left = BoolOp("||", left, self._parse_and_cond(), ln)
        return left

    def _parse_and_cond(self):
        left = self._parse_atom_cond()
        while self.maybe("&&"):
            ln = self.toks[self.i - 1].line
            left = BoolOp("&&", left, self._parse_atom_cond(), ln)
        return left

    def _parse_atom_cond(self):
        t = self.cur()
        if self.maybe("!"):
            return NotOp(self._parse_atom_cond(), t.line)
        if self.peek("("):
            # Disambiguate `(cond)` vs `(expr) < expr` by speculative parse
            save = self.i
            self.i += 1
            try:
                c = self.parse_cond()
                self.take(")")
                if self.cur().val not in ("+", "-", "*", "+%", "-%", "*%", "&", "|", "^", "<<", ">>", "==", "!=", "<", "<=", ">", ">="):
                    return c
            except HLErr:
                pass
            self.i = save
        left = self._parse_arith()
        op_t = self.cur()
        if op_t.val not in ("==", "!=", "<", "<=", ">", ">="):
            if isinstance(left, Var) and left.name in ("true", "false"):
                raise HLErr(
                    f"{self.src}: line {left.line}: Ode conditions require a numeric comparison "
                    f"(not bare `{left.name}`; use e.g. `0 == 0` / `0 == 1`, or remove the constant branch)"
                )
            raise HLErr(f"{self.src}: line {op_t.line}: expected comparison operator (==, !=, <, <=, >, >=), got {op_t.val!r}")
        self.i += 1
        right = self._parse_arith()
        return Cmp(op_t.val, left, right, op_t.line)

    # -- Expressions --
    def parse_expr(self):
        return self._parse_cmp()

    def _parse_cmp(self):
        left = self._parse_arith()
        op_t = self.cur()
        if op_t.val in ("==", "!=", "<", "<=", ">", ">="):
            self.i += 1
            right = self._parse_arith()
            return Select(Cmp(op_t.val, left, right, op_t.line), Num(1, op_t.line), Num(0, op_t.line), op_t.line)
        return left

    def _parse_arith(self):
        return self._parse_bitor()

    def _parse_bitor(self):
        e = self._parse_bitxor()
        while self.maybe("|"):
            e = BinOp("|", e, self._parse_bitxor(), self.toks[self.i - 1].line)
        return e

    def _parse_bitxor(self):
        e = self._parse_bitand()
        while self.maybe("^"):
            e = BinOp("^", e, self._parse_bitand(), self.toks[self.i - 1].line)
        return e

    def _parse_bitand(self):
        e = self._parse_shift()
        while self.maybe("&"):
            e = BinOp("&", e, self._parse_shift(), self.toks[self.i - 1].line)
        return e

    def _parse_shift(self):
        e = self._parse_add()
        while self.cur().val in ("<<", ">>"):
            op = self.take()
            e = BinOp(op.val, e, self._parse_add(), op.line)
        return e

    def _parse_add(self):
        e = self._parse_mul()
        while self.cur().val in ("+", "-", "+%", "-%"):
            op = self.take()
            e = BinOp(op.val, e, self._parse_mul(), op.line)
        return e

    def _parse_mul(self):
        e = self._parse_atom()
        while self.cur().val in ("*", "*%", "/", "%"):
            op = self.take()
            e = BinOp(op.val, e, self._parse_atom(), op.line)
        return e

    def _parse_atom(self):
        t = self.cur()
        if t.kind == "num":
            self.i += 1
            return Num(int(t.val, 0), t.line)
        if t.val == "-":
            self.i += 1
            nt = self.take(kind="num")
            return Num(-int(nt.val, 0), t.line)
        if t.val == "(":
            self.i += 1
            e = self.parse_expr()
            self.take(")")
            return e
        if t.val == "select":
            self.i += 1
            self.take("(")
            cond = self.parse_cond()
            self.take(",")
            te = self.parse_expr()
            self.take(",")
            fe = self.parse_expr()
            self.take(")")
            return Select(cond, te, fe, t.line)
        if t.kind == "id":
            self.i += 1
            nm = t.val
            # Qualified call `alias.fn(...)` or typed load `buf.u32(i)`
            if self.maybe("."):
                mem = self.take().val
                if mem in ("u16", "u32", "u64", "u32x4", "u32x16") and self.peek("("):
                    self.take("(")
                    idx_e = self.parse_expr()
                    self.take(")")
                    return IndexLoad(nm, idx_e, mem, t.line)
                nm = f"{nm}.{mem}"
            if self.maybe("["):
                idx_e = self.parse_expr()
                self.take("]")
                return IndexLoad(nm, idx_e, "u8", t.line)
            if self.maybe("("):
                args = []
                if not self.peek(")"):
                    while True:
                        arg_e = self.parse_expr()
                        if self.peek("="):
                            anm = arg_e.name if isinstance(arg_e, Var) else "arg"
                            raise HLErr(
                                f"{self.src}: line {self.cur().line}: calls in Ode are positional — "
                                f"named argument `{anm} = ...` in `{nm}(...)` is not supported (pass the value directly)"
                            )
                        args.append(arg_e)
                        if not self.maybe(",") or self.peek(")"):
                            break
                self.take(")")
                return Call(nm, args, t.line)
            return Var(nm, t.line)
        if t.val == "if":
            raise HLErr(
                f"{self.src}: line {t.line}: specification `if ... then ... else ...` cannot appear inside an executable expression — "
                f"use an `if cond {{ ... }} else {{ ... }}` statement, or `select(a < b, t, f)` for one comparison with two eagerly evaluated arms"
            )
        raise HLErr(f"{self.src}: line {t.line}: unexpected token {t.val or t.kind!r} in expression")


_LIST_USE = re.compile(r"[A-Za-z_]\w*(?:\s*\.\s*[A-Za-z_]\w*)?\s*\(")       # `name(` or `alias.name(`


def written_list(text):
    """What follows `=` in a `writes` clause, taken apart: (the use of a definition that names the list,
    `f(args)`; what is written after its closing parenthesis). Where the text does not begin with such a use
    (a list written out in place, a use in parentheses), the first is None and the second is empty."""
    s = text.strip()
    m = _LIST_USE.match(s)
    if not m:
        return None, ""
    depth = 0
    for k in range(m.end() - 1, len(s)):
        if s[k] == "(":
            depth += 1
        elif s[k] == ")":
            depth -= 1
            if depth == 0:
                return s[:k + 1], s[k + 1:].strip()
    return None, ""


def _join_spec_tokens(parts):
    """Reconstruct readable Ode specification text from raw tokens."""
    out = []
    no_space_before = {")", "]", ",", "."}
    no_space_after = {"(", "[", "."}
    for tok in parts:
        if not out:
            out.append(tok)
            continue
        prev = out[-1].strip()
        last_ch = prev[-1] if prev else ""
        if tok in no_space_before or last_ch in no_space_after:
            out.append(tok)
        elif tok == "(" and (last_ch.isalnum() or last_ch == "_"):
            out.append(tok)
        elif tok == "[" and (last_ch.isalnum() or last_ch == "_" or last_ch == ")"):
            out.append(tok)
        else:
            out.append(" " + tok)
    return "".join(out)


# ---------------------------------------------------------------------------
# AST Helpers: Compile-time Unrolling, Variable/Call/Write-Set Analysis
# ---------------------------------------------------------------------------

def iter_real_asm(lines):
    """Yield stripped executable assembly lines, skipping blank lines, `@labels`,
    `wrap`, and `place { ... }` / `check { ... }` blocks."""
    in_block = False
    for raw in lines:
        s = raw.strip()
        if s in ("place {", "check {"):
            in_block = True
            continue
        if in_block:
            if s == "}":
                in_block = False
            continue
        if not s or s.startswith("@") or s == "wrap":
            continue
        yield s


def _fold_expr(e, env, *, require_u64=False):
    """Substitute variable constants from `env` and fold compile-time arithmetic and `select`s."""
    if not env:
        return e
    def rw(n):
        if isinstance(n, Var) and n.name in env:
            return Num(env[n.name], n.line)
        if isinstance(n, BinOp) and isinstance(n.left, Num) and isinstance(n.right, Num):
            val = _const_eval_binop(n.op, n.left.val, n.right.val)
            if val is not None and (not require_u64 or 0 <= val < (1 << 64)):
                return Num(val, n.line)
        if isinstance(n, Select):
            cv = _const_eval_cond(n.cond)
            if cv is not None:
                return n.then_e if cv else n.else_e
        return n
    return map_expr(e, rw)


def _subst_expr(e, vname, kval):
    return _fold_expr(e, {vname: kval}, require_u64=False)


def _const_eval_cond(c):
    if isinstance(c, Cmp) and isinstance(c.left, Num) and isinstance(c.right, Num):
        a, b = c.left.val, c.right.val
        if c.op == "==": return a == b
        if c.op == "!=": return a != b
        if c.op == "<": return a < b
        if c.op == "<=": return a <= b
        if c.op == ">": return a > b
        if c.op == ">=": return a >= b
    if isinstance(c, BoolOp):
        lv = _const_eval_cond(c.left)
        rv = _const_eval_cond(c.right)
        if c.op == "&&":
            if lv is False or rv is False: return False
            if lv is True and rv is True: return True
        if c.op == "||":
            if lv is True or rv is True: return True
            if lv is False and rv is False: return False
    if isinstance(c, NotOp):
        v = _const_eval_cond(c.expr)
        if v is not None: return not v
    return None


def _const_eval_binop(op, a, b):
    M64 = (1 << 64) - 1
    if op == "+": return a + b
    if op == "-": return a - b
    if op == "*": return a * b
    if op == "/" and b > 0: return a // b
    if op == "%" and b > 0: return a % b
    if op == "+%": return (a + b) & M64
    if op == "-%": return (a - b) & M64
    if op == "*%": return (a * b) & M64
    if op == "&": return a & b
    if op == "|": return a | b
    if op == "^": return a ^ b
    if op == "<<" and 0 <= b < 64: return a << b
    if op == ">>" and 0 <= b < 64: return a >> b
    return None


def _is_on_stack(on_stack, arch):
    if on_stack is True:
        return True
    if isinstance(on_stack, (set, frozenset, tuple, list)):
        return arch in on_stack
    return False


def _subst_spec_var(text, vname, kval):
    """Substitute loop-index identifier `vname -> kval` inside a specification clause,
    skipping record field accesses (`.vname`) and partial identifier matches."""
    if text is None:
        return None
    return re.sub(rf"(?<!\.)\b{re.escape(vname)}\b", str(kval), text)


def _subst_writes_var(writes, vname, kval):
    return [
        (b, md, _subst_spec_var(ix, vname, kval), _subst_spec_var(rh, vname, kval))
        for b, md, ix, rh in writes
    ]


def _subst_stmts(stmts, vname, kval):
    out = []
    shadowed = False
    for st in stmts:
        if shadowed:
            out.append(st)
            continue
        if isinstance(st, LetStmt):
            out.append(LetStmt(st.name, st.ty, _subst_expr(st.expr, vname, kval) if st.expr is not None else None, st.mutable, st.line, on_stack=st.on_stack))
            if st.name == vname:
                shadowed = True
        elif isinstance(st, BufStmt):
            out.append(st)
            if st.name == vname:
                shadowed = True
        elif isinstance(st, AssignStmt):
            out.append(AssignStmt(st.target, st.op, _subst_expr(st.expr, vname, kval), st.line))
        elif isinstance(st, StoreStmt):
            out.append(StoreStmt(st.buf, _subst_expr(st.idx, vname, kval), st.width, _subst_expr(st.expr, vname, kval), st.line))
        elif isinstance(st, IfStmt):
            c = _subst_expr(st.cond, vname, kval)
            cv = _const_eval_cond(c)
            if cv is True:
                out.extend(_subst_stmts(st.then_body, vname, kval))
            elif cv is False:
                out.extend(_subst_stmts(st.else_body, vname, kval))
            else:
                out.append(IfStmt(c, _subst_stmts(st.then_body, vname, kval), _subst_stmts(st.else_body, vname, kval), st.line))
        elif isinstance(st, WhileStmt):
            out.append(WhileStmt(
                _subst_expr(st.cond, vname, kval),
                [_subst_spec_var(m, vname, kval) for m in st.maintains],
                _subst_writes_var(st.writes, vname, kval),
                _subst_spec_var(st.decreases, vname, kval),
                _subst_stmts(st.body, vname, kval),
                st.line,
            ))
        elif isinstance(st, ForStmt):
            lo2 = _subst_expr(st.lo, vname, kval)
            hi2 = _subst_expr(st.hi, vname, kval)
            if st.var == vname:
                out.append(ForStmt(st.var, lo2, hi2, st.step, st.unroll, st.maintains, st.writes, st.decreases, st.body, st.line, on_stack=st.on_stack))
            else:
                out.append(ForStmt(
                    st.var, lo2, hi2, st.step, st.unroll,
                    [_subst_spec_var(m, vname, kval) for m in st.maintains],
                    _subst_writes_var(st.writes, vname, kval),
                    _subst_spec_var(st.decreases, vname, kval),
                    _subst_stmts(st.body, vname, kval),
                    st.line,
                    on_stack=st.on_stack,
                ))
        elif isinstance(st, ReturnStmt):
            out.append(ReturnStmt(_subst_expr(st.expr, vname, kval) if st.expr is not None else None, st.line))
        elif isinstance(st, JoinStmt):
            out.append(JoinStmt([_subst_spec_var(f, vname, kval) for f in st.facts], st.line))
        elif isinstance(st, CheckStmt):
            out.append(CheckStmt([_subst_spec_var(f, vname, kval) for f in st.facts], st.line))
        elif isinstance(st, ExprStmt):
            out.append(ExprStmt(_subst_expr(st.expr, vname, kval), st.line))
        elif isinstance(st, BlockStmt):
            out.append(BlockStmt(_subst_stmts(st.body, vname, kval), st.line))
        elif isinstance(st, (BreakStmt, ContinueStmt, StackDeclStmt)):
            out.append(st)
        else:
            raise HLErr(f"internal: unhandled statement {type(st).__name__} in _subst_stmts")
    return out


def _alpha_rename_blocks(stmts, param_names):
    """Give block-local `let`/`var` declarations that shadow or reuse a name in disjoint blocks
    distinct internal names (`name$k`) so linear-scan live ranges never bleed across disjoint scopes."""
    seen = set(param_names)
    seq = [0]

    def ren_expr(e, env):
        def rw(n):
            if isinstance(n, Var):
                return Var(env.get(n.name, n.name), n.line)
            if isinstance(n, IndexLoad) and isinstance(n.buf, str):
                return IndexLoad(env.get(n.buf, n.buf), n.idx, n.width, n.line)
            return n
        return map_expr(e, rw)

    def ren_spec(s, env):
        if not s:
            return s
        return re.sub(r"(?<!\.)\b[A-Za-z_]\w*\b", lambda m: env.get(m.group(0), m.group(0)), s)

    def fresh(nm):
        if nm not in seen:
            seen.add(nm)
            return nm
        seq[0] += 1
        out = f"{nm}${seq[0]}"
        seen.add(out)
        return out

    def ren_block(body, outer_env):
        env = dict(outer_env)
        out = []
        for st in body:
            if isinstance(st, LetStmt):
                e2 = ren_expr(st.expr, env) if st.expr is not None else None
                nm2 = fresh(st.name)
                env[st.name] = nm2
                out.append(LetStmt(nm2, st.ty, e2, st.mutable, st.line, on_stack=st.on_stack))
            elif isinstance(st, BufStmt):
                nm2 = fresh(st.name)
                env[st.name] = nm2
                out.append(BufStmt(nm2, st.size, st.align, st.line))
            elif isinstance(st, AssignStmt):
                out.append(AssignStmt(env.get(st.target, st.target), st.op, ren_expr(st.expr, env), st.line))
            elif isinstance(st, StoreStmt):
                out.append(StoreStmt(env.get(st.buf, st.buf), ren_expr(st.idx, env), st.width, ren_expr(st.expr, env), st.line))
            elif isinstance(st, IfStmt):
                out.append(IfStmt(ren_expr(st.cond, env), ren_block(st.then_body, env), ren_block(st.else_body, env), st.line))
            elif isinstance(st, WhileStmt):
                out.append(WhileStmt(
                    ren_expr(st.cond, env),
                    [ren_spec(m, env) for m in st.maintains],
                    [(env.get(b, b), md, ren_spec(ix, env), ren_spec(rh, env)) for b, md, ix, rh in st.writes],
                    ren_spec(st.decreases, env),
                    ren_block(st.body, env),
                    st.line,
                ))
            elif isinstance(st, ForStmt):
                lo2 = ren_expr(st.lo, env)
                hi2 = ren_expr(st.hi, env)
                fenv = dict(env)
                v2 = fresh(st.var)
                fenv[st.var] = v2
                out.append(ForStmt(
                    v2, lo2, hi2, st.step, st.unroll,
                    [ren_spec(m, fenv) for m in st.maintains],
                    [(fenv.get(b, b), md, ren_spec(ix, fenv), ren_spec(rh, fenv)) for b, md, ix, rh in st.writes],
                    ren_spec(st.decreases, fenv),
                    ren_block(st.body, fenv),
                    st.line,
                    on_stack=st.on_stack,
                ))
            elif isinstance(st, ReturnStmt):
                out.append(ReturnStmt(ren_expr(st.expr, env) if st.expr is not None else None, st.line))
            elif isinstance(st, JoinStmt):
                out.append(JoinStmt([ren_spec(f, env) for f in st.facts], st.line))
            elif isinstance(st, CheckStmt):
                out.append(CheckStmt([ren_spec(f, env) for f in st.facts], st.line))
            elif isinstance(st, ExprStmt):
                out.append(ExprStmt(ren_expr(st.expr, env), st.line))
            elif isinstance(st, BlockStmt):
                # Flatten lexical `{ ... }` scope with its own alpha-renamed child env so locals stay disjoint!
                out.extend(ren_block(st.body, env))
            elif isinstance(st, (BreakStmt, ContinueStmt, StackDeclStmt)):
                out.append(st)
            else:
                raise HLErr(f"internal: unhandled statement {type(st).__name__} in _alpha_rename_blocks")
        return out

    return ren_block(stmts, {p: p for p in param_names})


MAX_EXPANDED_STMTS = 8192


def expand_unrolls(stmts, src, _budget=None, _owner=None):
    """Expand `for i in lo..hi unroll { ... }` and fold compile-time constant `if`s,
    enforcing a deterministic `MAX_EXPANDED_STMTS` cap against combinatorial blowup."""
    if _budget is None:
        _budget = [0]
    out = []
    for st in stmts:
        if isinstance(st, ForStmt) and st.unroll:
            if not (isinstance(st.lo, Num) and isinstance(st.hi, Num)):
                raise HLErr(f"{src}: line {st.line}: `unroll` requires constant bounds")
            for k in range(st.lo.val, st.hi.val, st.step):
                _budget[0] += 1
                if _budget[0] > MAX_EXPANDED_STMTS:
                    raise _expansion_cap_err(src, st.line, _owner)
                out.extend(expand_unrolls(_subst_stmts(st.body, st.var, k), src, _budget=_budget, _owner=_owner))
        elif isinstance(st, IfStmt):
            cv = _const_eval_cond(st.cond)
            if cv is True:
                out.extend(expand_unrolls(st.then_body, src, _budget=_budget, _owner=_owner))
            elif cv is False:
                out.extend(expand_unrolls(st.else_body, src, _budget=_budget, _owner=_owner))
            else:
                _budget[0] += 1
                if _budget[0] > MAX_EXPANDED_STMTS:
                    raise _expansion_cap_err(src, st.line, _owner)
                out.append(IfStmt(st.cond, expand_unrolls(st.then_body, src, _budget=_budget, _owner=_owner), expand_unrolls(st.else_body, src, _budget=_budget, _owner=_owner), st.line))
        elif isinstance(st, WhileStmt):
            _budget[0] += 1
            if _budget[0] > MAX_EXPANDED_STMTS:
                raise _expansion_cap_err(src, st.line, _owner)
            out.append(WhileStmt(st.cond, st.maintains, st.writes, st.decreases, expand_unrolls(st.body, src, _budget=_budget, _owner=_owner), st.line))
        elif isinstance(st, ForStmt):
            _budget[0] += 1
            if _budget[0] > MAX_EXPANDED_STMTS:
                raise _expansion_cap_err(src, st.line, _owner)
            out.append(ForStmt(st.var, st.lo, st.hi, st.step, False, st.maintains, st.writes, st.decreases, expand_unrolls(st.body, src, _budget=_budget, _owner=_owner), st.line, on_stack=st.on_stack))
        elif isinstance(st, BlockStmt):
            _budget[0] += 1
            if _budget[0] > MAX_EXPANDED_STMTS:
                raise _expansion_cap_err(src, st.line, _owner)
            out.append(BlockStmt(expand_unrolls(st.body, src, _budget=_budget, _owner=_owner), st.line))
        elif isinstance(st, (LetStmt, BufStmt, AssignStmt, StoreStmt, ReturnStmt, BreakStmt, ContinueStmt, JoinStmt, CheckStmt, ExprStmt, StackDeclStmt)):
            _budget[0] += 1
            if _budget[0] > MAX_EXPANDED_STMTS:
                raise _expansion_cap_err(src, getattr(st, "line", 0), _owner)
            out.append(st)
        else:
            raise HLErr(f"internal: unhandled statement {type(st).__name__} in expand_unrolls")
    return out


def _expansion_cap_err(src, line, owner):
    if owner:
        return HLErr(
            f"{src}: line {line}: inline expansion of `{owner}` exceeded {MAX_EXPANDED_STMTS} statements "
            f"(combinatorial `inline fn` / `unroll` expansion); make large or heavily-reused helpers "
            f"(`{owner}`) plain `fn`s with contracts instead of `inline fn`s"
        )
    return HLErr(
        f"{src}: line {line}: `unroll` expansion exceeded {MAX_EXPANDED_STMTS} statements; "
        f"use a runtime `for`/`while` loop or factor repeated work into a contracted plain `fn`"
    )


_INTRINSICS = frozenset({
    "load_u32x4", "store_u32x4", "load_u32x16", "store_u32x16", "broadcast_u32x16",
    "const_u32x4", "zeros_u32x16", "shl32", "shr32",
    "vprord", "rev32_16", "u64_to_vec",
    "shuf32", "shufps", "shufi32x4",
    "unpacklo32", "unpackhi32", "unpacklo64", "unpackhi64",
    "uzp1_32", "uzp2_32",
    "blend32", "ext4", "ext8", "ext12",
    "add_u32x16_data",
    "prefetch_l1", "prefetch_nta",
    "stream_u32x4", "stream_u32x16",
    "stream_u64x2", "stream_u32x4x2",
    "sha256h", "sha256h2", "sha256su0", "sha256su1",
})

# Instructions that change their first operand where it is: written `x := NAME(x, ...)`, the variable assigned
# being the one given first. NAME: how many `u32x4` values it takes.
_IN_PLACE_VEC4 = {"sha256h": 3, "sha256h2": 3, "sha256su0": 2, "sha256su1": 3}

_VEC4_INTRINSICS = frozenset({
    "load_u32x4", "const_u32x4", "rev32_16", "u64_to_vec", "shuf32", "shufps", "blend32",
    "uzp1_32", "uzp2_32",
    "ext4", "ext8", "ext12",
    "sha256h", "sha256h2", "sha256su0", "sha256su1",
})

_VEC16_INTRINSICS = frozenset({
    "load_u32x16", "broadcast_u32x16", "zeros_u32x16", "shufi32x4", "add_u32x16_data",
})



def _mutated_vars(stmts):
    """Return set of variable names that are mutable (`var`, `:=`, `+=`, `for` counter) anywhere in `stmts`."""
    w = set()
    for st in stmts:
        if isinstance(st, LetStmt) and st.mutable:
            w.add(st.name)
        elif isinstance(st, AssignStmt):
            w.add(st.target)
        elif isinstance(st, ForStmt):
            w.add(st.var)
            w |= _mutated_vars(st.body)
        elif isinstance(st, IfStmt):
            w |= _mutated_vars(st.then_body) | _mutated_vars(st.else_body)
        elif isinstance(st, WhileStmt):
            w |= _mutated_vars(st.body)
    return w


def _written_vars(stmts):
    w = set()
    for st in stmts:
        if isinstance(st, LetStmt):
            w.add(st.name)
        elif isinstance(st, AssignStmt):
            w.add(st.target)
        elif isinstance(st, IfStmt):
            w |= _written_vars(st.then_body) | _written_vars(st.else_body)
        elif isinstance(st, WhileStmt):
            w |= _written_vars(st.body)
        elif isinstance(st, ForStmt):
            w.add(st.var)
            w |= _written_vars(st.body)
    return w


def _used_vars_expr(e):
    u = set()
    stack = [e]
    while stack:
        n = stack.pop()
        if isinstance(n, Var):
            u.add(n.name)
        elif isinstance(n, IndexLoad) and isinstance(n.buf, str):
            u.add(n.buf)
        stack.extend(expr_children(n))
    return u


def _calls_a_fn(name, fn_names):
    """Is a call of `name` a call of a function, and not the use of a built-in operation? A function the
    source has is called by its name, whatever built-in operation has that name too (an `inline fn` of such
    a name is put in place of its calls before any of this is asked, so it is used in the same way).
    `fn_names` is None where the functions are not known: every name that is no built-in operation's is
    then taken for a function's."""
    if fn_names is None:
        return name not in _INTRINSICS
    return name in fn_names


def _has_real_call_expr(e, fn_names):
    if isinstance(e, Call) and _calls_a_fn(e.name, fn_names):
        return True
    return any(_has_real_call_expr(ch, fn_names) for ch in expr_children(e))


def _expr_is_tail_call(e, fn_names, self_name=None):
    return (isinstance(e, Call) and _calls_a_fn(e.name, fn_names)
            and (self_name is None or e.name != self_name)
            and not any(_has_real_call_expr(a, fn_names) for a in e.args))


def _collect_real_calls_expr(e, fn_names):
    out = []
    for ch in expr_children(e):
        out.extend(_collect_real_calls_expr(ch, fn_names))
    if isinstance(e, Call) and _calls_a_fn(e.name, fn_names):
        out.append(e)
    return out



def _stmts_always_exit(stmts):
    if not stmts:
        return False
    last = stmts[-1]
    if isinstance(last, (ReturnStmt, BreakStmt, ContinueStmt)):
        return True
    if isinstance(last, IfStmt) and last.else_body:
        return _stmts_always_exit(last.then_body) and _stmts_always_exit(last.else_body)
    return False


# ---------------------------------------------------------------------------
# Register Naming Tables
# ---------------------------------------------------------------------------

# Single source of truth for High-Level Ode scalar integer and local value types.
# Maps scalar contract type -> exclusive upper bound (or None for full 64-bit unsigned).
SCALAR_INT_TYPES = {"u8": 256, "u32": 1 << 32, "u64": None}
SCALAR_LOCAL_TYPES = frozenset({"u64", "u32", "u8"})
LOCAL_VALUE_TYPES = frozenset({"u64", "u32", "u8", "u32x4", "u32x16"})

X86_ARGS = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
X86_PRIVATE_ARGS = ["rdi", "rsi", "rdx", "rcx", "r8", "r9", "rbx", "rbp", "r12", "r13", "r14", "r15"]
X86_SCRATCH = ["r10", "r11", "rax"]          # scratch pool (`r11` reclaimed by allocator when depth <= 2)
X86_CALLER_POOL = ["r9", "r8", "rcx", "rdx", "rsi", "rdi"]
X86_CALLEE_SAVED = ["rbx", "rbp", "r12", "r13", "r14", "r15"]

X86_REG32 = {
    "rax": "eax", "rcx": "ecx", "rdx": "edx", "rbx": "ebx",
    "rsp": "esp", "rbp": "ebp", "rsi": "esi", "rdi": "edi",
    "r8": "r8d", "r9": "r9d", "r10": "r10d", "r11": "r11d",
    "r12": "r12d", "r13": "r13d", "r14": "r14d", "r15": "r15d",
}
X86_REG8 = {
    "rax": "al", "rcx": "cl", "rdx": "dl", "rbx": "bl",
    "rsp": "spl", "rbp": "bpl", "rsi": "sil", "rdi": "dil",
    "r8": "r8b", "r9": "r9b", "r10": "r10b", "r11": "r11b",
    "r12": "r12b", "r13": "r13b", "r14": "r14b", "r15": "r15b",
}

ARM_ARGS = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
ARM_PRIVATE_ARGS = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11"]
ARM_SCRATCH = ["x12", "x13", "x14", "x15"]    # 4 dedicated scratch regs
ARM_CALLER_POOL = ["x8", "x9", "x10", "x11", "x7", "x6", "x5", "x4", "x3", "x2", "x1"]
ARM_CALLEE_SAVED = ["x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28"]


def _arm_w(reg):
    assert reg.startswith("x")
    return "w" + reg[1:]



def _written_bufs(stmts):
    """Collect buffer names mutated directly by stores or streaming stores in `stmts`."""
    out = set()
    for st in stmts:
        if isinstance(st, StoreStmt):
            out.add(st.buf)
        elif isinstance(st, ExprStmt) and isinstance(st.expr, Call):
            if st.expr.name in ("store_u32x4", "store_u32x16", "stream_u32x4", "stream_u32x16", "stream_u64x2", "stream_u32x4x2"):
                if st.expr.args and isinstance(st.expr.args[0], Var):
                    out.add(st.expr.args[0].name)
        elif isinstance(st, IfStmt):
            out |= _written_bufs(st.then_body) | _written_bufs(st.else_body)
        elif isinstance(st, (WhileStmt, ForStmt)):
            out |= _written_bufs(st.body)
    return out


def _first_self_call_line(stmts, self_name):
    """Return the first source line where `stmts` calls `self_name`, or None."""
    def walk_expr(e):
        if e is None:
            return None
        if isinstance(e, Call) and e.name == self_name:
            return e.line
        for ch in expr_children(e):
            ln = walk_expr(ch)
            if ln is not None:
                return ln
        return None

    for st in stmts:
        if isinstance(st, (LetStmt, AssignStmt, ReturnStmt, ExprStmt)):
            ln = walk_expr(st.expr)
            if ln is not None:
                return ln
        elif isinstance(st, StoreStmt):
            ln = walk_expr(st.idx) or walk_expr(st.expr)
            if ln is not None:
                return ln
        elif isinstance(st, IfStmt):
            ln = walk_expr(st.cond) or _first_self_call_line(st.then_body, self_name) or _first_self_call_line(st.else_body, self_name)
            if ln is not None:
                return ln
        elif isinstance(st, WhileStmt):
            ln = walk_expr(st.cond) or _first_self_call_line(st.body, self_name)
            if ln is not None:
                return ln
        elif isinstance(st, ForStmt):
            ln = walk_expr(st.lo) or walk_expr(st.hi) or _first_self_call_line(st.body, self_name)
            if ln is not None:
                return ln
    return None



# ---------------------------------------------------------------------------
# Constant `let` Folding & Liveness Helpers
# ---------------------------------------------------------------------------

def _const_eval_expr(e, env):
    if isinstance(e, Num):
        return e.val
    if isinstance(e, Var) and e.name in env:
        return env[e.name]
    if isinstance(e, BinOp):
        lv = _const_eval_expr(e.left, env)
        rv = _const_eval_expr(e.right, env)
        if lv is not None and rv is not None:
            v = _const_eval_binop(e.op, lv, rv)
            if v is not None and 0 <= v < (1 << 64):
                return v
    return None


def _subst_consts_expr(e, env):
    return _fold_expr(e, env, require_u64=True)


def _fold_const_lets(stmts, arch=None, init_consts=None):
    """Fold pure immutable scalar constant `let m := <const>` bindings (and eligible file-level
    `const NAME = INT` declarations via `init_consts`) directly into `Num(k)` so constant
    masks/shifts (`c & m`, `x >> sh`) use immediate operands and zero physical registers."""
    mutated = _mutated_vars(stmts)
    const_vals = {}
    base_consts = dict(init_consts) if init_consts else {}

    def _sub_cs(s, env):
        for k, v in env.items():
            if k in base_consts and k not in const_vals:
                continue
            s = re.sub(rf"(?<![\w$.]){re.escape(k)}(?![\w$])", str(v), s)
        return s

    def walk(body, env):
        out = []
        cur = dict(env)
        for st in body:
            if isinstance(st, LetStmt):
                if st.expr is None:
                    cur.pop(st.name, None)
                    out.append(st)
                    continue
                ex = _subst_consts_expr(st.expr, cur)
                if (not st.mutable) and (not _is_on_stack(st.on_stack, arch)) and st.name not in mutated and st.ty in (None, "u64", "u8"):
                    kv = _const_eval_expr(ex, cur)
                    if kv is not None:
                        cur[st.name] = kv
                        const_vals[st.name] = kv
                        continue
                cur.pop(st.name, None)
                out.append(LetStmt(st.name, st.ty, ex, st.mutable, st.line, on_stack=st.on_stack))
            elif isinstance(st, AssignStmt):
                out.append(AssignStmt(st.target, st.op, _subst_consts_expr(st.expr, cur), st.line))
            elif isinstance(st, StoreStmt):
                out.append(StoreStmt(st.buf, _subst_consts_expr(st.idx, cur), st.width, _subst_consts_expr(st.expr, cur), st.line))
            elif isinstance(st, IfStmt):
                c = _subst_consts_expr(st.cond, cur)
                cv = _const_eval_cond(c)
                if cv is not None:
                    out.extend(walk(st.then_body if cv else st.else_body, cur))
                else:
                    out.append(IfStmt(c, walk(st.then_body, cur), walk(st.else_body, cur), st.line))
            elif isinstance(st, WhileStmt):
                out.append(WhileStmt(_subst_consts_expr(st.cond, cur), st.maintains, st.writes, st.decreases, walk(st.body, cur), st.line))
            elif isinstance(st, ForStmt):
                body_env = dict(cur)
                body_env.pop(st.var, None)
                out.append(ForStmt(st.var, _subst_consts_expr(st.lo, cur), _subst_consts_expr(st.hi, cur), st.step, st.unroll, st.maintains, st.writes, st.decreases, walk(st.body, body_env), st.line, on_stack=st.on_stack))
            elif isinstance(st, ReturnStmt):
                out.append(ReturnStmt(_subst_consts_expr(st.expr, cur) if st.expr is not None else None, st.line))
            elif isinstance(st, ExprStmt):
                out.append(ExprStmt(_subst_consts_expr(st.expr, cur), st.line))
            elif isinstance(st, (JoinStmt, CheckStmt)):
                out.append(type(st)([_sub_cs(f, cur) for f in st.facts], st.line))
            elif isinstance(st, BufStmt):
                cur.pop(st.name, None)
                out.append(st)
            elif isinstance(st, (BreakStmt, ContinueStmt, StackDeclStmt)):
                out.append(st)
            else:
                raise HLErr(f"internal: unhandled statement {type(st).__name__} in _fold_const_lets")
        return out

    return walk(stmts, base_consts), const_vals


def _expr_brief(e):
    """Short human-readable source preview of an expression for interactive register diagnostics."""
    if isinstance(e, Num):
        return str(e.val)
    if isinstance(e, Var):
        return e.name
    if isinstance(e, RawReg):
        return e.reg
    if isinstance(e, IndexLoad):
        bname = e.buf.reg if isinstance(e.buf, RawReg) else e.buf
        return f"{bname}[{_expr_brief(e.idx)}]"
    if isinstance(e, BinOp):
        return f"({_expr_brief(e.left)} {e.op} {_expr_brief(e.right)})"
    if isinstance(e, (Cmp, BoolOp)):
        return f"({_expr_brief(e.left)} {e.op} {_expr_brief(e.right)})"
    if isinstance(e, NotOp):
        return f"!{_expr_brief(e.expr)}"
    if isinstance(e, Select):
        return f"select({_expr_brief(e.cond)}, ...)"
    if isinstance(e, Call):
        return f"{e.name}(...)"
    return "expr"


def _clobber_sensitive_vars(e, is_vec=False):
    """Variables read inside `e` that must NOT share a register with `dst` because `e` may write `dst`
    before finishing reading them. Simple unary/single-var ops (`x`, `x & K`, `x << K`, `buf[x]`),
    3-operand vector binary ops (`u32x4`/`u32x16` `^`/`+%`/`&`/`|`), vector loads (`dst` is a vector
    register while address terms are scalars), and `select(cond, t, else_var)` where `else_var` is
    not read in `cond`/`t` can safely reuse dead operand registers in place."""
    if isinstance(e, (Num, Var, RawReg)):
        return set()
    if isinstance(e, IndexLoad):
        if e.width in ("u32x4", "u32x16"):
            return set()
        if e.width in ("u8", "u32", "u64") and isinstance(e.idx, (Num, Var)):
            return set()
    if isinstance(e, Select):
        u = _used_vars_expr(e)
        if isinstance(e.else_e, Var):
            enm = e.else_e.name
            if enm not in _used_vars_expr(e.cond) and enm not in _used_vars_expr(e.then_e):
                u.discard(enm)
        return u
    if isinstance(e, BinOp) and e.op in ("+", "-", "+%", "-%", "*", "/", "%", "<<", ">>", "&", "|", "^"):
        if isinstance(e.left, Var) and isinstance(e.right, Num):
            return set()
        if e.op in ("+", "+%", "*", "&", "|", "^") and isinstance(e.left, Num) and isinstance(e.right, Var):
            return set()
        if e.op in ("+", "-", "+%", "-%", "*", "&", "|", "^") and isinstance(e.left, Var) and isinstance(e.right, Var):
            if is_vec:
                return set()
            return {e.right.name} if e.right.name != e.left.name else set()
    return _used_vars_expr(e)



# ---------------------------------------------------------------------------
# Public Entry Points
# ---------------------------------------------------------------------------

def _parse_param_name_storage(nm_raw, src="<ode>"):
    """Parse optional `stack` / `stack(x86_64)` / `stack(arm64)` prefix on a parameter name.
    Returns `(clean_name, storage)` where `storage` is `False | True | frozenset[str]`."""
    s = nm_raw.strip()
    m = re.match(r"^stack(?:\s*\(\s*([^)]*?)\s*\))?\s+([A-Za-z_]\w*)$", s)
    if not m:
        return s, False
    tgt, clean = m.group(1), m.group(2)
    if tgt is None:
        return clean, True
    tgt = tgt.strip()
    if tgt not in ("x86_64", "arm64"):
        raise HLErr(
            f"{src}: unsupported `stack({tgt})` target on parameter `{clean}` "
            f"(expected `stack`, `stack(x86_64)`, or `stack(arm64)`)"
        )
    return clean, frozenset({tgt})


def parse_param_list(params_text):
    """Parse `a: n bytes, stack(x86_64) n: u64, c: u8` -> `[("a", "n bytes"), ("n", "u64"), ("c", "u8")]`."""
    out = []
    if not params_text.strip():
        return out
    for part in params_text.split(","):
        part = part.strip()
        if not part:
            continue
        if ":" not in part:
            continue
        nm_raw, ty = part.split(":", 1)
        m = re.match(r"^stack(?:\s*\([^)]*\))?\s+([A-Za-z_]\w*)$", nm_raw.strip())
        nm = m.group(1) if m else nm_raw.strip()
        out.append((nm, ty.strip()))
    return out


def parse_param_storage(params_text, src="<ode>"):
    """Parse optional `stack` / `stack(arch)` storage annotations on parameters -> `{name: storage}`."""
    out = {}
    if not params_text.strip():
        return out
    for part in params_text.split(","):
        part = part.strip()
        if not part or ":" not in part:
            continue
        nm_raw, _ = part.split(":", 1)
        nm, storage = _parse_param_name_storage(nm_raw, src=src)
        if storage:
            out[nm] = storage
    return out


def normalize_contract_params(params_text):
    """Normalize High-Level Ode types (`u64`, `u32`, `u8`) in parameter lists to Ode spec `number`,
    stripping implementation-only `stack` / `stack(arch)` storage annotations so content-addressed
    `.ocl` contracts stay storage-free. Returns `(normalized_params_text, extra_requires_lines)`."""
    if not params_text.strip():
        return params_text, []
    parts = []
    extra_req = []
    for raw in params_text.split(","):
        s = raw.strip()
        if not s:
            continue
        if ":" in s:
            nm_raw, ty = [x.strip() for x in s.split(":", 1)]
            m = re.match(r"^stack(?:\s*\([^)]*\))?\s+([A-Za-z_]\w*)$", nm_raw)
            nm = m.group(1) if m else nm_raw
            if ty in SCALAR_INT_TYPES:
                parts.append(f"{nm}: number")
                bound = SCALAR_INT_TYPES[ty]
                if bound is not None:
                    extra_req.append(f"requires 0 <= {nm}")
                    extra_req.append(f"requires {nm} <= {bound - 1}")
            else:
                parts.append(f"{nm}: {ty}")
        else:
            parts.append(s)
    return ", ".join(parts), extra_req


