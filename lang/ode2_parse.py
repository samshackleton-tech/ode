#!/usr/bin/env python3
"""Ode 2.0 lexer, recursive-descent parser, and typed AST (Layers 0-1).

Implements the unambiguous EBNF grammar locked in
`paper/PROPOSALS/ode-2-typeful-capability-language.md` §6:
  - Option 1A punctuation: `=` binds immutable definitions (`const`, `type`, `use`, `let`),
    `:=` initializes or mutates state (`var`, assign, store), `==`/`!=` tests equality everywhere.
  - Option 2B arithmetic: exact `+`/`-`/`*` and wrapping `+%`/`-%`/`*%` on `u8..u64` in both
    `spec fn` and `fn`.
  - Typed `spec fn`, indexed `record`, refinements (`u64 in lo..hi`, `{ x: T | P }`), parameter
    modes (`out`, `mut`), `vartime T`, `reveal`, `frame`/`frame(x86_64)` storage,
    Post-ABI `calling { preserves_all | preserves(...) | args(...) | ret(...) }`,
    and compile-time staged `proto` / `mixin` / `fix` + contracted `inline fn` lambdas.
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field, fields, is_dataclass, replace


# Internal key shared by the two readers of a contract declaration.
NAMELESS = "__ode_nameless__"


class Ode2ParseErr(ValueError):
    """Syntax error raised by the Ode 2.0 parser with source file and line number."""


# --- Types ---

@dataclass
class TypeRef:
    """Wrapper carrying optional `trace` and `align(A)` qualifiers around any BaseType."""
    base: object
    trace: bool = False
    align: int = 0
    line: int = 1


@dataclass
class PrimType:
    """`bool`, `nat`, `u32x4`, `u32x16`."""
    name: str
    line: int = 1


@dataclass
class IntType:
    """`u8`, `u16`, `u32`, `u64` with optional interval refinement `<lo..hi>` or `<lo..=hi>`."""
    name: str
    lo: object = None          # Expr or None
    hi: object = None          # Expr or None
    inclusive: bool = False
    line: int = 1


@dataclass
class ArrayType:
    """Fixed contiguous array `[N]T`."""
    elem: TypeRef
    length: object             # Expr
    line: int = 1


@dataclass
class SliceType:
    """Dependent dynamic-length slice `[T]`."""
    elem: TypeRef
    line: int = 1


@dataclass
class RefType:
    """How a buffer or record is passed: read-only (`ref`), `out T`, or `mut T`."""
    mode: str                  # "ref" | "out" | "mut"
    inner: TypeRef
    line: int = 1


@dataclass
class NamedType:
    """Named record/type alias with optional index args `Fe[1 << 51]`."""
    name: str
    idx_args: list = field(default_factory=list)
    line: int = 1


@dataclass
class PredType:
    """General refinement `{ x: BaseType | Expr }`."""
    var: str
    base: object               # BaseType
    pred: object               # Expr
    line: int = 1


@dataclass
class FnType:
    """Higher-order `[inline] fn(params) -> TypeRef {contracts}` parameter type."""
    params: list               # [Param]
    ret: object = None         # TypeRef or None
    contracts: list = field(default_factory=list)
    line: int = 1


# --- Declarations & Clauses ---

@dataclass
class IdxParam:
    name: str
    ty: TypeRef
    line: int = 1


@dataclass
class Param:
    name: str
    ty: TypeRef
    comptime: bool = False
    storage: object = None
    line: int = 1


@dataclass
class ContractClause:
    kind: str                  # "requires"|"ensures"|"decreases"|"reveal"|"stack"|"needs"
    items: list                # [Expr] or [str]
    line: int = 1
    target: str | None = None  # optional "x86_64"|"arm64" on `.ode` `needs(arch: ...)`


@dataclass
class CallingClause:
    preserves_all: bool = False
    preserves: list | None = None                 # None: nothing said, so what the platform's C convention keeps
    preserves_vec: list = field(default_factory=list)
    args: list = field(default_factory=list)      # [str | (param_name, reg_name)]
    ret: list = field(default_factory=list)
    line: int = 1


@dataclass
class ContractDecl:
    """Nameless (canonical `.acc`) or symbol-bound Accord `contract [Name] (...) [-> Type] { ... }`; or, with `program`,
    `executable { ... }`, the contract of a program, which speaks of `stdin` and `stdout`."""
    name: object               # str or None (nameless in canonical `.acc`)
    params: list               # [Param]
    ret: object                # TypeRef or None
    contracts: list            # [ContractClause]
    calling: object = None     # CallingClause or None
    line: int = 1
    program: bool = False


@dataclass
class UseDecl:
    alias: str                 # a module, or with `extern "C" fn` the function that keeps the contract in the file
    target: str
    line: int = 1
    function: bool = False


@dataclass
class ConstDecl:
    name: str
    ty: TypeRef
    expr: object
    line: int = 1


@dataclass
class TypeDecl:
    name: str
    idx_params: list
    ty: TypeRef
    line: int = 1


@dataclass
class FieldDecl:
    name: str
    ty: TypeRef
    line: int = 1


@dataclass
class StructDecl:
    name: str
    idx_params: list
    fields: list               # [FieldDecl]
    invariants: list           # [Expr]
    methods: list              # [SpecFnDecl | InlineFnDecl | FnDecl]
    line: int = 1


@dataclass
class SpecFnDecl:
    name: str
    idx_params: list
    params: list               # [Param]
    ret_ty: TypeRef
    decreases: object          # Expr or None
    body: object               # BlockExpr
    line: int = 1


@dataclass
class InlineFnDecl:
    name: str
    params: list               # [Param]
    ret: object                # TypeRef or None
    contracts: list            # [ContractClause]
    body: object               # Block
    line: int = 1


@dataclass
class FnDecl:
    name: str
    idx_params: list
    params: list               # [Param]
    ret: object                # TypeRef or None
    contracts: list            # [ContractClause]
    calling: object            # CallingClause or None
    body: object               # Block
    extern_abi: object = None  # "C" or None
    line: int = 1


@dataclass
class FileAst:
    uses: list
    items: list
    src: str = "<ode>"


# --- Statements ---

@dataclass
class Block:
    stmts: list
    tail_expr: object = None   # for BlockExpr in `spec fn`
    line: int = 1


@dataclass
class StorageSpec:
    target: object = None      # None (`frame`), "x86_64", or "arm64"
    line: int = 1


@dataclass
class LetStmt:
    name: str
    ty: object                 # TypeRef or None
    expr: object
    storage: object = None     # StorageSpec or None
    line: int = 1


@dataclass
class VarStmt:
    name: str
    ty: TypeRef
    init: object = None        # Expr or None
    storage: object = None     # StorageSpec or None
    line: int = 1


@dataclass
class AssignStmt:
    target: object             # LVal Expr
    expr: object
    line: int = 1


@dataclass
class ExprStmt:
    expr: object
    line: int = 1


@dataclass
class IfStmt:
    cond: object
    then_blk: Block
    else_blk: object = None    # IfStmt | Block | None
    line: int = 1


@dataclass
class MatchArm:
    pats: list                 # [] for `_`, else [IntLit | IdentExpr, ...]
    body: object               # Block (stmt) or Block | Expr (expr)
    line: int = 1


@dataclass
class MatchStmt:
    scrutinee: object          # IdentExpr
    arms: list                 # [MatchArm, ..., MatchArm(pats=[])]
    line: int = 1


@dataclass
class ForStmt:
    var: str
    lo: object
    hi: object
    step: int
    invariants: list
    decreases: object
    body: Block
    line: int = 1


@dataclass
class WhileStmt:
    cond: object
    invariants: list
    decreases: object
    body: Block
    line: int = 1


@dataclass
class UnrollStmt:
    var: str
    lo: object
    hi: object
    body: Block
    line: int = 1


@dataclass
class JoinStmt:
    invariants: list
    line: int = 1


@dataclass
class BreakStmt:
    line: int = 1


@dataclass
class ContinueStmt:
    line: int = 1


@dataclass
class ReturnStmt:
    expr: object = None
    line: int = 1


@dataclass
class TargetBlockStmt:
    arch: str                  # "x86_64" | "arm64"
    body: Block
    needs: list = field(default_factory=list)
    line: int = 1


@dataclass
class AsmBlockStmt:
    arch: str                  # "x86_64" | "arm64"
    raw_lines: list            # raw assembly lines inside `{ ... }`
    first_line: int = 1
    calling: object = None     # optional CallingClause
    stack_expr: object = None  # optional per-target stack(E) expr
    needs: list = field(default_factory=list)
    line: int = 1


# --- Expressions ---

@dataclass
class IntLit:
    value: int
    line: int = 1


@dataclass
class BoolLit:
    value: bool
    line: int = 1


@dataclass
class StrLit:
    value: str
    line: int = 1


@dataclass
class IdentExpr:
    name: str
    line: int = 1


@dataclass
class UnaryExpr:
    op: str                    # "!" | "~" | "-"
    expr: object
    line: int = 1


@dataclass
class BinExpr:
    op: str
    lhs: object
    rhs: object
    line: int = 1
    bits: int = 64            # in code: the width at which `+%`, `-%` and `*%` wrap (ode2_type fills it in)


@dataclass
class CallExpr:
    callee: object             # Expr (IdentExpr or FieldExpr)
    args: list
    line: int = 1


@dataclass
class IndexExpr:
    base: object
    idx: object
    line: int = 1


@dataclass
class SliceExpr:
    base: object
    lo: object                 # Expr or None
    hi: object                 # Expr or None
    line: int = 1


@dataclass
class FieldExpr:
    base: object
    field: str
    line: int = 1


@dataclass
class IfExpr:
    cond: object
    then_blk: Block
    else_blk: object           # IfExpr | Block
    line: int = 1


@dataclass
class MatchExpr:
    scrutinee: object          # IdentExpr
    arms: list                 # [MatchArm, ..., MatchArm(pats=[])]
    line: int = 1


@dataclass
class CompExpr:
    body: object
    var: str
    lo: object
    hi: object
    line: int = 1


@dataclass
class ListExpr:
    elems: list
    line: int = 1


@dataclass
class WithExpr:
    base: object
    puts: list                 # [(idx_expr, val_expr), ...]
    line: int = 1


@dataclass
class StructLitExpr:
    name: str
    fields: list               # [(field_name, Expr)]
    line: int = 1


@dataclass
class RefExpr:
    mode: str                  # "ref" | "out" | "mut"
    expr: object
    line: int = 1


@dataclass
class OldExpr:
    expr: object
    line: int = 1


@dataclass
class LambdaExpr:
    params: list               # [Param]
    ret: object                # TypeRef or None
    contracts: list            # [ContractClause]
    body: Block
    line: int = 1


def syntax_nodes(node):
    """Visit the syntax tree, not annotations attached during later passes."""
    if isinstance(node, (list, tuple)):
        for child in node:
            yield from syntax_nodes(child)
    elif is_dataclass(node):
        yield node
        for f in fields(node):
            yield from syntax_nodes(getattr(node, f.name))


# Which parts of a node know the names that it gives. In a block, everything after a `let` or a `var` knows that one's name.
KNOWS_ITS_NAMES = {CompExpr: ("body",), PredType: ("pred",), ForStmt: ("invariants", "decreases", "body"), UnrollStmt: ("body",), LambdaExpr: ("contracts", "body")}


def rebuilt(node, go, env, hide):
    """The same node, with `go(part, env)` in place of each node right under it. For the parts that know a name which the node gives, `env` is
    `hide(env, name, where it is given)`. A change to a syntax tree is such a `go`: it says what becomes of the nodes it is about, and leaves the rest to this."""
    def over(v, env):
        if isinstance(v, (list, tuple)):
            return type(v)([over(x, env) for x in v])
        return go(v, env) if is_dataclass(v) else v
    if isinstance(node, Block):
        stmts = []
        for s in node.stmts:
            stmts.append(go(s, env))
            if isinstance(s, (LetStmt, VarStmt)):
                env = hide(env, s.name, s)
        return replace(node, stmts=stmts, tail_expr=over(node.tail_expr, env))
    knows, inner = KNOWS_ITS_NAMES.get(type(node), ()), env
    for name in () if not knows else [p.name for p in node.params] if isinstance(node, LambdaExpr) else [node.var]:
        inner = hide(inner, name, node)
    return replace(node, **{f.name: over(getattr(node, f.name), inner if f.name in knows else env) for f in fields(node)})


def renamed(node, names, called=None):
    """The same tree with other names, or with expressions in place of names: `names` for values, `called` for what is called, whatever value has
    that name. A name that is bound inside stays."""
    called = names if called is None else called
    def new(e, names):
        to = names.get(e.name, e)
        return replace(e, name=to) if isinstance(to, str) else to if to is e else copy.deepcopy(to)
    def go(e, names):
        if isinstance(e, IdentExpr):
            return new(e, names)
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
            return replace(e, callee=new(e.callee, called), args=[go(a, names) for a in e.args])
        return rebuilt(e, go, names, lambda names, x, _: {k: v for k, v in names.items() if k != x} if x in names else names)
    return go(node, names) if is_dataclass(node) else node


def names_in(node):
    """The names that stand in this tree for something."""
    return {e.name for e in syntax_nodes(node) if isinstance(e, IdentExpr)}


def contents_in(node, arrays):
    """The same, but for those of `arrays` of which only the length is asked."""
    lengths = {id(e.base) for e in syntax_nodes(node) if isinstance(e, FieldExpr) and e.field == "len" and getattr(e.base, "name", None) in arrays}
    return {e.name for e in syntax_nodes(node) if isinstance(e, IdentExpr) and id(e) not in lengths}


def call_targets(node):
    return (e.callee for e in syntax_nodes(node) if isinstance(e, CallExpr))


# --- Lexer ---

KEYWORDS = frozenset({
    "use", "const", "type", "record", "spec", "fn", "inline", "extern", "contract",
    "let", "var", "frame", "if", "else", "case", "for", "in", "while", "unroll",
    "join", "break", "continue", "return", "asm",
    "requires", "ensures", "decreases", "invariant", "reveal", "needs",
    "calling",
    "vartime", "out", "mut", "old", "true", "false",
    "bool", "nat", "u8", "u16", "u32", "u64", "u32x4", "u32x16",
})

INT_TYPES = frozenset({"u8", "u16", "u32", "u64"})
# What the language itself gives a meaning. No definition has such a name, so that a name in a contract has one meaning.
SHARED = frozenset({"same_or_disjoint", "may_overlap"})         # (how two arrays may lie that may have bytes in common)
OWN_NAMES = frozenset({"result", "len", "words", "bytes_of", "le_bytes", "bits", "aligned", "disjoint"}) | SHARED
PRIM_TYPES = frozenset({"bool", "nat", "u32x4", "u32x16"})
_HARD_RESERVED = frozenset({"out", "mut", "in"})

TWO_CHAR_OPS = (
    "..=", ">>>", ":=", "==", "!=", "<=", ">=", "&&", "||", "+%", "-%", "*%",
    "<<", ">>", "->", "=>", "..",
)

SINGLE_CHARS = frozenset("(){}[],.;:=<>+-*/%&|^!~")


@dataclass
class Tok:
    kind: str    # "KW" | "IDENT" | "INT" | "STR" | "OP" | "EOF"
    val: str
    line: int
    pos: int


def tokenize(text, src="<ode>"):
    """Tokenize Ode 2.0 source into `Tok` list (tracking exact 1-based line numbers & char offsets)."""
    toks = []
    n = len(text)
    i = 0
    line = 1
    while i < n:
        ch = text[i]
        if ch in " \t\r":
            i += 1
            continue
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            start_ln = line
            i += 2
            depth = 1
            while i < n and depth > 0:
                if text[i] == "\n":
                    line += 1
                    i += 1
                elif text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                raise Ode2ParseErr(f"{src}: line {start_ln}: unclosed block comment")
            continue
        if ch == '"':
            start_ln = line
            start_p = i
            i += 1
            buf = []
            while i < n and text[i] != '"':
                if text[i] == "\\":
                    if i + 1 >= n:
                        raise Ode2ParseErr(f"{src}: line {start_ln}: unterminated string escape")
                    nxt = text[i + 1]
                    buf.append({"n": "\n", "t": "\t", "r": "\r", '"': '"', "\\": "\\"}.get(nxt, nxt))
                    i += 2
                elif text[i] == "\n":
                    raise Ode2ParseErr(f"{src}: line {start_ln}: unclosed string literal")
                else:
                    buf.append(text[i])
                    i += 1
            if i >= n:
                raise Ode2ParseErr(f"{src}: line {start_ln}: unclosed string literal")
            i += 1
            toks.append(Tok("STR", "".join(buf), start_ln, start_p))
            continue
        if ch.isdigit():
            start_p = i
            if ch == "0" and i + 1 < n and text[i + 1] in "xXbBoO":
                i += 2
                while i < n and (text[i].isalnum() or text[i] == "_"):
                    i += 1
            else:
                while i < n and (text[i].isdigit() or text[i] == "_"):
                    i += 1
            raw = text[start_p:i]
            toks.append(Tok("INT", raw, line, start_p))
            continue
        if ch.isalpha() or ch == "_":
            start_p = i
            while i < n and (text[i].isalnum() or text[i] == "_"):
                i += 1
            word = text[start_p:i]
            toks.append(Tok("KW" if word in KEYWORDS else "IDENT", word, line, start_p))
            if word == "asm":
                # Capture the balanced `{ ... }` raw assembly body verbatim (allows `@labels:`, `#imm`, `{v0.4s}`, etc.)
                j = i
                ln_j = line
                while j < n and text[j] in " \t\r\n":
                    if text[j] == "\n":
                        ln_j += 1
                    j += 1
                if j < n and text[j] == "{":
                    open_ln = ln_j
                    j += 1
                    body_start = j
                    depth = 1
                    while j < n and depth > 0:
                        c = text[j]
                        if c == "\n":
                            ln_j += 1; j += 1
                        elif c == "/" and j + 1 < n and text[j + 1] == "/":
                            while j < n and text[j] != "\n":
                                j += 1
                        elif c == "{":
                            depth += 1; j += 1
                        elif c == "}":
                            depth -= 1
                            if depth == 0:
                                body_end = j
                                j += 1
                                break
                            j += 1
                        else:
                            j += 1
                    if depth != 0:
                        raise Ode2ParseErr(f"{src}: line {open_ln}: unclosed `asm {{ ... }}` block")
                    toks.append(Tok("ASM_BLOCK", text[body_start:body_end], open_ln, body_start))
                    i = j
                    line = ln_j
            continue
        if text.startswith("**", i):
            raise Ode2ParseErr(f"{src}: line {line}: Ode has no `**` power operator. "
                               "Write the product explicitly or give its constant value.")
        if text.startswith("<<<", i):
            raise Ode2ParseErr(
                f"{src}: line {line}: Ode has no `<<<` operator "
                f"(use `>>>` for `u32` or `u64` right rotation, or explicit shifts)"
            )
        if text.startswith("==>", i):
            raise Ode2ParseErr(
                f"{src}: line {line}: Ode has no `==>` implication operator "
                f"(use a conditional inside a `spec fn`; for `p ==> x == y`, "
                f"a scalar example is `spec fn agree(p: nat, x: nat, y: nat) -> nat "
                f"{{ if p == 1 {{ x }} else {{ y }} }}` with `invariant agree(p, x, y) == y` for a 0/1 flag)"
            )
        matched = False
        for op in TWO_CHAR_OPS:
            if text.startswith(op, i):
                toks.append(Tok("OP", op, line, i))
                i += len(op)
                matched = True
                break
        if matched:
            continue
        if ch in SINGLE_CHARS:
            toks.append(Tok("OP", ch, line, i))
            i += 1
            continue
        raise Ode2ParseErr(f"{src}: line {line}: unexpected character {ch!r}")
    toks.append(Tok("EOF", "", line, n))
    return toks


# --- Recursive-Descent Parser ---

class Parser:
    def __init__(self, text, src="<ode>", allow_match=True):
        self.text = text
        self.src = src
        self.allow_match = allow_match
        self.toks = tokenize(text, src)
        self.i = 0
        self._in_spec = False

    def cur(self):
        return self.toks[self.i]

    def peek(self, offset=0):
        idx = self.i + offset
        return self.toks[idx] if idx < len(self.toks) else self.toks[-1]

    def at(self, val, kind=None):
        t = self.cur()
        if kind is not None and t.kind != kind:
            return False
        return t.val == val

    def err(self, msg, tok=None):
        t = tok or self.cur()
        raise Ode2ParseErr(f"{self.src}: line {t.line}: {msg}")

    def eat(self, val=None, kind=None):
        t = self.cur()
        if kind is not None and t.kind != kind:
            self.err(f"expected {kind}{' ' + repr(val) if val else ''}, got {t.val!r}")
        if val is not None and t.val != val:
            self.err(f"expected {val!r}, got {t.val!r}")
        self.i += 1
        return t

    def maybe(self, val, kind=None):
        if self.at(val, kind):
            self.i += 1
            return True
        return False

    def eat_ident(self, allow_kw=()):
        t = self.cur()
        if t.kind == "KW" and t.val in _HARD_RESERVED and t.val not in allow_kw:
            self.err(f"`{t.val}` is a reserved keyword and cannot be used as an identifier (use e.g. `dst`, `acc`, or `src`)")
        if t.kind == "IDENT" or (t.kind == "KW" and t.val in allow_kw):
            self.i += 1
            return t
        self.err(f"expected identifier, got {t.val!r}")

    def parse_int_val(self, raw, tok):
        try:
            return int(raw.replace("_", ""), 0)
        except ValueError:
            self.err(f"invalid integer literal {raw!r}", tok)

    # --- File & Top-Level ---

    def parse_file(self):
        uses, items, seen = [], [], set()
        while self.cur().kind != "EOF":
            start = self.cur()
            if self.at("use", "KW") or (self.at("extern", "KW") and self.peek(4).val == "="):
                decl = self.parse_use()
                uses.append(decl)
                name = decl.alias
            else:
                decl = self.parse_top_item()
                items.append(decl)
                if not isinstance(decl, (ConstDecl, SpecFnDecl, ContractDecl)):
                    continue
                name = decl.name or NAMELESS
            # Check before either reader builds a dictionary. In particular
            # two nameless orders must not look like a single contract.
            key = (type(decl), name)
            if key in seen:
                what = f'`{start.val} {name}`' if name != NAMELESS else 'nameless contract'
                if start.val == "extern": what = f'name `{name}`'
                self.err(f'duplicate {what}', start)
            seen.add(key)
        return FileAst(uses=uses, items=items, src=self.src)

    def parse_use(self):
        """`use NAME = "HASH"`, a module, or `extern "C" fn NAME = "HASH"`, a function that keeps that contract."""
        t = self.cur()
        function = not self.maybe("use", "KW")
        if function:
            self.eat("extern", "KW"), self.eat("C", "STR"), self.eat("fn", "KW")
        alias = self.eat_ident(allow_kw=("spec",)).val
        self.eat("=", "OP")
        target = self.eat(kind="STR").val
        self.maybe(";", "OP")
        return UseDecl(alias=alias, target=target, line=t.line, function=function)

    def parse_top_item(self):
        t = self.cur()
        if t.kind == "IDENT" and t.val == "struct":
            self.err("declare records with `record Name { ... }` (not `struct`)")
        if t.kind == "KW" and t.val == "const":
            return self.parse_const()
        if t.kind == "KW" and t.val == "type":
            return self.parse_type_decl()
        if t.kind == "KW" and t.val == "record":
            return self.parse_struct()
        if t.kind == "KW" and t.val == "spec":
            if self.peek(1).kind == "KW" and self.peek(1).val == "vartime":
                self.err("`vartime` is not allowed on `spec fn` (spec functions are mathematical and mode-neutral)", self.peek(1))
            return self.parse_spec_fn()
        if t.kind == "KW" and t.val == "vartime":
            self.err("`vartime fn` is removed; mark individual parameters/results `vartime T` (or declare `reveal`) instead", t)
        if t.kind == "KW" and t.val == "inline":
            if self.peek(1).kind == "KW" and self.peek(1).val == "vartime":
                self.err("`vartime inline fn` is removed; mark individual parameters/results `vartime T` instead", self.peek(1))
            return self.parse_inline_fn()
        if t.kind == "KW" and t.val == "extern":
            if self.peek(1).kind == "STR" and self.peek(2).kind == "KW" and self.peek(2).val == "inline":
                self.err('`extern "C"` cannot be combined with `inline fn`', self.peek(2))
            return self.parse_fn()
        if t.kind == "KW" and t.val == "fn":
            return self.parse_fn()
        if t.kind == "KW" and t.val == "contract":
            return self.parse_contract_decl()
        if t.val == "executable" and self.peek(1).val == "{":
            return self.parse_program_contract()
        if t.kind == "IDENT" and t.val in ("proto", "mixin", "module", "override"):
            self.err(f"`{t.val}` is removed; use closed `use` modules and `inline fn` templates instead", t)
        if t.val in ('for', 'while', 'if', 'unroll', 'join', 'return'):
            self.err(f"`{t.val}` outside a function body; expected a declaration here. Check the preceding braces.")
        if t.val == '}':
            self.err("closing `}` has no matching block here")
        self.err(f"unexpected top-level token {t.val!r}")

    def parse_idx_params(self):
        if not self.maybe("[", "OP"):
            return []
        out = []
        while not self.at("]", "OP"):
            nt = self.eat_ident()
            self.eat(":", "OP")
            ty = self.parse_type()
            out.append(IdxParam(name=nt.val, ty=ty, line=nt.line))
            if not self.maybe(",", "OP"):
                break
        self.eat("]", "OP")
        return out

    def parse_const(self):
        t = self.eat("const", "KW")
        name = self.eat_ident().val
        if not self.at(":", "OP"):
            self.err(f"expected `: TYPE` in `const` declaration (write `const {name}: u64 = ...`), got {self.cur().val!r}")
        self.eat(":", "OP")
        ty = self.parse_type()
        if self.at(":=", "OP"):
            self.err("use `=` (not `:=`) to bind immutable `const` definitions")
        self.eat("=", "OP")
        expr = self.parse_expr()
        self.maybe(";", "OP")
        return ConstDecl(name=name, ty=ty, expr=expr, line=t.line)

    def parse_type_decl(self):
        t = self.eat("type", "KW")
        name = self.eat_ident().val
        idx_params = self.parse_idx_params()
        if self.at(":=", "OP"):
            self.err("use `=` (not `:=`) to bind `type` definitions")
        self.eat("=", "OP")
        ty = self.parse_type()
        self.maybe(";", "OP")
        return TypeDecl(name=name, idx_params=idx_params, ty=ty, line=t.line)

    def parse_struct(self):
        t = self.eat("record", "KW")
        name = self.eat_ident().val
        idx_params = self.parse_idx_params()
        self.eat("{", "OP")
        fields = []
        invariants = []
        methods = []
        while not self.at("}", "OP"):
            if self.at("invariant", "KW"):
                self.eat("invariant", "KW")
                invariants.extend(self.parse_expr_list())
                self.maybe(",", "OP")
                self.maybe(";", "OP")
            elif self.cur().kind == "KW" and self.cur().val in ("spec", "inline", "fn", "extern"):
                if self.at("spec", "KW"):
                    methods.append(self.parse_spec_fn())
                elif self.at("inline", "KW"):
                    methods.append(self.parse_inline_fn())
                else:
                    methods.append(self.parse_fn())
            else:
                ft = self.eat_ident()
                self.eat(":", "OP")
                fty = self.parse_type()
                fields.append(FieldDecl(name=ft.val, ty=fty, line=ft.line))
                if not self.maybe(",", "OP"):
                    self.maybe(";", "OP")
        self.eat("}", "OP")
        return StructDecl(name=name, idx_params=idx_params, fields=fields, invariants=invariants, methods=methods, line=t.line)


    # --- Types ---

    def _parse_interval_bound(self):
        """Parse `Bound = IntLit | Ident | "(" Expr ")"` in integer interval refinements."""
        t = self.cur()
        if t.kind == "OP" and t.val == "(":
            self.i += 1
            e = self.parse_expr()
            self.eat(")", "OP")
            return e
        if t.kind == "INT":
            self.i += 1
            return IntLit(value=self.parse_int_val(t.val, t), line=t.line)
        if t.kind == "OP" and t.val == "-" and self.peek(1).kind == "INT":
            self.i += 1
            nt = self.eat(kind="INT")
            return UnaryExpr(op="-", expr=IntLit(value=self.parse_int_val(nt.val, nt), line=nt.line), line=t.line)
        if t.kind == "IDENT":
            self.i += 1
            if self.at(".", "OP"):
                self.err(f"parenthesize dotted interval bounds, e.g. `({t.val}.{self.peek(1).val})`", t)
            return IdentExpr(name=t.val, line=t.line)
        self.err(f"interval bound must be an integer literal, identifier, or parenthesized expression `(expr)`, got {t.val!r}", t)

    def parse_type(self, allow_trailing_align=True):
        t = self.cur()
        is_trace = False
        align_val = 0
        while True:
            if self.cur().kind == "IDENT" and self.cur().val == "trace":
                nxt = self.peek(1)
                if (nxt.kind == "KW" and nxt.val in INT_TYPES | PRIM_TYPES) or nxt.val in ("[", "{") or nxt.kind == "IDENT":
                    self.err("write `vartime` on scalar/element types, not `trace`")
            if self.at("vartime", "KW"):
                if is_trace:
                    self.err("duplicate `vartime` qualifier on type")
                vt_tok = self.cur()
                if self._in_spec:
                    self.err("`vartime` is not allowed in `spec fn` (spec functions are mathematical and mode-neutral)", vt_tok)
                self.eat("vartime", "KW")
                is_trace = True
            elif self.at("align", "IDENT") and self.peek(1).val == "(":
                if align_val:
                    self.err("duplicate `align(...)` qualifier on type")
                self.eat("align", "IDENT")
                self.eat("(", "OP")
                at = self.eat(kind="INT")
                align_val = self.parse_int_val(at.val, at)
                self.eat(")", "OP")
            else:
                break
        if is_trace:
            nt = self.cur()
            if nt.kind == "OP" and nt.val == "[":
                self.err("`vartime` marks the element type (write `[N]vartime T` or `[]vartime T`, not `vartime [N]T`)", nt)
            if nt.kind == "IDENT":
                self.err(f"mark scalar/element fields inside `record {nt.val}` rather than writing `vartime {nt.val}`", nt)
        base = self.parse_base_type()
        if allow_trailing_align and self.at("align", "IDENT") and self.peek(1).val == "(":
            if align_val:
                self.err("duplicate `align(...)` qualifier on type")
            self.eat("align", "IDENT")
            self.eat("(", "OP")
            at = self.eat(kind="INT")
            align_val = self.parse_int_val(at.val, at)
            self.eat(")", "OP")
        return TypeRef(base=base, trace=is_trace, align=align_val, line=t.line)

    def parse_base_type(self):
        t = self.cur()
        if t.kind == "OP" and t.val == "&":
            self.err("do not use `&` pointer sigils; leave read-only parameters unmarked and write `out` or `mut` before write-authority parameter names")
        if t.kind == "KW" and t.val in PRIM_TYPES:
            self.i += 1
            return PrimType(name=t.val, line=t.line)
        if t.kind == "KW" and t.val in INT_TYPES:
            self.i += 1
            lo, hi, incl = None, None, False
            if self.at("<", "OP"):
                self.err(f"write `{t.val} in lo..hi` (not `{t.val}<lo..hi>`)")
            if self.maybe("in", "KW"):
                if not self.at("..", "OP") and not self.at("..=", "OP"):
                    lo = self._parse_interval_bound()
                if self.maybe("..=", "OP"):
                    incl = True
                else:
                    self.eat("..", "OP")
                nxt = self.cur()
                if (
                    nxt.kind in ("INT", "IDENT")
                    or (nxt.kind == "OP" and nxt.val == "(")
                    or (nxt.kind == "OP" and nxt.val == "-" and self.peek(1).kind == "INT")
                ):
                    hi = self._parse_interval_bound()
                elif incl:
                    self.err("inclusive interval `..=` requires an upper bound", nxt)
            return IntType(name=t.val, lo=lo, hi=hi, inclusive=incl, line=t.line)
        if self.maybe("[", "OP"):
            if self.maybe("]", "OP"):
                elem = self.parse_type(allow_trailing_align=False)
                return SliceType(elem=elem, line=t.line)
            length = self.parse_expr()
            if self.at(";", "OP"):
                self.err("write `[N]T` (length before element type, not `[T; N]`)")
            self.eat("]", "OP")
            elem = self.parse_type(allow_trailing_align=False)
            return ArrayType(elem=elem, length=length, line=t.line)
        if self.at("{", "OP"):
            self.eat("{", "OP")
            vt = self.eat_ident()
            self.eat(":", "OP")
            bty = self.parse_base_type()
            self.eat("|", "OP")
            pred = self.parse_expr()
            self.eat("}", "OP")
            return PredType(var=vt.val, base=bty, pred=pred, line=t.line)
        if (self.at("inline", "KW") and self.peek(1).val == "fn") or (
            self.at("fn", "KW") and self.peek(1).val == "("
        ):
            self.maybe("inline", "KW")
            self.eat("fn", "KW")
            params = self.parse_params(allow_comptime=True)
            ret = self.parse_ret_type() if self.maybe("->", "OP") else None
            contracts = self.parse_contract_clauses(in_signature=True)
            return FnType(params=params, ret=ret, contracts=contracts, line=t.line)
        if t.kind == "IDENT":
            self.i += 1
            if self.at('.', 'OP'):
                self.err(f"expected a type name, not `{t.val}.…`; type names are local to their file")
            idx_args = []
            if self.maybe("[", "OP"):
                while not self.at("]", "OP"):
                    idx_args.append(self.parse_expr())
                    if not self.maybe(",", "OP"):
                        break
                self.eat("]", "OP")
            return NamedType(name=t.val, idx_args=idx_args, line=t.line)
        self.err(f"expected type, got {t.val!r}")

    # --- Functions & Contracts ---

    def parse_params(self, allow_comptime=False):
        self.eat("(", "OP")
        params, seen = [], set()
        while not self.at(")", "OP"):
            st_qual = None
            if self.at("frame", "KW"):
                st_qual = self.parse_storage()
            elif self.at("stack", "IDENT") and not (self.peek(1).kind == "OP" and self.peek(1).val == ":"):
                self.err("use `frame` or `frame(x86_64)` / `frame(arm64)` (not `stack`) to place a parameter on the stack")
            is_ct = allow_comptime and self.maybe("comptime", "IDENT")
            mode = None
            if self.at("in", "KW"):
                self.err("read-only parameters are unmarked (write `x: []T`, not `in x: []T`; `in` is only for intervals and loops)")
            if self.cur().kind == "KW" and self.cur().val in ("out", "mut"):
                if self._in_spec:
                    self.err(f"`{self.cur().val}` parameter mode is not allowed in `spec fn`")
                mode = self.cur().val
                self.i += 1
            pt = self.eat_ident()
            if pt.val in seen:
                self.err(f'duplicate parameter `{pt.val}`', pt)
            seen.add(pt.val)
            self.eat(":", "OP")
            ty = self.parse_type()
            if mode == "mut" and self.cur().kind == "OP" and self.cur().val in ("~", "->"):
                self.err("`mut x: T ~> U` strong-update syntax is removed; write `mut x: T` and state postconditions in `ensures`")
            if mode is not None:
                ty = TypeRef(base=RefType(mode=mode, inner=ty, line=pt.line), line=pt.line)
            params.append(Param(name=pt.val, ty=ty, comptime=is_ct, storage=st_qual, line=pt.line))
            if not self.maybe(",", "OP"):
                break
        self.eat(")", "OP")
        return params

    def parse_ret_type(self):
        t = self.cur()
        if self.at("(", "OP") and self.peek(1).kind == "OP" and self.peek(1).val == ")":
            self.err("omit `-> ()` for a function with no return value")
        if self.at("(", "OP") and self.peek(1).kind in ("IDENT", "KW") and self.peek(2).val == ":":
            self.err("named return syntax `-> (r: T)` is removed; write `-> T` and refer to the return value as `result`", t)
        return self.parse_type()

    def parse_ident_list(self):
        out = []
        while not self.at(")", "OP") and self.cur().kind != "EOF":
            out.append(self.eat_ident().val)
            if not self.maybe(",", "OP"):
                break
        return out

    def parse_contract_clauses(self, clauses=None, *, in_signature=False):
        if clauses is None:
            clauses = []
        while (self.cur().kind == "KW" and self.cur().val in ("requires", "ensures", "decreases", "reveal", "needs")) or (
            self.at("stack", "IDENT") and self.peek(1).val == "("
        ):
            t = self.cur()
            if t.val in ('stack', 'decreases') and any(c.kind == t.val for c in clauses):
                self.err(f"a contract has one `{t.val}` clause")
            self.i += 1
            if t.val in ("requires", "ensures", "reveal"):
                items = self.parse_expr_list(in_signature=in_signature)
                clauses.append(ContractClause(kind=t.val, items=items, line=t.line))
            elif t.val == "decreases":
                clauses.append(ContractClause(kind="decreases", items=[self.parse_expr()], line=t.line))
            elif t.val == "stack":
                self.eat("(", "OP")
                e = self.parse_expr()
                self.eat(")", "OP")
                clauses.append(ContractClause(kind="stack", items=[e], line=t.line))
            elif t.val == "needs":
                self.eat("(", "OP")
                ntarget = None
                if self.cur().kind == "IDENT" and self.cur().val in ("x86_64", "arm64") and self.peek(1).val == ":":
                    ntarget = self.cur().val
                    self.i += 2
                nms = self.parse_ident_list() or self.err("`needs()` names nothing", t)
                self.eat(")", "OP")
                clauses.append(ContractClause(kind="needs", items=nms, line=t.line, target=ntarget))
        return clauses

    def parse_calling_clause(self):
        t = self.eat("calling", "KW")
        self.eat("{", "OP")
        cc = CallingClause(line=t.line)
        while not self.at("}", "OP"):
            if self.maybe("preserves_all", "IDENT"):
                cc.preserves_all = True
            elif self.maybe("preserves", "IDENT"):
                self.eat("(", "OP")
                cc.preserves = (cc.preserves or []) + self.parse_ident_list()
                self.eat(")", "OP")
            elif self.maybe("preserves_vec", "IDENT"):
                self.eat("(", "OP")
                cc.preserves_vec.extend(self.parse_ident_list())
                self.eat(")", "OP")
            elif self.maybe("args", "IDENT"):
                self.eat("(", "OP")
                while not self.at(")", "OP") and self.cur().kind != "EOF":
                    nm = self.eat_ident().val
                    if self.maybe("=", "OP"):
                        rg = self.eat_ident().val
                        cc.args.append((nm, rg))
                    else:
                        cc.args.append(nm)
                    if not self.maybe(",", "OP"):
                        break
                self.eat(")", "OP")
            elif self.maybe("ret", "IDENT"):
                self.eat("(", "OP")
                cc.ret.extend(self.parse_ident_list())
                self.eat(")", "OP")
            else:
                self.err(f"unexpected token {self.cur().val!r} in calling clause")
            self.maybe(",", "OP")
            self.maybe(";", "OP")
        self.eat("}", "OP")
        return cc

    def parse_contract_decl(self):
        t = self.eat("contract", "KW")
        name = None
        if not self.at("(", "OP"):
            name = self.eat_ident().val
        params = self.parse_params()
        ret = self.parse_ret_type() if self.maybe("->", "OP") else None
        for ty in [p.ty for p in params] + [ret] * (ret is not None):
            if ty.align or isinstance(ty.base, RefType) and ty.base.inner.align:
                self.err("a contract has no `align(N)` in a type: write `requires aligned(x, N)`", t)
        self.eat("{", "OP")
        clauses = []
        calling = None
        while not self.at("}", "OP"):
            if self.at("calling", "KW"):
                if calling is not None:
                    self.err("a contract has one `calling` clause")
                calling = self.parse_calling_clause()
            elif (self.cur().kind == "KW" and self.cur().val in ("requires", "ensures", "decreases", "reveal", "needs")) or (
                self.at("stack", "IDENT") and self.peek(1).val == "("
            ):
                self.parse_contract_clauses(clauses)
            else:
                self.err(f"unexpected token {self.cur().val!r} in `contract` body")
            self.maybe(";", "OP")
        self.eat("}", "OP")
        return ContractDecl(name=name, params=params, ret=ret, contracts=clauses, calling=calling, line=t.line)

    def parse_program_contract(self):
        t = self.eat("executable", "IDENT")
        self.eat("{", "OP")
        clauses = self.parse_contract_clauses()
        self.eat("}", "OP")
        for c in clauses:
            if c.kind in ("reveal", "decreases"):
                self.err(f"the contract of a program has no `{c.kind}`")
        return ContractDecl(name=None, params=[], ret=None, contracts=clauses, line=t.line, program=True)

    def parse_spec_fn(self):
        t = self.eat("spec", "KW")
        if self.at("vartime", "KW"):
            self.err("`vartime` is not allowed on `spec fn` (spec functions are mathematical and mode-neutral)")
        self.eat("fn", "KW")
        prev_spec = self._in_spec
        self._in_spec = True
        try:
            name = self.eat_ident().val
            if name in OWN_NAMES:
                self.err(f"`{name}` is a name of the language: give this definition another", t)
            idx_params = self.parse_idx_params()
            params = self.parse_params()
            self.eat("->", "OP")
            ret_ty = self.parse_type()
            for of, ty in [(f"`{p.name}`", p.ty) for p in params] + [("the result", ret_ty)]:
                if isinstance(ty.base, IntType) and (ty.base.lo is not None or ty.base.hi is not None):
                    self.err(f"a definition has no ranges, since nothing holds {of} of `{name}` to one: write `{ty.base.name}`", t)
            dec = self.parse_expr() if self.maybe("decreases", "KW") else None
            if self.at("requires", "KW"):
                self.err(f"a definition has no `requires`, since nothing holds its uses to it: say in `{name}` what it is for every argument (a recursion can end with `>=`)")
            body = self.parse_block(allow_tail=True)
            return SpecFnDecl(name=name, idx_params=idx_params, params=params, ret_ty=ret_ty, decreases=dec, body=body, line=t.line)
        finally:
            self._in_spec = prev_spec

    def parse_inline_fn(self):
        t = self.cur()
        self.eat("inline", "KW")
        self.eat("fn", "KW")
        name = self.eat_ident().val
        params = self.parse_params(allow_comptime=True)
        ret = self.parse_ret_type() if self.maybe("->", "OP") else None
        contracts = self.parse_contract_clauses()
        body = self.parse_block(allow_tail=ret is not None)
        return InlineFnDecl(name=name, params=params, ret=ret, contracts=contracts, body=body, line=t.line)

    def parse_fn(self):
        t = self.cur()
        ext = None
        if self.maybe("extern", "KW"):
            ext = self.eat(kind="STR").val
        if self.at("vartime", "KW"):
            self.err("`vartime fn` is removed; mark individual parameters/results `vartime T` (or declare `reveal`) instead")
        if self.at("inline", "KW"):
            self.err('`extern "C"` cannot be combined with `inline fn`')
        self.eat("fn", "KW")
        name = self.eat_ident().val
        idx_params = self.parse_idx_params()
        params = self.parse_params()
        ret = self.parse_ret_type() if self.maybe("->", "OP") else None
        contracts = self.parse_contract_clauses()
        calling = self.parse_calling_clause() if self.at("calling", "KW") else None
        if self.at("for", "KW"):
            self.err("expected `{` to start function body (place `for x86_64 { ... }` / `for arm64 asm { ... }` inside `{ ... }`)")
        body = self.parse_block(context=f'the body of `fn {name}`')
        return FnDecl(name=name, idx_params=idx_params, params=params, ret=ret, contracts=contracts, calling=calling, body=body, extern_abi=ext, line=t.line)


    # --- Statements ---

    def parse_storage(self):
        t = self.eat("frame", "KW")
        tgt = None
        if self.maybe("(", "OP"):
            at = self.eat_ident()
            if at.val not in ("x86_64", "arm64"):
                self.err(f"expected `x86_64` or `arm64` in `frame(...)`, got {at.val!r}", at)
            tgt = at.val
            self.eat(")", "OP")
        return StorageSpec(target=tgt, line=t.line)

    def parse_block(self, allow_tail=False, context='this block'):
        if not self.at('{', 'OP'):
            found = 'end of file' if self.cur().kind == 'EOF' else repr(self.cur().val)
            self.err(f"expected `{{` to start {context} before {found}")
        t = self.eat("{", "OP")
        stmts = []
        tail = None
        while not self.at("}", "OP"):
            if self.cur().kind == "EOF":
                self.err("unclosed `{` block", t)
            if self.at('fn', 'KW') or self.at('extern', 'KW') or (self.at('spec', 'KW') and self.peek(1).val == 'fn'):
                self.err(f"expected `}}` to close the block from line {t.line} before `{self.cur().val}`")
            st = self.parse_stmt(allow_tail=allow_tail)
            if allow_tail and isinstance(st, ExprStmt) and self.at("}", "OP"):
                tail = st.expr
                break
            stmts.append(st)
        self.eat("}", "OP")
        return Block(stmts=stmts, tail_expr=tail, line=t.line)

    def _capture_raw_asm_block(self):
        t = self.eat(kind="ASM_BLOCK")
        raw = t.val
        lines = raw.splitlines()
        if lines and not lines[0].strip():
            lines = lines[1:]
            first_ln = t.line + 1
        else:
            first_ln = t.line
        return lines, first_ln

    def parse_loop_clauses(self):
        invs, dec = [], None
        while self.cur().kind == "KW" and self.cur().val in ("invariant", "decreases"):
            if self.maybe("invariant", "KW"):
                invs.extend(self.parse_expr_list())
            elif self.maybe("decreases", "KW"):
                if dec is not None: self.err("a loop has one `decreases` measure", self.peek(-1))
                dec = self.parse_expr()
        return invs, dec

    def parse_stmt(self, allow_tail=False):
        t = self.cur()
        if self.at('const', 'KW'):
            self.err('declare `const K: u64 = ...` at file scope. Inside a function bind a local with `let k = ...`.', t)
        if t.kind == "IDENT" and t.val == "stack" and (
            (self.peek(1).kind == "KW" and self.peek(1).val in ("let", "var"))
            or (self.peek(1).val == "(" and self.peek(2).kind == "IDENT" and self.peek(3).val == ")"
                and self.peek(4).kind == "KW" and self.peek(4).val in ("let", "var"))
        ):
            self.err("use `frame` or `frame(x86_64)` / `frame(arm64)` (not `stack`) to place a local variable on the stack")
        if t.kind == "KW" and t.val in ("frame", "let", "var"):
            storage = self.parse_storage() if self.at("frame", "KW") else None
            if self.maybe("let", "KW"):
                nt = self.eat_ident()
                ty = self.parse_type() if self.maybe(":", "OP") else None
                if self.at(":=", "OP"):
                    self.err("use `=` (not `:=`) to bind immutable `let` definitions; use `var x: T := e` for mutable variables")
                self.eat("=", "OP")
                expr = self.parse_expr()
                self.maybe(";", "OP")
                return LetStmt(name=nt.val, ty=ty, expr=expr, storage=storage, line=t.line)
            if self.maybe("var", "KW"):
                nt = self.eat_ident()
                self.eat(":", "OP")
                ty = self.parse_type()
                init = None
                if self.at("=", "OP"):
                    self.err("use `:=` (not `=`) to initialize mutable `var` declarations")
                if self.maybe(":=", "OP"):
                    init = self.parse_expr()
                self.maybe(";", "OP")
                return VarStmt(name=nt.val, ty=ty, init=init, storage=storage, line=t.line)
            self.err("expected `let` or `var` after `frame`")
        if self.at("if", "KW"):
            if allow_tail:
                cond = self.parse_expr() if self.eat("if", "KW") else None
                then_b = self.parse_block(allow_tail=True)
                if self.maybe("else", "KW"):
                    if then_b.tail_expr is not None:
                        else_b = self.parse_if_expr() if self.at("if", "KW") else self.parse_block(allow_tail=True, context='the `else` block')
                        self.maybe(";", "OP")
                        return ExprStmt(expr=IfExpr(cond=cond, then_blk=then_b, else_blk=else_b, line=t.line), line=t.line)
                    else_b = self.parse_if_stmt() if self.at("if", "KW") else self.parse_block(allow_tail=False, context='the `else` block')
                    return IfStmt(cond=cond, then_blk=then_b, else_blk=else_b, line=t.line)
                if then_b.tail_expr is not None:
                    self.err("expected `else` after value-producing `if` expression")
                return IfStmt(cond=cond, then_blk=then_b, else_blk=None, line=t.line)
            return self.parse_if_stmt()
        if self.cur().kind == "IDENT" and self.cur().val == "match":
            self.err("write `case x { 0 => { ... } else { ... } }` (not `match`)")
        if self.at("case", "KW"):
            if allow_tail:
                m = self._parse_match(is_expr=None)
                if isinstance(m, MatchExpr):
                    self.maybe(";", "OP")
                    return ExprStmt(expr=m, line=m.line)
                return m
            return self.parse_match_stmt()
        if self.at("for", "KW"):
            nxt = self.peek(1)
            if nxt.kind == "IDENT" and nxt.val in ("x86_64", "arm64") and self.peek(2).val != "in":
                self.eat("for", "KW")
                arch = self.eat_ident().val
                t_needs = []
                t_stack = None
                t_calling = None
                while True:
                    if self.maybe("needs", "KW"):
                        self.eat("(", "OP")
                        t_needs.extend(self.parse_ident_list())
                        self.eat(")", "OP")
                    elif self.at("stack", "IDENT") and self.peek(1).val == "(":
                        self.eat("stack", "IDENT")
                        if t_stack is not None:
                            self.err("a target has one `stack` clause", self.peek(-1))
                        self.eat("(", "OP")
                        t_stack = self.parse_expr()
                        self.eat(")", "OP")
                    elif self.at("calling", "KW"):
                        if t_calling is not None:
                            self.err("a target has one `calling` clause")
                        t_calling = self.parse_calling_clause()
                    else:
                        break
                if self.maybe("asm", "KW"):
                    raw_lines, fln = self._capture_raw_asm_block()
                    return AsmBlockStmt(arch=arch, raw_lines=raw_lines, first_line=fln, calling=t_calling, stack_expr=t_stack, needs=t_needs, line=t.line)
                if t_stack is not None or t_calling is not None:
                    self.err("target `stack` and `calling` clauses require an `asm` block; "
                             "put a high-level function's `stack` on its signature", t)
                blk = self.parse_block(allow_tail=False)
                return TargetBlockStmt(arch=arch, body=blk, needs=t_needs, line=t.line)
            self.eat("for", "KW")
            vt = self.eat_ident()
            self.eat("in", "KW")
            lo = self.parse_expr()
            self.eat("..", "OP")
            hi = self.parse_expr()
            step = 1
            if self.cur().kind == "IDENT" and self.cur().val == "step":
                self.i += 1
                st_tok = self.eat(kind="INT")
                step = self.parse_int_val(st_tok.val, st_tok)
            invs, dec = self.parse_loop_clauses()
            body = self.parse_block(allow_tail=False)
            return ForStmt(var=vt.val, lo=lo, hi=hi, step=step, invariants=invs, decreases=dec, body=body, line=t.line)
        if self.at("while", "KW"):
            self.eat("while", "KW")
            cond = self.parse_expr()
            invs, dec = self.parse_loop_clauses()
            body = self.parse_block(allow_tail=False)
            return WhileStmt(cond=cond, invariants=invs, decreases=dec, body=body, line=t.line)
        if self.at("unroll", "KW"):
            self.eat("unroll", "KW")
            vt = self.eat_ident()
            self.eat("in", "KW")
            lo = self.parse_expr()
            self.eat("..", "OP")
            hi = self.parse_expr()
            body = self.parse_block(allow_tail=False)
            return UnrollStmt(var=vt.val, lo=lo, hi=hi, body=body, line=t.line)
        if self.at("join", "KW"):
            self.eat("join", "KW")
            invs = []
            while self.maybe("invariant", "KW"):
                invs.extend(self.parse_expr_list())
            self.maybe(";", "OP")
            return JoinStmt(invariants=invs, line=t.line)
        if self.maybe("break", "KW"):
            self.maybe(";", "OP")
            return BreakStmt(line=t.line)
        if self.maybe("continue", "KW"):
            self.maybe(";", "OP")
            return ContinueStmt(line=t.line)
        if self.maybe("return", "KW"):
            if self.at("}", "OP") or self.maybe(";", "OP") or self.cur().line > t.line:
                return ReturnStmt(expr=None, line=t.line)
            e = self.parse_expr()
            self.maybe(";", "OP")
            return ReturnStmt(expr=e, line=t.line)
        if t.kind == "IDENT" and t.val == "drop" and self.peek(1).kind == "IDENT" and self.peek(1).line == t.line:
            self.err("`drop` is removed; use a lexical `{ ... }` block to limit a variable's lifetime", t)
        if self.at("{", "OP"):
            return self.parse_block(allow_tail=allow_tail)
        lhs = self.parse_expr()
        if self.maybe(":=", "OP"):
            rhs = self.parse_expr()
            self.maybe(";", "OP")
            return AssignStmt(target=lhs, expr=rhs, line=t.line)
        if self.at("=", "OP"):
            self.err("use `:=` (not `=`) to mutate a variable or buffer element")
        if not allow_tail and not isinstance(lhs, CallExpr):
            if t.val in ('assert', 'check'):
                self.err(f'`{t.val}` is not a High-Level Ode statement. State a loop fact in `invariant` '
                         'or a fact at a merge in `join invariant`. Every arriving path must prove it.', t)
            self.err(f"expected assignment (`:=`) or function call statement, got `{t.val}`", t)
        self.maybe(";", "OP")
        return ExprStmt(expr=lhs, line=t.line)

    def parse_if_stmt(self):
        t = self.eat("if", "KW")
        cond = self.parse_expr()
        then_b = self.parse_block(allow_tail=False)
        else_b = None
        if self.maybe("else", "KW"):
            else_b = self.parse_if_stmt() if self.at("if", "KW") else self.parse_block(allow_tail=False, context='the `else` block')
        return IfStmt(cond=cond, then_blk=then_b, else_blk=else_b, line=t.line)

    def parse_if_expr(self):
        t = self.eat("if", "KW")
        cond = self.parse_expr()
        then_b = self.parse_block(allow_tail=True)
        self.eat("else", "KW")
        else_b = self.parse_if_expr() if self.at("if", "KW") else self.parse_block(allow_tail=True, context='the `else` block')
        return IfExpr(cond=cond, then_blk=then_b, else_blk=else_b, line=t.line)

    def _parse_match(self, is_expr):
        t = self.eat("case", "KW")
        if not self.allow_match:
            self.err("`case` is a source construct and does not appear in canonical `.acc` contracts", t)
        st = self.cur()
        if st.kind == "IDENT":
            self.i += 1
            if not self.at("{", "OP"):
                self.err("`case` takes the name of a local or a parameter (bind a computed value with `let` first)", st)
            scrut = IdentExpr(name=st.val, line=st.line)
        else:
            self.err("`case` takes the name of a local or a parameter (bind a computed value with `let` first)", st)
        self.eat("{", "OP")
        arms = []
        seen_default = False
        while not self.at("}", "OP"):
            if self.cur().kind == "EOF":
                self.err("unclosed `case` block", t)
            if seen_default:
                self.err("`else` fallback arm must be the last arm of `case`")
            arm_tok = self.cur()
            if self.maybe("else", "KW"):
                pats = []
                seen_default = True
                if self.at("=>", "OP"):
                    self.err("write `else { ... }` (no `=>` on `else`)")
            else:
                if arm_tok.kind == "IDENT" and arm_tok.val == "_":
                    self.err("write `else { ... }` (not `_ => ...`) for the fallback arm", arm_tok)
                pats = [self._parse_match_atom()]
                while self.maybe(",", "OP"):
                    if self.at("else", "KW"):
                        self.err("`else` cannot be combined with constant labels in a `case` arm")
                    pats.append(self._parse_match_atom())
                self.eat("=>", "OP")
            if not self.at("{", "OP"):
                self.err("each `case` arm must have a `{ ... }` block body")
            body = self.parse_block(allow_tail=(is_expr is True or is_expr is None))
            arms.append(MatchArm(pats=pats, body=body, line=arm_tok.line))
            if self.at(",", "OP"):
                self.err("omit commas between `case` arms")
        self.eat("}", "OP")
        if not seen_default:
            self.err("`case` requires a final `else { ... }` fallback arm", t)
        if len(arms) < 2:
            self.err("`case` requires at least one constant arm before `else`", t)
        if is_expr is None:
            as_stmt = all(isinstance(a.body, Block) and a.body.tail_expr is None for a in arms)
            return (MatchStmt if as_stmt else MatchExpr)(scrutinee=scrut, arms=arms, line=t.line)
        return (MatchExpr if is_expr else MatchStmt)(scrutinee=scrut, arms=arms, line=t.line)

    def _parse_match_atom(self):
        pt = self.cur()
        if pt.kind == "INT":
            self.i += 1
            return IntLit(value=self.parse_int_val(pt.val, pt), line=pt.line)
        if pt.kind == "IDENT":
            if pt.val == "_":
                self.err("`_` cannot be used as a constant label", pt)
            self.i += 1
            return IdentExpr(name=pt.val, line=pt.line)
        self.err(f"expected integer literal or constant name in `case` arm, got {pt.val!r}", pt)

    def parse_match_stmt(self):
        return self._parse_match(is_expr=False)

    def parse_match_expr(self):
        return self._parse_match(is_expr=True)

    # --- Expressions (precedence climbing) ---

    def parse_expr_list(self, *, in_signature=False):
        out = [self.parse_expr()]
        while self.at(",", "OP"):
            # In an inline function type the surrounding parameter list
            # owns the comma before the next parameter or closing paren.
            if in_signature:
                nxt = self.peek(1)
                if ((nxt.kind == 'KW' and nxt.val == 'frame') or
                        (nxt.kind == 'IDENT' and nxt.val == 'comptime') or
                        (nxt.kind == 'OP' and nxt.val == ')') or
                        (self.peek(2).kind == 'OP' and self.peek(2).val == ':')):
                    break
            self.i += 1
            # Stop cleanly if a trailing comma precedes `{` or another clause keyword
            if self.at("{", "OP") or (self.cur().kind == "KW" and self.cur().val in (
                "requires", "ensures", "decreases", "invariant", "reveal", "needs", "calling"
            )) or (self.at("stack", "IDENT") and self.peek(1).val == "("):
                break
            out.append(self.parse_expr())
        return out

    def parse_expr(self):
        return self._parse_bin(0)

    PREC = [
        ("||",),
        ("&&",),
        ("==", "!=", "<", "<=", ">", ">="),
        ("|",),
        ("^",),
        ("&",),
        ("<<", ">>", ">>>"),
        ("+", "-", "+%", "-%"),
        ("*", "/", "%", "*%"),
    ]

    def _parse_bin(self, lvl):
        if lvl >= len(self.PREC):
            return self._parse_unary()
        lhs = self._parse_bin(lvl + 1)
        ops = self.PREC[lvl]
        while self.cur().kind == "OP" and self.cur().val in ops:
            op_tok = self.cur()
            self.i += 1
            rhs = self._parse_bin(lvl + 1)
            lhs = BinExpr(op=op_tok.val, lhs=lhs, rhs=rhs, line=op_tok.line)
            if "==" in ops and self.cur().kind == "OP" and self.cur().val in ops:
                self.err("comparisons do not chain: write `a < b && b < c`, or parentheses around the first of the two")
        return lhs

    def _parse_unary(self):
        t = self.cur()
        if t.kind == "OP" and t.val in ("!", "~", "-"):
            self.i += 1
            return UnaryExpr(op=t.val, expr=self._parse_unary(), line=t.line)
        if t.kind == "OP" and t.val == "&":
            self.err("do not use `&` at call sites; write `out x`, `mut x`, or bare `x` for read-only")
        return self._parse_postfix()

    def _parse_call_arg(self):
        t = self.cur()
        if t.kind == "KW" and t.val == "in":
            self.err("read-only call arguments are unmarked (write `f(x)`, not `f(in x)`)")
        if t.kind == "KW" and t.val in ("out", "mut"):
            self.i += 1
            return RefExpr(mode=t.val, expr=self.parse_expr(), line=t.line)
        return self.parse_expr()

    def _parse_postfix(self):
        e = self._parse_primary()
        while True:
            t = self.cur()
            prev_ln = self.toks[self.i - 1].line if self.i > 0 else t.line
            if t.line == prev_ln and self.maybe("(", "OP"):
                args = []
                while not self.at(")", "OP"):
                    args.append(self._parse_call_arg())
                    if not self.maybe(",", "OP"):
                        break
                self.eat(")", "OP")
                e = CallExpr(callee=e, args=args, line=t.line)
            elif t.line == prev_ln and self.maybe("[", "OP"):
                if self.maybe("..", "OP"):
                    hi = None if self.at("]", "OP") else self.parse_expr()
                    self.eat("]", "OP")
                    e = SliceExpr(base=e, lo=None, hi=hi, line=t.line)
                else:
                    idx = self.parse_expr()
                    if self.maybe("..", "OP"):
                        hi = None if self.at("]", "OP") else self.parse_expr()
                        self.eat("]", "OP")
                        e = SliceExpr(base=e, lo=idx, hi=hi, line=t.line)
                    else:
                        self.eat("]", "OP")
                        e = IndexExpr(base=e, idx=idx, line=t.line)
            elif self.maybe(".", "OP"):
                ft = self.eat_ident(allow_kw=("u8", "u16", "u32", "u64", "u32x4", "u32x16"))
                e = FieldExpr(base=e, field=ft.val, line=t.line)
            elif t.kind == "IDENT" and t.val == "with" and self.peek(1).kind == "OP" and self.peek(1).val == "[":
                self.i += 2  # consume `with` and `[`
                puts = []
                if self.at("]", "OP"):
                    self.err("`with [...]` expects at least one `index: value` update", t)
                while not self.at("]", "OP"):
                    idx_e = self.parse_expr()
                    self.eat(":", "OP")
                    val_e = self.parse_expr()
                    puts.append((idx_e, val_e))
                    if not self.maybe(",", "OP"):
                        break
                self.eat("]", "OP")
                e = WithExpr(base=e, puts=puts, line=t.line)
            else:
                break
        return e

    def _looks_like_struct_lit(self):
        # Ident `{` followed by `}` or `ident :` (never a `{ stmt }` block!).
        if not self.at("{", "OP"):
            return False
        t1 = self.peek(1)
        t2 = self.peek(2)
        if t1.val == "}":
            return True
        if t1.kind in ("IDENT", "KW") and t2.val == ":":
            return True
        return False

    def _parse_primary(self):
        t = self.cur()
        if t.kind == "INT":
            self.i += 1
            return IntLit(value=self.parse_int_val(t.val, t), line=t.line)
        if t.kind == "STR":
            self.i += 1
            return StrLit(value=t.val, line=t.line)
        if t.kind == "KW" and t.val in ("true", "false"):
            self.i += 1
            return BoolLit(value=(t.val == "true"), line=t.line)
        if t.kind == "KW" and t.val == "old":
            self.i += 1
            self.eat("(", "OP")
            inner = self.parse_expr()
            self.eat(")", "OP")
            return OldExpr(expr=inner, line=t.line)
        if t.kind == "KW" and t.val in _HARD_RESERVED:
            self.err(f"`{t.val}` is a reserved keyword and cannot be used as a variable name")
        if t.kind == "KW" and t.val == "if":
            return self.parse_if_expr()
        if t.kind == "KW" and t.val == "case":
            return self.parse_match_expr()
        if t.kind == "IDENT" and t.val == "match":
            self.err("write `case x { 0 => { ... } else { ... } }` (not `match`)")
        if t.kind == "KW" and t.val == "inline" and self.peek(1).val == "fn":
            self.eat("inline", "KW")
            self.eat("fn", "KW")
            params = self.parse_params(allow_comptime=True)
            ret = self.parse_ret_type() if self.maybe("->", "OP") else None
            contracts = self.parse_contract_clauses()
            body = self.parse_block(allow_tail=True)
            return LambdaExpr(params=params, ret=ret, contracts=contracts, body=body, line=t.line)
        if t.kind == "KW" and t.val in INT_TYPES:
            # Explicit width cast: `u8(e)`, `u16(e)`, `u32(e)`, `u64(e)`
            self.i += 1
            return IdentExpr(name=t.val, line=t.line)
        if t.kind == "KW" and t.val == "spec":
            self.i += 1
            return IdentExpr(name=t.val, line=t.line)
        if t.kind == "IDENT":
            self.i += 1
            if t.val[0].isupper() and self._looks_like_struct_lit():
                self.eat("{", "OP")
                flds = []
                while not self.at("}", "OP"):
                    ft = self.eat_ident()
                    self.eat(":", "OP")
                    fe = self.parse_expr()
                    flds.append((ft.val, fe))
                    if not self.maybe(",", "OP"):
                        break
                self.eat("}", "OP")
                return StructLitExpr(name=t.val, fields=flds, line=t.line)
            return IdentExpr(name=t.val, line=t.line)
        if self.maybe("(", "OP"):
            e = self.parse_expr()
            self.eat(")", "OP")
            return e
        if self.maybe("[", "OP"):
            if self.maybe("]", "OP"):
                return ListExpr(elems=[], line=t.line)
            first = self.parse_expr()
            if self.at('if', 'KW'):
                self.err('a conditional value starts with `if`: `if condition { value } else { other }`')
            if self.maybe("for", "KW"):
                vt = self.eat_ident()
                self.eat("in", "KW")
                lo = self.parse_expr()
                self.eat("..", "OP")
                hi = self.parse_expr()
                if self.at(",", "OP"):
                    self.err("a comprehension has one index range; expected `]` after the range, not `,`")
                self.eat("]", "OP")
                return CompExpr(body=first, var=vt.val, lo=lo, hi=hi, line=t.line)
            elems = [first]
            while self.maybe(",", "OP"):
                if self.at("]", "OP"):
                    break
                elems.append(self.parse_expr())
            self.eat("]", "OP")
            return ListExpr(elems=elems, line=t.line)
        self.err(f"expected expression, got {t.val!r}")


def parse_ode2(text, src="<ode>"):
    """Parse an Ode 2.0 `.ode` source or `.acc` contract string into a `FileAst`."""
    return Parser(text, src=src).parse_file()


def parse_acc(text, src="<acc>"):
    """An object must carry every definition of its claim, not a source import."""
    ast = Parser(text, src=src, allow_match=False).parse_file()
    if ast.uses:
        raise Ode2ParseErr(f"{src}: line {ast.uses[0].line}: `use` imports source modules, not "
                           "standalone .acc contracts; this contract needs its definitions here")
    for it in ast.items:
        for cl in getattr(it, "contracts", ()):
            if cl.target is not None:
                raise Ode2ParseErr(
                    f"{src}: line {cl.line}: target-qualified `needs({cl.target}: ...)` is only "
                    "allowed in `.ode` source, not standalone `.acc` contracts"
                )
    return ast


def parse_ode2_expr(text, src="<expr>"):
    """Parse a single Ode 2.0 expression (refusing trailing tokens)."""
    p = Parser(text, src=src)
    e = p.parse_expr()
    if p.cur().kind != "EOF":
        p.err(f"unexpected trailing token {p.cur().val!r} in expression")
    return e
