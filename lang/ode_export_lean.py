"""Export canonical `.accord` contracts from audited ELF64 `.o` objects or `.acc` files
as deterministic, Mathlib-free Lean 4 modules pinned to `BLAKE3(.accord)`.

Implements `ode export-lean <obj.o | contract.acc> [--out FILE] [--namespace NAME]`.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
for d in (HERE, HERE.parent / "lang"):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import ode2_parse as P  # noqa: E402
import delivered
import ode_audit  # noqa: E402
import ode_canon  # noqa: E402
from ode_fit import inside  # noqa: E402

_LEAN_KW = frozenset({
    "def", "theorem", "lemma", "let", "in", "if", "then", "else", "match", "with",
    "fun", "do", "where", "end", "namespace", "open", "import", "structure",
    "inductive", "class", "instance", "return", "for", "while", "true", "false",
    "by", "have", "show", "from", "set", "type", "Type", "Prop", "Nat", "Int",
    "Bool", "List", "String", "UInt8", "UInt32", "UInt64",
    "meta", "private", "protected", "partial", "noncomputable", "unsafe",
    "mutual", "section", "variable", "universe", "abbrev", "axiom", "opaque",
    "macro", "syntax", "elab",
})


def _lident(name: str) -> str:
    return f"{name}_" if name in _LEAN_KW else name


def _lean_type(tref) -> str:
    if isinstance(tref, P.TypeRef):
        base = tref.base
    else:
        base = tref
    if isinstance(base, P.IntType):
        return "Nat"
    if isinstance(base, P.PrimType):
        if base.name == "bool":
            return "Bool"
        if base.name == "nat":
            return "Nat"
        if base.name in ("u32x4", "u32x16"):
            return "List Nat"
        return "Nat"
    if isinstance(base, (P.ArrayType, P.SliceType)):
        elem = _lean_type(base.elem)
        return f"List {elem}"
    if isinstance(base, P.RefType):
        return _lean_type(base.inner)
    if isinstance(base, P.NamedType):
        return _lident(base.name)
    return "Nat"


def _lean_str(s: str) -> str:
    esc = (
        s.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{esc}"'


_PRELUDE = """-- Pure Mathlib-free prelude matching `proof-core/Contract.lean` word/byte semantics.
def M32 : Nat := 4294967296
def M64 : Nat := 18446744073709551616

def odeGet [Inhabited α] (xs : List α) (i : Nat) : α := xs.getD i default

def odePut (xs : List α) (i : Nat) (v : α) : List α :=
  if i < xs.length then xs.set i v else xs

def odePuts (xs : List α) (ps : List (Nat × α)) : List α :=
  ps.foldl (fun acc (i, v) => odePut acc i v) xs

def odeSlice (xs : List α) (lo hi : Nat) : List α :=
  (xs.drop lo).take (hi - lo)

def odeRoR32 (x n : Nat) : Nat :=
  let w := x % M32
  let k := n % 32
  if k == 0 then w else ((w >>> k) ||| ((w <<< (32 - k)) % M32)) % M32

def odeRoL32 (x n : Nat) : Nat :=
  let k := n % 32
  if k == 0 then x % M32 else odeRoR32 x (32 - k)

def odeWordsAux (bs : List Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | o, k + 1 =>
    (odeGet bs o + odeGet bs (o + 1) * 256 + odeGet bs (o + 2) * 65536 + odeGet bs (o + 3) * 16777216)
      :: odeWordsAux bs (o + 4) k

def odeWords (bs : List Nat) : List Nat :=
  odeWordsAux bs 0 (bs.length / 4)

def odeBytesOf (ws : List Nat) : List Nat :=
  ws.flatMap fun w => [w % 256, (w / 256) % 256, (w / 65536) % 256, (w / 16777216) % 256]

def odeLeBytesOne (eb : Nat) (v : Nat) : List Nat :=
  (List.range eb).map fun j => (v / (256 ^ j)) % 256

def odeLeBytes (eb : Nat) (xs : List Nat) : List Nat :=
  xs.flatMap (odeLeBytesOne eb)

def odeRange (lo hi : Nat) : List Nat :=
  (List.range (hi - lo)).map (· + lo)

def odeCounter (x : Nat) : Nat := x % M64
def odeLo (x : Nat) : Nat := x % M32
def odeHi (x : Nat) : Nat := (x / M32) % M32
"""


def _ident_used(name: str, node) -> bool:
    if node is None:
        return False
    if isinstance(node, P.IdentExpr):
        return node.name == name
    if isinstance(node, P.Block):
        for st in node.stmts:
            if isinstance(st, P.LetStmt):
                if _ident_used(name, st.expr):
                    return True
                if st.name == name:
                    return False
        return _ident_used(name, node.tail_expr)
    if isinstance(node, P.CompExpr):
        if _ident_used(name, node.lo) or _ident_used(name, node.hi):
            return True
        return False if node.var == name else _ident_used(name, node.body)
    if isinstance(node, P.BinExpr):
        return _ident_used(name, node.lhs) or _ident_used(name, node.rhs)
    if isinstance(node, (P.UnaryExpr, P.OldExpr)):
        return _ident_used(name, node.expr)
    if isinstance(node, P.FieldExpr):
        return _ident_used(name, node.base)
    if isinstance(node, P.IndexExpr):
        return _ident_used(name, node.base) or _ident_used(name, node.idx)
    if isinstance(node, P.SliceExpr):
        return _ident_used(name, node.base) or _ident_used(name, node.lo) or _ident_used(name, node.hi)
    if isinstance(node, P.ListExpr):
        return any(_ident_used(name, x) for x in node.elems)
    if isinstance(node, P.WithExpr):
        return _ident_used(name, node.base) or any(_ident_used(name, i) or _ident_used(name, v) for i, v in node.puts)
    if isinstance(node, P.IfExpr):
        return _ident_used(name, node.cond) or _ident_used(name, node.then_blk) or _ident_used(name, node.else_blk)
    if isinstance(node, P.CallExpr):
        return _ident_used(name, node.callee) or any(_ident_used(name, a) for a in node.args)
    return False


def _fits_64(e) -> bool:
    """Is this number below 2^64 by its form alone? Then `u64(e)` is e, here as for the verifiers."""
    if isinstance(e, P.IntLit):
        return e.value < 1 << 64
    if isinstance(e, P.IndexExpr) or isinstance(e, P.FieldExpr) and e.field == "len":
        return True
    if isinstance(e, P.CallExpr) and isinstance(e.callee, P.IdentExpr):
        return e.callee.name in ("u8", "u16", "u32", "u64")
    if isinstance(e, P.BinExpr):
        return e.op == "%" and isinstance(e.rhs, P.IntLit) and e.rhs.value > 0 or e.op in ("%", "/", "-", ">>") and _fits_64(e.lhs)
    return False


class _LeanEmitter:
    def __init__(self, spec_fn_names: set[str]):
        self.spec_fn_names = spec_fn_names
        self.used_prelude = False

    def emit_prop(self, e) -> str:
        if isinstance(e, P.BoolLit):
            return "True" if e.value else "False"
        if isinstance(e, P.UnaryExpr) and e.op == "!":
            return f"(¬ {self.emit_prop(e.expr)})"
        if isinstance(e, P.BinExpr):
            if e.op == "&&":
                return f"({self.emit_prop(e.lhs)} ∧ {self.emit_prop(e.rhs)})"
            if e.op == "||":
                return f"({self.emit_prop(e.lhs)} ∨ {self.emit_prop(e.rhs)})"
            if e.op in ("==", "!=", "<", "<=", ">", ">="):
                m = {"==": "=", "!=": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}
                return f"({self.emit_expr(e.lhs)} {m[e.op]} {self.emit_expr(e.rhs)})"
        return f"({self.emit_expr(e)} = true)"

    def emit_expr(self, e, bool_ctx: bool = False) -> str:
        if isinstance(e, P.IntLit):
            return str(e.value)
        if isinstance(e, P.BoolLit):
            return "true" if e.value else "false"
        if isinstance(e, P.IdentExpr):
            return _lident(e.name)
        if isinstance(e, P.OldExpr):
            return self.emit_expr(e.expr)
        if isinstance(e, P.UnaryExpr):
            if e.op == "!":
                return f"decide ({self.emit_prop(e)})"
            sub = self.emit_expr(e.expr)
            if e.op == "~":
                self.used_prelude = True
                return f"((M64 - 1) - ({sub} % M64))"
            if e.op == "-":
                return f"(0 - {sub})"
            raise ValueError(f"unary op `{e.op}` is not handled by export-lean")
        if isinstance(e, P.BinExpr):
            op = e.op
            if op in ("&&", "||", "==", "!=", "<", "<=", ">", ">="):
                return f"decide ({self.emit_prop(e)})"
            l = self.emit_expr(e.lhs)
            r = self.emit_expr(e.rhs)
            if op in ("+", "-", "*", "/", "%"):
                return f"({l} {op} {r})"
            if op == "+%":
                self.used_prelude = True
                return f"(({l} + {r}) % M64)"
            if op == "-%":
                self.used_prelude = True
                return f"(({l} + M64 - ({r} % M64)) % M64)"
            if op == "*%":
                self.used_prelude = True
                return f"(({l} * {r}) % M64)"
            if op == "&":
                return f"({l} &&& {r})"
            if op == "|":
                return f"({l} ||| {r})"
            if op == "^":
                return f"({l} ^^^ {r})"
            if op == "<<":
                return f"({l} <<< {r})"
            if op in (">>", ">>>"):
                return f"({l} >>> {r})"
            raise ValueError(f"binary op `{op}` is not handled by export-lean")
        if isinstance(e, P.FieldExpr):
            base = self.emit_expr(e.base)
            if e.field == "len":
                return f"({base}).length"
            return f"({base}).{_lident(e.field)}"
        if isinstance(e, P.IndexExpr):
            self.used_prelude = True
            return f"(odeGet {self.emit_expr(e.base)} {self.emit_expr(e.idx)})"
        if isinstance(e, P.SliceExpr):
            self.used_prelude = True
            lo = self.emit_expr(e.lo) if e.lo is not None else "0"
            hi = self.emit_expr(e.hi) if e.hi is not None else f"({self.emit_expr(e.base)}).length"
            return f"(odeSlice {self.emit_expr(e.base)} {lo} {hi})"
        if isinstance(e, P.ListExpr):
            items = ", ".join(self.emit_expr(x) for x in e.elems)
            return f"[{items}]"
        if isinstance(e, P.CompExpr):
            self.used_prelude = True
            v = _lident(e.var) if _ident_used(e.var, e.body) else "_"
            lo = self.emit_expr(e.lo)
            hi = self.emit_expr(e.hi)
            body = self.emit_expr(e.body)
            return f"((odeRange {lo} {hi}).map fun {v} => {body})"
        if isinstance(e, P.WithExpr):
            self.used_prelude = True
            base = self.emit_expr(e.base)
            if len(e.puts) == 1:
                i0, v0 = e.puts[0]
                return f"(odePut {base} {self.emit_expr(i0)} {self.emit_expr(v0)})"
            pairs = ", ".join(f"({self.emit_expr(i)}, {self.emit_expr(v)})" for i, v in e.puts)
            return f"(odePuts {base} [{pairs}])"
        if isinstance(e, P.IfExpr):
            c = self.emit_prop(e.cond)
            t = self.emit_block(e.then_blk)
            if isinstance(e.else_blk, P.IfExpr):
                el = self.emit_expr(e.else_blk)
            else:
                el = self.emit_block(e.else_blk)
            return f"(if {c} then {t} else {el})"
        if isinstance(e, P.CallExpr):
            if isinstance(e.callee, P.IdentExpr):
                nm = e.callee.name
                args = [self.emit_expr(a) for a in e.args]
                if nm in ("u8", "u16", "u32", "u64", "nat", "usize") and len(args) == 1:
                    if nm == "u8":
                        return f"(({args[0]}) % 256)"
                    if nm == "u16":
                        return f"(({args[0]}) % 65536)"
                    if nm == "u32":
                        self.used_prelude = True
                        return f"(({args[0]}) % M32)"
                    if nm == "u64" and _fits_64(e.args[0]):
                        return args[0]
                    if nm == "u64":
                        self.used_prelude = True
                        return f"(({args[0]}) % M64)"
                    return f"({args[0]})"
                if nm == "counter" and len(args) == 1:
                    self.used_prelude = True
                    return f"(odeCounter {args[0]})"
                if nm == "lo" and len(args) == 1:
                    self.used_prelude = True
                    return f"(odeLo {args[0]})"
                if nm == "hi" and len(args) == 1:
                    self.used_prelude = True
                    return f"(odeHi {args[0]})"
                if nm == "rotr32" and len(args) == 2:
                    self.used_prelude = True
                    return f"(odeRoR32 {args[0]} {args[1]})"
                if nm == "rotl32" and len(args) == 2:
                    self.used_prelude = True
                    return f"(odeRoL32 {args[0]} {args[1]})"
                if nm == "words" and len(args) == 1:
                    self.used_prelude = True
                    return f"(odeWords {args[0]})"
                if nm == "bytes_of" and len(args) == 1:
                    self.used_prelude = True
                    return f"(odeBytesOf {args[0]})"
                if nm == "le_bytes" and len(args) == 2:
                    self.used_prelude = True
                    return f"(odeLeBytes {args[0]} {args[1]})"
                if nm == "concat" and len(args) == 2:
                    return f"({args[0]} ++ {args[1]})"
                if nm == "sum" and len(args) == 1:
                    return f"(({args[0]}).foldl (· + ·) 0)"
                if nm == "min" and len(args) == 2:
                    return f"(Nat.min {args[0]} {args[1]})"
                if nm == "max" and len(args) == 2:
                    return f"(Nat.max {args[0]} {args[1]})"
                lnm = _lident(nm)
                if not args:
                    call_s = lnm
                else:
                    call_s = "(" + " ".join([lnm] + [f"({a})" if " " in a else a for a in args]) + ")"
                return call_s
            raise ValueError(f"callee {e.callee!r} is not handled by export-lean")
        raise ValueError(f"expression {type(e).__name__} is not handled by export-lean")

    def emit_block(self, blk: P.Block, indent: str = "  ") -> str:
        if not blk.stmts:
            return self.emit_expr(blk.tail_expr)
        lines = []
        for idx, st in enumerate(blk.stmts):
            if isinstance(st, P.LetStmt):
                rest = P.Block(stmts=blk.stmts[idx + 1:], tail_expr=blk.tail_expr)
                nm = _lident(st.name) if _ident_used(st.name, rest) else f"_{_lident(st.name)}"
                lines.append(f"let {nm} := {self.emit_expr(st.expr)}")
            else:
                raise ValueError(f"statement in spec block is not handled by export-lean: {type(st).__name__}")
        lines.append(self.emit_expr(blk.tail_expr))
        return "(\n" + "\n".join(f"{indent}{ln}" for ln in lines) + "\n)"


def _behind_arguments(sfn) -> list[str]:
    """The definitions that are called to work out what a recursive definition gives itself."""
    nodes, lets, found = list(inside(sfn.body)), {}, []
    for x in nodes:
        if isinstance(x, P.LetStmt): lets[x.name] = x.expr
    todo = [a for x in nodes if isinstance(x, P.CallExpr) and isinstance(x.callee, P.IdentExpr) and x.callee.name == sfn.name for a in x.args]
    while todo:
        for x in inside(todo.pop()):
            if isinstance(x, P.IdentExpr) and x.name in lets: todo.append(lets.pop(x.name))
            if isinstance(x, P.CallExpr) and isinstance(x.callee, P.IdentExpr) and re.fullmatch(r"f\d+", x.callee.name) and x.callee.name not in (sfn.name, *found):
                found.append(x.callee.name)
    return sorted(found, key=lambda f: int(f[1:]))


def extract_accord_from_path(path: str) -> tuple[str, str, str]:
    """Return `(acc_text, contract_b32, source_kind)` from an `.o` object or `.acc` file.

    For an ELF64 `.o` object, verifies that `.accord` hashes to `contract_b32` and that
    `accord_<contract_b32>` is exported in `.symtab`.
    """
    raw, kind = Path(path).read_bytes(), "acc"
    if raw[:4] == b"\x7fELF":
        elf = delivered.parse_elf64(raw)
        accs = elf["by_name"].get(".accord") or []
        if len(accs) != 1:
            raise ValueError(f"{path}: expected exactly 1 `.accord` section, found {len(accs)}")
        raw, kind = accs[0]["body"], "elf64"
        digest = ode_canon.blake3_b32(raw)
        globals_def = [s["name"] for s in elf["symbols"] if s["bind"] == 1 and s["shndx"] != 0]
        if ode_canon.accord_symbol(digest) not in globals_def:
            raise ValueError(f"{path}: BLAKE3(.accord)={digest} does not match exported symbol(s) {globals_def}")
    cid = ode_canon.contract_id(raw)
    return raw.decode("utf-8"), cid, kind


def export_lean_text(acc_text: str, contract_b32: str, namespace: str | None = None) -> str:
    """Emit a deterministic, Mathlib-free Lean 4 module for canonical Accord `.acc` text."""
    is_exec = bool(re.search(r"(?m)^executable\s*\{", acc_text))
    if is_exec:
        consts, spec_fns, contract = ode_canon._parse_exec_ocl_ast(acc_text)
    else:
        consts, spec_fns, contracts = ode_canon._parse_ocl_ast(acc_text)
        if len(contracts) != 1:
            raise ValueError(f"expected 1 contract block, found {len(contracts)}")
        contract = next(iter(contracts.values()))

    ns = namespace or f"OdeContract_{contract_b32[:8]}"
    em = _LeanEmitter(set(spec_fns.keys()))

    def_blocks = []
    for cname, cdecl in consts.items():
        ty = _lean_type(cdecl.ty)
        val = em.emit_expr(cdecl.expr)
        def_blocks.append(f"abbrev {_lident(cname)} : {ty} :=\n  {val}")

    for fname, sfn in spec_fns.items():
        p_strs = []
        for p in sfn.params:
            used = _ident_used(p.name, sfn.body) or _ident_used(p.name, sfn.decreases)
            pname = _lident(p.name) if used else f"_{_lident(p.name)}"
            p_strs.append(f"({pname} : {_lean_type(p.ty)})")
        params = " ".join(p_strs)
        rty = _lean_type(sfn.ret_ty)
        body = em.emit_block(sfn.body)
        sig = f"def {_lident(fname)}" + (f" {params}" if params else "") + f" : {rty} :=\n  {body}"
        if sfn.decreases is not None:
            # Lean checks that the measure falls: by the conditions around the call and what `let` names stand for; or also by the definitions of
            # what is called to work out the arguments. If it cannot see that, the module does not compile: nothing is put in the place of a value.
            helpers = ", ".join(_lident(f) for f in _behind_arguments(sfn) if spec_fns[f].decreases is None)
            sig += f"\ntermination_by {em.emit_expr(sfn.decreases)}\ndecreasing_by all_goals first | decreasing_tactic | grind" + (f" | grind [{helpers}]" if helpers else "")
        def_blocks.append(sig)

    header = [
        f"/-!",
        f"# Exported Accord Contract `{contract_b32}`",
        f"",
        f"Generated deterministically from canonical `.accord` text by `ode export-lean`.",
        f"Mathlib-free; relies only on Lean 4 core.",
        f"-/",
        f"",
        f"namespace {ns}",
        f"",
        f"def contractB32 : String := {_lean_str(contract_b32)}",
        f"def accordSymbol : String := {_lean_str('accord_' + contract_b32)}",
        f"def isExecutable : Bool := {'true' if is_exec else 'false'}",
        f"def accordText : String := {_lean_str(acc_text)}",
        f"",
    ]
    parts = ["\n".join(header)]
    if em.used_prelude:
        parts.append(_PRELUDE)
    parts.extend(def_blocks)
    parts.append(f"\nend {ns}\n")
    return "\n\n".join(parts)
