"""Export canonical `.accord` contracts from audited ELF64 `.o` objects or `.acc` files
as deterministic, Mathlib-free Lean 4 modules pinned to `BLAKE3(.accord)`.

Implements `ode export-lean <obj.o | contract.acc> [--out FILE] [--namespace NAME]`.
"""
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
for d in (HERE, HERE.parent / "lang"):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import ode2_parse as P  # noqa: E402
import ode_audit  # noqa: E402
import ode_canon  # noqa: E402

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
private def M32 : Nat := 4294967296
private def M64 : Nat := 18446744073709551616

private def odeGet [Inhabited α] (xs : List α) (i : Nat) : α := xs.getD i default

private def odePut (xs : List α) (i : Nat) (v : α) : List α :=
  if i < xs.length then xs.set i v else xs

private def odePuts (xs : List α) (ps : List (Nat × α)) : List α :=
  ps.foldl (fun acc (i, v) => odePut acc i v) xs

private def odeSlice (xs : List α) (lo hi : Nat) : List α :=
  (xs.drop lo).take (hi - lo)

private def odeRoR32 (x n : Nat) : Nat :=
  let w := x % M32
  let k := n % 32
  if k == 0 then w else ((w >>> k) ||| ((w <<< (32 - k)) % M32)) % M32

private def odeRoL32 (x n : Nat) : Nat :=
  let k := n % 32
  if k == 0 then x % M32 else odeRoR32 x (32 - k)

private def odeWordsAux (bs : List Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | o, k + 1 =>
    (odeGet bs o + odeGet bs (o + 1) * 256 + odeGet bs (o + 2) * 65536 + odeGet bs (o + 3) * 16777216)
      :: odeWordsAux bs (o + 4) k

private def odeWords (bs : List Nat) : List Nat :=
  odeWordsAux bs 0 (bs.length / 4)

private def odeBytesOf (ws : List Nat) : List Nat :=
  ws.flatMap fun w => [w % 256, (w / 256) % 256, (w / 65536) % 256, (w / 16777216) % 256]

private def odeLeBytesOne (eb : Nat) (v : Nat) : List Nat :=
  (List.range eb).map fun j => (v / (256 ^ j)) % 256

private def odeLeBytes (eb : Nat) (xs : List Nat) : List Nat :=
  xs.flatMap (odeLeBytesOne eb)

private def odeRange (lo hi : Nat) : List Nat :=
  (List.range (hi - lo)).map (· + lo)

private def odeCounter (x : Nat) : Nat := x % M64
private def odeLo (x : Nat) : Nat := x % M32
private def odeHi (x : Nat) : Nat := (x / M32) % M32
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


class _LeanEmitter:
    def __init__(self, spec_fn_names: set[str]):
        self.spec_fn_names = spec_fn_names
        self.used_prelude = False
        self.cur_rec: tuple[str, list[str], object, str] | None = None

    def _subst_expr(self, expr, env: dict[str, object]):
        if isinstance(expr, P.IdentExpr) and expr.name in env:
            return env[expr.name]
        if isinstance(expr, P.BinExpr):
            return P.BinExpr(expr.op, self._subst_expr(expr.lhs, env), self._subst_expr(expr.rhs, env), expr.line, expr.bits)
        if isinstance(expr, P.UnaryExpr):
            return P.UnaryExpr(expr.op, self._subst_expr(expr.expr, env), expr.line)
        if isinstance(expr, P.FieldExpr):
            return P.FieldExpr(self._subst_expr(expr.base, env), expr.field, expr.line)
        if isinstance(expr, P.IndexExpr):
            return P.IndexExpr(self._subst_expr(expr.base, env), self._subst_expr(expr.idx, env), expr.line)
        if isinstance(expr, P.CallExpr):
            return P.CallExpr(self._subst_expr(expr.callee, env), [self._subst_expr(a, env) for a in expr.args], expr.line)
        return expr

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
                if self.cur_rec is not None and nm == self.cur_rec[0]:
                    _, pnames, dec_ast, cur_dec_s = self.cur_rec
                    if len(e.args) == len(pnames):
                        sub_dec = self.emit_expr(self._subst_expr(dec_ast, dict(zip(pnames, e.args))))
                        return f"(if _h_dec : {sub_dec} < {cur_dec_s} then {call_s} else default)"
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


def extract_accord_from_path(path: str) -> tuple[str, str, str]:
    """Return `(acc_text, contract_b32, source_kind)` from an `.o` object or `.acc` file.

    For an ELF64 `.o` object, verifies that `.accord` hashes to `contract_b32` and that
    `accord_<contract_b32>` is exported in `.symtab`.
    """
    raw = Path(path).read_bytes()
    if raw[:4] == b"\x7fELF":
        elf = ode_audit.parse_elf64(raw)
        accs = elf["by_name"].get(".accord") or []
        if len(accs) != 1:
            raise ValueError(f"{path}: expected exactly 1 `.accord` section, found {len(accs)}")
        acc_bytes = accs[0]["body"]
        cid = ode_canon.blake3_b32(acc_bytes)
        want_sym = f"accord_{cid}"
        globals_def = [s["name"] for s in elf["symbols"] if s["bind"] == 1 and s["shndx"] != 0]
        if want_sym not in globals_def:
            raise ValueError(f"{path}: BLAKE3(.accord)={cid} does not match exported symbol(s) {globals_def}")
        return acc_bytes.decode("utf-8"), cid, "elf64"
    cid = ode_canon.blake3_b32(raw)
    return raw.decode("utf-8"), cid, "acc"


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
        def_blocks.append(f"def {_lident(cname)} : {ty} :=\n  {val}")

    for fname, sfn in spec_fns.items():
        p_strs = []
        pnames = [p.name for p in sfn.params]
        for p in sfn.params:
            used = _ident_used(p.name, sfn.body) or _ident_used(p.name, sfn.decreases)
            pname = _lident(p.name) if used else f"_{_lident(p.name)}"
            p_strs.append(f"({pname} : {_lean_type(p.ty)})")
        params = " ".join(p_strs)
        rty = _lean_type(sfn.ret_ty)
        if sfn.decreases is not None:
            em.cur_rec = (fname, pnames, sfn.decreases, em.emit_expr(sfn.decreases))
        else:
            em.cur_rec = None
        body = em.emit_block(sfn.body)
        em.cur_rec = None
        sig = f"def {_lident(fname)}" + (f" {params}" if params else "") + f" : {rty} :=\n  {body}"
        if sfn.decreases is not None:
            sig += f"\ntermination_by {em.emit_expr(sfn.decreases)}\ndecreasing_by all_goals exact _h_dec"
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
