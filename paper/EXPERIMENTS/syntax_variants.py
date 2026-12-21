#!/usr/bin/env python3
"""Three-arm surface syntax front-end & pretty-printer for Crucible 34.

Arms (100% identical semantics, lowering to the exact same `lang/ode2_parse.FileAst`):
  - `current`: Ode 2.0 as shipped (`fn`, `struct`, `&`/`&out`/`&mut`, `[T; N]`,
               `[T]`, `u64<lo..hi>`, `&mut T ~> U`, `match`, `{ ... }`).
  - `mode`:    Hoare/Wirth 6-panelist consensus — modern mode-based braces
               (`fn`, `record`, `in`/`out`/`mut` params & `out`/`mut` call sites,
               `[N]T`, `[]T`, `u64 in lo..hi`, `mut x: T -> U`, `case`, `{ ... }`).
  - `wirth`:   Wirth / Modula-2 / Oberon structured syntax (`import`, `proc`,
               `spec`, `record ... end`, `in`/`out`/`mut` params & call sites,
               `array[N] T`, `slice T`, `u64 in lo..hi`, `mut x: T to U`,
               `do ... end`, `if ... then ... elsif ... else ... end`,
               `case x of ... | ... else => ... end`).

All three arms share `=` (bind), `:=` (mutate), `==` (compare), `+%`/`-%`/`*%`
(wrapping arithmetic), `trace`, `with [i: v]`, `old(...)`, and Accord clauses.
"""
from __future__ import annotations

import copy
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LANG_DIR = ROOT / "lang"
if str(LANG_DIR) not in sys.path:
    sys.path.insert(0, str(LANG_DIR))

import ode2_parse as p

ARMS = ("current", "mode", "wirth")

MODE_KEYWORDS = (p.KEYWORDS - {"struct", "match", "trace"}) | {"record", "case", "vartime"}
WIRTH_KEYWORDS = (p.KEYWORDS - {"use", "fn", "struct", "match"}) | {
    "import", "proc", "record", "case", "of", "when", "array", "slice",
    "do", "end", "then", "elsif", "to",
}

_MODE_SOFT_KW = (
    "ret", "args", "step", "align", "stack", "on", "mix", "spec", "calling", "needs", "reveal",
)
_WIRTH_SOFT_KW = (
    "out", "ret", "args", "in", "step", "align", "stack", "on", "mix", "spec", "calling", "needs", "reveal", "to", "of",
)
_MODE_HARD_RESERVED = frozenset({"out", "mut", "in"})


def _tokenize_arm(text: str, arm: str, src: str = "<ode>") -> list[p.Tok]:
    """Re-tag keywords on `ode2_parse.tokenize` output for `mode` or `wirth`."""
    toks = p.tokenize(text, src)
    if arm == "current":
        return toks
    kws = MODE_KEYWORDS if arm == "mode" else WIRTH_KEYWORDS
    out: list[p.Tok] = []
    for t in toks:
        if t.kind in ("KW", "IDENT"):
            out.append(p.Tok("KW" if t.val in kws else "IDENT", t.val, t.line, t.pos))
        else:
            out.append(t)
    return out


class ModeParser(p.Parser):
    """Recursive-descent parser for Arm B (`mode`, Round 2: implicit `in` + `vartime` / `vartime fn`)."""

    arm_name = "mode"
    soft_kw = _MODE_SOFT_KW

    def __init__(self, text: str, src: str = "<ode>", allow_match: bool = True):
        self.text = text
        self.src = src
        self.allow_match = allow_match
        self.toks = _tokenize_arm(text, self.arm_name, src)
        self.i = 0
        self._in_spec = False

    @property
    def _is_mode(self) -> bool:
        return self.arm_name == "mode"

    def eat_ident(self, allow_kw=()):
        t = self.cur()
        if self._is_mode and t.kind == "KW" and t.val in _MODE_HARD_RESERVED:
            self.err(f"in `mode` syntax, `{t.val}` is a reserved keyword and cannot be used as an identifier (use e.g. `dst`, `acc`, or `src`)")
        if self._is_mode:
            allow_kw = tuple(k for k in allow_kw if k not in _MODE_HARD_RESERVED)
        return super().eat_ident(allow_kw=allow_kw)

    def parse_top_item(self):
        t = self.cur()
        if t.kind == "IDENT" and t.val == "struct":
            self.err("in `mode` syntax, declare records with `record Name { ... }` (not `struct`)")
        if t.kind == "KW" and t.val == "record":
            return self.parse_record()
        if self._is_mode:
            if t.kind == "KW" and t.val == "vartime":
                nxt = self.peek(1)
                if nxt.kind == "KW" and nxt.val == "extern":
                    self.err('write `extern "C" vartime fn ...` (put `extern "C"` before `vartime`)', t)
                if nxt.kind == "KW" and nxt.val == "spec":
                    self.err("`vartime` is not allowed on `spec fn` (spec functions are mathematical and mode-neutral)", t)
                if nxt.kind == "KW" and nxt.val == "inline":
                    return self.parse_inline_fn()
                if nxt.kind == "KW" and nxt.val == "fn":
                    return self.parse_fn()
                self.err(f"expected `fn` or `inline fn` after `vartime`, got {nxt.val!r}", nxt)
            if t.kind == "KW" and t.val == "extern":
                # Check `extern "C" inline fn` forbidden by FnHead
                if self.peek(1).kind == "STR" and self.peek(2).kind == "KW" and self.peek(2).val == "inline":
                    self.err('`extern "C"` cannot be combined with `inline fn`', self.peek(2))
                return self.parse_fn()
            if t.kind == "KW" and t.val == "inline":
                if self.peek(1).kind == "KW" and self.peek(1).val == "vartime":
                    self.err("write `vartime inline fn ...` (put `vartime` before `inline`)", self.peek(1))
                return self.parse_inline_fn()
            if t.kind == "KW" and t.val == "spec":
                if self.peek(1).kind == "KW" and self.peek(1).val == "vartime":
                    self.err("`vartime` is not allowed on `spec fn` (spec functions are mathematical and mode-neutral)", self.peek(1))
                return self.parse_spec_fn()
            if t.kind == "KW" and t.val in ("override", "fn"):
                return self.parse_fn()
        return super().parse_top_item()

    def parse_spec_fn(self):
        prev = self._in_spec
        self._in_spec = True
        try:
            return super().parse_spec_fn()
        finally:
            self._in_spec = prev

    def parse_inline_fn(self):
        if not self._is_mode:
            return super().parse_inline_fn()
        t = self.cur()
        is_vt = self.maybe("vartime", "KW")
        self.eat("inline", "KW")
        if self.at("vartime", "KW"):
            self.err("write `vartime inline fn ...` (put `vartime` before `inline`)")
        self.eat("fn", "KW")
        name = self.eat_ident(allow_kw=self.soft_kw).val
        gparams = self.parse_gen_params()
        params = self.parse_params(allow_comptime=True, allow_fn_ty=True)
        ret = self.parse_ret_spec() if self.maybe("->", "OP") else None
        contracts = self.parse_contract_clauses()
        body = self.parse_block(allow_tail=ret is not None, context=f"the body of `inline fn {name}`")
        decl = p.InlineFnDecl(name=name, gen_params=gparams, params=params, ret=ret, contracts=contracts, body=body, line=t.line)
        decl._vartime = is_vt
        return decl

    def parse_fn(self):
        if not self._is_mode:
            return super().parse_fn()
        t = self.cur()
        ext = None
        is_ovr = False
        if self.maybe("extern", "KW"):
            ext = self.eat(kind="STR").val
        if self.maybe("override", "KW"):
            is_ovr = True
        is_vt = self.maybe("vartime", "KW")
        if self.at("inline", "KW"):
            self.err('`extern "C"` cannot be combined with `inline fn`')
        self.eat("fn", "KW")
        name = self.eat_ident(allow_kw=self.soft_kw).val
        idx_params = self.parse_idx_params()
        params = self.parse_params()
        ret = self.parse_ret_spec() if self.maybe("->", "OP") else None
        contracts = self.parse_contract_clauses()
        calling = self.parse_calling_clause() if self.at("calling", "KW") else None
        body = self.parse_block(allow_tail=False, context=f"the body of `fn {name}`")
        decl = p.FnDecl(name=name, idx_params=idx_params, params=params, ret=ret, contracts=contracts, calling=calling, body=body, extern_abi=ext, is_override=is_ovr, line=t.line)
        decl._vartime = is_vt
        return decl

    def parse_record(self):
        t = self.eat("record", "KW")
        name = self.eat_ident().val
        idx_params = self.parse_idx_params()
        self.eat("{", "OP")
        fields, invariants, methods = [], [], []
        while not self.at("}", "OP"):
            if self.at("invariant", "KW"):
                self.eat("invariant", "KW")
                invariants.extend(self.parse_expr_list())
                self.maybe(",", "OP")
                self.maybe(";", "OP")
            elif self.cur().kind == "KW" and self.cur().val in ("spec", "inline", "fn", "override", "extern", "vartime"):
                if self.at("spec", "KW"):
                    methods.append(self.parse_spec_fn())
                elif self.at("inline", "KW") or (self.at("vartime", "KW") and self.peek(1).val == "inline"):
                    methods.append(self.parse_inline_fn())
                else:
                    methods.append(self.parse_fn())
            else:
                ft = self.eat_ident(allow_kw=self.soft_kw)
                self.eat(":", "OP")
                fty = self.parse_type()
                fields.append(p.FieldDecl(name=ft.val, ty=fty, line=ft.line))
                if not self.maybe(",", "OP"):
                    self.maybe(";", "OP")
        self.eat("}", "OP")
        return p.StructDecl(name=name, idx_params=idx_params, fields=fields, invariants=invariants, methods=methods, line=t.line)

    def _parse_interval_bound(self):
        """Parse `Bound = IntLit | Ident | "(" Expr ")"` in `mode` interval refinements."""
        t = self.cur()
        if t.kind == "OP" and t.val == "(":
            self.i += 1
            e = self.parse_expr()
            self.eat(")", "OP")
            return e
        if t.kind == "INT":
            self.i += 1
            return p.IntLit(value=self.parse_int_val(t.val, t), line=t.line)
        if t.kind == "OP" and t.val == "-" and self.peek(1).kind == "INT":
            self.i += 1
            nt = self.eat(kind="INT")
            return p.UnaryExpr(op="-", expr=p.IntLit(value=self.parse_int_val(nt.val, nt), line=nt.line), line=t.line)
        if t.kind == "IDENT" or (t.kind == "KW" and t.val in self.soft_kw):
            self.i += 1
            if self.at(".", "OP"):
                self.err(f"parenthesize dotted interval bounds, e.g. `({t.val}.{self.peek(1).val})`", t)
            return p.IdentExpr(name=t.val, line=t.line)
        self.err(f"interval bound must be an integer literal, identifier, or parenthesized expression `(expr)`, got {t.val!r}", t)

    def _parse_int_refinement(self, t):
        lo, hi, incl = None, None, False
        if self.at("<", "OP"):
            self.err(f"in `{self.arm_name}` syntax, write `{t.val} in lo..hi` (not `{t.val}<lo..hi>`)")
        if self.at("in", "KW"):
            self.eat("in", "KW")
            if self._is_mode:
                if not self.at("..", "OP") and not self.at("..=", "OP"):
                    lo = self._parse_interval_bound()
                if self.maybe("..=", "OP"):
                    incl = True
                else:
                    self.eat("..", "OP")
                hi = self._parse_interval_bound()
            else:
                if not self.at("..", "OP") and not self.at("..=", "OP"):
                    lo = self.parse_expr()
                if self.maybe("..=", "OP"):
                    incl = True
                else:
                    self.eat("..", "OP")
                hi = self.parse_expr()
        return p.IntType(name=t.val, lo=lo, hi=hi, inclusive=incl, line=t.line)

    def parse_type(self, allow_trailing_align: bool = True):
        t = self.cur()
        is_trace = False
        align_val = 0
        while True:
            if self._is_mode and self.cur().kind == "IDENT" and self.cur().val == "trace":
                nxt = self.peek(1)
                if (nxt.kind == "KW" and nxt.val in p.INT_TYPES | p.PRIM_TYPES) or nxt.val in ("[", "{") or nxt.kind == "IDENT":
                    self.err("in `mode` syntax, write `vartime` (on scalar/element types or `vartime fn`), not `trace`")
            if self._is_mode and self.at("vartime", "KW"):
                vt_tok = self.cur()
                if self._in_spec:
                    self.err("`vartime` is not allowed in `spec fn` (spec functions are mathematical and mode-neutral)", vt_tok)
                self.eat("vartime", "KW")
                is_trace = True
            elif not self._is_mode and self.at("trace", "KW"):
                self.eat("trace", "KW")
                is_trace = True
            elif self.at("align", "KW"):
                self.eat("align", "KW")
                self.eat("(", "OP")
                at = self.eat(kind="INT")
                align_val = self.parse_int_val(at.val, at)
                self.eat(")", "OP")
            else:
                break
        if self._is_mode and is_trace:
            nt = self.cur()
            if nt.kind == "OP" and nt.val == "[":
                self.err("in `mode` syntax, `vartime` marks the element type (write `[N]vartime T` or `[]vartime T`, not `vartime [N]T`)", nt)
            if nt.kind == "IDENT":
                self.err(f"in `mode` syntax, mark scalar/element fields inside `record {nt.val}` rather than writing `vartime {nt.val}`", nt)
        base = self.parse_base_type()
        if allow_trailing_align and self.at("align", "KW"):
            self.eat("align", "KW")
            self.eat("(", "OP")
            at = self.eat(kind="INT")
            align_val = self.parse_int_val(at.val, at)
            self.eat(")", "OP")
        return p.TypeRef(base=base, trace=is_trace, align=align_val, line=t.line)

    def parse_base_type(self):
        t = self.cur()
        if t.kind == "OP" and t.val == "&":
            self.err(f"in `{self.arm_name}` syntax, do not use `&` pointer sigils; leave read-only parameters unmarked and write `out` or `mut` before write-authority parameter names")
        if t.kind == "KW" and t.val in p.PRIM_TYPES:
            self.i += 1
            return p.PrimType(name=t.val, line=t.line)
        if t.kind == "KW" and t.val in p.INT_TYPES:
            self.i += 1
            return self._parse_int_refinement(t)
        if self.maybe("[", "OP"):
            if self.maybe("]", "OP"):
                elem = self.parse_type(allow_trailing_align=False)
                return p.SliceType(elem=elem, line=t.line)
            length = self.parse_expr()
            if self.at(";", "OP"):
                self.err("in `mode` syntax, write `[N]T` (length before element type, not `[T; N]`)")
            self.eat("]", "OP")
            elem = self.parse_type(allow_trailing_align=False)
            return p.ArrayType(elem=elem, length=length, line=t.line)
        if self.at("{", "OP"):
            self.eat("{", "OP")
            vt = self.eat_ident()
            self.eat(":", "OP")
            bty = self.parse_base_type()
            self.eat("|", "OP")
            pred = self.parse_expr()
            self.eat("}", "OP")
            return p.PredType(var=vt.val, base=bty, pred=pred, line=t.line)
        if (self.at("inline", "KW") and self.peek(1).val == "fn") or (
            self._is_mode and self.at("fn", "KW") and self.peek(1).val == "("
        ) or (
            self._is_mode and self.at("vartime", "KW") and self.peek(1).val == "fn" and self.peek(2).val == "("
        ):
            fn_vt = self.maybe("vartime", "KW") if self._is_mode else False
            self.maybe("inline", "KW")
            self.eat("fn", "KW")
            params = self.parse_params(allow_comptime=True, allow_fn_ty=True)
            ret = self.parse_ret_spec() if self.maybe("->", "OP") else None
            contracts = self.parse_contract_clauses(in_signature=True)
            ft = p.FnType(params=params, ret=ret, contracts=contracts, line=t.line)
            ft._vartime = fn_vt
            return ft
        if t.kind == "IDENT":
            self.i += 1
            if self.at(".", "OP"):
                self.err(f"expected a type name, not `{t.val}.…`; type names are local to their file")
            idx_args = []
            if self.maybe("[", "OP"):
                while not self.at("]", "OP"):
                    idx_args.append(self.parse_expr())
                    if not self.maybe(",", "OP"):
                        break
                self.eat("]", "OP")
            return p.NamedType(name=t.val, idx_args=idx_args, line=t.line)
        self.err(f"expected type, got {t.val!r}")

    def _strong_update_sep(self) -> bool:
        if self._is_mode:
            if self.at("->", "OP"):
                self.err("in `mode` syntax, strong refinement updates use `~>` (write `mut x: T ~> U`, not `->`)")
            return self.maybe("~>", "OP")
        return self.maybe("->", "OP")

    def parse_params(self, allow_comptime=False, allow_fn_ty=False):
        self.eat("(", "OP")
        params, seen = [], set()
        while not self.at(")", "OP"):
            st_qual = None
            if self.at("frame", "KW"):
                st_qual = self.parse_storage()
            is_ct = allow_comptime and self.maybe("comptime", "KW")
            mode = None
            if self._is_mode:
                if self.at("in", "KW"):
                    self.err("in `mode` syntax, read-only parameters are unmarked (write `x: []T`, not `in x: []T`; `in` is only for intervals and loops)")
                if self.cur().kind == "KW" and self.cur().val in ("out", "mut"):
                    if self._in_spec:
                        self.err(f"`{self.cur().val}` parameter mode is not allowed in `spec fn`")
                    m_tok = self.cur()
                    self.i += 1
                    mode = m_tok.val
            else:
                if self.cur().kind == "KW" and self.cur().val in ("in", "out", "mut") and self.peek(1).val != ":":
                    m_tok = self.cur()
                    self.i += 1
                    mode = {"in": "ref", "out": "out", "mut": "mut"}[m_tok.val]
            pt = self.eat_ident(allow_kw=self.soft_kw)
            if pt.val in seen:
                self.err(f"duplicate parameter `{pt.val}`", pt)
            seen.add(pt.val)
            self.eat(":", "OP")
            ty = self.parse_type()
            exit_ty = None
            if mode == "mut" and self._strong_update_sep():
                exit_ty = self.parse_type()
            if mode is not None:
                ty = p.TypeRef(base=p.RefType(mode=mode, inner=ty, exit_type=exit_ty, line=pt.line), line=pt.line)
            params.append(p.Param(name=pt.val, ty=ty, comptime=is_ct, storage=st_qual, line=pt.line))
            if not self.maybe(",", "OP"):
                break
        self.eat(")", "OP")
        return params

    def _parse_call_arg(self):
        t = self.cur()
        if self._is_mode:
            if t.kind == "KW" and t.val == "in":
                self.err("in `mode` syntax, read-only call arguments are unmarked (write `f(x)`, not `f(in x)`)")
            if t.kind == "KW" and t.val in ("out", "mut"):
                self.i += 1
                return p.RefExpr(mode=t.val, expr=self.parse_expr(), line=t.line)
            return self.parse_expr()
        if t.kind == "KW" and t.val in ("in", "out", "mut"):
            nxt = self.peek(1)
            if nxt.kind in ("IDENT", "KW") and nxt.val not in ("true", "false") and nxt.val not in (
                "and", "or", "else", "then", "end", "do", "elsif",
            ):
                self.i += 1
                mode = {"in": "ref", "out": "out", "mut": "mut"}[t.val]
                return p.RefExpr(mode=mode, expr=self.parse_expr(), line=t.line)
        return self.parse_expr()

    def _parse_unary(self):
        t = self.cur()
        if t.kind == "OP" and t.val == "&":
            if self._is_mode:
                self.err("in `mode` syntax, do not use `&` at call sites; write `out x`, `mut x`, or bare `x` for read-only")
            self.err(f"in `{self.arm_name}` syntax, do not use `&` at call sites; write `out x`, `mut x`, or `in x` (or bare `x` for read-only)")
        return super()._parse_unary()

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
                e = p.CallExpr(callee=e, args=args, line=t.line)
            elif t.line == prev_ln and self.maybe("[", "OP"):
                if self.maybe("..", "OP"):
                    hi = None if self.at("]", "OP") else self.parse_expr()
                    self.eat("]", "OP")
                    e = p.SliceExpr(base=e, lo=None, hi=hi, line=t.line)
                else:
                    idx = self.parse_expr()
                    if self.maybe("..", "OP"):
                        hi = None if self.at("]", "OP") else self.parse_expr()
                        self.eat("]", "OP")
                        e = p.SliceExpr(base=e, lo=idx, hi=hi, line=t.line)
                    else:
                        self.eat("]", "OP")
                        e = p.IndexExpr(base=e, idx=idx, line=t.line)
            elif self.maybe(".", "OP"):
                ft = self.eat_ident(allow_kw=self.soft_kw + ("len", "u8", "u16", "u32", "u64", "u32x4", "u32x16"))
                e = p.FieldExpr(base=e, field=ft.val, line=t.line)
            elif t.kind == "IDENT" and t.val == "with" and self.peek(1).kind == "OP" and self.peek(1).val == "[":
                self.i += 2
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
                e = p.WithExpr(base=e, puts=puts, line=t.line)
            else:
                break
        return e

    def parse_stmt(self, allow_tail=False):
        t = self.cur()
        if t.kind == "IDENT" and t.val == "match":
            self.err("in `mode` syntax, write `case x { 0 => { ... } else { ... } }` (not `match`)")
        if self.at("case", "KW"):
            if allow_tail:
                m = self._parse_case(is_expr=None)
                if isinstance(m, p.MatchExpr):
                    self.maybe(";", "OP")
                    return p.ExprStmt(expr=m, line=m.line)
                return m
            return self._parse_case(is_expr=False)
        return super().parse_stmt(allow_tail=allow_tail)

    def _parse_primary(self):
        t = self.cur()
        if self._is_mode and t.kind == "KW" and t.val in _MODE_HARD_RESERVED:
            self.err(f"in `mode` syntax, `{t.val}` is a reserved keyword and cannot be used as a variable name")
        if self.at("case", "KW"):
            return self._parse_case(is_expr=True)
        if t.kind == "IDENT" and t.val == "match":
            self.err("in `mode` syntax, write `case x { 0 => { ... } else { ... } }` (not `match`)")
        return super()._parse_primary()

    def _parse_case(self, is_expr):
        t = self.eat("case", "KW")
        if not self.allow_match:
            self.err("`case` is a source construct and does not appear in canonical `.acc` contracts", t)
        st = self.cur()
        if st.kind == "IDENT" or (st.kind == "KW" and st.val in self.soft_kw):
            self.i += 1
            if not self.at("{", "OP"):
                self.err("a `case` scrutinee must be a plain local or parameter name (bind a computed value with `let` first)", st)
            scrut = p.IdentExpr(name=st.val, line=st.line)
        else:
            self.err("a `case` scrutinee must be a plain local or parameter name", st)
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
                    self.err("in `mode` syntax, write `else { ... }` (no `=>` on `else`)")
            else:
                if arm_tok.kind == "IDENT" and arm_tok.val == "_":
                    self.err("in `mode` syntax, write `else { ... }` (not `_ => ...`) for the fallback arm", arm_tok)
                pats = [self._parse_match_atom()]
                while self.maybe(",", "OP"):
                    if self.at("else", "KW"):
                        self.err("`else` cannot be combined with constant labels in a `case` arm")
                    pats.append(self._parse_match_atom())
                self.eat("=>", "OP")
            if not self.at("{", "OP"):
                self.err("each `case` arm in `mode` syntax must have a `{ ... }` block body")
            body = self.parse_block(allow_tail=(is_expr is True or is_expr is None))
            arms.append(p.MatchArm(pats=pats, body=body, line=arm_tok.line))
            if self.at(",", "OP"):
                self.err("in `mode` syntax, omit commas between `case` arms")
        self.eat("}", "OP")
        if not seen_default:
            self.err("`case` requires a final `else { ... }` fallback arm", t)
        if len(arms) < 2:
            self.err("`case` requires at least one constant arm before `else`", t)
        if is_expr is None:
            as_stmt = all(isinstance(a.body, p.Block) and a.body.tail_expr is None for a in arms)
            return (p.MatchStmt if as_stmt else p.MatchExpr)(scrutinee=scrut, arms=arms, line=t.line)
        return (p.MatchExpr if is_expr else p.MatchStmt)(scrutinee=scrut, arms=arms, line=t.line)


class WirthParser(ModeParser):
    """Recursive-descent parser for Arm C (`wirth`)."""

    arm_name = "wirth"
    soft_kw = _WIRTH_SOFT_KW

    def parse_file(self):
        uses, items, seen = [], [], set()
        while self.cur().kind != "EOF":
            start = self.cur()
            if self.at("import", "KW"):
                decl = self.parse_use()
                uses.append(decl)
                name = decl.alias
            elif start.kind == "IDENT" and start.val == "use":
                self.err("in `wirth` syntax, write `import alias = \"file.ode\"` (not `use`)")
            else:
                decl = self.parse_top_item()
                items.append(decl)
                if not isinstance(decl, (p.ConstDecl, p.SpecFnDecl, p.ContractDecl)):
                    continue
                name = decl.name or p.NAMELESS
            key = (type(decl), name)
            if key in seen:
                what = f"`{start.val} {name}`" if name != p.NAMELESS else "nameless contract"
                self.err(f"duplicate {what}", start)
            seen.add(key)
        return p.FileAst(uses=uses, items=items, src=self.src)

    def parse_use(self):
        t = self.eat("import", "KW")
        alias = self.eat_ident(allow_kw=("spec", "out", "in")).val
        self.eat("=", "OP")
        target = self.eat(kind="STR").val
        self.maybe(";", "OP")
        return p.UseDecl(alias=alias, target=target, line=t.line)

    def parse_top_item(self):
        t = self.cur()
        if t.kind == "IDENT" and t.val == "fn":
            self.err("in `wirth` syntax, declare procedures with `proc name(...)` (not `fn`)")
        if t.kind == "IDENT" and t.val == "struct":
            self.err("in `wirth` syntax, declare records with `record Name ... end` (not `struct`)")
        if t.kind == "KW" and t.val == "const":
            return self.parse_const()
        if t.kind == "KW" and t.val == "type":
            return self.parse_type_decl()
        if t.kind == "KW" and t.val == "record":
            return self.parse_record()
        if t.kind == "KW" and t.val == "spec":
            return self.parse_spec_fn()
        if t.kind == "KW" and t.val == "inline":
            return self.parse_inline_fn()
        if t.kind == "KW" and t.val in ("extern", "override", "proc"):
            return self.parse_fn()
        if t.kind == "KW" and t.val == "contract":
            return self.parse_contract_decl()
        if t.val in ("for", "while", "if", "unroll", "join", "return", "do"):
            self.err(f"`{t.val}` outside a procedure body; check preceding `end`")
        if t.val == "end":
            self.err("closing `end` has no matching block here")
        self.err(f"unexpected top-level token {t.val!r}")

    def parse_record(self):
        t = self.eat("record", "KW")
        name = self.eat_ident().val
        idx_params = self.parse_idx_params()
        if self.at("{", "OP"):
            self.err("in `wirth` syntax, close records with `end` (no `{ ... }` braces)")
        fields, invariants, methods = [], [], []
        while not self.at("end", "KW"):
            if self.cur().kind == "EOF":
                self.err(f"unclosed `record {name}` (expected `end`)", t)
            if self.at("invariant", "KW"):
                self.eat("invariant", "KW")
                invariants.extend(self.parse_expr_list())
                self.maybe(";", "OP")
            elif self.cur().kind == "KW" and self.cur().val in ("spec", "inline", "proc", "override", "extern"):
                if self.at("spec", "KW"):
                    methods.append(self.parse_spec_fn())
                elif self.at("inline", "KW"):
                    methods.append(self.parse_inline_fn())
                else:
                    methods.append(self.parse_fn())
            else:
                ft = self.eat_ident(allow_kw=self.soft_kw)
                self.eat(":", "OP")
                fty = self.parse_type()
                fields.append(p.FieldDecl(name=ft.val, ty=fty, line=ft.line))
                if not self.maybe(";", "OP"):
                    self.maybe(",", "OP")
        self.eat("end", "KW")
        self.maybe(";", "OP")
        return p.StructDecl(name=name, idx_params=idx_params, fields=fields, invariants=invariants, methods=methods, line=t.line)

    def _strong_update_sep(self) -> bool:
        return self.maybe("to", "KW")

    def parse_base_type(self):
        t = self.cur()
        if t.kind == "OP" and t.val == "&":
            self.err("in `wirth` syntax, do not use `&`; write parameter modes `in`, `out`, or `mut` before the parameter name")
        if t.kind == "OP" and t.val == "[":
            self.err("in `wirth` syntax, write `array[N] T` for fixed arrays and `slice T` for slices (not `[...]`)")
        if t.kind == "KW" and t.val == "array":
            self.i += 1
            self.eat("[", "OP")
            length = self.parse_expr()
            self.eat("]", "OP")
            elem = self.parse_type(allow_trailing_align=False)
            return p.ArrayType(elem=elem, length=length, line=t.line)
        if t.kind == "KW" and t.val == "slice":
            self.i += 1
            elem = self.parse_type(allow_trailing_align=False)
            return p.SliceType(elem=elem, line=t.line)
        if t.kind == "KW" and t.val in p.PRIM_TYPES:
            self.i += 1
            return p.PrimType(name=t.val, line=t.line)
        if t.kind == "KW" and t.val in p.INT_TYPES:
            self.i += 1
            return self._parse_int_refinement(t)
        if self.at("{", "OP"):
            self.eat("{", "OP")
            vt = self.eat_ident()
            self.eat(":", "OP")
            bty = self.parse_base_type()
            self.eat("|", "OP")
            pred = self.parse_expr()
            self.eat("}", "OP")
            return p.PredType(var=vt.val, base=bty, pred=pred, line=t.line)
        if t.kind == "IDENT":
            self.i += 1
            if self.at(".", "OP"):
                self.err(f"expected a type name, not `{t.val}.…`; type names are local to their file")
            idx_args = []
            if self.maybe("[", "OP"):
                while not self.at("]", "OP"):
                    idx_args.append(self.parse_expr())
                    if not self.maybe(",", "OP"):
                        break
                self.eat("]", "OP")
            return p.NamedType(name=t.val, idx_args=idx_args, line=t.line)
        self.err(f"expected type, got {t.val!r}")

    def _eat_ret_sep(self, required: bool = False) -> bool:
        if self.at("->", "OP"):
            self.err("in `wirth` syntax, write `: RetType` (colon, not `->`) for return types")
        if self.maybe(":", "OP"):
            return True
        if required:
            self.err(f"expected `:` before return type, got {self.cur().val!r}")
        return False

    def parse_spec_fn(self):
        t = self.eat("spec", "KW")
        if self.cur().kind == "IDENT" and self.cur().val == "fn":
            self.err("in `wirth` syntax, write `spec name(...): RetType` (not `spec fn`)")
        name = self.eat_ident(allow_kw=self.soft_kw).val
        idx_params = self.parse_idx_params()
        params = self.parse_params()
        self._eat_ret_sep(required=True)
        ret_ty = self.parse_type()
        reqs, dec = [], None
        while self.cur().kind == "KW" and self.cur().val in ("requires", "decreases"):
            if self.maybe("requires", "KW"):
                reqs.extend(self.parse_expr_list())
                self.maybe(";", "OP")
            elif self.maybe("decreases", "KW"):
                if dec is not None:
                    self.err("a specification function has one `decreases` measure", self.peek(-1))
                dec = self.parse_expr()
                self.maybe(";", "OP")
        if self.maybe("=", "OP"):
            e = self.parse_expr()
            self.maybe(";", "OP")
            body = p.Block(stmts=[], tail_expr=e, line=e.line)
        else:
            body = self.parse_block(allow_tail=True, context=f"the body of `spec {name}`")
        return p.SpecFnDecl(name=name, idx_params=idx_params, params=params, ret_ty=ret_ty, requires=reqs, decreases=dec, body=body, line=t.line)

    def parse_inline_fn(self):
        t = self.eat("inline", "KW")
        self.eat("proc", "KW")
        name = self.eat_ident(allow_kw=self.soft_kw).val
        gparams = self.parse_gen_params()
        params = self.parse_params(allow_comptime=True, allow_fn_ty=True)
        ret = self.parse_ret_spec() if self._eat_ret_sep() else None
        contracts = self.parse_contract_clauses()
        body = self.parse_block(allow_tail=ret is not None, context=f"the body of `inline proc {name}`")
        return p.InlineFnDecl(name=name, gen_params=gparams, params=params, ret=ret, contracts=contracts, body=body, line=t.line)

    def parse_fn(self):
        t = self.cur()
        ext = None
        is_ovr = False
        if self.maybe("extern", "KW"):
            ext = self.eat(kind="STR").val
        if self.maybe("override", "KW"):
            is_ovr = True
        self.eat("proc", "KW")
        name = self.eat_ident(allow_kw=self.soft_kw).val
        idx_params = self.parse_idx_params()
        params = self.parse_params()
        ret = self.parse_ret_spec() if self._eat_ret_sep() else None
        contracts = self.parse_contract_clauses()
        calling = self.parse_calling_clause() if self.at("calling", "KW") else None
        body = self.parse_block(allow_tail=False, context=f"the body of `proc {name}`")
        return p.FnDecl(name=name, idx_params=idx_params, params=params, ret=ret, contracts=contracts, calling=calling, body=body, extern_abi=ext, is_override=is_ovr, line=t.line)

    def parse_contract_clauses(self, clauses=None, *, in_signature=False):
        if clauses is None:
            clauses = []
        while self.cur().kind == "KW" and self.cur().val in ("requires", "ensures", "decreases", "reveal", "stack", "needs"):
            t = self.cur()
            if t.val in ("stack", "decreases") and any(c.kind == t.val for c in clauses):
                self.err(f"a contract has one `{t.val}` clause")
            self.i += 1
            if t.val in ("requires", "ensures", "reveal"):
                items = self.parse_expr_list(in_signature=in_signature)
                clauses.append(p.ContractClause(kind=t.val, items=items, line=t.line))
            elif t.val == "decreases":
                clauses.append(p.ContractClause(kind="decreases", items=[self.parse_expr()], line=t.line))
            elif t.val == "stack":
                self.eat("(", "OP")
                e = self.parse_expr()
                self.eat(")", "OP")
                clauses.append(p.ContractClause(kind="stack", items=[e], line=t.line))
            elif t.val == "needs":
                self.eat("(", "OP")
                nms = self.parse_ident_list()
                self.eat(")", "OP")
                clauses.append(p.ContractClause(kind="needs", items=nms, line=t.line))
            self.maybe(";", "OP")
        return clauses

    def parse_loop_clauses(self):
        invs, dec = [], None
        while self.cur().kind == "KW" and self.cur().val in ("invariant", "decreases"):
            if self.maybe("invariant", "KW"):
                invs.extend(self.parse_expr_list())
                self.maybe(";", "OP")
            elif self.maybe("decreases", "KW"):
                if dec is not None:
                    self.err("a loop has one `decreases` measure", self.peek(-1))
                dec = self.parse_expr()
                self.maybe(";", "OP")
        return invs, dec

    def parse_expr_list(self, *, in_signature=False):
        out = [self.parse_expr()]
        while self.at(",", "OP"):
            if in_signature:
                nxt = self.peek(1)
                if ((nxt.kind == "KW" and nxt.val in ("frame", "comptime", "in", "out", "mut"))
                        or (nxt.kind == "OP" and nxt.val == ")")
                        or (self.peek(2).kind == "OP" and self.peek(2).val == ":")):
                    break
            self.i += 1
            if self.at("do", "KW") or self.at("end", "KW") or (self.cur().kind == "KW" and self.cur().val in (
                "requires", "ensures", "decreases", "invariant", "reveal", "stack", "needs", "calling",
            )):
                break
            out.append(self.parse_expr())
        return out

    def _parse_seq_until(self, stop_kws: tuple[str, ...], *, allow_tail: bool, start_tok: p.Tok) -> p.Block:
        stmts = []
        tail = None
        while True:
            c = self.cur()
            if c.kind == "EOF":
                self.err(f"unclosed block starting at line {start_tok.line} (expected `end`)", start_tok)
            if (c.kind == "KW" and c.val in stop_kws) or (c.kind == "OP" and c.val in stop_kws):
                break
            if c.kind == "KW" and c.val in ("proc", "extern") or (c.kind == "KW" and c.val == "spec" and self.peek(1).kind == "IDENT"):
                self.err(f"expected `end` to close block from line {start_tok.line} before `{c.val}`")
            st = self.parse_stmt(allow_tail=allow_tail)
            c2 = self.cur()
            at_stop = (c2.kind == "KW" and c2.val in stop_kws) or (c2.kind == "OP" and c2.val in stop_kws)
            if allow_tail and isinstance(st, p.ExprStmt) and at_stop:
                tail = st.expr
                break
            stmts.append(st)
        return p.Block(stmts=stmts, tail_expr=tail, line=start_tok.line)

    def parse_block(self, allow_tail=False, context="this block"):
        if self.at("{", "OP"):
            self.err(f"in `wirth` syntax, delimit {context} with `do ... end` (not `{{ ... }}`)")
        t = self.eat("do", "KW")
        blk = self._parse_seq_until(("end",), allow_tail=allow_tail, start_tok=t)
        self.eat("end", "KW")
        self.maybe(";", "OP")
        return blk

    def parse_stmt(self, allow_tail=False):
        t = self.cur()
        if t.kind == "OP" and t.val == "{":
            self.err("in `wirth` syntax, delimit blocks with `do ... end` (not `{ ... }`)")
        if t.kind == "IDENT" and t.val == "match":
            self.err("in `wirth` syntax, write `case x of 0 => ... else => ... end` (not `match`)")
        if t.kind == "KW" and t.val in ("frame", "let", "var"):
            storage = self.parse_storage() if self.at("frame", "KW") else None
            if self.maybe("let", "KW"):
                nt = self.eat_ident(allow_kw=self.soft_kw)
                ty = self.parse_type() if self.maybe(":", "OP") else None
                if storage is None and self.at("frame", "KW"):
                    storage = self.parse_storage()
                if self.at(":=", "OP"):
                    self.err("use `=` (not `:=`) to bind immutable `let` definitions; use `var x: T := e` for mutable variables")
                self.eat("=", "OP")
                expr = self.parse_expr()
                self.maybe(";", "OP")
                return p.LetStmt(name=nt.val, ty=ty, expr=expr, storage=storage, line=t.line)
            if self.maybe("var", "KW"):
                nt = self.eat_ident(allow_kw=self.soft_kw)
                self.eat(":", "OP")
                ty = self.parse_type()
                if storage is None and self.at("frame", "KW"):
                    storage = self.parse_storage()
                init = None
                if self.at("=", "OP"):
                    self.err("use `:=` (not `=`) to initialize mutable `var` declarations")
                if self.maybe(":=", "OP"):
                    init = self.parse_expr()
                self.maybe(";", "OP")
                return p.VarStmt(name=nt.val, ty=ty, init=init, storage=storage, line=t.line)
            self.err("expected `let` or `var` after `frame`")
        if self.at("if", "KW"):
            return self._parse_wirth_if(allow_tail=allow_tail, expr_only=False)
        if self.at("case", "KW"):
            if allow_tail:
                m = self._parse_case(is_expr=None)
                if isinstance(m, p.MatchExpr):
                    self.maybe(";", "OP")
                    return p.ExprStmt(expr=m, line=m.line)
                return m
            return self._parse_case(is_expr=False)
        if self.at("for", "KW"):
            self.eat("for", "KW")
            vt = self.eat_ident()
            self.eat("in", "KW")
            lo = self.parse_expr()
            self.eat("..", "OP")
            hi = self.parse_expr()
            step = 1
            if self.maybe("step", "KW"):
                st_tok = self.eat(kind="INT")
                step = self.parse_int_val(st_tok.val, st_tok)
            invs, dec = self.parse_loop_clauses()
            body = self.parse_block(allow_tail=False, context="the `for` loop body")
            return p.ForStmt(var=vt.val, lo=lo, hi=hi, step=step, invariants=invs, decreases=dec, body=body, line=t.line)
        if self.at("while", "KW"):
            self.eat("while", "KW")
            cond = self.parse_expr()
            invs, dec = self.parse_loop_clauses()
            body = self.parse_block(allow_tail=False, context="the `while` loop body")
            return p.WhileStmt(cond=cond, invariants=invs, decreases=dec, body=body, line=t.line)
        if self.at("unroll", "KW"):
            self.eat("unroll", "KW")
            vt = self.eat_ident()
            self.eat("in", "KW")
            lo = self.parse_expr()
            self.eat("..", "OP")
            hi = self.parse_expr()
            body = self.parse_block(allow_tail=False, context="the `unroll` loop body")
            return p.UnrollStmt(var=vt.val, lo=lo, hi=hi, body=body, line=t.line)
        if self.at("do", "KW"):
            return self.parse_block(allow_tail=allow_tail)
        if self.maybe("return", "KW"):
            c = self.cur()
            if (c.kind == "KW" and c.val in ("end", "else", "elsif", "when")) or (c.kind == "OP" and c.val == ";"):
                self.maybe(";", "OP")
                return p.ReturnStmt(expr=None, line=t.line)
            if c.line > t.line and c.kind == "KW" and c.val in (
                "let", "var", "if", "case", "for", "while", "unroll", "return", "join", "drop", "break", "continue",
            ):
                return p.ReturnStmt(expr=None, line=t.line)
            e = self.parse_expr()
            self.maybe(";", "OP")
            return p.ReturnStmt(expr=e, line=t.line)
        return super().parse_stmt(allow_tail=allow_tail)

    def _parse_wirth_if(self, *, allow_tail: bool, expr_only: bool):
        t = self.eat("if", "KW")
        cond = self.parse_expr()
        self.eat("then", "KW")
        then_b = self._parse_seq_until(("elsif", "else", "end"), allow_tail=(allow_tail or expr_only), start_tok=t)
        branches = [(cond, then_b, t.line)]
        while self.at("elsif", "KW"):
            et = self.eat("elsif", "KW")
            ec = self.parse_expr()
            self.eat("then", "KW")
            eb = self._parse_seq_until(("elsif", "else", "end"), allow_tail=(allow_tail or expr_only), start_tok=et)
            branches.append((ec, eb, et.line))
        else_b = None
        if self.at("else", "KW"):
            el_t = self.eat("else", "KW")
            else_b = self._parse_seq_until(("end",), allow_tail=(allow_tail or expr_only), start_tok=el_t)
        self.eat("end", "KW")
        self.maybe(";", "OP")

        is_val = expr_only or (allow_tail and then_b.tail_expr is not None)
        if is_val:
            if else_b is None:
                self.err("expected `else` in value-producing `if ... then ... else ... end` expression", t)
            node = else_b
            for c_i, b_i, ln_i in reversed(branches):
                node = p.IfExpr(cond=c_i, then_blk=b_i, else_blk=node, line=ln_i)
            return node if expr_only else p.ExprStmt(expr=node, line=t.line)
        node = else_b
        for c_i, b_i, ln_i in reversed(branches):
            node = p.IfStmt(cond=c_i, then_blk=b_i, else_blk=node, line=ln_i)
        return node

    def parse_if_expr(self):
        return self._parse_wirth_if(allow_tail=True, expr_only=True)

    def _parse_primary(self):
        if self.at("if", "KW"):
            return self.parse_if_expr()
        if self.at("case", "KW"):
            return self._parse_case(is_expr=True)
        if self.cur().kind == "IDENT" and self.cur().val == "match":
            self.err("in `wirth` syntax, write `case x of ... else => ... end` (not `match`)")
        return super()._parse_primary()

    def _parse_case(self, is_expr):
        t = self.eat("case", "KW")
        if not self.allow_match:
            self.err("`case` is a source construct and does not appear in canonical `.acc` contracts", t)
        st = self.cur()
        if st.kind == "IDENT" or (st.kind == "KW" and st.val in self.soft_kw):
            self.i += 1
            if not self.at("of", "KW"):
                self.err("a `case` scrutinee must be a plain local or parameter name followed by `of`", st)
            scrut = p.IdentExpr(name=st.val, line=st.line)
        else:
            self.err("a `case` scrutinee must be a plain local or parameter name", st)
        self.eat("of", "KW")
        arms = []
        seen_default = False
        while not self.at("end", "KW"):
            if self.cur().kind == "EOF":
                self.err("unclosed `case` (expected `end`)", t)
            if seen_default:
                self.err("`else` fallback arm must be the last arm of `case`")
            arm_tok = self.cur()
            if self.maybe("else", "KW"):
                pats = []
                seen_default = True
            else:
                if arm_tok.kind == "IDENT" and arm_tok.val == "_":
                    self.err("in `wirth` syntax, write `else => ...` (not `_ => ...`) for the fallback arm", arm_tok)
                self.eat("when", "KW")
                pats = [self._parse_match_atom()]
                while self.maybe(",", "OP"):
                    if self.at("else", "KW"):
                        self.err("`else` cannot be combined with constant labels in a `case` arm")
                    pats.append(self._parse_match_atom())
            self.eat("=>", "OP")
            if is_expr is True:
                body = self._parse_seq_until(("when", "else", "end"), allow_tail=True, start_tok=arm_tok)
                if not body.stmts and body.tail_expr is not None:
                    body = body.tail_expr
            elif is_expr is None:
                body = self._parse_seq_until(("when", "else", "end"), allow_tail=True, start_tok=arm_tok)
            else:
                body = self._parse_seq_until(("when", "else", "end"), allow_tail=False, start_tok=arm_tok)
            arms.append(p.MatchArm(pats=pats, body=body, line=arm_tok.line))
        self.eat("end", "KW")
        self.maybe(";", "OP")
        if not seen_default:
            self.err("`case` requires a final `else => ...` fallback arm", t)
        if len(arms) < 2:
            self.err("`case` requires at least one constant arm before `else`", t)
        if is_expr is None:
            as_stmt = all(isinstance(a.body, p.Block) and a.body.tail_expr is None for a in arms)
            return (p.MatchStmt if as_stmt else p.MatchExpr)(scrutinee=scrut, arms=arms, line=t.line)
        return (p.MatchExpr if is_expr else p.MatchStmt)(scrutinee=scrut, arms=arms, line=t.line)


# --- Round 2 `mode` Elaboration (`implicit in` + `vartime fn` + directional `vartime`) ---

def _mode_err(src: str, line: int, msg: str) -> None:
    raise p.Ode2ParseErr(f"{src}: line {line}: {msg}")


def _resolve_alias(ty: p.TypeRef, aliases: dict[str, p.TypeDecl], depth: int = 0) -> p.TypeRef:
    if depth > 16 or not isinstance(ty, p.TypeRef):
        return ty
    if isinstance(ty.base, p.NamedType) and ty.base.name in aliases:
        td = aliases[ty.base.name]
        merged = p.TypeRef(
            base=td.ty.base,
            trace=(ty.trace or td.ty.trace),
            align=(ty.align or td.ty.align),
            line=ty.line,
        )
        return _resolve_alias(merged, aliases, depth + 1)
    return ty


def _is_aggregate_type(ty: p.TypeRef, structs: dict[str, p.StructDecl], aliases: dict[str, p.TypeDecl]) -> bool:
    rt = _resolve_alias(ty, aliases)
    b = rt.base
    if isinstance(b, (p.ArrayType, p.SliceType)):
        return True
    if isinstance(b, p.NamedType) and b.name in structs:
        return True
    return False


def _type_is_vt(ty: p.TypeRef | None, structs: dict[str, p.StructDecl], aliases: dict[str, p.TypeDecl]) -> bool:
    if ty is None or not isinstance(ty, p.TypeRef):
        return False
    rt = _resolve_alias(ty, aliases)
    if rt.trace:
        return True
    b = rt.base
    if isinstance(b, p.RefType):
        return _type_is_vt(b.inner, structs, aliases)
    if isinstance(b, (p.ArrayType, p.SliceType)):
        return _type_is_vt(b.elem, structs, aliases)
    if isinstance(b, p.NamedType) and b.name in structs:
        sd = structs[b.name]
        return bool(sd.fields) and all(_type_is_vt(f.ty, structs, aliases) for f in sd.fields)
    return False


def _expand_vartime_type(
    ty: p.TypeRef,
    structs: dict[str, p.StructDecl],
    aliases: dict[str, p.TypeDecl],
    fn_name: str,
    src: str,
) -> p.TypeRef:
    # Idempotent inside `vartime fn`: explicit per-type `vartime` is accepted without error.
    b = ty.base
    if isinstance(b, (p.PrimType, p.IntType, p.PredType)):
        return p.TypeRef(base=b, trace=True, align=ty.align, line=ty.line)
    if isinstance(b, p.ArrayType):
        return p.TypeRef(
            base=p.ArrayType(elem=_expand_vartime_type(b.elem, structs, aliases, fn_name, src), length=b.length, line=b.line),
            trace=False,
            align=ty.align,
            line=ty.line,
        )
    if isinstance(b, p.SliceType):
        return p.TypeRef(
            base=p.SliceType(elem=_expand_vartime_type(b.elem, structs, aliases, fn_name, src), line=b.line),
            trace=False,
            align=ty.align,
            line=ty.line,
        )
    if isinstance(b, p.RefType):
        inner = _expand_vartime_type(b.inner, structs, aliases, fn_name, src)
        ext = _expand_vartime_type(b.exit_type, structs, aliases, fn_name, src) if b.exit_type is not None else None
        return p.TypeRef(
            base=p.RefType(mode=b.mode, inner=inner, exit_type=ext, line=b.line),
            trace=False,
            align=ty.align,
            line=ty.line,
        )
    if isinstance(b, p.NamedType):
        # Nominal `record` fields keep their declared modes; `type` aliases expand only if non-record.
        if b.name in aliases and b.name not in structs:
            return _expand_vartime_type(_resolve_alias(ty, aliases), structs, aliases, fn_name, src)
        return ty
    return ty


def _promote_param_mode(pr: p.Param, structs: dict[str, p.StructDecl], aliases: dict[str, p.TypeDecl]) -> p.Param:
    if not isinstance(pr.ty.base, p.RefType) and _is_aggregate_type(pr.ty, structs, aliases):
        pr.ty = p.TypeRef(base=p.RefType(mode="ref", inner=pr.ty, exit_type=None, line=pr.line), line=pr.line)
    return pr


def _is_place_expr(e) -> bool:
    if isinstance(e, p.IdentExpr):
        return True
    if isinstance(e, (p.FieldExpr, p.IndexExpr, p.SliceExpr)):
        return _is_place_expr(e.base)
    return False


def _place_root(e) -> str | None:
    cur = e
    while isinstance(cur, (p.FieldExpr, p.IndexExpr, p.SliceExpr)):
        cur = cur.base
    return cur.name if isinstance(cur, p.IdentExpr) else None


def _load_imported_sigs(uses: list[p.UseDecl], base_dir: pathlib.Path | None) -> dict[tuple[str, str], p.FnDecl]:
    """Load callable signatures from imported modules present in `base_dir` (current or mode syntax)."""
    sigs: dict[tuple[str, str], p.FnDecl] = {}
    if base_dir is None or not base_dir.is_dir():
        return sigs
    # Map any sibling `.ode` files both by basename and (best-effort) by known task module mapping
    by_name = {f.name: f for f in base_dir.glob("*.ode")}
    for u in uses:
        cand = by_name.get(u.target)
        if cand is None and u.target.endswith(".ode"):
            fp = base_dir / u.target
            if fp.is_file():
                cand = fp
        if cand is None:
            # Check if a single non-spec library module matches an alias like `lib`
            for f in by_name.values():
                if not f.name.endswith("_spec.ode") and u.alias in f.stem:
                    cand = f
                    break
        if cand is None:
            continue
        try:
            txt = cand.read_text(encoding="utf-8")
            try:
                mast = p.parse_ode2(txt, src=str(cand))
            except p.Ode2ParseErr:
                mast = ModeParser(txt, src=str(cand)).parse_file()
                _elaborate_mode_file(mast, str(cand), base_dir=None)
            for it in mast.items:
                if isinstance(it, (p.FnDecl, p.InlineFnDecl)):
                    sigs[(u.alias, it.name)] = it
        except Exception:
            pass
    return sigs


def _check_old_in_expr(e, mut_params: set[str], ro_params: set[str], out_params: set[str], src: str) -> None:
    if e is None:
        return
    if isinstance(e, p.OldExpr):
        if isinstance(e.expr, p.IdentExpr):
            nm = e.expr.name
            if nm in ro_params:
                _mode_err(src, e.line, f"read-only parameter `{nm}` does not change; write `{nm}` instead of `old({nm})`")
            if nm in out_params:
                _mode_err(src, e.line, f"write-only `out` parameter `{nm}` has no entry value; `old({nm})` is only valid on `mut` parameters")
            if nm not in mut_params:
                _mode_err(src, e.line, f"`old({nm})` is only valid on `mut` parameters")
        return
    if isinstance(e, p.BinExpr):
        _check_old_in_expr(e.lhs, mut_params, ro_params, out_params, src)
        _check_old_in_expr(e.rhs, mut_params, ro_params, out_params, src)
    elif isinstance(e, (p.UnaryExpr, p.RefExpr)):
        _check_old_in_expr(e.expr, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.CallExpr):
        _check_old_in_expr(e.callee, mut_params, ro_params, out_params, src)
        for a in e.args:
            _check_old_in_expr(a, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.IndexExpr):
        _check_old_in_expr(e.base, mut_params, ro_params, out_params, src)
        _check_old_in_expr(e.idx, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.SliceExpr):
        _check_old_in_expr(e.base, mut_params, ro_params, out_params, src)
        _check_old_in_expr(e.lo, mut_params, ro_params, out_params, src)
        _check_old_in_expr(e.hi, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.FieldExpr):
        _check_old_in_expr(e.base, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.WithExpr):
        _check_old_in_expr(e.base, mut_params, ro_params, out_params, src)
        for k, v in e.puts:
            _check_old_in_expr(k, mut_params, ro_params, out_params, src)
            _check_old_in_expr(v, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.ListExpr):
        for x in e.elems:
            _check_old_in_expr(x, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.CompExpr):
        _check_old_in_expr(e.lo, mut_params, ro_params, out_params, src)
        _check_old_in_expr(e.hi, mut_params, ro_params, out_params, src)
        _check_old_in_expr(e.body, mut_params, ro_params, out_params, src)
    elif isinstance(e, p.IfExpr):
        _check_old_in_expr(e.cond, mut_params, ro_params, out_params, src)
        _check_old_in_block(e.then_blk, mut_params, ro_params, out_params, src)
        if isinstance(e.else_blk, p.IfExpr):
            _check_old_in_expr(e.else_blk, mut_params, ro_params, out_params, src)
        elif isinstance(e.else_blk, p.Block):
            _check_old_in_block(e.else_blk, mut_params, ro_params, out_params, src)


def _check_old_in_block(blk: p.Block, mut_params: set[str], ro_params: set[str], out_params: set[str], src: str) -> None:
    for st in blk.stmts:
        if isinstance(st, p.LetStmt):
            _check_old_in_expr(st.expr, mut_params, ro_params, out_params, src)
        elif isinstance(st, p.VarStmt):
            _check_old_in_expr(st.init, mut_params, ro_params, out_params, src)
        elif isinstance(st, p.AssignStmt):
            _check_old_in_expr(st.expr, mut_params, ro_params, out_params, src)
        elif isinstance(st, p.ExprStmt):
            _check_old_in_expr(st.expr, mut_params, ro_params, out_params, src)
        elif isinstance(st, p.ReturnStmt):
            _check_old_in_expr(st.expr, mut_params, ro_params, out_params, src)
    _check_old_in_expr(blk.tail_expr, mut_params, ro_params, out_params, src)


def _elaborate_mode_file(ast: p.FileAst, src: str, base_dir: pathlib.Path | None = None) -> p.FileAst:
    """Elaborate Round 2 `mode` AST into canonical Ode 2.0 `FileAst`:
    1. Promote unmarked aggregate parameters to `RefType("ref")` (leaving `spec fn` untouched).
    2. Expand `vartime fn` / `vartime inline fn` to per-type `trace=True` on params, return, and typed locals.
    3. Elaborate bare read-only aggregate call arguments to `RefExpr("ref")` and enforce disjointness.
    4. Enforce directional `vartime` rules on calls, typed bindings, stores, and returns.
    """
    structs: dict[str, p.StructDecl] = {it.name: it for it in ast.items if isinstance(it, p.StructDecl)}
    aliases: dict[str, p.TypeDecl] = {it.name: it for it in ast.items if isinstance(it, p.TypeDecl)}
    const_names: set[str] = {it.name for it in ast.items if isinstance(it, p.ConstDecl)}
    imported_sigs = _load_imported_sigs(ast.uses, base_dir)
    local_sigs: dict[str, p.FnDecl | p.InlineFnDecl] = {}

    # Pass 1: finalize all executable function signatures (parameter modes + `vartime fn` header expansion).
    for it in ast.items:
        if isinstance(it, (p.FnDecl, p.InlineFnDecl)):
            is_vt = bool(getattr(it, "_vartime", False))
            for pr in it.params:
                _promote_param_mode(pr, structs, aliases)
                if is_vt:
                    pr.ty = _expand_vartime_type(pr.ty, structs, aliases, it.name, src)
            if it.ret is not None and is_vt:
                it.ret.ty = _expand_vartime_type(it.ret.ty, structs, aliases, it.name, src)
            local_sigs[it.name] = it
        elif isinstance(it, p.ContractDecl):
            for pr in it.params:
                _promote_param_mode(pr, structs, aliases)

    def _lookup_callee(callee) -> p.FnDecl | p.InlineFnDecl | None:
        if isinstance(callee, p.IdentExpr):
            return local_sigs.get(callee.name)
        if isinstance(callee, p.FieldExpr) and isinstance(callee.base, p.IdentExpr):
            return imported_sigs.get((callee.base.name, callee.field))
        return None

    def _infer_ty(e, env_ty: dict[str, p.TypeRef]) -> p.TypeRef | None:
        if isinstance(e, p.IdentExpr):
            return env_ty.get(e.name)
        if isinstance(e, p.FieldExpr):
            bt = _infer_ty(e.base, env_ty)
            if bt is not None:
                rt = _resolve_alias(bt.base.inner if isinstance(bt.base, p.RefType) else bt, aliases)
                if isinstance(rt.base, p.NamedType) and rt.base.name in structs:
                    for fld in structs[rt.base.name].fields:
                        if fld.name == e.field:
                            return fld.ty
            return None
        if isinstance(e, p.IndexExpr):
            bt = _infer_ty(e.base, env_ty)
            if bt is not None:
                rt = _resolve_alias(bt.base.inner if isinstance(bt.base, p.RefType) else bt, aliases)
                if isinstance(rt.base, (p.ArrayType, p.SliceType)):
                    return rt.base.elem
            return None
        if isinstance(e, p.SliceExpr):
            bt = _infer_ty(e.base, env_ty)
            if bt is not None:
                rt = _resolve_alias(bt.base.inner if isinstance(bt.base, p.RefType) else bt, aliases)
                if isinstance(rt.base, (p.ArrayType, p.SliceType)):
                    return p.TypeRef(base=p.SliceType(elem=rt.base.elem, line=e.line), line=e.line)
            return None
        if isinstance(e, p.CallExpr):
            cal = _lookup_callee(e.callee)
            if cal is not None and cal.ret is not None:
                return cal.ret.ty
        return None

    def _expr_vt(e, vt_vars: set[str], env_ty: dict[str, p.TypeRef]) -> bool:
        if e is None or isinstance(e, (p.IntLit, p.BoolLit)):
            return True
        if isinstance(e, p.IdentExpr):
            return e.name in vt_vars
        if isinstance(e, p.UnaryExpr):
            return _expr_vt(e.expr, vt_vars, env_ty)
        if isinstance(e, p.RefExpr):
            if e.mode == "out":
                return True
            return _expr_vt(e.expr, vt_vars, env_ty)
        if isinstance(e, p.BinExpr):
            return _expr_vt(e.lhs, vt_vars, env_ty) and _expr_vt(e.rhs, vt_vars, env_ty)
        if isinstance(e, p.FieldExpr):
            if e.field == "len":
                return True
            ft = _infer_ty(e, env_ty)
            if ft is not None:
                # Nominal `record` fields carry their own `vartime` mode independently of other fields on the record.
                return _type_is_vt(ft, structs, aliases)
            return _expr_vt(e.base, vt_vars, env_ty)
        if isinstance(e, p.IndexExpr):
            return _expr_vt(e.base, vt_vars, env_ty) and _expr_vt(e.idx, vt_vars, env_ty)
        if isinstance(e, p.SliceExpr):
            return (
                _expr_vt(e.base, vt_vars, env_ty)
                and _expr_vt(e.lo, vt_vars, env_ty)
                and _expr_vt(e.hi, vt_vars, env_ty)
            )
        if isinstance(e, p.CallExpr):
            if isinstance(e.callee, p.FieldExpr) and e.callee.field in ("u32", "u64", "u32x4", "u32x16"):
                return _expr_vt(e.callee.base, vt_vars, env_ty) and all(_expr_vt(a, vt_vars, env_ty) for a in e.args)
            cal = _lookup_callee(e.callee)
            non_out_args = [a for a in e.args if not (isinstance(a, p.RefExpr) and a.mode == "out")]
            args_vt = all(_expr_vt(a, vt_vars, env_ty) for a in non_out_args)
            if cal is not None and cal.ret is not None:
                if _type_is_vt(cal.ret.ty, structs, aliases):
                    return True
                return args_vt
            return args_vt
        if isinstance(e, p.IfExpr):
            return _expr_vt(e.cond, vt_vars, env_ty)
        return True

    def _elab_expr(e, env_ty: dict[str, p.TypeRef], vt_vars: set[str], has_rev: bool) -> None:
        if e is None:
            return
        if isinstance(e, p.CallExpr):
            for a in e.args:
                if isinstance(a, p.RefExpr):
                    _elab_expr(a.expr, env_ty, vt_vars, has_rev)
                else:
                    _elab_expr(a, env_ty, vt_vars, has_rev)
            # Built-in scalar conversions / method calls (`buf.u32(off)`, `u64(x)`, `select(...)`)
            if isinstance(e.callee, p.FieldExpr) and e.callee.field in ("u32", "u64", "u32x4", "u32x16"):
                _elab_expr(e.callee.base, env_ty, vt_vars, has_rev)
                return
            if isinstance(e.callee, p.IdentExpr) and e.callee.name in ("u8", "u16", "u32", "u64", "select", "u32x4", "u32x16"):
                return
            cal = _lookup_callee(e.callee)
            new_args = []
            ro_agg_roots: list[tuple[int, str]] = []
            for idx, a in enumerate(e.args):
                formal = cal.params[idx] if (cal is not None and idx < len(cal.params)) else None
                if isinstance(a, p.RefExpr):
                    new_args.append(a)
                    continue
                if formal is not None and isinstance(formal.ty.base, p.RefType) and formal.ty.base.mode == "ref":
                    if not _is_place_expr(a):
                        _mode_err(src, a.line, f"argument for read-only aggregate parameter `{formal.name}` must be a place (variable, field, or slice)")
                    rt = _place_root(a)
                    if rt is not None:
                        ro_agg_roots.append((a.line, rt))
                    # In Ode 2.0 `current`, slice parameters (`&[T]`) are passed bare (`src`); fixed arrays/records use `&place`.
                    aty = _infer_ty(a, env_ty)
                    is_bare_slice = (
                        isinstance(a, p.IdentExpr)
                        and aty is not None
                        and isinstance(aty.base, p.RefType)
                        and aty.base.mode == "ref"
                        and isinstance(aty.base.inner.base, p.SliceType)
                    )
                    new_args.append(a if is_bare_slice else p.RefExpr(mode="ref", expr=a, line=a.line))
                elif formal is None:
                    # Unknown external callee: wrap bare non-slice aggregate places cleanly as read-only `&place`
                    aty = _infer_ty(a, env_ty)
                    if aty is not None and _is_place_expr(a):
                        inner_t = aty.base.inner if isinstance(aty.base, p.RefType) else aty
                        if _is_aggregate_type(inner_t, structs, aliases):
                            rt = _place_root(a)
                            if rt is not None:
                                ro_agg_roots.append((a.line, rt))
                            is_bare_slice = (
                                isinstance(a, p.IdentExpr)
                                and isinstance(aty.base, p.RefType)
                                and aty.base.mode == "ref"
                                and isinstance(aty.base.inner.base, p.SliceType)
                            )
                            new_args.append(a if is_bare_slice else p.RefExpr(mode="ref", expr=a, line=a.line))
                            continue
                    new_args.append(a)
                else:
                    new_args.append(a)
            e.args = new_args

            # Disjointness check: read-only aggregate actual cannot alias any `out`/`mut` actual in the same call.
            write_roots: set[str] = set()
            for a in e.args:
                if isinstance(a, p.RefExpr) and a.mode in ("out", "mut"):
                    rt = _place_root(a.expr)
                    if rt is not None:
                        if rt in write_roots:
                            _mode_err(src, a.line, f"aliasing conflict: `{rt}` passed more than once as `out`/`mut` in the same call")
                        write_roots.add(rt)
            for ln_a, rt in ro_agg_roots:
                if rt in write_roots:
                    _mode_err(src, ln_a, f"aliasing conflict: cannot pass `{rt}` as both read-only and `out`/`mut` in the same call")

            # Directional `vartime` call checks when callee signature is known.
            if cal is not None and not has_rev and len(e.args) == len(cal.params):
                callee_has_ko_in = any(
                    not (isinstance(fp.ty.base, p.RefType) and fp.ty.base.mode == "out")
                    and not _type_is_vt(fp.ty, structs, aliases)
                    for fp in cal.params
                )
                call_has_ko_in = any(
                    not (isinstance(a, p.RefExpr) and a.mode == "out")
                    and not _expr_vt(a, vt_vars, env_ty)
                    for a in e.args
                )
                for fp, a in zip(cal.params, e.args):
                    f_vt = _type_is_vt(fp.ty, structs, aliases)
                    f_mode = fp.ty.base.mode if isinstance(fp.ty.base, p.RefType) else "val"
                    if f_mode in ("val", "ref"):
                        a_vt = _expr_vt(a, vt_vars, env_ty)
                        if f_vt and not a_vt:
                            _mode_err(src, a.line, f"cannot pass value kept out of the trace to `vartime` parameter `{fp.name}` of `{cal.name}`")
                    elif f_mode == "out":
                        at = _infer_ty(a.expr if isinstance(a, p.RefExpr) else a, env_ty)
                        a_vt = _type_is_vt(at, structs, aliases) if at is not None else False
                        if a_vt and not f_vt and (callee_has_ko_in or call_has_ko_in):
                            _mode_err(src, a.line, f"cannot pass `vartime` destination to `out` parameter `{fp.name}` of `{cal.name}` that may receive values kept out of the trace")
                    elif f_mode == "mut":
                        rt_a = _place_root(a.expr if isinstance(a, p.RefExpr) else a)
                        at = _infer_ty(a.expr if isinstance(a, p.RefExpr) else a, env_ty)
                        a_ty_vt = _type_is_vt(at, structs, aliases) if at is not None else False
                        a_live_vt = (rt_a in vt_vars) if rt_a is not None else _expr_vt(a, vt_vars, env_ty)
                        if f_vt and not (a_ty_vt or a_live_vt):
                            _mode_err(src, a.line, f"cannot pass value kept out of the trace to `mut` `vartime` parameter `{fp.name}` of `{cal.name}`")
                        if not f_vt and a_ty_vt and (callee_has_ko_in or call_has_ko_in):
                            _mode_err(src, a.line, f"cannot pass `vartime` place to `mut` parameter `{fp.name}` of `{cal.name}` that may receive values kept out of the trace")
        elif isinstance(e, p.BinExpr):
            _elab_expr(e.lhs, env_ty, vt_vars, has_rev)
            _elab_expr(e.rhs, env_ty, vt_vars, has_rev)
        elif isinstance(e, (p.UnaryExpr, p.RefExpr, p.OldExpr)):
            _elab_expr(e.expr, env_ty, vt_vars, has_rev)
        elif isinstance(e, p.IndexExpr):
            _elab_expr(e.base, env_ty, vt_vars, has_rev)
            _elab_expr(e.idx, env_ty, vt_vars, has_rev)
        elif isinstance(e, p.SliceExpr):
            _elab_expr(e.base, env_ty, vt_vars, has_rev)
            _elab_expr(e.lo, env_ty, vt_vars, has_rev)
            _elab_expr(e.hi, env_ty, vt_vars, has_rev)
        elif isinstance(e, p.FieldExpr):
            _elab_expr(e.base, env_ty, vt_vars, has_rev)
        elif isinstance(e, p.WithExpr):
            _elab_expr(e.base, env_ty, vt_vars, has_rev)
            for k, v in e.puts:
                _elab_expr(k, env_ty, vt_vars, has_rev)
                _elab_expr(v, env_ty, vt_vars, has_rev)
        elif isinstance(e, p.ListExpr):
            for x in e.elems:
                _elab_expr(x, env_ty, vt_vars, has_rev)
        elif isinstance(e, p.IfExpr):
            _elab_expr(e.cond, env_ty, vt_vars, has_rev)
            _elab_block(e.then_blk, env_ty, vt_vars, False, "", None, has_rev, set(), set(), set())
            if isinstance(e.else_blk, p.IfExpr):
                _elab_expr(e.else_blk, env_ty, vt_vars, has_rev)
            elif isinstance(e.else_blk, p.Block):
                _elab_block(e.else_blk, env_ty, vt_vars, False, "", None, has_rev, set(), set(), set())

    def _update_out_vt(e, cur_ty: dict[str, p.TypeRef], cur_vt: set[str], out_params: set[str], ro_params: set[str]) -> None:
        """Mirror `ode2_type.py:_update_out_arg_clean`: propagate `vartime`-cleanliness into locals written by `out`/`mut` calls."""
        if not isinstance(e, p.CallExpr):
            return
        cal = _lookup_callee(e.callee)
        non_out = [a for a in e.args if not (isinstance(a, p.RefExpr) and a.mode == "out")]
        read_vt = all(_expr_vt(a, cur_vt, cur_ty) for a in non_out)
        if cal is not None:
            callee_has_ko_in = any(
                not (isinstance(fp.ty.base, p.RefType) and fp.ty.base.mode == "out")
                and not _type_is_vt(fp.ty, structs, aliases)
                for fp in cal.params
            )
            read_vt = read_vt and (not callee_has_ko_in or all(_expr_vt(a, cur_vt, cur_ty) for a in non_out))
        for a in e.args:
            if isinstance(a, p.RefExpr) and a.mode in ("out", "mut"):
                rt = _place_root(a.expr)
                if rt is not None and rt not in out_params and rt not in ro_params:
                    if read_vt and a.mode == "out":
                        cur_vt.add(rt)
                    elif not read_vt:
                        cur_vt.discard(rt)

    def _elab_block(
        blk: p.Block,
        env_ty: dict[str, p.TypeRef],
        vt_vars: set[str],
        is_vt_fn: bool,
        fn_name: str,
        ret_ty: p.TypeRef | None,
        has_rev: bool,
        mut_params: set[str],
        ro_params: set[str],
        out_params: set[str],
    ) -> set[str]:
        cur_ty = dict(env_ty)
        cur_vt = set(vt_vars)
        for st in blk.stmts:
            if isinstance(st, p.LetStmt):
                _elab_expr(st.expr, cur_ty, cur_vt, has_rev)
                expr_vt = _expr_vt(st.expr, cur_vt, cur_ty)
                _update_out_vt(st.expr, cur_ty, cur_vt, out_params, ro_params)
                if st.ty is not None:
                    if is_vt_fn:
                        st.ty = _expand_vartime_type(st.ty, structs, aliases, fn_name, src)
                    ty_vt = _type_is_vt(st.ty, structs, aliases)
                    if ty_vt and not expr_vt and not has_rev:
                        _mode_err(src, st.line, f"cannot relabel value kept out of the trace as `vartime` in `let {st.name}`")
                    cur_ty[st.name] = st.ty
                    if ty_vt or expr_vt:
                        cur_vt.add(st.name)
                    else:
                        cur_vt.discard(st.name)
                else:
                    ity = _infer_ty(st.expr, cur_ty)
                    if ity is not None:
                        cur_ty[st.name] = ity
                    if expr_vt:
                        cur_vt.add(st.name)
                    else:
                        cur_vt.discard(st.name)
            elif isinstance(st, p.VarStmt):
                if st.ty is not None and is_vt_fn:
                    st.ty = _expand_vartime_type(st.ty, structs, aliases, fn_name, src)
                if st.init is not None:
                    _elab_expr(st.init, cur_ty, cur_vt, has_rev)
                    _update_out_vt(st.init, cur_ty, cur_vt, out_params, ro_params)
                ty_vt = _type_is_vt(st.ty, structs, aliases)
                if st.init is not None and ty_vt and not _expr_vt(st.init, cur_vt, cur_ty) and not has_rev:
                    _mode_err(src, st.line, f"cannot initialize `vartime` variable `{st.name}` from value kept out of the trace")
                if st.ty is not None:
                    cur_ty[st.name] = st.ty
                if ty_vt or (st.init is not None and _expr_vt(st.init, cur_vt, cur_ty)):
                    cur_vt.add(st.name)
                else:
                    cur_vt.discard(st.name)
            elif isinstance(st, p.AssignStmt):
                _elab_expr(st.target, cur_ty, cur_vt, has_rev)
                _elab_expr(st.expr, cur_ty, cur_vt, has_rev)
                rhs_vt = _expr_vt(st.expr, cur_vt, cur_ty)
                _update_out_vt(st.expr, cur_ty, cur_vt, out_params, ro_params)
                tgt_ty = _infer_ty(st.target, cur_ty)
                if tgt_ty is not None and _type_is_vt(tgt_ty, structs, aliases) and not rhs_vt and not has_rev:
                    _mode_err(src, st.line, "cannot store value kept out of the trace into `vartime` destination")
                if isinstance(st.target, p.IdentExpr):
                    if rhs_vt:
                        cur_vt.add(st.target.name)
                    else:
                        cur_vt.discard(st.target.name)
            elif isinstance(st, p.ExprStmt):
                _elab_expr(st.expr, cur_ty, cur_vt, has_rev)
                _update_out_vt(st.expr, cur_ty, cur_vt, out_params, ro_params)
            elif isinstance(st, p.ReturnStmt):
                if st.expr is not None:
                    _elab_expr(st.expr, cur_ty, cur_vt, has_rev)
                    if ret_ty is not None and _type_is_vt(ret_ty, structs, aliases) and not _expr_vt(st.expr, cur_vt, cur_ty) and not has_rev:
                        _mode_err(src, st.line, f"cannot return value kept out of the trace from `vartime` return of `{fn_name}`")
            elif isinstance(st, p.IfStmt):
                _elab_expr(st.cond, cur_ty, cur_vt, has_rev)
                then_vt = _elab_block(st.then_blk, cur_ty, cur_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                if isinstance(st.else_blk, p.IfStmt):
                    else_vt = _elab_block(p.Block(stmts=[st.else_blk], line=st.else_blk.line), cur_ty, cur_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                elif isinstance(st.else_blk, p.Block):
                    else_vt = _elab_block(st.else_blk, cur_ty, cur_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                else:
                    else_vt = set(cur_vt)
                # Preserve existing vars that stayed clean in both branches, plus locals newly initialized cleanly in both branches
                cur_vt = (cur_vt & then_vt & else_vt) | ((then_vt & else_vt) & set(cur_ty))
            elif isinstance(st, p.MatchStmt):
                arm_vts = []
                for a in st.arms:
                    if isinstance(a.body, p.Block):
                        arm_vts.append(_elab_block(a.body, cur_ty, cur_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params))
                if arm_vts:
                    both = set.intersection(*arm_vts)
                    cur_vt = (cur_vt & both) | (both & set(cur_ty))
            elif isinstance(st, p.ForStmt):
                _elab_expr(st.lo, cur_ty, cur_vt, has_rev)
                _elab_expr(st.hi, cur_ty, cur_vt, has_rev)
                for iv in st.invariants:
                    _check_old_in_expr(iv, mut_params, ro_params, out_params, src)
                sub_ty = dict(cur_ty)
                sub_ty[st.var] = p.TypeRef(base=p.IntType("u64", line=st.line), trace=True, line=st.line)
                sub_vt = set(cur_vt) | {st.var}
                body_vt = _elab_block(st.body, sub_ty, sub_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                cur_vt = cur_vt & body_vt
            elif isinstance(st, p.WhileStmt):
                _elab_expr(st.cond, cur_ty, cur_vt, has_rev)
                for iv in st.invariants:
                    _check_old_in_expr(iv, mut_params, ro_params, out_params, src)
                body_vt = _elab_block(st.body, cur_ty, cur_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                cur_vt = cur_vt & body_vt
            elif isinstance(st, p.UnrollStmt):
                sub_ty = dict(cur_ty)
                sub_ty[st.var] = p.TypeRef(base=p.IntType("u64", line=st.line), trace=True, line=st.line)
                sub_vt = set(cur_vt) | {st.var}
                body_vt = _elab_block(st.body, sub_ty, sub_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                cur_vt = cur_vt & body_vt
            elif isinstance(st, p.JoinStmt):
                for iv in st.invariants:
                    _check_old_in_expr(iv, mut_params, ro_params, out_params, src)
            elif isinstance(st, p.Block):
                blk_vt = _elab_block(st, cur_ty, cur_vt, is_vt_fn, fn_name, ret_ty, has_rev, mut_params, ro_params, out_params)
                cur_vt = (cur_vt & blk_vt) | (blk_vt & set(cur_ty))
        if blk.tail_expr is not None:
            _elab_expr(blk.tail_expr, cur_ty, cur_vt, has_rev)
        return cur_vt

    # Pass 2: elaborate bodies & contracts for every executable function.
    for it in ast.items:
        if isinstance(it, (p.FnDecl, p.InlineFnDecl)):
            is_vt = bool(getattr(it, "_vartime", False))
            has_rev = any(c.kind == "reveal" for c in it.contracts)
            env_ty: dict[str, p.TypeRef] = {}
            vt_vars: set[str] = set(const_names)
            mut_params: set[str] = set()
            ro_params: set[str] = set()
            out_params: set[str] = set()
            for pr in it.params:
                env_ty[pr.name] = pr.ty
                if isinstance(pr.ty.base, p.RefType):
                    if pr.ty.base.mode == "mut":
                        mut_params.add(pr.name)
                    elif pr.ty.base.mode == "out":
                        out_params.add(pr.name)
                    else:
                        ro_params.add(pr.name)
                else:
                    ro_params.add(pr.name)
                if _type_is_vt(pr.ty, structs, aliases):
                    vt_vars.add(pr.name)
            for cl in it.contracts:
                if cl.kind in ("requires", "ensures"):
                    for ce in cl.items:
                        _check_old_in_expr(ce, mut_params, ro_params, out_params, src)
            _elab_block(
                it.body, env_ty, vt_vars, is_vt, it.name,
                it.ret.ty if it.ret is not None else None,
                has_rev, mut_params, ro_params, out_params,
            )
    return ast


def parse_variant(
    text: str,
    arm: str,
    src: str = "<ode>",
    *,
    base_dir: pathlib.Path | None = None,
) -> p.FileAst:
    """Parse source text in `arm` (`current`, `mode`, or `wirth`) into `ode2_parse.FileAst`."""
    if arm == "current":
        return p.parse_ode2(text, src=src)
    if arm == "mode":
        ast = ModeParser(text, src=src).parse_file()
        return _elaborate_mode_file(ast, src=src, base_dir=base_dir)
    if arm == "wirth":
        return WirthParser(text, src=src).parse_file()
    raise ValueError(f"unknown syntax arm {arm!r}")


# --- Deterministic AST Pretty-Printer for All Three Arms ---

_BIN_PREC = {op: idx for idx, ops in enumerate(p.Parser.PREC) for op in ops}


def _fmt_expr(e, arm: str, parent_prec: int = -1) -> str:
    if isinstance(e, p.IntLit):
        return str(e.value)
    if isinstance(e, p.BoolLit):
        return "true" if e.value else "false"
    if isinstance(e, p.StrLit):
        return '"' + e.value.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if isinstance(e, p.IdentExpr):
        return e.name
    if isinstance(e, p.UnaryExpr):
        inner = _fmt_expr(e.expr, arm, 99)
        return f"{e.op}{inner}"
    if isinstance(e, p.RefExpr):
        inner = _fmt_expr(e.expr, arm, 99)
        if arm == "current":
            pref = {"ref": "&", "out": "&out ", "mut": "&mut "}[e.mode]
            return f"{pref}{inner}"
        if arm == "mode":
            if e.mode == "ref":
                return inner
            pref = {"out": "out ", "mut": "mut "}[e.mode]
            return f"{pref}{inner}"
        pref = {"ref": "in ", "out": "out ", "mut": "mut "}[e.mode]
        return f"{pref}{inner}"
    if isinstance(e, p.OldExpr):
        return f"old({_fmt_expr(e.expr, arm)})"
    if isinstance(e, p.BinExpr):
        pr = _BIN_PREC.get(e.op, 0)
        l = _fmt_expr(e.lhs, arm, pr)
        r = _fmt_expr(e.rhs, arm, pr + 1)
        s = f"{l} {e.op} {r}"
        return f"({s})" if pr < parent_prec else s
    if isinstance(e, p.CallExpr):
        cal = _fmt_expr(e.callee, arm, 99)
        args = ", ".join(_fmt_expr(a, arm) for a in e.args)
        return f"{cal}({args})"
    if isinstance(e, p.IndexExpr):
        return f"{_fmt_expr(e.base, arm, 99)}[{_fmt_expr(e.idx, arm)}]"
    if isinstance(e, p.SliceExpr):
        lo = "" if e.lo is None else _fmt_expr(e.lo, arm)
        hi = "" if e.hi is None else _fmt_expr(e.hi, arm)
        return f"{_fmt_expr(e.base, arm, 99)}[{lo}..{hi}]"
    if isinstance(e, p.FieldExpr):
        return f"{_fmt_expr(e.base, arm, 99)}.{e.field}"
    if isinstance(e, p.WithExpr):
        ps = ", ".join(f"{_fmt_expr(k, arm)}: {_fmt_expr(v, arm)}" for k, v in e.puts)
        return f"{_fmt_expr(e.base, arm, 99)} with [{ps}]"
    if isinstance(e, p.ListExpr):
        return "[" + ", ".join(_fmt_expr(x, arm) for x in e.elems) + "]"
    if isinstance(e, p.CompExpr):
        return f"[{_fmt_expr(e.body, arm)} for {e.var} in {_fmt_expr(e.lo, arm)}..{_fmt_expr(e.hi, arm)}]"
    if isinstance(e, p.StructLitExpr):
        flds = ", ".join(f"{fn}: {_fmt_expr(fv, arm)}" for fn, fv in e.fields)
        return f"{e.name} {{ {flds} }}"
    if isinstance(e, p.IfExpr):
        return _fmt_if_expr(e, arm, 0)
    if isinstance(e, p.MatchExpr):
        return _fmt_match(e, arm, 0, is_expr=True)
    raise TypeError(f"cannot render expression node {type(e).__name__}")


def _fmt_if_expr(e: p.IfExpr, arm: str, ind: int) -> str:
    if arm == "wirth":
        tb = _fmt_inline_block(e.then_blk, arm)
        if isinstance(e.else_blk, p.IfExpr):
            parts = [f"if {_fmt_expr(e.cond, arm)} then {tb}"]
            cur = e.else_blk
            while isinstance(cur, p.IfExpr):
                parts.append(f"elsif {_fmt_expr(cur.cond, arm)} then {_fmt_inline_block(cur.then_blk, arm)}")
                cur = cur.else_blk
            parts.append(f"else {_fmt_inline_block(cur, arm)} end")
            return " ".join(parts)
        eb = _fmt_inline_block(e.else_blk, arm)
        return f"if {_fmt_expr(e.cond, arm)} then {tb} else {eb} end"
    tb = _fmt_brace_inline(e.then_blk, arm)
    if isinstance(e.else_blk, p.IfExpr):
        return f"if {_fmt_expr(e.cond, arm)} {tb} else {_fmt_if_expr(e.else_blk, arm, ind)}"
    eb = _fmt_brace_inline(e.else_blk, arm)
    return f"if {_fmt_expr(e.cond, arm)} {tb} else {eb}"


def _fmt_inline_block(blk: p.Block, arm: str) -> str:
    if not blk.stmts and blk.tail_expr is not None:
        return _fmt_expr(blk.tail_expr, arm)
    parts = [_fmt_stmt(st, arm, 0).strip() for st in blk.stmts]
    if blk.tail_expr is not None:
        parts.append(_fmt_expr(blk.tail_expr, arm))
    return "; ".join(parts)


def _fmt_brace_inline(blk: p.Block, arm: str) -> str:
    if not blk.stmts and blk.tail_expr is not None:
        return f"{{ {_fmt_expr(blk.tail_expr, arm)} }}"
    parts = [_fmt_stmt(st, arm, 0).strip() for st in blk.stmts]
    if blk.tail_expr is not None:
        parts.append(_fmt_expr(blk.tail_expr, arm))
    return "{ " + "; ".join(parts) + " }"


def _fmt_bound(e, arm: str) -> str:
    if arm == "mode" and not isinstance(e, (p.IntLit, p.IdentExpr)):
        return f"({_fmt_expr(e, arm)})"
    return _fmt_expr(e, arm)


def _fmt_type(tr: p.TypeRef, arm: str, *, strip_vt: bool = False) -> str:
    b = tr.base
    kw_vt = "vartime " if arm == "mode" else "trace "
    pref = "" if (strip_vt or not tr.trace) else kw_vt
    al = f" align({tr.align})" if tr.align else ""
    if isinstance(b, p.PrimType):
        return f"{pref}{b.name}{al}"
    if isinstance(b, p.IntType):
        if b.lo is None and b.hi is None:
            return f"{pref}{b.name}{al}"
        lo = "" if b.lo is None else _fmt_bound(b.lo, arm)
        hi = "" if b.hi is None else _fmt_bound(b.hi, arm)
        dots = "..=" if b.inclusive else ".."
        if arm == "current":
            return f"{pref}{b.name}<{lo}{dots}{hi}>{al}"
        return f"{pref}{b.name} in {lo}{dots}{hi}{al}"
    if isinstance(b, p.ArrayType):
        el = _fmt_type(b.elem, arm, strip_vt=strip_vt)
        ln = _fmt_expr(b.length, arm)
        if arm == "current":
            return f"{pref}[{el}; {ln}]{al}"
        if arm == "mode":
            return f"[{ln}]{el}{al}"
        return f"{pref}array[{ln}] {el}{al}"
    if isinstance(b, p.SliceType):
        el = _fmt_type(b.elem, arm, strip_vt=strip_vt)
        if arm == "current":
            return f"{pref}[{el}]{al}"
        if arm == "mode":
            return f"[]{el}{al}"
        return f"{pref}slice {el}{al}"
    if isinstance(b, p.RefType):
        # For current, render `&` / `&out` / `&mut`. (For mode/wirth, params render mode before name.)
        inner = _fmt_type(b.inner, arm, strip_vt=strip_vt)
        if arm == "current":
            mp = {"ref": "&", "out": "&out ", "mut": "&mut "}[b.mode]
            ext = f" ~> {_fmt_type(b.exit_type, arm, strip_vt=strip_vt)}" if b.exit_type is not None else ""
            return f"{pref}{mp}{inner}{ext}{al}"
        if arm == "mode":
            mp = {"ref": "", "out": "out ", "mut": "mut "}[b.mode]
            ext = f" ~> {_fmt_type(b.exit_type, arm, strip_vt=strip_vt)}" if b.exit_type is not None else ""
            return f"{mp}{inner}{ext}{al}"
        mp = {"ref": "in ", "out": "out ", "mut": "mut "}[b.mode]
        ext = f" to {_fmt_type(b.exit_type, arm, strip_vt=strip_vt)}" if b.exit_type is not None else ""
        return f"{pref}{mp}{inner}{ext}{al}"
    if isinstance(b, p.NamedType):
        idx = "[" + ", ".join(_fmt_expr(x, arm) for x in b.idx_args) + "]" if b.idx_args else ""
        return f"{pref}{b.name}{idx}{al}"
    if isinstance(b, p.PredType):
        bt = _fmt_type(p.TypeRef(base=b.base), arm, strip_vt=strip_vt)
        return f"{pref}{{ {b.var}: {bt} | {_fmt_expr(b.pred, arm)} }}{al}"
    raise TypeError(f"cannot render type {type(b).__name__}")


def _fmt_storage(st: p.StorageSpec | None) -> str:
    if st is None:
        return ""
    return f"frame({st.target})" if st.target else "frame"


def _fmt_param(pr: p.Param, arm: str, *, strip_vt: bool = False) -> str:
    st = (_fmt_storage(pr.storage) + " ") if pr.storage else ""
    ct = "comptime " if pr.comptime else ""
    if arm != "current" and isinstance(pr.ty.base, p.RefType):
        rb = pr.ty.base
        inner = _fmt_type(rb.inner, arm, strip_vt=strip_vt)
        al = f" align({pr.ty.align})" if pr.ty.align else ""
        if arm == "mode":
            mw = "" if rb.mode == "ref" else f"{rb.mode} "
            ext = f" ~> {_fmt_type(rb.exit_type, arm, strip_vt=strip_vt)}" if rb.exit_type is not None else ""
            return f"{st}{ct}{mw}{pr.name}: {inner}{ext}{al}"
        mw = {"ref": "in", "out": "out", "mut": "mut"}[rb.mode]
        ext = f" to {_fmt_type(rb.exit_type, arm, strip_vt=strip_vt)}" if rb.exit_type is not None else ""
        return f"{st}{ct}{mw} {pr.name}: {inner}{ext}{al}"
    return f"{st}{ct}{pr.name}: {_fmt_type(pr.ty, arm, strip_vt=strip_vt)}"


def _fmt_ret(ret: p.RetSpec | None, arm: str, *, strip_vt: bool = False) -> str:
    if ret is None:
        return ""
    sep = ": " if arm == "wirth" else " -> "
    if ret.name:
        return f"{sep}({ret.name}: {_fmt_type(ret.ty, arm, strip_vt=strip_vt)})"
    return f"{sep}{_fmt_type(ret.ty, arm, strip_vt=strip_vt)}"


def _fmt_clauses(clauses: list[p.ContractClause], arm: str, ind: int) -> list[str]:
    pad = " " * ind
    out = []
    for c in clauses:
        if c.kind in ("requires", "ensures", "reveal"):
            out.append(f"{pad}{c.kind} " + ", ".join(_fmt_expr(x, arm) for x in c.items))
        elif c.kind == "decreases":
            out.append(f"{pad}decreases {_fmt_expr(c.items[0], arm)}")
        elif c.kind == "stack":
            out.append(f"{pad}stack({_fmt_expr(c.items[0], arm)})")
        elif c.kind == "needs":
            out.append(f"{pad}needs(" + ", ".join(c.items) + ")")
    return out


def _fmt_calling(cc: p.CallingClause | None, ind: int) -> list[str]:
    if cc is None:
        return []
    pad = " " * ind
    parts = []
    if cc.preserves_all:
        parts.append("preserves_all")
    if cc.preserves:
        parts.append("preserves(" + ", ".join(cc.preserves) + ")")
    if cc.preserves_vec:
        parts.append("preserves_vec(" + ", ".join(cc.preserves_vec) + ")")
    if cc.args:
        a = [f"{x[0]} = {x[1]}" if isinstance(x, tuple) else x for x in cc.args]
        parts.append("args(" + ", ".join(a) + ")")
    if cc.ret:
        parts.append("ret(" + ", ".join(cc.ret) + ")")
    return [f"{pad}calling {{ " + ", ".join(parts) + " }"]


def _fmt_match(node, arm: str, ind: int, *, is_expr: bool) -> str:
    pad = " " * ind
    ip = " " * (ind + 2)
    if arm == "current":
        lines = [f"{pad}match {node.scrutinee.name} {{"]
        for idx, a in enumerate(node.arms):
            pat = "_" if not a.pats else " | ".join(_fmt_expr(x, arm) for x in a.pats)
            comma = "," if idx + 1 < len(node.arms) else ""
            if isinstance(a.body, p.Block):
                btxt = _fmt_block_lines(a.body, arm, ind + 2)
                lines.append(f"{ip}{pat} => {btxt.lstrip()}{comma}")
            else:
                lines.append(f"{ip}{pat} => {_fmt_expr(a.body, arm)}{comma}")
        lines.append(f"{pad}}}")
        return "\n".join(lines)
    if arm == "mode":
        lines = [f"{pad}case {node.scrutinee.name} {{"]
        for a in node.arms:
            if not a.pats:
                if isinstance(a.body, p.Block):
                    btxt = _fmt_block_lines(a.body, arm, ind + 2)
                    lines.append(f"{ip}else {btxt.lstrip()}")
                else:
                    lines.append(f"{ip}else {{ {_fmt_expr(a.body, arm)} }}")
            else:
                pat = ", ".join(_fmt_expr(x, arm) for x in a.pats)
                if isinstance(a.body, p.Block):
                    btxt = _fmt_block_lines(a.body, arm, ind + 2)
                    lines.append(f"{ip}{pat} => {btxt.lstrip()}")
                else:
                    lines.append(f"{ip}{pat} => {{ {_fmt_expr(a.body, arm)} }}")
        lines.append(f"{pad}}}")
        return "\n".join(lines)
    # wirth
    lines = [f"{pad}case {node.scrutinee.name} of"]
    for a in node.arms:
        head = "else" if not a.pats else ("when " + ", ".join(_fmt_expr(x, arm) for x in a.pats))
        if isinstance(a.body, p.Block):
            lines.append(f"{ip}{head} =>")
            for st in a.body.stmts:
                lines.append(_fmt_stmt(st, arm, ind + 4))
            if a.body.tail_expr is not None:
                lines.append(" " * (ind + 4) + _fmt_expr(a.body.tail_expr, arm))
        else:
            lines.append(f"{ip}{head} => {_fmt_expr(a.body, arm)}")
    lines.append(f"{pad}end")
    return "\n".join(lines)


def _fmt_block_lines(blk: p.Block, arm: str, ind: int, *, strip_vt: bool = False) -> str:
    pad = " " * ind
    if arm == "wirth":
        lines = [f"{pad}do"]
        for st in blk.stmts:
            lines.append(_fmt_stmt(st, arm, ind + 2, strip_vt=strip_vt))
        if blk.tail_expr is not None:
            lines.append(" " * (ind + 2) + _fmt_expr(blk.tail_expr, arm))
        lines.append(f"{pad}end")
        return "\n".join(lines)
    lines = [f"{pad}{{"]
    for st in blk.stmts:
        lines.append(_fmt_stmt(st, arm, ind + 2, strip_vt=strip_vt))
    if blk.tail_expr is not None:
        lines.append(" " * (ind + 2) + _fmt_expr(blk.tail_expr, arm))
    lines.append(f"{pad}}}")
    return "\n".join(lines)


def _fmt_stmt(st, arm: str, ind: int, *, strip_vt: bool = False) -> str:
    pad = " " * ind
    if isinstance(st, p.LetStmt):
        stg = (_fmt_storage(st.storage) + " ") if st.storage else ""
        ty = f": {_fmt_type(st.ty, arm, strip_vt=strip_vt)}" if st.ty is not None else ""
        return f"{pad}{stg}let {st.name}{ty} = {_fmt_expr(st.expr, arm)}"
    if isinstance(st, p.VarStmt):
        init = f" := {_fmt_expr(st.init, arm)}" if st.init is not None else ""
        if arm == "wirth":
            stg = (" " + _fmt_storage(st.storage)) if st.storage else ""
            return f"{pad}var {st.name}: {_fmt_type(st.ty, arm, strip_vt=strip_vt)}{stg}{init}"
        stg = (_fmt_storage(st.storage) + " ") if st.storage else ""
        return f"{pad}{stg}var {st.name}: {_fmt_type(st.ty, arm, strip_vt=strip_vt)}{init}"
    if isinstance(st, p.AssignStmt):
        return f"{pad}{_fmt_expr(st.target, arm)} := {_fmt_expr(st.expr, arm)}"
    if isinstance(st, p.ExprStmt):
        return f"{pad}{_fmt_expr(st.expr, arm)}"
    if isinstance(st, p.DropStmt):
        return f"{pad}drop {st.name}"
    if isinstance(st, p.BreakStmt):
        return f"{pad}break"
    if isinstance(st, p.ContinueStmt):
        return f"{pad}continue"
    if isinstance(st, p.ReturnStmt):
        return f"{pad}return" if st.expr is None else f"{pad}return {_fmt_expr(st.expr, arm)}"
    if isinstance(st, p.JoinStmt):
        invs = " ".join(f"invariant {_fmt_expr(x, arm)}" for x in st.invariants)
        return f"{pad}join {invs}".rstrip()
    if isinstance(st, p.IfStmt):
        if arm == "wirth":
            lines = [f"{pad}if {_fmt_expr(st.cond, arm)} then"]
            for s in st.then_blk.stmts:
                lines.append(_fmt_stmt(s, arm, ind + 2, strip_vt=strip_vt))
            cur = st.else_blk
            while isinstance(cur, p.IfStmt):
                lines.append(f"{pad}elsif {_fmt_expr(cur.cond, arm)} then")
                for s in cur.then_blk.stmts:
                    lines.append(_fmt_stmt(s, arm, ind + 2, strip_vt=strip_vt))
                cur = cur.else_blk
            if isinstance(cur, p.Block):
                lines.append(f"{pad}else")
                for s in cur.stmts:
                    lines.append(_fmt_stmt(s, arm, ind + 2, strip_vt=strip_vt))
            lines.append(f"{pad}end")
            return "\n".join(lines)
        lines = [f"{pad}if {_fmt_expr(st.cond, arm)} {{"]
        for s in st.then_blk.stmts:
            lines.append(_fmt_stmt(s, arm, ind + 2, strip_vt=strip_vt))
        cur = st.else_blk
        while isinstance(cur, p.IfStmt):
            lines.append(f"{pad}}} else if {_fmt_expr(cur.cond, arm)} {{")
            for s in cur.then_blk.stmts:
                lines.append(_fmt_stmt(s, arm, ind + 2, strip_vt=strip_vt))
            cur = cur.else_blk
        if isinstance(cur, p.Block):
            lines.append(f"{pad}}} else {{")
            for s in cur.stmts:
                lines.append(_fmt_stmt(s, arm, ind + 2, strip_vt=strip_vt))
        lines.append(f"{pad}}}")
        return "\n".join(lines)
    if isinstance(st, p.MatchStmt):
        return _fmt_match(st, arm, ind, is_expr=False)
    if isinstance(st, p.ForStmt):
        step_s = f" step {st.step}" if st.step != 1 else ""
        lines = [f"{pad}for {st.var} in {_fmt_expr(st.lo, arm)}..{_fmt_expr(st.hi, arm)}{step_s}"]
        for iv in st.invariants:
            lines.append(f"{pad}  invariant {_fmt_expr(iv, arm)}")
        if st.decreases is not None:
            lines.append(f"{pad}  decreases {_fmt_expr(st.decreases, arm)}")
        lines.append(_fmt_block_lines(st.body, arm, ind, strip_vt=strip_vt))
        return "\n".join(lines)
    if isinstance(st, p.WhileStmt):
        lines = [f"{pad}while {_fmt_expr(st.cond, arm)}"]
        for iv in st.invariants:
            lines.append(f"{pad}  invariant {_fmt_expr(iv, arm)}")
        if st.decreases is not None:
            lines.append(f"{pad}  decreases {_fmt_expr(st.decreases, arm)}")
        lines.append(_fmt_block_lines(st.body, arm, ind, strip_vt=strip_vt))
        return "\n".join(lines)
    if isinstance(st, p.UnrollStmt):
        lines = [f"{pad}unroll {st.var} in {_fmt_expr(st.lo, arm)}..{_fmt_expr(st.hi, arm)}"]
        lines.append(_fmt_block_lines(st.body, arm, ind, strip_vt=strip_vt))
        return "\n".join(lines)
    if isinstance(st, p.Block):
        return _fmt_block_lines(st, arm, ind, strip_vt=strip_vt)
    raise TypeError(f"cannot render statement {type(st).__name__}")


_RES_RENAME_BASE = {"out": "dst", "mut": "acc", "in": "src"}


def _collect_idents_expr(e, out: set[str]) -> None:
    if e is None:
        return
    if isinstance(e, p.IdentExpr):
        out.add(e.name)
    elif isinstance(e, p.BinExpr):
        _collect_idents_expr(e.lhs, out); _collect_idents_expr(e.rhs, out)
    elif isinstance(e, (p.UnaryExpr, p.RefExpr, p.OldExpr)):
        _collect_idents_expr(e.expr, out)
    elif isinstance(e, p.CallExpr):
        _collect_idents_expr(e.callee, out)
        for a in e.args:
            _collect_idents_expr(a, out)
    elif isinstance(e, p.IndexExpr):
        _collect_idents_expr(e.base, out); _collect_idents_expr(e.idx, out)
    elif isinstance(e, p.SliceExpr):
        _collect_idents_expr(e.base, out); _collect_idents_expr(e.lo, out); _collect_idents_expr(e.hi, out)
    elif isinstance(e, p.FieldExpr):
        _collect_idents_expr(e.base, out)
    elif isinstance(e, p.WithExpr):
        _collect_idents_expr(e.base, out)
        for k, v in e.puts:
            _collect_idents_expr(k, out); _collect_idents_expr(v, out)
    elif isinstance(e, p.ListExpr):
        for x in e.elems:
            _collect_idents_expr(x, out)
    elif isinstance(e, p.CompExpr):
        out.add(e.var); _collect_idents_expr(e.lo, out); _collect_idents_expr(e.hi, out); _collect_idents_expr(e.body, out)
    elif isinstance(e, p.IfExpr):
        _collect_idents_expr(e.cond, out); _collect_idents_block(e.then_blk, out)
        if isinstance(e.else_blk, p.IfExpr):
            _collect_idents_expr(e.else_blk, out)
        elif isinstance(e.else_blk, p.Block):
            _collect_idents_block(e.else_blk, out)
    elif isinstance(e, p.MatchExpr):
        out.add(e.scrutinee.name)
        for a in e.arms:
            if isinstance(a.body, p.Block):
                _collect_idents_block(a.body, out)
            else:
                _collect_idents_expr(a.body, out)


def _collect_idents_block(blk: p.Block, out: set[str]) -> None:
    for st in blk.stmts:
        if isinstance(st, p.LetStmt):
            out.add(st.name); _collect_idents_expr(st.expr, out)
        elif isinstance(st, p.VarStmt):
            out.add(st.name); _collect_idents_expr(st.init, out)
        elif isinstance(st, p.AssignStmt):
            _collect_idents_expr(st.target, out); _collect_idents_expr(st.expr, out)
        elif isinstance(st, p.ExprStmt):
            _collect_idents_expr(st.expr, out)
        elif isinstance(st, p.ReturnStmt):
            _collect_idents_expr(st.expr, out)
        elif isinstance(st, p.IfStmt):
            _collect_idents_expr(st.cond, out); _collect_idents_block(st.then_blk, out)
            if isinstance(st.else_blk, p.IfStmt):
                _collect_idents_block(p.Block(stmts=[st.else_blk], line=st.line), out)
            elif isinstance(st.else_blk, p.Block):
                _collect_idents_block(st.else_blk, out)
        elif isinstance(st, p.MatchStmt):
            out.add(st.scrutinee.name)
            for a in st.arms:
                if isinstance(a.body, p.Block):
                    _collect_idents_block(a.body, out)
        elif isinstance(st, (p.ForStmt, p.UnrollStmt)):
            out.add(st.var); _collect_idents_expr(st.lo, out); _collect_idents_expr(st.hi, out)
            if isinstance(st, p.ForStmt):
                for iv in st.invariants:
                    _collect_idents_expr(iv, out)
                _collect_idents_expr(st.decreases, out)
            _collect_idents_block(st.body, out)
        elif isinstance(st, p.WhileStmt):
            _collect_idents_expr(st.cond, out)
            for iv in st.invariants:
                _collect_idents_expr(iv, out)
            _collect_idents_expr(st.decreases, out)
            _collect_idents_block(st.body, out)
        elif isinstance(st, p.JoinStmt):
            for iv in st.invariants:
                _collect_idents_expr(iv, out)
        elif isinstance(st, p.Block):
            _collect_idents_block(st, out)
    _collect_idents_expr(blk.tail_expr, out)


def _subst_idents_expr(e, rmap: dict[str, str]) -> None:
    if e is None or not rmap:
        return
    if isinstance(e, p.IdentExpr):
        if e.name in rmap:
            e.name = rmap[e.name]
    elif isinstance(e, p.BinExpr):
        _subst_idents_expr(e.lhs, rmap); _subst_idents_expr(e.rhs, rmap)
    elif isinstance(e, (p.UnaryExpr, p.RefExpr, p.OldExpr)):
        _subst_idents_expr(e.expr, rmap)
    elif isinstance(e, p.CallExpr):
        _subst_idents_expr(e.callee, rmap)
        for a in e.args:
            _subst_idents_expr(a, rmap)
    elif isinstance(e, p.IndexExpr):
        _subst_idents_expr(e.base, rmap); _subst_idents_expr(e.idx, rmap)
    elif isinstance(e, p.SliceExpr):
        _subst_idents_expr(e.base, rmap); _subst_idents_expr(e.lo, rmap); _subst_idents_expr(e.hi, rmap)
    elif isinstance(e, p.FieldExpr):
        _subst_idents_expr(e.base, rmap)
    elif isinstance(e, p.WithExpr):
        _subst_idents_expr(e.base, rmap)
        for k, v in e.puts:
            _subst_idents_expr(k, rmap); _subst_idents_expr(v, rmap)
    elif isinstance(e, p.ListExpr):
        for x in e.elems:
            _subst_idents_expr(x, rmap)
    elif isinstance(e, p.CompExpr):
        _subst_idents_expr(e.lo, rmap); _subst_idents_expr(e.hi, rmap)
        sub = {k: v for k, v in rmap.items() if k != e.var}
        _subst_idents_expr(e.body, sub)
    elif isinstance(e, p.IfExpr):
        _subst_idents_expr(e.cond, rmap); _subst_idents_block(e.then_blk, rmap)
        if isinstance(e.else_blk, p.IfExpr):
            _subst_idents_expr(e.else_blk, rmap)
        elif isinstance(e.else_blk, p.Block):
            _subst_idents_block(e.else_blk, rmap)
    elif isinstance(e, p.MatchExpr):
        if e.scrutinee.name in rmap:
            e.scrutinee.name = rmap[e.scrutinee.name]
        for a in e.arms:
            if isinstance(a.body, p.Block):
                _subst_idents_block(a.body, rmap)
            else:
                _subst_idents_expr(a.body, rmap)


def _subst_idents_block(blk: p.Block, rmap: dict[str, str]) -> None:
    if not rmap:
        return
    for st in blk.stmts:
        if isinstance(st, p.LetStmt):
            _subst_idents_expr(st.expr, rmap)
        elif isinstance(st, p.VarStmt):
            _subst_idents_expr(st.init, rmap)
        elif isinstance(st, p.AssignStmt):
            _subst_idents_expr(st.target, rmap); _subst_idents_expr(st.expr, rmap)
        elif isinstance(st, p.ExprStmt):
            _subst_idents_expr(st.expr, rmap)
        elif isinstance(st, p.ReturnStmt):
            _subst_idents_expr(st.expr, rmap)
        elif isinstance(st, p.IfStmt):
            _subst_idents_expr(st.cond, rmap); _subst_idents_block(st.then_blk, rmap)
            if isinstance(st.else_blk, p.IfStmt):
                _subst_idents_block(p.Block(stmts=[st.else_blk], line=st.line), rmap)
            elif isinstance(st.else_blk, p.Block):
                _subst_idents_block(st.else_blk, rmap)
        elif isinstance(st, p.MatchStmt):
            if st.scrutinee.name in rmap:
                st.scrutinee.name = rmap[st.scrutinee.name]
            for a in st.arms:
                if isinstance(a.body, p.Block):
                    _subst_idents_block(a.body, rmap)
        elif isinstance(st, (p.ForStmt, p.UnrollStmt)):
            _subst_idents_expr(st.lo, rmap); _subst_idents_expr(st.hi, rmap)
            sub = {k: v for k, v in rmap.items() if k != st.var}
            if isinstance(st, p.ForStmt):
                for iv in st.invariants:
                    _subst_idents_expr(iv, sub)
                _subst_idents_expr(st.decreases, sub)
            _subst_idents_block(st.body, sub)
        elif isinstance(st, p.WhileStmt):
            _subst_idents_expr(st.cond, rmap)
            for iv in st.invariants:
                _subst_idents_expr(iv, rmap)
            _subst_idents_expr(st.decreases, rmap)
            _subst_idents_block(st.body, rmap)
        elif isinstance(st, p.JoinStmt):
            for iv in st.invariants:
                _subst_idents_expr(iv, rmap)
        elif isinstance(st, p.Block):
            _subst_idents_block(st, rmap)
    _subst_idents_expr(blk.tail_expr, rmap)


def _rename_reserved_binders(ast: p.FileAst) -> p.FileAst:
    """Capture-freely rename any `out`/`mut`/`in` parameter binders (`out->dst`, `mut->acc`, `in->src`) for `mode`."""
    cp = copy.deepcopy(ast)
    for item in cp.items:
        if isinstance(item, (p.FnDecl, p.InlineFnDecl, p.SpecFnDecl)):
            used: set[str] = {pr.name for pr in item.params}
            if isinstance(item, (p.FnDecl, p.InlineFnDecl)):
                for cl in item.contracts:
                    for x in cl.items:
                        if not isinstance(x, str):
                            _collect_idents_expr(x, used)
            else:
                for rq in item.requires:
                    _collect_idents_expr(rq, used)
                _collect_idents_expr(item.decreases, used)
            _collect_idents_block(item.body, used)
            rmap: dict[str, str] = {}
            for pr in item.params:
                if pr.name in _RES_RENAME_BASE:
                    base = _RES_RENAME_BASE[pr.name]
                    cand = base
                    k = 1
                    while cand in used:
                        cand = f"{base}_{k}"
                        k += 1
                    used.add(cand)
                    rmap[pr.name] = cand
                    pr.name = cand
            if rmap:
                if isinstance(item, (p.FnDecl, p.InlineFnDecl)):
                    for cl in item.contracts:
                        for x in cl.items:
                            if not isinstance(x, str):
                                _subst_idents_expr(x, rmap)
                else:
                    for rq in item.requires:
                        _subst_idents_expr(rq, rmap)
                    _subst_idents_expr(item.decreases, rmap)
                _subst_idents_block(item.body, rmap)
    return cp


def _all_leaves_trace(ty: p.TypeRef, structs: dict[str, p.StructDecl]) -> bool:
    b = ty.base
    if isinstance(b, p.RefType):
        ok_in = _all_leaves_trace(b.inner, structs)
        ok_ex = True if b.exit_type is None else _all_leaves_trace(b.exit_type, structs)
        return ok_in and ok_ex
    if isinstance(b, (p.ArrayType, p.SliceType)):
        return _all_leaves_trace(b.elem, structs)
    if isinstance(b, (p.PrimType, p.IntType, p.PredType)):
        return bool(ty.trace)
    if isinstance(b, p.NamedType):
        if b.name in structs:
            sd = structs[b.name]
            return bool(sd.fields) and all(_all_leaves_trace(f.ty, structs) for f in sd.fields)
        return False
    return False


def _body_typed_locals_all_trace(blk: p.Block, structs: dict[str, p.StructDecl]) -> bool:
    for st in blk.stmts:
        if isinstance(st, (p.LetStmt, p.VarStmt)) and st.ty is not None:
            if not _all_leaves_trace(st.ty, structs):
                return False
        elif isinstance(st, p.IfStmt):
            if not _body_typed_locals_all_trace(st.then_blk, structs):
                return False
            if isinstance(st.else_blk, p.IfStmt):
                if not _body_typed_locals_all_trace(p.Block(stmts=[st.else_blk], line=st.line), structs):
                    return False
            elif isinstance(st.else_blk, p.Block):
                if not _body_typed_locals_all_trace(st.else_blk, structs):
                    return False
        elif isinstance(st, p.MatchStmt):
            for a in st.arms:
                if isinstance(a.body, p.Block) and not _body_typed_locals_all_trace(a.body, structs):
                    return False
        elif isinstance(st, (p.ForStmt, p.WhileStmt, p.UnrollStmt)):
            if not _body_typed_locals_all_trace(st.body, structs):
                return False
        elif isinstance(st, p.Block):
            if not _body_typed_locals_all_trace(st, structs):
                return False
    return True


def _fn_qualifies_vartime(fn: p.FnDecl | p.InlineFnDecl, structs: dict[str, p.StructDecl]) -> bool:
    if not fn.params and fn.ret is None:
        return False
    if any(c.kind == "reveal" for c in fn.contracts):
        return False
    if not all(_all_leaves_trace(pr.ty, structs) for pr in fn.params):
        return False
    if fn.ret is not None and not _all_leaves_trace(fn.ret.ty, structs):
        return False
    return _body_typed_locals_all_trace(fn.body, structs)


def render_ast(ast: p.FileAst, arm: str) -> str:
    """Render a `FileAst` deterministically into `current`, `mode`, or `wirth` syntax."""
    if arm not in ARMS:
        raise ValueError(f"unknown syntax arm {arm!r}")
    if arm == "mode":
        ast = _rename_reserved_binders(ast)
    structs: dict[str, p.StructDecl] = {it.name: it for it in ast.items if isinstance(it, p.StructDecl)}
    out: list[str] = []
    for u in ast.uses:
        kw = "import" if arm == "wirth" else "use"
        out.append(f'{kw} {u.alias} = "{u.target}"')
    if ast.uses:
        out.append("")
    for item in ast.items:
        if isinstance(item, p.ConstDecl):
            out.append(f"const {item.name}: {_fmt_type(item.ty, arm)} = {_fmt_expr(item.expr, arm)}")
        elif isinstance(item, p.TypeDecl):
            idx = "[" + ", ".join(f"{x.name}: {_fmt_type(x.ty, arm)}" for x in item.idx_params) + "]" if item.idx_params else ""
            out.append(f"type {item.name}{idx} = {_fmt_type(item.ty, arm)}")
        elif isinstance(item, p.StructDecl):
            kw = "struct" if arm == "current" else "record"
            idx = "[" + ", ".join(f"{x.name}: {_fmt_type(x.ty, arm)}" for x in item.idx_params) + "]" if item.idx_params else ""
            if arm == "wirth":
                out.append(f"{kw} {item.name}{idx}")
                for f in item.fields:
                    out.append(f"  {f.name}: {_fmt_type(f.ty, arm)};")
                for iv in item.invariants:
                    out.append(f"  invariant {_fmt_expr(iv, arm)}")
                out.append("end")
            else:
                out.append(f"{kw} {item.name}{idx} {{")
                for f in item.fields:
                    out.append(f"  {f.name}: {_fmt_type(f.ty, arm)},")
                for iv in item.invariants:
                    out.append(f"  invariant {_fmt_expr(iv, arm)},")
                out.append("}")
        elif isinstance(item, p.SpecFnDecl):
            head = "spec" if arm == "wirth" else "spec fn"
            idx = "[" + ", ".join(f"{x.name}: {_fmt_type(x.ty, arm)}" for x in item.idx_params) + "]" if item.idx_params else ""
            ps = ", ".join(_fmt_param(pr, arm) for pr in item.params)
            sep = ": " if arm == "wirth" else " -> "
            out.append(f"{head} {item.name}{idx}({ps}){sep}{_fmt_type(item.ret_ty, arm)}")
            for rq in item.requires:
                out.append(f"  requires {_fmt_expr(rq, arm)}")
            if item.decreases is not None:
                out.append(f"  decreases {_fmt_expr(item.decreases, arm)}")
            out.append(_fmt_block_lines(item.body, arm, 0))
        elif isinstance(item, p.InlineFnDecl):
            use_vt = arm == "mode" and _fn_qualifies_vartime(item, structs)
            vt_pref = "vartime " if use_vt else ""
            head = "inline proc" if arm == "wirth" else f"{vt_pref}inline fn"
            ps = ", ".join(_fmt_param(pr, arm, strip_vt=use_vt) for pr in item.params)
            out.append(f"{head} {item.name}({ps}){_fmt_ret(item.ret, arm, strip_vt=use_vt)}")
            out.extend(_fmt_clauses(item.contracts, arm, 2))
            out.append(_fmt_block_lines(item.body, arm, 0, strip_vt=use_vt))
        elif isinstance(item, p.FnDecl):
            ext = f'extern "{item.extern_abi}" ' if item.extern_abi else ""
            ovr = "override " if item.is_override else ""
            use_vt = arm == "mode" and _fn_qualifies_vartime(item, structs)
            vt_pref = "vartime " if use_vt else ""
            head = "proc" if arm == "wirth" else f"{vt_pref}fn"
            idx = "[" + ", ".join(f"{x.name}: {_fmt_type(x.ty, arm)}" for x in item.idx_params) + "]" if item.idx_params else ""
            ps = ", ".join(_fmt_param(pr, arm, strip_vt=use_vt) for pr in item.params)
            out.append(f"{ext}{ovr}{head} {item.name}{idx}({ps}){_fmt_ret(item.ret, arm, strip_vt=use_vt)}")
            out.extend(_fmt_clauses(item.contracts, arm, 2))
            out.extend(_fmt_calling(item.calling, 2))
            out.append(_fmt_block_lines(item.body, arm, 0, strip_vt=use_vt))
        else:
            raise TypeError(f"cannot render top-level item {type(item).__name__}")
        out.append("")
    return "\n".join(out).rstrip() + "\n"


def to_ode2_source(
    text: str,
    arm: str,
    src: str = "<ode>",
    *,
    base_dir: pathlib.Path | None = None,
) -> str:
    """Parse `text` in `arm` and return canonical Ode 2.0 (`current`) source."""
    ast = parse_variant(text, arm, src=src, base_dir=base_dir)
    if arm == "current":
        return text
    return render_ast(ast, "current")


def neutralize_diag(msg: str, arm: str) -> str:
    """Rewrite surface-syntax terms in compiler/prover diagnostics into `arm`."""
    if arm == "current" or not msg:
        return msg
    s = msg
    if arm == "mode":
        s = re.sub(r"&mut\s+\[trace\s+([^;\]]+);\s*([^\]]+)\]", r"mut [\2]vartime \1", s)
        s = re.sub(r"&out\s+\[trace\s+([^;\]]+);\s*([^\]]+)\]", r"out [\2]vartime \1", s)
        s = re.sub(r"&\[trace\s+([^;\]]+);\s*([^\]]+)\]", r"[\2]vartime \1", s)
        s = re.sub(r"&\[trace\s+([^\]]+)\]", r"[]vartime \1", s)
        s = re.sub(r"&mut\s+\[([^;\]]+);\s*([^\]]+)\]", r"mut [\2]\1", s)
        s = re.sub(r"&out\s+\[([^;\]]+);\s*([^\]]+)\]", r"out [\2]\1", s)
        s = re.sub(r"&\[([^;\]]+);\s*([^\]]+)\]", r"[\2]\1", s)
        s = re.sub(r"&\[([^\]]+)\]", r"[]\1", s)
        s = re.sub(r"\btrace\s+(u8|u16|u32|u64|bool|u32x4|u32x16)\b", r"vartime \1", s)
        s = re.sub(r"\b(u8|u16|u32|u64)<([^>]+)>", r"\1 in \2", s)
        s = s.replace("read-only `&`", "read-only").replace("`&out`", "`out`").replace("`&mut`", "`mut`").replace("`&`", "read-only")
        s = s.replace("`trace`", "`vartime`").replace("`trace T`", "`vartime T` (or `vartime fn`)")
        s = s.replace("non-trace", "kept-out (non-vartime)")
        s = s.replace("`struct`", "`record`").replace("`match`", "`case`")
        return s
    # wirth
    s = re.sub(r"&mut\s+\[([^;\]]+);\s*([^\]]+)\]", r"mut array[\2] \1", s)
    s = re.sub(r"&out\s+\[([^;\]]+);\s*([^\]]+)\]", r"out array[\2] \1", s)
    s = re.sub(r"&\[([^;\]]+);\s*([^\]]+)\]", r"in array[\2] \1", s)
    s = re.sub(r"&\[([^\]]+)\]", r"in slice \1", s)
    s = re.sub(r"\b(u8|u16|u32|u64)<([^>]+)>", r"\1 in \2", s)
    s = s.replace("`&out`", "`out`").replace("`&mut`", "`mut`").replace("`&`", "`in`")
    s = s.replace("`struct`", "`record`").replace("`match`", "`case`").replace("`fn`", "`proc`").replace("`use`", "`import`")
    return s
