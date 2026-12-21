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

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LANG_DIR = ROOT / "lang"
if str(LANG_DIR) not in sys.path:
    sys.path.insert(0, str(LANG_DIR))

import ode2_parse as p

ARMS = ("current", "mode", "wirth")

MODE_KEYWORDS = (p.KEYWORDS - {"struct", "match"}) | {"record", "case"}
WIRTH_KEYWORDS = (p.KEYWORDS - {"use", "fn", "struct", "match"}) | {
    "import", "proc", "record", "case", "of", "when", "array", "slice",
    "do", "end", "then", "elsif", "to",
}

_MODE_SOFT_KW = (
    "out", "ret", "args", "in", "step", "align", "stack", "on", "mix", "spec", "calling", "needs", "reveal",
)
_WIRTH_SOFT_KW = _MODE_SOFT_KW + ("to", "of")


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
    """Recursive-descent parser for Arm B (`mode`)."""

    arm_name = "mode"
    soft_kw = _MODE_SOFT_KW

    def __init__(self, text: str, src: str = "<ode>", allow_match: bool = True):
        self.text = text
        self.src = src
        self.allow_match = allow_match
        self.toks = _tokenize_arm(text, self.arm_name, src)
        self.i = 0

    def parse_top_item(self):
        t = self.cur()
        if t.kind == "IDENT" and t.val == "struct":
            self.err("in `mode` syntax, declare records with `record Name { ... }` (not `struct`)")
        if t.kind == "KW" and t.val == "record":
            return self.parse_record()
        return super().parse_top_item()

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
            elif self.cur().kind == "KW" and self.cur().val in ("spec", "inline", "fn", "override", "extern"):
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
                if not self.maybe(",", "OP"):
                    self.maybe(";", "OP")
        self.eat("}", "OP")
        return p.StructDecl(name=name, idx_params=idx_params, fields=fields, invariants=invariants, methods=methods, line=t.line)

    def _parse_int_refinement(self, t):
        lo, hi, incl = None, None, False
        if self.at("<", "OP"):
            self.err(f"in `{self.arm_name}` syntax, write `{t.val} in lo..hi` (not `{t.val}<lo..hi>`)")
        if self.at("in", "KW"):
            self.eat("in", "KW")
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
            if self.at("trace", "KW"):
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
            self.err(f"in `{self.arm_name}` syntax, do not use `&` pointer sigils; write parameter modes `in`, `out`, or `mut` before the parameter name")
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
        if self.at("inline", "KW") and self.peek(1).val == "fn":
            self.eat("inline", "KW")
            self.eat("fn", "KW")
            params = self.parse_params(allow_comptime=True, allow_fn_ty=True)
            ret = self.parse_ret_spec() if self.maybe("->", "OP") else None
            contracts = self.parse_contract_clauses(in_signature=True)
            return p.FnType(params=params, ret=ret, contracts=contracts, line=t.line)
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
        if t.kind == "KW" and t.val in ("in", "out", "mut"):
            nxt = self.peek(1)
            # Treat as call-site capability mode when followed by a place/expression starter,
            # NOT when a parameter/local happens to be named `out` or `in` (`f(out)` or `f(in + 1)`).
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
            self.err("in `mode` syntax, write `case x { 0 => { ... } else => { ... } }` (not `match`)")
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
        if self.at("case", "KW"):
            return self._parse_case(is_expr=True)
        if self.cur().kind == "IDENT" and self.cur().val == "match":
            self.err("in `mode` syntax, write `case x { ... else => ... }` (not `match`)")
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
            else:
                if arm_tok.kind == "IDENT" and arm_tok.val == "_":
                    self.err("in `mode` syntax, write `else => ...` (not `_ => ...`) for the fallback arm", arm_tok)
                pats = [self._parse_match_atom()]
                while self.maybe(",", "OP"):
                    if self.at("else", "KW"):
                        self.err("`else` cannot be combined with constant labels in a `case` arm")
                    pats.append(self._parse_match_atom())
            self.eat("=>", "OP")
            if is_expr is True or is_expr is None:
                body = self.parse_block(allow_tail=True) if self.at("{", "OP") else self.parse_expr()
            else:
                if not self.at("{", "OP"):
                    self.err("each `case` arm in `fn` must have a `{ ... }` block body")
                body = self.parse_block(allow_tail=False)
            arms.append(p.MatchArm(pats=pats, body=body, line=arm_tok.line))
            self.maybe(",", "OP")
        self.eat("}", "OP")
        if not seen_default:
            self.err("`case` requires a final `else => ...` fallback arm", t)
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


def parse_variant(text: str, arm: str, src: str = "<ode>") -> p.FileAst:
    """Parse source text in `arm` (`current`, `mode`, or `wirth`) into `ode2_parse.FileAst`."""
    if arm == "current":
        return p.parse_ode2(text, src=src)
    if arm == "mode":
        return ModeParser(text, src=src).parse_file()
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


def _fmt_type(tr: p.TypeRef, arm: str) -> str:
    b = tr.base
    pref = "trace " if tr.trace else ""
    al = f" align({tr.align})" if tr.align else ""
    if isinstance(b, p.PrimType):
        return f"{pref}{b.name}{al}"
    if isinstance(b, p.IntType):
        if b.lo is None and b.hi is None:
            return f"{pref}{b.name}{al}"
        lo = "" if b.lo is None else _fmt_expr(b.lo, arm)
        hi = "" if b.hi is None else _fmt_expr(b.hi, arm)
        dots = "..=" if b.inclusive else ".."
        if arm == "current":
            return f"{pref}{b.name}<{lo}{dots}{hi}>{al}"
        return f"{pref}{b.name} in {lo}{dots}{hi}{al}"
    if isinstance(b, p.ArrayType):
        el = _fmt_type(b.elem, arm)
        ln = _fmt_expr(b.length, arm)
        if arm == "current":
            return f"{pref}[{el}; {ln}]{al}"
        if arm == "mode":
            return f"{pref}[{ln}]{el}{al}"
        return f"{pref}array[{ln}] {el}{al}"
    if isinstance(b, p.SliceType):
        el = _fmt_type(b.elem, arm)
        if arm == "current":
            return f"{pref}[{el}]{al}"
        if arm == "mode":
            return f"{pref}[]{el}{al}"
        return f"{pref}slice {el}{al}"
    if isinstance(b, p.RefType):
        # For current, render `&` / `&out` / `&mut`. (For mode/wirth, params render mode before name.)
        inner = _fmt_type(b.inner, arm)
        if arm == "current":
            mp = {"ref": "&", "out": "&out ", "mut": "&mut "}[b.mode]
            ext = f" ~> {_fmt_type(b.exit_type, arm)}" if b.exit_type is not None else ""
            return f"{pref}{mp}{inner}{ext}{al}"
        mp = {"ref": "in ", "out": "out ", "mut": "mut "}[b.mode]
        sep = " to " if arm == "wirth" else " -> "
        ext = f"{sep}{_fmt_type(b.exit_type, arm)}" if b.exit_type is not None else ""
        return f"{pref}{mp}{inner}{ext}{al}"
    if isinstance(b, p.NamedType):
        idx = "[" + ", ".join(_fmt_expr(x, arm) for x in b.idx_args) + "]" if b.idx_args else ""
        return f"{pref}{b.name}{idx}{al}"
    if isinstance(b, p.PredType):
        bt = _fmt_type(p.TypeRef(base=b.base), arm)
        return f"{pref}{{ {b.var}: {bt} | {_fmt_expr(b.pred, arm)} }}{al}"
    raise TypeError(f"cannot render type {type(b).__name__}")


def _fmt_storage(st: p.StorageSpec | None) -> str:
    if st is None:
        return ""
    return f"frame({st.target})" if st.target else "frame"


def _fmt_param(pr: p.Param, arm: str) -> str:
    st = (_fmt_storage(pr.storage) + " ") if pr.storage else ""
    ct = "comptime " if pr.comptime else ""
    if arm != "current" and isinstance(pr.ty.base, p.RefType):
        rb = pr.ty.base
        mw = {"ref": "in", "out": "out", "mut": "mut"}[rb.mode]
        inner = _fmt_type(rb.inner, arm)
        al = f" align({pr.ty.align})" if pr.ty.align else ""
        sep = " to " if arm == "wirth" else " -> "
        ext = f"{sep}{_fmt_type(rb.exit_type, arm)}" if rb.exit_type is not None else ""
        return f"{st}{ct}{mw} {pr.name}: {inner}{ext}{al}"
    return f"{st}{ct}{pr.name}: {_fmt_type(pr.ty, arm)}"


def _fmt_ret(ret: p.RetSpec | None, arm: str) -> str:
    if ret is None:
        return ""
    sep = ": " if arm == "wirth" else " -> "
    if ret.name:
        return f"{sep}({ret.name}: {_fmt_type(ret.ty, arm)})"
    return f"{sep}{_fmt_type(ret.ty, arm)}"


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
    return [f"{pad}calling {{ " + ", ".join(parts) + " }}"]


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
        for idx, a in enumerate(node.arms):
            pat = "else" if not a.pats else ", ".join(_fmt_expr(x, arm) for x in a.pats)
            comma = "," if is_expr and idx + 1 < len(node.arms) else ""
            if isinstance(a.body, p.Block):
                btxt = _fmt_block_lines(a.body, arm, ind + 2)
                lines.append(f"{ip}{pat} => {btxt.lstrip()}{comma}")
            else:
                lines.append(f"{ip}{pat} => {_fmt_expr(a.body, arm)}{comma}")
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


def _fmt_block_lines(blk: p.Block, arm: str, ind: int) -> str:
    pad = " " * ind
    if arm == "wirth":
        lines = [f"{pad}do"]
        for st in blk.stmts:
            lines.append(_fmt_stmt(st, arm, ind + 2))
        if blk.tail_expr is not None:
            lines.append(" " * (ind + 2) + _fmt_expr(blk.tail_expr, arm))
        lines.append(f"{pad}end")
        return "\n".join(lines)
    lines = [f"{pad}{{"]
    for st in blk.stmts:
        lines.append(_fmt_stmt(st, arm, ind + 2))
    if blk.tail_expr is not None:
        lines.append(" " * (ind + 2) + _fmt_expr(blk.tail_expr, arm))
    lines.append(f"{pad}}}")
    return "\n".join(lines)


def _fmt_stmt(st, arm: str, ind: int) -> str:
    pad = " " * ind
    if isinstance(st, p.LetStmt):
        stg = (_fmt_storage(st.storage) + " ") if st.storage else ""
        ty = f": {_fmt_type(st.ty, arm)}" if st.ty is not None else ""
        return f"{pad}{stg}let {st.name}{ty} = {_fmt_expr(st.expr, arm)}"
    if isinstance(st, p.VarStmt):
        init = f" := {_fmt_expr(st.init, arm)}" if st.init is not None else ""
        if arm == "wirth":
            stg = (" " + _fmt_storage(st.storage)) if st.storage else ""
            return f"{pad}var {st.name}: {_fmt_type(st.ty, arm)}{stg}{init}"
        stg = (_fmt_storage(st.storage) + " ") if st.storage else ""
        return f"{pad}{stg}var {st.name}: {_fmt_type(st.ty, arm)}{init}"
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
                lines.append(_fmt_stmt(s, arm, ind + 2))
            cur = st.else_blk
            while isinstance(cur, p.IfStmt):
                lines.append(f"{pad}elsif {_fmt_expr(cur.cond, arm)} then")
                for s in cur.then_blk.stmts:
                    lines.append(_fmt_stmt(s, arm, ind + 2))
                cur = cur.else_blk
            if isinstance(cur, p.Block):
                lines.append(f"{pad}else")
                for s in cur.stmts:
                    lines.append(_fmt_stmt(s, arm, ind + 2))
            lines.append(f"{pad}end")
            return "\n".join(lines)
        lines = [f"{pad}if {_fmt_expr(st.cond, arm)} {{"]
        for s in st.then_blk.stmts:
            lines.append(_fmt_stmt(s, arm, ind + 2))
        cur = st.else_blk
        while isinstance(cur, p.IfStmt):
            lines.append(f"{pad}}} else if {_fmt_expr(cur.cond, arm)} {{")
            for s in cur.then_blk.stmts:
                lines.append(_fmt_stmt(s, arm, ind + 2))
            cur = cur.else_blk
        if isinstance(cur, p.Block):
            lines.append(f"{pad}}} else {{")
            for s in cur.stmts:
                lines.append(_fmt_stmt(s, arm, ind + 2))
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
        lines.append(_fmt_block_lines(st.body, arm, ind))
        return "\n".join(lines)
    if isinstance(st, p.WhileStmt):
        lines = [f"{pad}while {_fmt_expr(st.cond, arm)}"]
        for iv in st.invariants:
            lines.append(f"{pad}  invariant {_fmt_expr(iv, arm)}")
        if st.decreases is not None:
            lines.append(f"{pad}  decreases {_fmt_expr(st.decreases, arm)}")
        lines.append(_fmt_block_lines(st.body, arm, ind))
        return "\n".join(lines)
    if isinstance(st, p.UnrollStmt):
        lines = [f"{pad}unroll {st.var} in {_fmt_expr(st.lo, arm)}..{_fmt_expr(st.hi, arm)}"]
        lines.append(_fmt_block_lines(st.body, arm, ind))
        return "\n".join(lines)
    if isinstance(st, p.Block):
        return _fmt_block_lines(st, arm, ind)
    raise TypeError(f"cannot render statement {type(st).__name__}")


def render_ast(ast: p.FileAst, arm: str) -> str:
    """Render a `FileAst` deterministically into `current`, `mode`, or `wirth` syntax."""
    if arm not in ARMS:
        raise ValueError(f"unknown syntax arm {arm!r}")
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
            head = "inline proc" if arm == "wirth" else "inline fn"
            ps = ", ".join(_fmt_param(pr, arm) for pr in item.params)
            out.append(f"{head} {item.name}({ps}){_fmt_ret(item.ret, arm)}")
            out.extend(_fmt_clauses(item.contracts, arm, 2))
            out.append(_fmt_block_lines(item.body, arm, 0))
        elif isinstance(item, p.FnDecl):
            ext = f'extern "{item.extern_abi}" ' if item.extern_abi else ""
            ovr = "override " if item.is_override else ""
            head = "proc" if arm == "wirth" else "fn"
            idx = "[" + ", ".join(f"{x.name}: {_fmt_type(x.ty, arm)}" for x in item.idx_params) + "]" if item.idx_params else ""
            ps = ", ".join(_fmt_param(pr, arm) for pr in item.params)
            out.append(f"{ext}{ovr}{head} {item.name}{idx}({ps}){_fmt_ret(item.ret, arm)}")
            out.extend(_fmt_clauses(item.contracts, arm, 2))
            out.extend(_fmt_calling(item.calling, 2))
            out.append(_fmt_block_lines(item.body, arm, 0))
        else:
            raise TypeError(f"cannot render top-level item {type(item).__name__}")
        out.append("")
    return "\n".join(out).rstrip() + "\n"


def to_ode2_source(text: str, arm: str, src: str = "<ode>") -> str:
    """Parse `text` in `arm` and return canonical Ode 2.0 (`current`) source."""
    ast = parse_variant(text, arm, src=src)
    if arm == "current":
        return text
    return render_ast(ast, "current")


def neutralize_diag(msg: str, arm: str) -> str:
    """Rewrite surface-syntax terms in compiler/prover diagnostics into `arm`."""
    if arm == "current" or not msg:
        return msg
    s = msg
    if arm == "mode":
        s = re.sub(r"&mut\s+\[([^;\]]+);\s*([^\]]+)\]", r"mut [\2]\1", s)
        s = re.sub(r"&out\s+\[([^;\]]+);\s*([^\]]+)\]", r"out [\2]\1", s)
        s = re.sub(r"&\[([^;\]]+);\s*([^\]]+)\]", r"in [\2]\1", s)
        s = re.sub(r"&\[([^\]]+)\]", r"in []\1", s)
        s = re.sub(r"\b(u8|u16|u32|u64)<([^>]+)>", r"\1 in \2", s)
        s = s.replace("`&out`", "`out`").replace("`&mut`", "`mut`").replace("`&`", "`in`")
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
