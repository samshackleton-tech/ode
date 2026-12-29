"""Canonicalization, glossary splitting, and 52-char base-32 BLAKE3 IDs for Accord contracts (.acc).

A canonical Accord `.acc` contract has NO name, NO comments, NO `calling` blocks, NO unused helper
definitions, and NO author-chosen identifiers: every reachable constant (`C0..`), `spec fn` (`f0..`),
parameter (`a0..`), and local variable (`v0..`) is numbered in deterministic first-mention order from
the contract root and emitted in dependency-first pure Ode 2.0 syntax.

The contract's sole identity is the 52-character lowercase RFC 4648 base-32 encoding (without
padding) of the 256-bit BLAKE3 hash of its canonical UTF-8 bytes (`[a-z2-7]{52}`).
"""
import base64
import functools
import hmac
import os
import re
import struct

from ode2_parse import (
    parse_acc, tokenize, Ode2ParseErr, INT_TYPES, OWN_NAMES, NAMELESS as _SENTINEL,
    ConstDecl, SpecFnDecl, ContractDecl, ContractClause, Param,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType,
    Block, LetStmt, ExprStmt,
    IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, WithExpr, RefExpr, OldExpr,
)
import ode_fit
from ode2_acc import format_type, format_param, format_expr
from ode2_proto import eval_const_int
from ode2_type import Ode2TypeErr, promised_part, settle_array_parts

B32_RE = re.compile(r"^[a-z2-7]{52}$")
HASH_ACC_RE = re.compile(r"^([a-z2-7]{52})\.acc$")

BUILTINS = OWN_NAMES | INT_TYPES | {"true", "false"}


def check_acc_filename(path, contract_id):
    """If `path` uses a 52-char base-32 hash filename (`<52>.acc`), verify its contents match."""
    base = os.path.basename(path)
    m = HASH_ACC_RE.fullmatch(base)
    if m and not hmac.compare_digest(m.group(1), contract_id):
        raise ValueError(
            f"contract filename mismatch: `{base}` names {m.group(1)}, "
            f"but BLAKE3(contents) is {contract_id}"
        )


def acc_filename(contract_id):
    if not B32_RE.fullmatch(contract_id):
        raise ValueError(f"contract ID must be a full 52-char lowercase base-32 BLAKE3 digest, got {contract_id!r}")
    return f"{contract_id}.acc"


# ---------------------------------------------------------------------------
# Self-contained BLAKE3-256 (standard mode, exact spec; cross-checked vs b3sum)
# ---------------------------------------------------------------------------

_IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
_MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_CHUNK_START = 1
_CHUNK_END = 2
_PARENT = 4
_ROOT = 8
_M32 = 0xFFFFFFFF


def _rotr32(x, n):
    return ((x >> n) | (x << (32 - n))) & _M32


def _g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & _M32
    s[d] = _rotr32(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & _M32
    s[b] = _rotr32(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & _M32
    s[d] = _rotr32(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & _M32
    s[b] = _rotr32(s[b] ^ s[c], 7)


def _compress(cv, block, counter, block_len, flags):
    s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        _IV[0], _IV[1], _IV[2], _IV[3],
        counter & _M32, (counter >> 32) & _M32, block_len, flags,
    ]
    m = list(block)
    for r in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1])
        _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5])
        _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9])
        _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13])
        _g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[p] for p in _MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _chunk_output(data, chunk_counter):
    cv = list(_IV)
    if not data:
        return (cv, (0,) * 16, chunk_counter, 0, _CHUNK_START | _CHUNK_END)
    n = len(data)
    off = 0
    while n - off > 64:
        blk = struct.unpack_from("<16I", data, off)
        fl = _CHUNK_START if off == 0 else 0
        cv = _compress(cv, blk, chunk_counter, 64, fl)[:8]
        off += 64
    rem = data[off:]
    padded = rem + b"\x00" * (64 - len(rem))
    blk = struct.unpack("<16I", padded)
    fl = _CHUNK_END | (_CHUNK_START if off == 0 else 0)
    return (cv, blk, chunk_counter, len(rem), fl)


def _parent_output(left_cv, right_cv):
    return (list(_IV), tuple(left_cv) + tuple(right_cv), 0, 64, _PARENT)


def blake3_256(data):
    """Standard 32-byte BLAKE3-256 digest of `bytes`."""
    if isinstance(data, str):
        data = data.encode("utf-8")
    if len(data) <= 1024:
        cv, blk, ctr, blen, fl = _chunk_output(data, 0)
        words = _compress(cv, blk, ctr, blen, fl | _ROOT)[:8]
        return struct.pack("<8I", *words)
    stack = []
    total_chunks = 0
    off = 0
    n = len(data)
    while off < n:
        end = min(off + 1024, n)
        chunk = data[off:end]
        out = _chunk_output(chunk, total_chunks)
        off = end
        if off == n:
            while stack:
                left_cv = stack.pop()
                right_cv = _compress(*out)[:8]
                out = _parent_output(left_cv, right_cv)
            cv, blk, ctr, blen, fl = out
            words = _compress(cv, blk, ctr, blen, fl | _ROOT)[:8]
            return struct.pack("<8I", *words)
        cv = _compress(*out)[:8]
        total_chunks += 1
        t = total_chunks
        while (t & 1) == 0:
            left_cv = stack.pop()
            cv = _compress(*_parent_output(left_cv, cv))[:8]
            t >>= 1
        stack.append(cv)
    raise AssertionError("unreachable")


def blake3_b32(data):
    """52-character lowercase unpadded RFC 4648 base-32 BLAKE3-256 digest."""
    return base64.b32encode(blake3_256(data)).decode("ascii").rstrip("=").lower()


def files_by_hash(ending, dirs):
    """The files in these folders that have this ending, by hash: {hash: (path, bytes)}. A folder only offers files: what they are
    called says nothing. Of two that are the same, it is that of the first folder."""
    found = {}
    for d in dirs:
        for name in sorted(os.listdir(d)) if os.path.isdir(d) else ():
            path = os.path.join(d, name)
            if not name.endswith(ending) or not os.path.isfile(path):
                continue
            with open(path, "rb") as f:
                data = f.read()
            found.setdefault(blake3_b32(data), (path, data))
    return found


def find_by_hash(wanted, ending, dirs):
    """Return `(path, bytes)` for `wanted`, trying O(1) `<wanted><ending>` before scanning `dirs`."""
    if B32_RE.fullmatch(wanted):
        for d in dirs:
            path = os.path.join(d, f"{wanted}{ending}")
            if os.path.isfile(path):
                with open(path, "rb") as f:
                    data = f.read()
                if hmac.compare_digest(blake3_b32(data), wanted):
                    return path, data
    return files_by_hash(ending, dirs).get(wanted)


def nearest(there, wanted):
    """What files there are, for a message: those first whose hash begins like the one that was wanted, in case it was copied badly."""
    near = sorted(there, key=lambda h: -len(os.path.commonprefix([h, wanted])))
    return ("There are: " + "; ".join(f"{os.path.basename(there[h][0])} = {h}" for h in near[:8]) + (f"; and {len(near) - 8} more" if len(near) > 8 else "")) if near else "There is none"


def contracts_by_id(ids, dirs):
    """The texts of these contracts: {name of a function that keeps it: text}, from the files that some folders offer."""
    dirs = list(dict.fromkeys(os.path.abspath(d) for d in dirs))
    found = {}
    scanned = None
    for i in ids:
        hit = find_by_hash(i, ".acc", dirs) if B32_RE.fullmatch(i) else None
        if hit is None:
            if scanned is None:
                scanned = files_by_hash(".acc", dirs)
            what = f"no file in [{', '.join(dirs)}] has the contract {i}" if B32_RE.fullmatch(i) else f"a contract is named by its ID, 52 characters that `ode canon FILE` prints, and not by `{i}`"
            raise ValueError(f"{what}. {nearest(scanned, i)}")
        path, data = hit
        try:
            contract_id(data)
        except ValueError as exc:
            raise ValueError(f"{path}: {exc}") from None
        found[accord_symbol(i)] = data
    return found


def accord_symbol(contract_id):
    if not B32_RE.fullmatch(contract_id):
        raise ValueError(f"invalid contract ID {contract_id!r}")
    return f"accord_{contract_id}"


def bind_symbol(acc_text, symbol):
    """Bind a nameless canonical Ode 2.0 `.acc` contract (`contract (`) to a concrete symbol."""
    m = re.search(r"(?m)^contract\s*\(", acc_text)
    if not m:
        raise ValueError("canonical `.acc` contract must contain a nameless `contract (` block")
    return acc_text[:m.start()] + f"contract {symbol}(" + acc_text[m.end():]


# ---------------------------------------------------------------------------
# Pure Ode 2.0 `.acc` Canonicalizer (zero pre-2.0 syntax accepted or emitted)
# ---------------------------------------------------------------------------

def _parse_acc_ast(text, src="<acc>"):
    try:
        ast = parse_acc(text, src=src)
    except Ode2ParseErr as exc:
        raise ValueError(f"invalid Ode 2.0 `.acc` contract: {exc}") from exc
    consts, values, spec_fns, contracts = {}, {}, {}, {}
    for it in ast.items:
        if isinstance(it, ConstDecl):
            consts[it.name] = it
            values[it.name] = eval_const_int(it.expr, values, src)
        elif isinstance(it, SpecFnDecl):
            spec_fns[it.name] = it
        elif isinstance(it, ContractDecl):
            cname = it.name if it.name is not None else _SENTINEL
            contracts[cname] = it
            try:
                settle_array_parts(it.contracts, it.params, values, src)
            except Ode2TypeErr as exc:
                raise ValueError(f"invalid Ode 2.0 `.acc` contract: {exc}") from exc
        else:
            raise ValueError(f"unexpected `{type(it).__name__}` in `.acc` contract")
    return consts, spec_fns, contracts


_INT_WIDTHS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}


def _split_conj(items):
    """Flatten top-level `&&` conjunctions and drop literal `true` clauses."""
    out = []
    def walk(e):
        if isinstance(e, BoolLit) and e.value is True:
            return
        if isinstance(e, BinExpr) and e.op == "&&":
            walk(e.lhs)
            walk(e.rhs)
        else:
            out.append(e)
    for e in items:
        walk(e)
    return out


def _expand_disjoint(e):
    """Normalize `disjoint(b, a, c, G)` into sorted canonical pairwise `disjoint(a, b, G)` calls."""
    if not (isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name == "disjoint" and len(e.args) >= 3):
        return [e]
    bufs = e.args[:-1]
    gran = e.args[-1]
    if not all(isinstance(a, IdentExpr) for a in bufs):
        return [e]
    names = [a.name for a in bufs]
    if len(set(names)) != len(names):
        return [e]
    ordered = sorted(bufs, key=lambda a: a.name)
    out = []
    for i in range(len(ordered)):
        for j in range(i + 1, len(ordered)):
            out.append(CallExpr(callee=e.callee, args=[ordered[i], ordered[j], gran], line=e.line))
    return out


def _norm_int_type(ty):
    """Canonicalize constant integer range types (`..=` -> `..`, `..hi` -> `0..hi`, full range -> bare `uW`)."""
    if ty.lo is None and ty.hi is None:
        return ty
    w = _INT_WIDTHS.get(ty.name)
    lo, hi, inc = ty.lo, ty.hi, ty.inclusive
    if inc and isinstance(hi, IntLit):
        hi = IntLit(hi.value + 1, hi.line)
        inc = False
    if w is not None and not inc and isinstance(hi, IntLit) and hi.value == (1 << w):
        hi = None
    if lo is None and hi is not None:
        lo = IntLit(0, ty.line)
    if hi is None and isinstance(lo, IntLit) and lo.value == 0:
        lo = None
    return IntType(name=ty.name, lo=lo, hi=hi, inclusive=inc, line=ty.line)


class _Canon2:
    """Single-pass Merkle-keyed order-independent canonicalizer for Accord `.acc` contracts."""

    def __init__(self, consts, spec_fns, contracts):
        self.consts = consts
        self.spec_fns = spec_fns
        self.contracts = contracts
        self.const_map = {}
        self.fn_map = {}
        self.emitted_consts = []
        self.emitted_fns = []
        self.glossary = {}
        self.alias_map = {}

    def _rw_type(self, ty, env, vcount, const_res, fn_res):
        if ty is None:
            return None
        if isinstance(ty, TypeRef):
            return TypeRef(base=self._rw_type(ty.base, env, vcount, const_res, fn_res), trace=ty.trace, align=ty.align, line=ty.line)
        if isinstance(ty, PrimType):
            return ty
        if isinstance(ty, IntType):
            t2 = IntType(
                name=ty.name,
                lo=self._rw_expr(ty.lo, env, vcount, const_res, fn_res) if ty.lo is not None else None,
                hi=self._rw_expr(ty.hi, env, vcount, const_res, fn_res) if ty.hi is not None else None,
                inclusive=ty.inclusive, line=ty.line,
            )
            return _norm_int_type(t2)
        if isinstance(ty, ArrayType):
            return ArrayType(
                elem=self._rw_type(ty.elem, env, vcount, const_res, fn_res),
                length=self._rw_expr(ty.length, env, vcount, const_res, fn_res),
                line=ty.line,
            )
        if isinstance(ty, SliceType):
            return SliceType(elem=self._rw_type(ty.elem, env, vcount, const_res, fn_res), line=ty.line)
        if isinstance(ty, RefType):
            return RefType(mode=ty.mode, inner=self._rw_type(ty.inner, env, vcount, const_res, fn_res), line=ty.line)
        if isinstance(ty, PredType):
            vn = f"v{vcount[0]}"
            vcount[0] += 1
            sub = dict(env); sub[ty.var] = vn
            return PredType(
                var=vn,
                base=self._rw_type(ty.base, env, vcount, const_res, fn_res),
                pred=self._rw_expr(ty.pred, sub, vcount, const_res, fn_res),
                line=ty.line,
            )
        if isinstance(ty, NamedType):
            return NamedType(name=ty.name, idx_args=[self._rw_expr(a, env, vcount, const_res, fn_res) for a in ty.idx_args], line=ty.line)
        return ty

    def _rw_expr(self, e, env, vcount, const_res, fn_res):
        if e is None:
            return None
        if isinstance(e, (IntLit, BoolLit)):
            return e
        if isinstance(e, IdentExpr):
            if e.name in env:
                return IdentExpr(name=env[e.name], line=e.line)
            if e.name in self.consts:
                return IdentExpr(name=const_res(e.name), line=e.line)
            if e.name in self.spec_fns:
                return IdentExpr(name=fn_res(e.name), line=e.line)
            if e.name in BUILTINS:
                return e
            raise ValueError(f"unknown identifier `{e.name}` while canonicalizing Ode 2.0 `.acc`")
        if isinstance(e, UnaryExpr):
            return UnaryExpr(op=e.op, expr=self._rw_expr(e.expr, env, vcount, const_res, fn_res), line=e.line)
        if isinstance(e, BinExpr):
            if e.op == ">":
                return BinExpr(
                    op="<",
                    lhs=self._rw_expr(e.rhs, env, vcount, const_res, fn_res),
                    rhs=self._rw_expr(e.lhs, env, vcount, const_res, fn_res),
                    line=e.line,
                )
            if e.op == ">=":
                return BinExpr(
                    op="<=",
                    lhs=self._rw_expr(e.rhs, env, vcount, const_res, fn_res),
                    rhs=self._rw_expr(e.lhs, env, vcount, const_res, fn_res),
                    line=e.line,
                )
            return BinExpr(
                op=e.op,
                lhs=self._rw_expr(e.lhs, env, vcount, const_res, fn_res),
                rhs=self._rw_expr(e.rhs, env, vcount, const_res, fn_res),
                line=e.line,
            )
        if isinstance(e, FieldExpr):
            return FieldExpr(base=self._rw_expr(e.base, env, vcount, const_res, fn_res), field=e.field, line=e.line)
        if isinstance(e, IndexExpr):
            return IndexExpr(base=self._rw_expr(e.base, env, vcount, const_res, fn_res), idx=self._rw_expr(e.idx, env, vcount, const_res, fn_res), line=e.line)
        if isinstance(e, SliceExpr):
            return SliceExpr(
                base=self._rw_expr(e.base, env, vcount, const_res, fn_res),
                lo=self._rw_expr(e.lo, env, vcount, const_res, fn_res),
                hi=self._rw_expr(e.hi, env, vcount, const_res, fn_res),
                line=e.line,
            )
        if isinstance(e, CallExpr):
            if isinstance(e.callee, IdentExpr):
                nm = e.callee.name
                if nm in self.spec_fns:
                    count = len(self.spec_fns[nm].params)
                    if len(e.args) != count:
                        raise ValueError(f'line {e.line}: spec fn `{nm}` expects {count} argument(s), got {len(e.args)}')
                    cn = fn_res(nm)
                elif nm in BUILTINS:
                    cn = nm
                else:
                    raise ValueError(f"unknown function `{nm}` while canonicalizing Ode 2.0 `.acc`")
                return CallExpr(
                    callee=IdentExpr(name=cn, line=e.callee.line),
                    args=[self._rw_expr(a, env, vcount, const_res, fn_res) for a in e.args],
                    line=e.line,
                )
            return CallExpr(
                callee=self._rw_expr(e.callee, env, vcount, const_res, fn_res),
                args=[self._rw_expr(a, env, vcount, const_res, fn_res) for a in e.args],
                line=e.line,
            )
        if isinstance(e, IfExpr):
            eb = self._rw_expr(e.else_blk, env, vcount, const_res, fn_res) if isinstance(e.else_blk, IfExpr) else self._rw_block(e.else_blk, env, vcount, const_res, fn_res)
            return IfExpr(
                cond=self._rw_expr(e.cond, env, vcount, const_res, fn_res),
                then_blk=self._rw_block(e.then_blk, env, vcount, const_res, fn_res),
                else_blk=eb,
                line=e.line,
            )
        if isinstance(e, CompExpr):
            lo2 = self._rw_expr(e.lo, env, vcount, const_res, fn_res)
            hi2 = self._rw_expr(e.hi, env, vcount, const_res, fn_res)
            vn = f"v{vcount[0]}"
            vcount[0] += 1
            sub = dict(env); sub[e.var] = vn
            return CompExpr(body=self._rw_expr(e.body, sub, vcount, const_res, fn_res), var=vn, lo=lo2, hi=hi2, line=e.line)
        if isinstance(e, ListExpr):
            return ListExpr(elems=[self._rw_expr(x, env, vcount, const_res, fn_res) for x in e.elems], line=e.line)
        if isinstance(e, WithExpr):
            return WithExpr(
                base=self._rw_expr(e.base, env, vcount, const_res, fn_res),
                puts=[(self._rw_expr(k, env, vcount, const_res, fn_res), self._rw_expr(v, env, vcount, const_res, fn_res)) for k, v in e.puts],
                line=e.line,
            )
        if isinstance(e, OldExpr):
            return OldExpr(expr=self._rw_expr(e.expr, env, vcount, const_res, fn_res), line=e.line)
        if isinstance(e, RefExpr):
            return RefExpr(mode=e.mode, expr=self._rw_expr(e.expr, env, vcount, const_res, fn_res), line=e.line)
        raise ValueError(f"unsupported expression `{type(e).__name__}` in Ode 2.0 `.acc`")

    def _rw_block(self, blk, env, vcount, const_res, fn_res):
        cur = dict(env)
        out = []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                val2 = self._rw_expr(st.expr, cur, vcount, const_res, fn_res)
                ty2 = self._rw_type(st.ty, cur, vcount, const_res, fn_res) if st.ty is not None else None
                vn = f"v{vcount[0]}"
                vcount[0] += 1
                cur[st.name] = vn
                out.append(LetStmt(name=vn, ty=ty2, expr=val2, line=st.line))
            elif isinstance(st, ExprStmt):
                out.append(ExprStmt(expr=self._rw_expr(st.expr, cur, vcount, const_res, fn_res), line=st.line))
        tail2 = self._rw_expr(blk.tail_expr, cur, vcount, const_res, fn_res) if blk.tail_expr is not None else None
        return Block(stmts=out, tail_expr=tail2, line=blk.line)

    def _format_spec_fn(self, cf, sf, const_res, fn_res, record_glossary=False):
        env = {}
        cparams = []
        for idx, p in enumerate(sf.params):
            ap = f"a{idx}"
            env[p.name] = ap
            if record_glossary:
                self.glossary[f"{cf}.{ap}"] = p.name
            cparams.append(f"{ap}: {format_type(self._rw_type(p.ty, env, [0], const_res, fn_res))}")
        cret = format_type(self._rw_type(sf.ret_ty, env, [0], const_res, fn_res))
        vcount = [0]
        cdec = format_expr(self._rw_expr(sf.decreases, env, vcount, const_res, fn_res)) if sf.decreases is not None else None
        cbody = self._rw_block(sf.body, env, vcount, const_res, fn_res)
        lines = [f"spec fn {cf}({', '.join(cparams)}) -> {cret}"]
        if cdec is not None:
            lines.append(f"    decreases {cdec}")
        lines.append("{")
        for st in cbody.stmts:
            if isinstance(st, LetStmt):
                ts = f": {format_type(st.ty)}" if st.ty is not None else ""
                lines.append(f"    let {st.name}{ts} = {format_expr(st.expr)}")
            elif isinstance(st, ExprStmt):
                lines.append(f"    {format_expr(st.expr)}")
        if cbody.tail_expr is not None:
            lines.append(f"    {format_expr(cbody.tail_expr)}")
        lines.append("}")
        return "\n".join(lines)

    def _plan_defs(self, root_cd, root_env, seed_fn=None):
        """Compute reachable consts/spec fns, deduplicate by Merkle closure hash, and assign C0../f0.. in
        deterministic topological order with Merkle-hash tie-breaking (single pass, 100% order-independent)."""
        reach_c, reach_f = set(), set()
        c_deps, f_deps = {}, {}
        h_const, h_fn = {}, {}
        vis_c, vis_f = set(), set()

        def hash_const(nm):
            if nm in h_const:
                return h_const[nm]
            if nm in vis_c:
                raise ValueError(f"cyclic `const` definition involving `{nm}`")
            vis_c.add(nm)
            reach_c.add(nm)
            deps = set()
            def c_res(c):
                deps.add(c)
                return f"C_{hash_const(c)}"
            def f_res(f):
                raise ValueError(f"const `{nm}` cannot call spec fn `{f}`")
            cd = self.consts[nm]
            ty_s = format_type(self._rw_type(cd.ty, {}, [0], c_res, f_res))
            ex_s = format_expr(self._rw_expr(cd.expr, {}, [0], c_res, f_res))
            vis_c.remove(nm)
            c_deps[nm] = deps
            h_const[nm] = blake3_b32(f"const:{ty_s}={ex_s}".encode("utf-8"))
            return h_const[nm]

        def hash_fn(nm):
            if nm in h_fn:
                return h_fn[nm]
            if nm in vis_f:
                raise ValueError(f"mutually recursive `spec fn` definitions involving `{nm}`")
            vis_f.add(nm)
            reach_f.add(nm)
            deps = set()
            def c_res(c):
                return f"C_{hash_const(c)}"
            def f_res(f):
                if f == nm:
                    return "F_SELF"
                deps.add(f)
                return f"F_{hash_fn(f)}"
            sf = self.spec_fns[nm]
            txt = self._format_spec_fn("F_SELF", sf, c_res, f_res, record_glossary=False)
            vis_f.remove(nm)
            f_deps[nm] = deps
            h_fn[nm] = blake3_b32(f"spec:{txt}".encode("utf-8"))
            return h_fn[nm]

        c_res_root = lambda c: f"C_{hash_const(c)}"
        f_res_root = lambda f: f"F_{hash_fn(f)}"
        if seed_fn is not None:
            hash_fn(seed_fn)
        if root_cd is not None:
            env = dict(root_env)
            for idx, p in enumerate(root_cd.params):
                env[p.name] = f"a{idx}"
                self._rw_type(p.ty, env, [0], c_res_root, f_res_root)
            if root_cd.ret is not None:
                self._rw_type(root_cd.ret, env, [0], c_res_root, f_res_root)
            for cl in root_cd.contracts:
                if cl.kind in ("requires", "ensures", "reveal", "decreases", "stack"):
                    for e in cl.items:
                        self._rw_expr(e, env, [0], c_res_root, f_res_root)

        def topo_by_hash(names, hmap, dmap):
            groups = {}
            for nm in names:
                groups.setdefault(hmap[nm], []).append(nm)
            hdeps = {h: {hmap[d] for d in dmap[nms[0]] if hmap[d] != h} for h, nms in groups.items()}
            in_deg = {h: len(ds) for h, ds in hdeps.items()}
            rev = {h: [] for h in groups}
            for h, ds in hdeps.items():
                for d in ds:
                    rev[d].append(h)
            ready = sorted(h for h, deg in in_deg.items() if deg == 0)
            ordered = []
            while ready:
                h = ready.pop(0)
                ordered.append((h, sorted(groups[h])))
                for nxt in rev[h]:
                    in_deg[nxt] -= 1
                    if in_deg[nxt] == 0:
                        ready.append(nxt)
                        ready.sort()
            return ordered

        ordered_c = topo_by_hash(reach_c, h_const, c_deps)
        for idx, (_, nms) in enumerate(ordered_c):
            cn = f"C{idx}"
            self.glossary[cn] = nms[0]
            for nm in nms:
                self.const_map[nm] = cn
                self.alias_map[nm] = cn

        ordered_f = topo_by_hash(reach_f, h_fn, f_deps)
        for idx, (_, nms) in enumerate(ordered_f):
            cf = f"f{idx}"
            self.glossary[cf] = nms[0]
            for nm in nms:
                self.fn_map[nm] = cf
                self.alias_map[nm] = cf

        c_lookup = self.const_map.__getitem__
        f_lookup = self.fn_map.__getitem__
        for idx, (_, nms) in enumerate(ordered_c):
            cn = f"C{idx}"
            cd = self.consts[nms[0]]
            ty2 = self._rw_type(cd.ty, {}, [0], c_lookup, f_lookup)
            ex2 = self._rw_expr(cd.expr, {}, [0], c_lookup, f_lookup)
            self.emitted_consts.append(f"const {cn}: {format_type(ty2)} = {format_expr(ex2)}")
        for idx, (_, nms) in enumerate(ordered_f):
            cf = f"f{idx}"
            sf = self.spec_fns[nms[0]]
            self.emitted_fns.append(self._format_spec_fn(cf, sf, c_lookup, f_lookup, record_glossary=True))

    def canonical_fn_shape(self, name):
        """Return `(tuple(emitted_consts + emitted_fns), dict(fn_map))` for a single closed `spec fn`."""
        self._plan_defs(None, {}, seed_fn=name)
        return tuple(self.emitted_consts + self.emitted_fns), dict(self.fn_map)

    def rw_type(self, ty, env, vcount):
        return self._rw_type(ty, env, vcount, self.const_map.__getitem__, self.fn_map.__getitem__)

    def rw_expr(self, e, env, vcount):
        return self._rw_expr(e, env, vcount, self.const_map.__getitem__, self.fn_map.__getitem__)

    def canonical_contract(self, cname):
        cd = self.contracts[cname]
        if cname != _SENTINEL:
            self.glossary["contract"] = cname
        self._plan_defs(cd, {})
        env = {}
        cparams = []
        for idx, p in enumerate(cd.params):
            ap = f"a{idx}"
            env[p.name] = ap
            self.glossary[ap] = p.name
            cparams.append(format_param(ap, self.rw_type(p.ty, env, [0])))
        ret_s = ""
        if cd.ret is not None:
            rty = format_type(self.rw_type(cd.ret, env, [0]))
            ret_s = f" -> {rty}"

        reqs, ensures, reveals, needs = [], [], [], []
        dec_s, stack_s = None, None
        for cl in cd.contracts:
            if cl.kind == "requires":
                for e in _split_conj(cl.items):
                    e2 = self.rw_expr(e, env, [0])
                    for dj in _expand_disjoint(e2):
                        reqs.append(format_expr(dj))
            elif cl.kind == "ensures":
                for e in _split_conj(cl.items):
                    e2 = self.rw_expr(e, env, [0])
                    said, part = format_expr(e2), promised_part(e2)
                    ensures.append((*part[:2], said) if part else (said, 0, said))
            elif cl.kind == "reveal":
                for e in cl.items:
                    reveals.append(format_expr(self.rw_expr(e, env, [0])))
            elif cl.kind == "needs":
                needs.extend(cl.items)
            elif cl.kind == "decreases":
                dec_s = format_expr(self.rw_expr(cl.items[0], env, [0]))
            elif cl.kind == "stack":
                stack_s = format_expr(self.rw_expr(cl.items[0], env, [0]))

        body_lines = []
        for rq in sorted(set(reqs)):
            body_lines.append(f"    requires {rq}")
        for _, _, en in sorted(set(ensures)):
            body_lines.append(f"    ensures {en}")
        for rv in sorted(set(reveals)):
            body_lines.append(f"    reveal {rv}")
        if needs:
            body_lines.append(f"    needs({', '.join(sorted(set(needs)))})")
        if dec_s is not None:
            body_lines.append(f"    decreases {dec_s}")
        if stack_s is not None:
            body_lines.append(f"    stack({stack_s})")

        hdr = f"contract ({', '.join(cparams)}){ret_s} {{"
        contract_blk = "\n".join([hdr] + body_lines + ["}"])
        blocks = self.emitted_consts + self.emitted_fns + [contract_blk]
        return "\n\n".join(blocks) + "\n"

    def canonical_exec(self, cd):
        env = {"stdin": "stdin", "stdout": "stdout"}
        self._plan_defs(cd, env)
        reqs, ensures, needs = [], [], []
        stack_s = None
        for cl in cd.contracts:
            if cl.kind == "requires":
                for e in _split_conj(cl.items):
                    reqs.append(format_expr(self.rw_expr(e, env, [0])))
            elif cl.kind == "ensures":
                for e in _split_conj(cl.items):
                    ensures.append(format_expr(self.rw_expr(e, env, [0])))
            elif cl.kind == "needs":
                needs.extend(cl.items)
            elif cl.kind == "stack":
                stack_s = format_expr(self.rw_expr(cl.items[0], env, [0]))
        body_lines = []
        for rq in sorted(set(reqs)):
            body_lines.append(f"    requires {rq}")
        for en in sorted(set(ensures)):
            body_lines.append(f"    ensures {en}")
        if needs:
            body_lines.append(f"    needs({', '.join(sorted(set(needs)))})")
        if stack_s is not None:
            body_lines.append(f"    stack({stack_s})")
        exec_blk = "\n".join(["executable {"] + body_lines + ["}"])
        blocks = self.emitted_consts + self.emitted_fns + [exec_blk]
        return "\n\n".join(blocks) + "\n"


def _parse_exec_acc_ast(acc_text):
    """Parse an `executable { ... }` Accord `.acc` text by temporarily rewriting the
    `executable {` header into a nameless contract so `parse_acc` parses every clause."""
    m = re.search(r"(?m)^executable\s*\{", acc_text)
    if not m:
        raise ValueError("expected an `executable { ... }` block")
    rewritten = acc_text[:m.start()] + "contract () {" + acc_text[m.end():]
    consts, spec_fns, contracts = _parse_acc_ast(rewritten)
    if len(contracts) != 1:
        raise ValueError(f"expected 1 `executable` block, found {len(contracts)}")
    return consts, spec_fns, next(iter(contracts.values()))


def canonicalize_exec(acc_text):
    """Canonicalize an `executable { ... }` Accord `.acc` contract to deterministic UTF-8 + BLAKE3 ID."""
    consts, spec_fns, cd = _parse_exec_acc_ast(acc_text)
    c1 = _Canon2(consts, spec_fns, {})
    canon_text = c1.canonical_exec(cd)
    c2s, f2s, cd2 = _parse_exec_acc_ast(canon_text)
    c2 = _Canon2(c2s, f2s, {})
    if c2.canonical_exec(cd2) != canon_text:
        raise ValueError("internal error: executable canonicalizer is not idempotent")
    ode_fit.check(c2s, f2s, cd2, c1.glossary, streams=("stdin", "stdout"))
    cid = blake3_b32(canon_text.encode("utf-8"))
    return {
        "canonical": canon_text,
        "contract_id": cid,
        "symbol": accord_symbol(cid),
        "glossary": dict(c1.glossary),
        "alias_map": dict(c1.alias_map),
    }


def exec_contract_from_lib(lib_acc_text, *, max_stdin=None, stack=None):
    """Derive a canonical `executable { ... }` `.acc` contract directly from a filter library `.acc`
    contract of shape `contract (out a0: [K]u8, a1: []u8) { requires a1.len <= M; ensures a0 == E(a1); stack(L) }`."""
    lib = canonicalize(lib_acc_text)
    consts, spec_fns, contracts = _parse_acc_ast(lib["canonical"])
    cd = next(iter(contracts.values()))
    if len(cd.params) != 2 or cd.ret is not None:
        raise ValueError("--to-exec requires a void 2-parameter filter library `(out dst: [K]u8, inp: []u8)`")
    p0, p1 = cd.params
    unwrap = lambda t: t.base if isinstance(t, TypeRef) else t
    t0, t1 = unwrap(p0.ty), unwrap(p1.ty)
    i0 = unwrap(t0.inner) if isinstance(t0, RefType) else None
    i1 = unwrap(t1.inner) if isinstance(t1, RefType) else t1
    is_ro_slice = (isinstance(t1, RefType) and t1.mode == "ref" and isinstance(i1, SliceType)) or isinstance(t1, SliceType)
    if not (isinstance(t0, RefType) and t0.mode == "out" and isinstance(i0, ArrayType)
            and isinstance(i0.length, IntLit) and is_ro_slice):
        raise ValueError("--to-exec requires signature `(out a0: [K]u8, a1: []u8)`")
    out_len = i0.length.value
    lib_max, lib_stack, ens_rhs, needs = None, None, None, []
    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in cl.items:
                if (isinstance(e, BinExpr) and e.op == "<="
                        and isinstance(e.lhs, FieldExpr) and e.lhs.field == "len"
                        and isinstance(e.lhs.base, IdentExpr) and e.lhs.base.name == p1.name
                        and isinstance(e.rhs, IntLit)):
                    lib_max = e.rhs.value if lib_max is None else min(lib_max, e.rhs.value)
                else:
                    raise ValueError(f"--to-exec cannot translate library precondition `requires {format_expr(e)}`")
        elif cl.kind == "ensures":
            for e in cl.items:
                if (ens_rhs is None and isinstance(e, BinExpr) and e.op == "=="
                        and isinstance(e.lhs, IdentExpr) and e.lhs.name == p0.name):
                    ens_rhs = e.rhs
                else:
                    raise ValueError(f"--to-exec cannot translate extra postcondition `ensures {format_expr(e)}`")
        elif cl.kind == "needs":
            needs.extend(cl.items)
        elif cl.kind == "stack":
            if not (cl.items and isinstance(cl.items[0], IntLit)):
                raise ValueError("--to-exec requires a constant `stack(N)` on the library contract")
            lib_stack = cl.items[0].value
        else:
            raise ValueError(f"--to-exec cannot translate `{cl.kind}` clause from library contract")
    if ens_rhs is None:
        raise ValueError("--to-exec requires an `ensures a0 == ...` clause on the library contract")
    if lib_stack is None:
        lib_stack = 0
    limit = max_stdin if max_stdin is not None else lib_max
    if limit is None:
        raise ValueError("--to-exec needs `--max-stdin N` (or `requires a1.len <= N` in the library contract)")
    if lib_max is not None and limit > lib_max:
        raise ValueError(f"--max-stdin {limit} exceeds library contract limit {lib_max}")
    if stack is None:
        inp_off = ((out_len + 15) // 16) * 16
        frame = ((inp_off + limit + 1 + 15) // 16) * 16
        stack = ((frame + lib_stack + 64 + 4095) // 4096) * 4096
    c = _Canon2(consts, spec_fns, {})
    synth_cd = ContractDecl(
        name=None, params=[], ret=None,
        contracts=[
            ContractClause("requires", [BinExpr("<=", FieldExpr(IdentExpr("stdin", 1), "len", 1), IntLit(limit, 1), 1)], 1),
            ContractClause("ensures", [BinExpr("==", IdentExpr("stdout", 1), _rename_ast_names(ens_rhs, {p1.name: "stdin"}), 1)], 1),
            *([ContractClause("needs", list(sorted(set(needs))), 1)] if needs else []),
            ContractClause("stack", [IntLit(stack, 1)], 1),
        ],
        line=1,
    )
    raw_exec = c.canonical_exec(synth_cd)
    return canonicalize_exec(raw_exec)


def canonicalize(acc_text, contract_name=None):
    """Canonicalize an Ode 2.0 `.acc` contract to deterministic nameless UTF-8 + 52-char BLAKE3 ID."""
    consts, spec_fns, contracts = _parse_acc_ast(acc_text)
    if contract_name is None:
        if len(contracts) != 1:
            raise ValueError(f"expected 1 contract, found {len(contracts)}")
        contract_name = next(iter(contracts))
    elif contract_name not in contracts:
        raise ValueError(f"contract `{contract_name}` not found (have: {', '.join(sorted(contracts))})")

    c1 = _Canon2(consts, spec_fns, contracts)
    canon_text = c1.canonical_contract(contract_name)
    c2s, f2s, k2s = _parse_acc_ast(canon_text)
    c2 = _Canon2(c2s, f2s, k2s)
    if c2.canonical_contract(_SENTINEL) != canon_text:
        raise ValueError("internal error: contract canonicalizer is not idempotent")
    ode_fit.check(c2s, f2s, k2s[_SENTINEL], c1.glossary)
    cid = blake3_b32(canon_text.encode("utf-8"))
    return {
        "canonical": canon_text,
        "contract_id": cid,
        "symbol": accord_symbol(cid),
        "glossary": dict(c1.glossary),
        "alias_map": dict(c1.alias_map),
    }


def canonicalize_ode(ode_text, fn_name=None, target=None, src="<ode>", stores=()):
    """Extract and canonicalize one function's Ode 2.0 `.acc` contract from an `.ode` file."""
    import ode_unified
    parsed = ode_unified.parse_unified(ode_text, src=src, stores=stores, target=target)
    if fn_name is None:
        root_fns = parsed.get("root_fns", parsed["fns"])
        if len(root_fns) != 1:
            raise ValueError(f"{src}: expected 1 `fn` when fn_name is omitted, found {len(root_fns)}")
        fn_name = root_fns[0]["name"]
    acc_text, sym = ode_unified.extract_spec(parsed, target_key=target or parsed["target"], fn_name=fn_name, include_calling=False, src=src)
    pretty = parsed.get("pretty_names") or {}
    try: res = canonicalize(acc_text, contract_name=sym)
    except ode_fit.Unfit as x: raise x.of(src, pretty) from None
    if pretty:
        res["glossary"] = {k: pretty.get(v, v) for k, v in res["glossary"].items()}
    return res


def canonicalize_file(path, contract_name=None, target=None, stores=()):
    """Canonicalize an Ode 2.0 `.ode` source file or Accord `.acc` contract file."""
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    if re.search(r"(?m)^executable\s*\{", text):
        res = canonicalize_exec(text)
        check_acc_filename(path, res["contract_id"])
        return res
    if path.endswith(".acc") or re.search(r"(?m)^contract\b", text):
        res = canonicalize(text, contract_name=contract_name)
        check_acc_filename(path, res["contract_id"])
        return res
    return canonicalize_ode(text, fn_name=contract_name, target=target, src=path, stores=stores)


@functools.lru_cache(maxsize=1024)
def contract_id(contract):
    """The ID of a contract, of a function or of a program, from the bytes of its text: their hash. The text has to be in canonical form. With
    names that somebody chose, one contract would have as many IDs as there are names."""
    try:
        text = contract.decode("utf-8")
        form = (canonicalize_exec if re.search(r"(?m)^executable\s*\{", text) else canonicalize)(text)
    except Exception as exc:                # whatever a text from anywhere does to the parser, it has no ID then
        raise ValueError(f"not a contract: {exc}") from exc
    if form["canonical"] != text:
        raise ValueError(f"this contract is not in canonical form, so the hash of its text is not its ID. Its canonical form, which `ode canon FILE` prints, has the ID {form['contract_id']}")
    return form["contract_id"]


def render_with_glossary(canonical_text, glossary):
    """Scope-aware AST renaming of canonical identifiers (`C0`, `f0`, `f0.a0`, `a0`, ...) using a reader glossary."""
    if not glossary:
        return canonical_text
    from ode2_parse import KEYWORDS
    is_exec = bool(re.search(r"(?m)^executable\s*\{", canonical_text))
    try:
        if is_exec:
            consts, spec_fns, cd = _parse_exec_acc_ast(canonical_text)
        else:
            consts, spec_fns, contracts = _parse_acc_ast(canonical_text)
            if len(contracts) != 1:
                return canonical_text
            cd = next(iter(contracts.values()))
    except ValueError:
        return canonical_text

    reserved = set(BUILTINS) | set(KEYWORDS) | {"result", "stdin", "stdout"}
    valid = lambda v: isinstance(v, str) and bool(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", v)) and v not in reserved

    top_all = (*consts.keys(), *spec_fns.keys())
    top_map = {}
    top_used = set(reserved) | set(top_all)
    for k in top_all:
        v = glossary.get(k)
        if valid(v) and (v == k or v not in top_used):
            top_map[k] = v
            top_used.add(v)

    blocks = []
    for nm, cdecl in consts.items():
        blocks.append(_format_decl_ode2(cdecl, new_name=top_map.get(nm, nm), top_map=top_map))
    for nm, sf in spec_fns.items():
        p_used = set(top_used) | {p.name for p in sf.params}
        p_map = {}
        new_params = []
        for p in sf.params:
            cand = glossary.get(f"{nm}.{p.name}")
            pnm = cand if (valid(cand) and (cand == p.name or cand not in p_used)) else p.name
            p_used.add(pnm)
            p_map[p.name] = pnm
            new_params.append(Param(name=pnm, ty=_rename_ast_names(p.ty, {**top_map, **p_map}, frozenset()), comptime=p.comptime, storage=p.storage, line=p.line))
        merged = {**top_map, **p_map}
        sf2 = SpecFnDecl(
            name=top_map.get(nm, nm), idx_params=sf.idx_params, params=new_params,
            ret_ty=_rename_ast_names(sf.ret_ty, merged, frozenset()),
            decreases=_rename_ast_names(sf.decreases, merged, frozenset()),
            body=_rename_block(sf.body, merged, frozenset()),
            line=sf.line,
        )
        blocks.append(_format_decl_ode2(sf2, new_name=sf2.name, top_map={}))

    c_used = set(top_used) | {p.name for p in cd.params}
    c_map = {}
    new_cparams = []
    for p in cd.params:
        cand = glossary.get(p.name)
        pnm = cand if (valid(cand) and (cand == p.name or cand not in c_used)) else p.name
        c_used.add(pnm)
        c_map[p.name] = pnm
        new_cparams.append(Param(name=pnm, ty=_rename_ast_names(p.ty, {**top_map, **c_map}, frozenset()), comptime=p.comptime, storage=p.storage, line=p.line))
    c_merged = {**top_map, **c_map}
    cd2 = ContractDecl(
        name=None, params=new_cparams,
        ret=_rename_ast_names(cd.ret, c_merged, frozenset()),
        contracts=[
            ContractClause(
                kind=cl.kind,
                items=(list(cl.items) if cl.kind == "needs" else [_rename_ast_names(e, c_merged, frozenset()) for e in cl.items]),
                line=cl.line,
            )
            for cl in cd.contracts
        ],
        calling=cd.calling, line=cd.line,
    )
    blk_s = _format_decl_ode2(cd2, new_name=None, top_map={})
    if is_exec:
        blk_s = blk_s.replace("contract () {", "executable {", 1)
    blocks.append(blk_s)
    return "\n\n".join(blocks) + "\n"


def _rename_ast_names(node, top_map, bound=frozenset()):
    if node is None:
        return None
    if isinstance(node, IdentExpr):
        if node.name not in bound and node.name in top_map:
            return IdentExpr(name=top_map[node.name], line=node.line)
        return node
    if isinstance(node, CallExpr):
        # A helper's parameters bind value uses, not definition calls.
        scope = frozenset() if isinstance(node.callee, IdentExpr) else bound
        return CallExpr(callee=_rename_ast_names(node.callee, top_map, scope),
                        args=[_rename_ast_names(a, top_map, bound) for a in node.args], line=node.line)
    if isinstance(node, BinExpr):
        return BinExpr(op=node.op, lhs=_rename_ast_names(node.lhs, top_map, bound), rhs=_rename_ast_names(node.rhs, top_map, bound), line=node.line)
    if isinstance(node, UnaryExpr):
        return UnaryExpr(op=node.op, expr=_rename_ast_names(node.expr, top_map, bound), line=node.line)
    if isinstance(node, FieldExpr):
        return FieldExpr(base=_rename_ast_names(node.base, top_map, bound), field=node.field, line=node.line)
    if isinstance(node, IndexExpr):
        return IndexExpr(base=_rename_ast_names(node.base, top_map, bound), idx=_rename_ast_names(node.idx, top_map, bound), line=node.line)
    if isinstance(node, SliceExpr):
        return SliceExpr(base=_rename_ast_names(node.base, top_map, bound), lo=_rename_ast_names(node.lo, top_map, bound), hi=_rename_ast_names(node.hi, top_map, bound), line=node.line)
    if isinstance(node, IfExpr):
        eb = _rename_ast_names(node.else_blk, top_map, bound) if isinstance(node.else_blk, IfExpr) else _rename_block(node.else_blk, top_map, bound)
        return IfExpr(cond=_rename_ast_names(node.cond, top_map, bound), then_blk=_rename_block(node.then_blk, top_map, bound), else_blk=eb, line=node.line)
    if isinstance(node, CompExpr):
        return CompExpr(body=_rename_ast_names(node.body, top_map, bound | {node.var}), var=node.var, lo=_rename_ast_names(node.lo, top_map, bound), hi=_rename_ast_names(node.hi, top_map, bound), line=node.line)
    if isinstance(node, ListExpr):
        return ListExpr(elems=[_rename_ast_names(x, top_map, bound) for x in node.elems], line=node.line)
    if isinstance(node, WithExpr):
        return WithExpr(
            base=_rename_ast_names(node.base, top_map, bound),
            puts=[(_rename_ast_names(k, top_map, bound), _rename_ast_names(v, top_map, bound)) for k, v in node.puts],
            line=node.line,
        )
    if isinstance(node, OldExpr):
        return OldExpr(expr=_rename_ast_names(node.expr, top_map, bound), line=node.line)
    if isinstance(node, RefExpr):
        return RefExpr(mode=node.mode, expr=_rename_ast_names(node.expr, top_map, bound), line=node.line)
    if isinstance(node, TypeRef):
        return TypeRef(base=_rename_ast_names(node.base, top_map, bound), trace=node.trace, align=node.align, line=node.line)
    if isinstance(node, IntType):
        return IntType(name=node.name, lo=_rename_ast_names(node.lo, top_map, bound), hi=_rename_ast_names(node.hi, top_map, bound), inclusive=node.inclusive, line=node.line)
    if isinstance(node, ArrayType):
        return ArrayType(elem=_rename_ast_names(node.elem, top_map, bound), length=_rename_ast_names(node.length, top_map, bound), line=node.line)
    if isinstance(node, SliceType):
        return SliceType(elem=_rename_ast_names(node.elem, top_map, bound), line=node.line)
    if isinstance(node, RefType):
        return RefType(mode=node.mode, inner=_rename_ast_names(node.inner, top_map, bound), line=node.line)
    if isinstance(node, PredType):
        return PredType(var=node.var, base=_rename_ast_names(node.base, top_map, bound), pred=_rename_ast_names(node.pred, top_map, bound | {node.var}), line=node.line)
    return node


def _rename_block(blk, top_map, bound):
    cur = set(bound)
    stmts = []
    for st in blk.stmts:
        if isinstance(st, LetStmt):
            stmts.append(LetStmt(name=st.name, ty=_rename_ast_names(st.ty, top_map, cur), expr=_rename_ast_names(st.expr, top_map, cur), line=st.line))
            cur.add(st.name)
        elif isinstance(st, ExprStmt):
            stmts.append(ExprStmt(expr=_rename_ast_names(st.expr, top_map, cur), line=st.line))
    return Block(stmts=stmts, tail_expr=_rename_ast_names(blk.tail_expr, top_map, cur), line=blk.line)


def _format_decl_ode2(it, new_name=None, top_map=None):
    top_map = top_map or {}
    if isinstance(it, ConstDecl):
        nm = new_name or top_map.get(it.name, it.name)
        return f"const {nm}: {format_type(_rename_ast_names(it.ty, top_map))} = {format_expr(_rename_ast_names(it.expr, top_map))}"
    if isinstance(it, SpecFnDecl):
        nm = new_name or top_map.get(it.name, it.name)
        bound = {p.name for p in it.params}
        ps = ", ".join(f"{p.name}: {format_type(_rename_ast_names(p.ty, top_map, bound))}" for p in it.params)
        rt = format_type(_rename_ast_names(it.ret_ty, top_map, bound))
        lines = [f"spec fn {nm}({ps}) -> {rt}"]
        if it.decreases is not None:
            lines.append(f"    decreases {format_expr(_rename_ast_names(it.decreases, top_map, bound))}")
        blk = _rename_block(it.body, top_map, bound)
        lines.append("{")
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                ts = f": {format_type(st.ty)}" if st.ty is not None else ""
                lines.append(f"    let {st.name}{ts} = {format_expr(st.expr)}")
            elif isinstance(st, ExprStmt):
                lines.append(f"    {format_expr(st.expr)}")
        if blk.tail_expr is not None:
            lines.append(f"    {format_expr(blk.tail_expr)}")
        lines.append("}")
        return "\n".join(lines)
    if isinstance(it, ContractDecl):
        nm = new_name if new_name is not None else it.name
        bound = {p.name for p in it.params}
        ps = ", ".join(format_param(p.name, _rename_ast_names(p.ty, top_map, bound)) for p in it.params)
        ret_s = ""
        if it.ret is not None:
            rty = format_type(_rename_ast_names(it.ret, top_map, bound))
            ret_s = f" -> {rty}"
        lines = [f"contract {nm}({ps}){ret_s} {{" if nm else f"contract ({ps}){ret_s} {{"]
        for cl in it.contracts:
            if cl.kind in ("requires", "ensures", "reveal"):
                for e in cl.items:
                    lines.append(f"    {cl.kind} {format_expr(_rename_ast_names(e, top_map, bound))}")
            elif cl.kind == "decreases":
                lines.append(f"    decreases {format_expr(_rename_ast_names(cl.items[0], top_map, bound))}")
            elif cl.kind == "stack":
                lines.append(f"    stack({format_expr(_rename_ast_names(cl.items[0], top_map, bound))})")
            elif cl.kind == "needs":
                lines.append(f"    needs({', '.join(cl.items)})")
        if it.calling is not None:
            cc = it.calling
            lines.append("    calling {")
            if cc.args:
                aparts = [f"{a[0]} = {a[1]}" if isinstance(a, tuple) else a for a in cc.args]
                lines.append(f"        args({', '.join(aparts)})")
            if cc.ret:
                lines.append(f"        ret({', '.join(cc.ret)})")
            if cc.preserves is not None:
                lines.append(f"        preserves({', '.join(cc.preserves)})")
            if cc.preserves_vec:
                lines.append(f"        preserves_vec({', '.join(cc.preserves_vec)})")
            lines.append("    }")
        lines.append("}")
        return "\n".join(lines)
    raise ValueError(f"cannot format `{type(it).__name__}` in helper spec")


def _collect_idents_in_node(node, out):
    if node is None:
        return
    if isinstance(node, IdentExpr):
        out.add(node.name)
    elif isinstance(node, ConstDecl):
        _collect_idents_in_node(node.expr, out)
    elif isinstance(node, SpecFnDecl):
        _collect_idents_in_node(node.decreases, out)
        _collect_idents_in_node(node.body, out)
    elif isinstance(node, ContractDecl):
        for cl in node.contracts:
            if cl.kind in ("requires", "ensures", "reveal", "decreases", "stack"):
                for e in cl.items: _collect_idents_in_node(e, out)
    elif isinstance(node, Block):
        for st in node.stmts:
            if isinstance(st, LetStmt): _collect_idents_in_node(st.expr, out)
            elif isinstance(st, ExprStmt): _collect_idents_in_node(st.expr, out)
        _collect_idents_in_node(node.tail_expr, out)
    elif isinstance(node, BinExpr):
        _collect_idents_in_node(node.lhs, out); _collect_idents_in_node(node.rhs, out)
    elif isinstance(node, UnaryExpr):
        _collect_idents_in_node(node.expr, out)
    elif isinstance(node, CallExpr):
        _collect_idents_in_node(node.callee, out)
        for a in node.args: _collect_idents_in_node(a, out)
    elif isinstance(node, FieldExpr):
        _collect_idents_in_node(node.base, out)
    elif isinstance(node, IndexExpr):
        _collect_idents_in_node(node.base, out); _collect_idents_in_node(node.idx, out)
    elif isinstance(node, SliceExpr):
        _collect_idents_in_node(node.base, out); _collect_idents_in_node(node.lo, out); _collect_idents_in_node(node.hi, out)
    elif isinstance(node, IfExpr):
        _collect_idents_in_node(node.cond, out); _collect_idents_in_node(node.then_blk, out); _collect_idents_in_node(node.else_blk, out)
    elif isinstance(node, CompExpr):
        _collect_idents_in_node(node.body, out); _collect_idents_in_node(node.lo, out); _collect_idents_in_node(node.hi, out)
    elif isinstance(node, ListExpr):
        for x in node.elems: _collect_idents_in_node(x, out)
    elif isinstance(node, WithExpr):
        _collect_idents_in_node(node.base, out)
        for k, v in node.puts:
            _collect_idents_in_node(k, out); _collect_idents_in_node(v, out)
    elif isinstance(node, (OldExpr, RefExpr)):
        _collect_idents_in_node(node.expr, out)


def build_helper_spec(full_spec_text, exported_cname, helper_rename_map, canon, extra_place_texts=()):
    """Build the pure Ode 2.0 helper Accord block stored in `.accord.proof` beside `.accord`."""
    top_map = dict(canon.get("alias_map") or {})
    for can, orig in canon["glossary"].items():
        if can != "contract" and "." not in can and can[0] in ("C", "f"):
            top_map.setdefault(orig, can)
    in_acc = set(top_map.keys())
    acc_ident_set = {t.val for t in tokenize(canon["canonical"]) if t.kind == "IDENT"} | {canon["symbol"]}

    consts, spec_fns, contracts = _parse_acc_ast(full_spec_text)
    decl_by_name = {}
    for nm, cd in consts.items():
        if nm not in in_acc:
            decl_by_name[nm] = cd
    for nm, sf in spec_fns.items():
        if nm not in in_acc:
            decl_by_name[nm] = sf

    reachable = set()
    work = []
    for hnm in helper_rename_map:
        if hnm in contracts:
            ids = set()
            _collect_idents_in_node(contracts[hnm], ids)
            for nm in ids:
                if nm in decl_by_name and nm not in reachable:
                    reachable.add(nm)
                    work.append(nm)
    for pl_txt in (extra_place_texts or ()):
        if not pl_txt:
            continue
        for tok, call in place_references(pl_txt):
            if (call or tok in consts) and tok in decl_by_name and tok not in reachable:
                reachable.add(tok)
                work.append(tok)
    while work:
        cur = work.pop()
        ids = set()
        _collect_idents_in_node(decl_by_name[cur], ids)
        for nm in ids:
            if nm in decl_by_name and nm not in reachable:
                reachable.add(nm)
                work.append(nm)

    hd_idx = 0
    for nm in sorted(reachable):
        if nm in acc_ident_set:
            while f"hd{hd_idx}" in acc_ident_set or f"hd{hd_idx}" in top_map.values():
                hd_idx += 1
            top_map[nm] = f"hd{hd_idx}"
            hd_idx += 1

    blocks = []
    for nm, cd in consts.items():
        if nm in reachable:
            blocks.append(_format_decl_ode2(cd, top_map=top_map))
    for nm, sf in spec_fns.items():
        if nm in reachable:
            blocks.append(_format_decl_ode2(sf, top_map=top_map))
    for nm, kdecl in contracts.items():
        if nm == exported_cname or nm not in helper_rename_map:
            continue
        blocks.append(_format_decl_ode2(kdecl, new_name=helper_rename_map[nm], top_map=top_map))
    return "\n\n".join(blocks) + ("\n" if blocks else ""), dict(top_map)


def _place_field(line):
    """A clause taken apart: its tag, its operands, and what comes after them: of an array, the words `all` and `quiet`, which are no names."""
    return re.fullmatch(r'(\s*(?:fact|decreases|drop)\s+)(.*)(\n?)', line) or re.fullmatch(r'(\s*array\s+)(.*?=\s*\S.*?)((?:\s+all)?(?:\s+quiet)?\s*)', line)


_OPERAND = re.compile(r'(?<![.\w])([A-Za-z_]\w*)(\s*\()?')


_BINDING = re.compile(r'^(\s*(?:name|slot)\s+)(\w+)(\s*=.*)$')


def _place_sites(text):
    for block in re.split(r'(?m)(?=^(?:place|check) \+)', text):
        lines = block.splitlines(keepends=True)
        yield lines, dict.fromkeys(m[2] for line in lines if (m := _BINDING.match(line)))


def place_references(text):
    """Free references in source expressions, in the same scopes as remap_places."""
    for lines, local in _place_sites(text):
        for line in lines:
            if field := _place_field(line):
                for word, call in _OPERAND.findall(field[2]):
                    if call or word not in local:
                        yield word, bool(call)


def remap_places(text, definitions, names):
    """Rename the operands of place clauses, not their tags or machine bindings.

    `array out[f .. i] = f(f) all` has four value uses and one definition use: the words `all` and `quiet` at its end are no names.
    A name given to a register or slot belongs to this site alone.
    """
    if not text:
        return text
    reserved = set(names) | set(names.values())

    def site(lines, local):
        fresh = 0
        for name in local:
            if name not in reserved:
                local[name] = name
                continue
            while f'ode_p{fresh}' in reserved or f'ode_p{fresh}' in local:
                fresh += 1
            local[name] = f'ode_p{fresh}'
            fresh += 1

        def replace(m):
            word = m[1]
            if m[2]:
                return definitions.get(word, word) + m[2]
            return local.get(word, names.get(word, word))

        for line in lines:
            if _BINDING.match(line):
                yield _BINDING.sub(lambda m: m[1] + local[m[2]] + m[3], line)
            elif m := _place_field(line):
                yield m[1] + _OPERAND.sub(replace, m[2]) + m[3]
            else:
                yield line

    return ''.join(line for lines, local in _place_sites(text) for line in site(lines, local))


def remap_proof_expr(line, top_map, names):
    """Rename whole atoms, independent of the spacing in the expression."""
    if "(" not in line:
        return line

    def replace(m):
        prefix, kind, word = m.groups()
        if kind == 'name':
            return prefix + names.get(word, word)
        head, dot, tail = word.partition('.')
        return prefix + top_map.get(word, top_map.get(head, head) + dot + tail)

    return re.sub(r'(\( *(call|name) +)([^ ()]+)', replace, line)


def remap_proof_field(line, top_map, names):
    """In proof records an array that a clause is about sits outside the expression, as do those that a place drops."""
    if names and (m := re.match(r' *(?:array +[^ ]+|drop_array .*)', line)):
        tag, runs = re.match(r'( *[^ ]+)(.*)', m[0]).groups()
        line = tag + re.sub(r'[^ ]+', lambda m: names.get(m[0], m[0]), runs) + line[m.end():]
    return remap_proof_expr(line, top_map, names)


def remap_proof_lines(lines, fn_rename_map, top_map, export, params):
    """Rename symbols in validated records after canonicalizing the contract."""
    names = {}
    for line in lines:
        header = re.fullmatch(r' *for +([^ ]+) *', line)
        if header:
            symbol = header.group(1)
            names = params if symbol == export else {}
            yield 'for ' + fn_rename_map.get(symbol, symbol)
        else:
            yield remap_proof_field(line, top_map, names)
