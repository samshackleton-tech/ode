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
    parse_ocl, tokenize, Ode2ParseErr, NAMELESS as _SENTINEL,
    ConstDecl, SpecFnDecl, ContractDecl,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType,
    Block, LetStmt, ExprStmt,
    IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, WithExpr, RefExpr, OldExpr,
)
from ode2_ocl import format_type, format_param, format_expr
from ode2_proto import eval_const_int
from ode2_type import Ode2TypeErr, promised_part, settle_array_parts

B32_RE = re.compile(r"^[a-z2-7]{52}$")
HASH_ACC_RE = re.compile(r"^([a-z2-7]{52})\.acc$")

BUILTINS = frozenset({
    "len", "word", "words", "bytes_of", "le_bytes", "counter", "lo", "hi", "bits",
    "u8", "u16", "u32", "u64", "select", "rotl", "rotr", "aligned", "disjoint",
    "min", "max", "abs", "true", "false", "result",
})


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


_READ = {}              # the files that were read: {(path, time, size): (hash, bytes)}


def files_by_hash(ending, dirs):
    """The files in these folders that have this ending, by hash: {hash: (path, bytes)}. A folder only offers files: what they are
    called says nothing. Of two that are the same, it is that of the first folder."""
    found = {}
    for d in dirs:
        for name in sorted(os.listdir(d)) if os.path.isdir(d) else ():
            path = os.path.join(d, name)
            if not name.endswith(ending) or not os.path.isfile(path):
                continue
            st = os.stat(path)
            key = path, st.st_mtime_ns, st.st_size
            if key not in _READ:
                with open(path, "rb") as f:
                    data = f.read()
                if len(_READ) >= 4096:
                    _READ.clear()
                _READ[key] = blake3_b32(data), data
            h, data = _READ[key]
            found.setdefault(h, (path, data))
    return found


def nearest(there, wanted):
    """What files there are, for a message: those first whose hash begins like the one that was wanted, in case it was copied badly."""
    near = sorted(there, key=lambda h: -len(os.path.commonprefix([h, wanted])))
    return ("There are: " + "; ".join(f"{os.path.basename(there[h][0])} = {h}" for h in near[:8]) + (f"; and {len(near) - 8} more" if len(near) > 8 else "")) if near else "There is none"


def contracts_by_id(ids, dirs):
    """The texts of these contracts: {name of a function that keeps it: text}, from the files that some folders offer."""
    dirs = list(dict.fromkeys(os.path.abspath(d) for d in dirs))
    there = files_by_hash(".acc", dirs)
    for i in ids:
        if i not in there:
            what = f"no file in [{', '.join(dirs)}] has the contract {i}" if B32_RE.fullmatch(i) else f"a contract is named by its ID, 52 characters that `ode canon FILE` prints, and not by `{i}`"
            raise ValueError(f"{what}. {nearest(there, i)}")
        try:
            contract_id(there[i][1])
        except ValueError as exc:
            raise ValueError(f"{there[i][0]}: {exc}") from None
    return {accord_symbol(i): there[i][1] for i in ids}


def accord_symbol(contract_id):
    if not B32_RE.fullmatch(contract_id):
        raise ValueError(f"invalid contract ID {contract_id!r}")
    return f"accord_{contract_id}"


def bind_symbol(ocl_text, symbol):
    """Bind a nameless canonical Ode 2.0 `.acc` contract (`contract (`) to a concrete symbol."""
    m = re.search(r"(?m)^contract\s*\(", ocl_text)
    if not m:
        raise ValueError("canonical `.acc` contract must contain a nameless `contract (` block")
    return ocl_text[:m.start()] + f"contract {symbol}(" + ocl_text[m.end():]


# ---------------------------------------------------------------------------
# Pure Ode 2.0 `.acc` Canonicalizer (zero pre-2.0 syntax accepted or emitted)
# ---------------------------------------------------------------------------

def _parse_ocl_ast(text, src="<ocl>"):
    try:
        ast = parse_ocl(text, src=src)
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


class _Canon2:
    def __init__(self, consts, spec_fns, contracts):
        self.consts = consts
        self.spec_fns = spec_fns
        self.contracts = contracts
        self.const_map = {}
        self.fn_map = {}
        self.emitted_consts = []
        self.emitted_fns = []
        self.glossary = {}

    def use_const(self, nm):
        if nm in self.const_map:
            return self.const_map[nm]
        cn = f"C{len(self.const_map)}"
        self.const_map[nm] = cn
        self.glossary[cn] = nm
        cd = self.consts[nm]
        e2 = self.rw_expr(cd.expr, {}, [0])
        ty2 = self.rw_type(cd.ty, {}, [0])
        self.emitted_consts.append(f"const {cn}: {format_type(ty2)} = {format_expr(e2)}")
        return cn

    def use_fn(self, nm):
        if nm in self.fn_map:
            return self.fn_map[nm]
        cf = f"f{len(self.fn_map)}"
        self.fn_map[nm] = cf
        self.glossary[cf] = nm
        sf = self.spec_fns[nm]
        env = {}
        cparams = []
        for idx, p in enumerate(sf.params):
            ap = f"a{idx}"
            env[p.name] = ap
            self.glossary[f"{cf}.{ap}"] = p.name
            cparams.append(f"{ap}: {format_type(self.rw_type(p.ty, env, [0]))}")
        cret = format_type(self.rw_type(sf.ret_ty, env, [0]))
        vcount = [0]
        creqs = sorted(format_expr(self.rw_expr(r, env, vcount)) for r in sf.requires)
        cdec = format_expr(self.rw_expr(sf.decreases, env, vcount)) if sf.decreases is not None else None
        cbody = self.rw_block(sf.body, env, vcount)
        lines = [f"spec fn {cf}({', '.join(cparams)}) -> {cret}"]
        for rq in creqs:
            lines.append(f"    requires {rq}")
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
        self.emitted_fns.append("\n".join(lines))
        return cf

    def rw_type(self, ty, env, vcount):
        if ty is None:
            return None
        if isinstance(ty, TypeRef):
            return TypeRef(base=self.rw_type(ty.base, env, vcount), trace=ty.trace, align=ty.align, line=ty.line)
        if isinstance(ty, PrimType):
            return ty
        if isinstance(ty, IntType):
            return IntType(
                name=ty.name,
                lo=self.rw_expr(ty.lo, env, vcount) if ty.lo is not None else None,
                hi=self.rw_expr(ty.hi, env, vcount) if ty.hi is not None else None,
                inclusive=ty.inclusive, line=ty.line,
            )
        if isinstance(ty, ArrayType):
            return ArrayType(elem=self.rw_type(ty.elem, env, vcount), length=self.rw_expr(ty.length, env, vcount), line=ty.line)
        if isinstance(ty, SliceType):
            return SliceType(elem=self.rw_type(ty.elem, env, vcount), line=ty.line)
        if isinstance(ty, RefType):
            return RefType(
                mode=ty.mode, inner=self.rw_type(ty.inner, env, vcount),
                exit_type=self.rw_type(ty.exit_type, env, vcount) if ty.exit_type is not None else None,
                line=ty.line,
            )
        if isinstance(ty, PredType):
            vn = f"v{vcount[0]}"
            vcount[0] += 1
            sub = dict(env); sub[ty.var] = vn
            return PredType(var=vn, base=self.rw_type(ty.base, env, vcount), pred=self.rw_expr(ty.pred, sub, vcount), line=ty.line)
        if isinstance(ty, NamedType):
            return NamedType(name=ty.name, idx_args=[self.rw_expr(a, env, vcount) for a in ty.idx_args], line=ty.line)
        return ty

    def rw_expr(self, e, env, vcount):
        if e is None:
            return None
        if isinstance(e, (IntLit, BoolLit)):
            return e
        if isinstance(e, IdentExpr):
            if e.name in env:
                return IdentExpr(name=env[e.name], line=e.line)
            if e.name in self.consts:
                return IdentExpr(name=self.use_const(e.name), line=e.line)
            if e.name in self.spec_fns:
                return IdentExpr(name=self.use_fn(e.name), line=e.line)
            if e.name in BUILTINS:
                return e
            raise ValueError(f"unknown identifier `{e.name}` while canonicalizing Ode 2.0 `.acc`")
        if isinstance(e, UnaryExpr):
            return UnaryExpr(op=e.op, expr=self.rw_expr(e.expr, env, vcount), line=e.line)
        if isinstance(e, BinExpr):
            return BinExpr(op=e.op, lhs=self.rw_expr(e.lhs, env, vcount), rhs=self.rw_expr(e.rhs, env, vcount), line=e.line)
        if isinstance(e, FieldExpr):
            return FieldExpr(base=self.rw_expr(e.base, env, vcount), field=e.field, line=e.line)
        if isinstance(e, IndexExpr):
            return IndexExpr(base=self.rw_expr(e.base, env, vcount), idx=self.rw_expr(e.idx, env, vcount), line=e.line)
        if isinstance(e, SliceExpr):
            return SliceExpr(base=self.rw_expr(e.base, env, vcount), lo=self.rw_expr(e.lo, env, vcount), hi=self.rw_expr(e.hi, env, vcount), line=e.line)
        if isinstance(e, CallExpr):
            if isinstance(e.callee, IdentExpr):
                nm = e.callee.name
                if nm in self.spec_fns:
                    count = len(self.spec_fns[nm].params)
                    if len(e.args) != count:
                        raise ValueError(f'line {e.line}: spec fn `{nm}` expects {count} argument(s), got {len(e.args)}')
                    cn = self.use_fn(nm)
                elif nm in BUILTINS:
                    cn = nm
                else:
                    raise ValueError(f"unknown function `{nm}` while canonicalizing Ode 2.0 `.acc`")
                return CallExpr(callee=IdentExpr(name=cn, line=e.callee.line), args=[self.rw_expr(a, env, vcount) for a in e.args], line=e.line)
            return CallExpr(callee=self.rw_expr(e.callee, env, vcount), args=[self.rw_expr(a, env, vcount) for a in e.args], line=e.line)
        if isinstance(e, IfExpr):
            eb = self.rw_expr(e.else_blk, env, vcount) if isinstance(e.else_blk, IfExpr) else self.rw_block(e.else_blk, env, vcount)
            return IfExpr(cond=self.rw_expr(e.cond, env, vcount), then_blk=self.rw_block(e.then_blk, env, vcount), else_blk=eb, line=e.line)
        if isinstance(e, CompExpr):
            lo2 = self.rw_expr(e.lo, env, vcount)
            hi2 = self.rw_expr(e.hi, env, vcount)
            vn = f"v{vcount[0]}"
            vcount[0] += 1
            sub = dict(env); sub[e.var] = vn
            return CompExpr(body=self.rw_expr(e.body, sub, vcount), var=vn, lo=lo2, hi=hi2, line=e.line)
        if isinstance(e, ListExpr):
            return ListExpr(elems=[self.rw_expr(x, env, vcount) for x in e.elems], line=e.line)
        if isinstance(e, WithExpr):
            return WithExpr(
                base=self.rw_expr(e.base, env, vcount),
                puts=[(self.rw_expr(k, env, vcount), self.rw_expr(v, env, vcount)) for k, v in e.puts],
                line=e.line,
            )
        if isinstance(e, OldExpr):
            return OldExpr(expr=self.rw_expr(e.expr, env, vcount), line=e.line)
        if isinstance(e, RefExpr):
            return RefExpr(mode=e.mode, expr=self.rw_expr(e.expr, env, vcount), line=e.line)
        raise ValueError(f"unsupported expression `{type(e).__name__}` in Ode 2.0 `.acc`")

    def rw_block(self, blk, env, vcount):
        cur = dict(env)
        out = []
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                val2 = self.rw_expr(st.expr, cur, vcount)
                ty2 = self.rw_type(st.ty, cur, vcount) if st.ty is not None else None
                vn = f"v{vcount[0]}"
                vcount[0] += 1
                cur[st.name] = vn
                out.append(LetStmt(name=vn, ty=ty2, expr=val2, line=st.line))
            elif isinstance(st, ExprStmt):
                out.append(ExprStmt(expr=self.rw_expr(st.expr, cur, vcount), line=st.line))
        tail2 = self.rw_expr(blk.tail_expr, cur, vcount) if blk.tail_expr is not None else None
        return Block(stmts=out, tail_expr=tail2, line=blk.line)

    def canonical_contract(self, cname):
        cd = self.contracts[cname]
        if cname != _SENTINEL:
            self.glossary["contract"] = cname
        env = {}
        cparams = []
        vcount = [0]
        for idx, p in enumerate(cd.params):
            ap = f"a{idx}"
            env[p.name] = ap
            self.glossary[ap] = p.name
            cparams.append(format_param(ap, self.rw_type(p.ty, env, vcount)))
        ret_s = ""
        if cd.ret is not None:
            rty = format_type(self.rw_type(cd.ret.ty, env, vcount))
            if cd.ret.name is not None:
                env[cd.ret.name] = "result"
            ret_s = f" -> {rty}"

        reqs, ensures, reveals, needs = [], [], [], []
        dec_s, stack_s = None, None
        for cl in cd.contracts:
            if cl.kind == "requires":
                for e in cl.items: reqs.append(format_expr(self.rw_expr(e, env, vcount)))
            elif cl.kind == "ensures":
                for e in cl.items:
                    e2 = self.rw_expr(e, env, vcount)
                    said, part = format_expr(e2), promised_part(e2)
                    # the parts of an array stand in its order, the other clauses in that of their text
                    ensures.append((*part[:2], said) if part else (said, 0, said))
            elif cl.kind == "reveal":
                for e in cl.items: reveals.append(format_expr(self.rw_expr(e, env, vcount)))
            elif cl.kind == "needs":
                needs.extend(cl.items)
            elif cl.kind == "decreases":
                dec_s = format_expr(self.rw_expr(cl.items[0], env, vcount))
            elif cl.kind == "stack":
                stack_s = format_expr(self.rw_expr(cl.items[0], env, vcount))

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
        vcount = [0]
        reqs, ensures, needs = [], [], []
        stack_s = None
        for cl in cd.contracts:
            if cl.kind == "requires":
                for e in cl.items: reqs.append(format_expr(self.rw_expr(e, env, vcount)))
            elif cl.kind == "ensures":
                for e in cl.items: ensures.append(format_expr(self.rw_expr(e, env, vcount)))
            elif cl.kind == "needs":
                needs.extend(cl.items)
            elif cl.kind == "stack":
                stack_s = format_expr(self.rw_expr(cl.items[0], env, vcount))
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


def _parse_exec_ocl_ast(ocl_text):
    """Parse an `executable { ... }` Accord `.acc` text by temporarily rewriting the
    `executable {` header into a nameless contract so `parse_ocl` parses every clause."""
    m = re.search(r"(?m)^executable\s*\{", ocl_text)
    if not m:
        raise ValueError("expected an `executable { ... }` block")
    rewritten = ocl_text[:m.start()] + "contract () {" + ocl_text[m.end():]
    consts, spec_fns, contracts = _parse_ocl_ast(rewritten)
    if len(contracts) != 1:
        raise ValueError(f"expected 1 `executable` block, found {len(contracts)}")
    return consts, spec_fns, next(iter(contracts.values()))


def canonicalize_exec(ocl_text):
    """Canonicalize an `executable { ... }` Accord `.acc` contract to deterministic UTF-8 + BLAKE3 ID."""
    consts, spec_fns, cd = _parse_exec_ocl_ast(ocl_text)
    c1 = _Canon2(consts, spec_fns, {})
    canon_text = c1.canonical_exec(cd)
    glossary = dict(c1.glossary)
    for _ in range(3):
        c2s, f2s, cd2 = _parse_exec_ocl_ast(canon_text)
        c_next = _Canon2(c2s, f2s, {})
        next_text = c_next.canonical_exec(cd2)
        if next_text == canon_text:
            break
        glossary = {nk: glossary.get(mk, mk) for nk, mk in c_next.glossary.items()}
        canon_text = next_text
    cid = blake3_b32(canon_text.encode("utf-8"))
    return {
        "canonical": canon_text,
        "contract_id": cid,
        "symbol": accord_symbol(cid),
        "glossary": glossary,
    }


def exec_contract_from_lib(lib_acc_text, *, max_stdin=None, stack=None):
    """Derive a canonical `executable { ... }` `.acc` contract directly from a filter library `.acc`
    contract of shape `contract (out a0: [K]u8, a1: []u8) { requires a1.len <= M; ensures a0 == E(a1); stack(L) }`."""
    lib = canonicalize(lib_acc_text)
    consts, spec_fns, contracts = _parse_ocl_ast(lib["canonical"])
    cd = next(iter(contracts.values()))
    if len(cd.params) != 2:
        raise ValueError(f"--to-exec requires a 2-parameter filter library `(out dst: [K]u8, inp: []u8)`, got {len(cd.params)} params")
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
    lib_max, lib_stack, ens_rhs, needs = None, 0, None, []
    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in cl.items:
                if (isinstance(e, BinExpr) and e.op == "<="
                        and isinstance(e.lhs, FieldExpr) and e.lhs.field == "len"
                        and isinstance(e.lhs.base, IdentExpr) and e.lhs.base.name == p1.name
                        and isinstance(e.rhs, IntLit)):
                    lib_max = e.rhs.value
        elif cl.kind == "ensures":
            for e in cl.items:
                if (isinstance(e, BinExpr) and e.op == "=="
                        and isinstance(e.lhs, IdentExpr) and e.lhs.name == p0.name):
                    ens_rhs = e.rhs
        elif cl.kind == "needs":
            needs.extend(cl.items)
        elif cl.kind == "stack" and isinstance(cl.items[0], IntLit):
            lib_stack = cl.items[0].value
    if ens_rhs is None:
        raise ValueError("--to-exec requires an `ensures a0 == ...` clause on the library contract")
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
    rhs_s = format_expr(c.rw_expr(ens_rhs, {p1.name: "stdin"}, [0]))
    body = [f"    requires stdin.len <= {limit}", f"    ensures stdout == {rhs_s}"]
    if needs:
        body.append(f"    needs({', '.join(sorted(set(needs)))})")
    body.append(f"    stack({stack})")
    raw_exec = "\n\n".join(c.emitted_consts + c.emitted_fns + ["\n".join(["executable {"] + body + ["}"])]) + "\n"
    return canonicalize_exec(raw_exec)


def canonicalize(ocl_text, contract_name=None):
    """Canonicalize an Ode 2.0 `.acc` contract to deterministic nameless UTF-8 + 52-char BLAKE3 ID."""
    consts, spec_fns, contracts = _parse_ocl_ast(ocl_text)
    if contract_name is None:
        if len(contracts) != 1:
            raise ValueError(f"expected 1 contract, found {len(contracts)}")
        contract_name = next(iter(contracts))
    elif contract_name not in contracts:
        raise ValueError(f"contract `{contract_name}` not found (have: {', '.join(sorted(contracts))})")

    c1 = _Canon2(consts, spec_fns, contracts)
    canon_text = c1.canonical_contract(contract_name)
    glossary = dict(c1.glossary)
    for _ in range(3):
        c2s, f2s, k2s = _parse_ocl_ast(canon_text)
        c_next = _Canon2(c2s, f2s, k2s)
        next_text = c_next.canonical_contract(_SENTINEL)
        if next_text == canon_text:
            break
        composed = {}
        if "contract" in glossary:
            composed["contract"] = glossary["contract"]
        for nk, mk in c_next.glossary.items():
            composed[nk] = glossary.get(mk, mk)
        glossary = composed
        canon_text = next_text

    cid = blake3_b32(canon_text.encode("utf-8"))
    return {
        "canonical": canon_text,
        "contract_id": cid,
        "symbol": accord_symbol(cid),
        "glossary": glossary,
    }


def canonicalize_ode(ode_text, fn_name=None, target=None, src="<ode>", stores=()):
    """Extract and canonicalize one function's Ode 2.0 `.acc` contract from an `.ode` file."""
    import ode_unified
    parsed = ode_unified.parse_unified(ode_text, src=src, stores=stores)
    if fn_name is None:
        root_fns = parsed.get("root_fns", parsed["fns"])
        if len(root_fns) != 1:
            raise ValueError(f"{src}: expected 1 `fn` when fn_name is omitted, found {len(root_fns)}")
        fn_name = root_fns[0]["name"]
    ocl_text, sym = ode_unified.extract_spec(parsed, target_key=target, fn_name=fn_name, include_calling=False, src=src)
    res = canonicalize(ocl_text, contract_name=sym)
    pretty = parsed.get("pretty_names") or {}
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
    """Cosmetically replace canonical identifiers (`C0`, `f0`, `a0`, ...) using a reader glossary."""
    if not glossary:
        return canonical_text
    from ode2_parse import KEYWORDS
    safe = {}
    used = set(BUILTINS) | set(KEYWORDS)
    for k, v in glossary.items():
        if k == "contract" or "." in k:
            continue
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", v) or v in used:
            continue
        used.add(v)
        safe[k] = v
    if not safe:
        return canonical_text
    pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in sorted(safe, key=len, reverse=True)) + r")\b")
    return pat.sub(lambda m: safe[m.group(1)], canonical_text)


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
        return RefType(mode=node.mode, inner=_rename_ast_names(node.inner, top_map, bound), exit_type=_rename_ast_names(node.exit_type, top_map, bound), line=node.line)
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
        for rq in it.requires:
            lines.append(f"    requires {format_expr(_rename_ast_names(rq, top_map, bound))}")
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
        if it.ret and it.ret.name:
            bound.add(it.ret.name)
        ps = ", ".join(format_param(p.name, _rename_ast_names(p.ty, top_map, bound)) for p in it.params)
        ret_s = ""
        if it.ret is not None:
            rty = format_type(_rename_ast_names(it.ret.ty, top_map, bound))
            ret_s = f" -> ({it.ret.name}: {rty})" if it.ret.name else f" -> {rty}"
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
        for rq in node.requires: _collect_idents_in_node(rq, out)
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
    top_map = {
        orig: can
        for can, orig in canon["glossary"].items()
        if can != "contract" and "." not in can and can[0] in ("C", "f")
    }
    in_ocl = set(top_map.keys())
    ocl_ident_set = {t.val for t in tokenize(canon["canonical"]) if t.kind == "IDENT"} | {canon["symbol"]}

    consts, spec_fns, contracts = _parse_ocl_ast(full_spec_text)
    decl_by_name = {}
    for nm, cd in consts.items():
        if nm not in in_ocl:
            decl_by_name[nm] = cd
    for nm, sf in spec_fns.items():
        if nm not in in_ocl:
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
        if nm in ocl_ident_set:
            while f"hd{hd_idx}" in ocl_ident_set or f"hd{hd_idx}" in top_map.values():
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


_PLACE_FIELD = re.compile(r'^(\s*(?:(?:fact|decreases|wrote|mut)\s+|(?:lane|cell)\s+[^=]+=\s*))(.*)$')
_OPERAND = re.compile(r'(?<![.\w])([A-Za-z_]\w*)(\s*\()?')


def _operands(match):
    prefix, body = match.groups()
    if prefix.lstrip().startswith('lane '):
        return body.rpartition(' after ')
    return body, '', ''


_BINDING = re.compile(r'^(\s*(?:name|slot)\s+)(\w+)(\s*=.*)$')


def _place_sites(text):
    for block in re.split(r'(?m)(?=^(?:place|check) \+)', text):
        lines = block.splitlines(keepends=True)
        yield lines, dict.fromkeys(m[2] for line in lines if (m := _BINDING.match(line)))


def place_references(text):
    """Free references in source expressions, in the same scopes as remap_places."""
    for lines, local in _place_sites(text):
        for line in lines:
            if field := _PLACE_FIELD.match(line):
                left, _, right = _operands(field)
                for expr in (left, right):
                    for word, call in _OPERAND.findall(expr):
                        if call or word not in local:
                            yield word, bool(call)


def remap_places(text, definitions, names):
    """Rename the operands of place clauses, not their tags or machine bindings.

    `wrote out[.. i] = f(f)` has three value uses and one definition use.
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

        def clause(m):
            left, after, right = _operands(m)
            return m[1] + _OPERAND.sub(replace, left) + after + _OPERAND.sub(replace, right)

        for line in lines:
            if _BINDING.match(line):
                yield _BINDING.sub(lambda m: m[1] + local[m[2]] + m[3], line)
            else:
                yield _PLACE_FIELD.sub(clause, line)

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
    """In proof records the output of a write or mutable-run clause sits outside the expression."""
    if names and line.lstrip(' ').startswith(('wrote', 'mut ')):
        line = re.sub(r'^( *(?:wrote(?:_pre)?|mut) +)([^ ]+)', lambda m: m[1] + names.get(m[2], m[2]), line)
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
