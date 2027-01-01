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
from dataclasses import replace
import os
import re
import struct

from ode2_parse import (
    parse_acc, tokenize, Ode2ParseErr, INT_TYPES, OWN_NAMES, SHARED, NAMELESS as _SENTINEL,
    ConstDecl, SpecFnDecl, ContractDecl, ContractClause,
    TypeRef, PrimType, IntType, ArrayType, SliceType, RefType, NamedType, PredType,
    Block, LetStmt, renamed, rebuilt, names_in,
    IntLit, BoolLit, IdentExpr, UnaryExpr, BinExpr, CallExpr, IndexExpr, SliceExpr,
    FieldExpr, IfExpr, CompExpr, ListExpr, WithExpr, OldExpr,
)
import ode_fit
from ode2_acc import format_type, format_param, format_expr, format_declaration, number_as_u64
from ode2_proto import eval_const_int
from ode2_type import Ode2TypeErr, promised_part, settle_array_parts

B32_RE = re.compile(r"^[a-z2-7]{52}$")
HASH_ACC_RE = re.compile(r"^([a-z2-7]{52})\.acc$")

BUILTINS = OWN_NAMES | INT_TYPES | {"true", "false"}
IN_A_CONTRACT = (IntLit, BoolLit, UnaryExpr, BinExpr, FieldExpr, IndexExpr, SliceExpr, CallExpr, IfExpr, ListExpr, WithExpr, OldExpr,
                 TypeRef, PrimType, IntType, ArrayType, SliceType, RefType)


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


@functools.lru_cache(maxsize=1024)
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
            what = f"no file in [{', '.join(dirs)}] has the contract {i}" if B32_RE.fullmatch(i) else f"a contract is named by its ID, 52 characters that `accord id FILE` prints, and not by `{i}`"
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
        raise ValueError(str(exc)) from exc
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
                raise ValueError(str(exc)) from exc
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
    """Normalize `disjoint(b, a, c, G)` into sorted canonical pairwise `disjoint(a, b, G)` calls, and the order of two arrays that may have bytes in common."""
    if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and e.callee.name in SHARED and all(isinstance(a, IdentExpr) for a in e.args):
        return [CallExpr(callee=e.callee, args=sorted(e.args, key=lambda a: a.name), line=e.line)]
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

    def _rw(self, node, env, vcount, const_res, fn_res):
        """An expression, a type or a block in its canonical form. `env`: what each bound name is called there; `vcount[0]`: the number of the next `v`."""
        def next_v():
            vcount[0] += 1
            return f"v{vcount[0] - 1}"
        def go(e, env):
            if isinstance(e, TypeRef): env = {}                     # (a type speaks of constants alone, and of the `x` in `{ x: T | P }`)
            if isinstance(e, IdentExpr):
                if e.name in env:
                    return replace(e, name=env[e.name])
                if e.name in self.consts:
                    return replace(e, name=const_res(e.name))
                if e.name in self.spec_fns:
                    return replace(e, name=fn_res(e.name))
                if e.name in BUILTINS:
                    return e
                raise ValueError(f"line {e.line}: nothing is called `{e.name}`")
            if isinstance(e, UnaryExpr) and e.op == "-":
                raise ValueError(f"line {e.line}: a contract has no numbers below zero, so there is no `-` before an expression")
            if isinstance(e, BinExpr) and e.op in (">", ">="):
                return go(BinExpr(e.op.replace(">", "<"), e.rhs, e.lhs, e.line), env)
            if isinstance(e, SliceExpr) and None in (e.lo, e.hi):   # (`a[..k]` is `a[0..k]`, and `a[k..]` is `a[k..a.len]`)
                return go(replace(e, lo=e.lo or IntLit(0, e.line), hi=e.hi or FieldExpr(e.base, "len", e.line)), env)
            if isinstance(e, IfExpr) and isinstance(e.else_blk, Block) and not e.else_blk.stmts and isinstance(e.else_blk.tail_expr, IfExpr):
                return go(replace(e, else_blk=e.else_blk.tail_expr), env)       # (`else { if c { a } else { b } }` is `else if c { a } else { b }`)
            if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr):
                nm = e.callee.name
                if nm in self.spec_fns:
                    count = len(self.spec_fns[nm].params)
                    if len(e.args) != count:
                        raise ValueError(f'line {e.line}: spec fn `{nm}` expects {count} argument(s), got {len(e.args)}')
                    nm = fn_res(nm)
                elif nm not in BUILTINS:
                    raise ValueError(f"line {e.line}: no definition of `{nm}`")
                return replace(e, callee=replace(e.callee, name=nm), args=[go(a, env) for a in e.args])
            if isinstance(e, CompExpr):
                lo, hi, v = go(e.lo, env), go(e.hi, env), next_v()
                return replace(e, body=go(e.body, {**env, e.var: v}), var=v, lo=lo, hi=hi)
            if isinstance(e, PredType):
                base, v = go(e.base, env), next_v()
                return replace(e, var=v, base=base, pred=go(e.pred, {**env, e.var: v}))
            if isinstance(e, Block):
                stmts = []
                for st in e.stmts:
                    st = rebuilt(st, go, env, None)
                    if isinstance(st, LetStmt):
                        env = {**env, st.name: next_v()}
                        st = replace(st, name=env[st.name])
                    stmts.append(st)
                return replace(e, stmts=stmts, tail_expr=go(e.tail_expr, env))
            if isinstance(e, NamedType):
                raise ValueError(f"line {e.line}: a contract has no type `{format_type(e)}`")
            if not isinstance(e, IN_A_CONTRACT):
                raise ValueError(f"line {e.line}: `{type(e).__name__}` is no expression of a contract")
            e = rebuilt(e, go, env, None)
            return _norm_int_type(e) if isinstance(e, IntType) else e
        return go(node, env)

    def _definition(self, name, sf, const_res, fn_res):
        """A definition in its canonical form, under this name."""
        env, params = {}, []
        for i, p in enumerate(sf.params):
            env[p.name] = f"a{i}"
            params.append(replace(p, name=f"a{i}", ty=self._rw(p.ty, env, [0], const_res, fn_res)))
        count = [0]
        return format_declaration(replace(
            sf, name=name, params=params, ret_ty=self._rw(sf.ret_ty, env, [0], const_res, fn_res),
            decreases=None if sf.decreases is None else self._rw(sf.decreases, env, count, const_res, fn_res),
            body=self._rw(sf.body, env, count, const_res, fn_res)))

    def _plan_defs(self, root_cd, root_env):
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
            ty_s = format_type(self._rw(cd.ty, {}, [0], c_res, f_res))
            ex_s = format_expr(self._rw(cd.expr, {}, [0], c_res, f_res))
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
            txt = self._definition("F_SELF", sf, c_res, f_res)
            vis_f.remove(nm)
            f_deps[nm] = deps
            h_fn[nm] = blake3_b32(f"spec:{txt}".encode("utf-8"))
            return h_fn[nm]

        c_res_root = lambda c: f"C_{hash_const(c)}"
        f_res_root = lambda f: f"F_{hash_fn(f)}"
        env = dict(root_env)
        for idx, p in enumerate(root_cd.params):
            env[p.name] = f"a{idx}"
            self._rw(p.ty, env, [0], c_res_root, f_res_root)
        if root_cd.ret is not None:
            self._rw(root_cd.ret, env, [0], c_res_root, f_res_root)
        for cl in root_cd.contracts:
            if cl.kind in ("requires", "ensures", "reveal", "decreases", "stack"):
                for e in cl.items:
                    self._rw(e, env, [0], c_res_root, f_res_root)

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
            ty2 = self._rw(cd.ty, {}, [0], c_lookup, f_lookup)
            ex2 = self._rw(cd.expr, {}, [0], c_lookup, f_lookup)
            self.emitted_consts.append(f"const {cn}: {format_type(ty2)} = {format_expr(ex2)}")
        for idx, (_, nms) in enumerate(ordered_f):
            cf = f"f{idx}"
            sf = self.spec_fns[nms[0]]
            self.glossary.update({f"{cf}.a{i}": p.name for i, p in enumerate(sf.params)})
            self.emitted_fns.append(self._definition(cf, sf, c_lookup, f_lookup))

    def rw(self, node, env):
        """What stands in the contract itself, once its definitions have their names."""
        return self._rw(node, env, [0], self.const_map.__getitem__, self.fn_map.__getitem__)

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
            cparams.append(format_param(ap, self.rw(p.ty, env)))
        ret_s = ""
        if cd.ret is not None:
            rty = format_type(self.rw(cd.ret, env))
            ret_s = f" -> {rty}"

        reqs, ensures, reveals, needs = [], [], [], []
        dec_s, stack_s = None, None
        for cl in cd.contracts:
            if cl.kind == "requires":
                for e in _split_conj(cl.items):
                    e2 = self.rw(e, env)
                    for dj in _expand_disjoint(e2):
                        reqs.append(format_expr(dj))
            elif cl.kind == "ensures":
                for e in _split_conj(cl.items):
                    e2 = self.rw(e, env)
                    said, part = format_expr(e2), promised_part(e2)
                    ensures.append((part[0], len(ensures), said) if part else (said, 0, said))      # (the parts of an array stand in its order)
            elif cl.kind == "reveal":
                for e in cl.items:
                    reveals.append(format_expr(self.rw(e, env)))
            elif cl.kind == "needs":
                needs.extend(cl.items)
            elif cl.kind == "decreases":
                dec_s = format_expr(self.rw(cl.items[0], env))
            elif cl.kind == "stack":
                stack_s = format_expr(self.rw(cl.items[0], env))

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
        said = {"requires": set(), "ensures": set(), "needs": set(), "stack": set()}
        for cl in cd.contracts:
            said[cl.kind] |= set(cl.items) if cl.kind == "needs" else {format_expr(self.rw(e, env)) for e in _split_conj(cl.items)}
        lines = [f"    {kind} {e}" for kind in ("requires", "ensures") for e in sorted(said[kind])]
        if said["needs"]: lines.append(f"    needs({', '.join(sorted(said['needs']))})")
        lines += [f"    stack({e})" for e in said["stack"]]
        return "\n\n".join([*self.emitted_consts, *self.emitted_fns, "\n".join(["executable {", *lines, "}"])]) + "\n"

    def canonical(self, name):
        cd = self.contracts[name]
        return self.canonical_exec(cd) if cd.program else self.canonical_contract(name)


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
            ContractClause("ensures", [BinExpr("==", IdentExpr("stdout", 1), renamed(ens_rhs, {p1.name: "stdin"}, {}), 1)], 1),
            *([ContractClause("needs", list(sorted(set(needs))), 1)] if needs else []),
            ContractClause("stack", [IntLit(stack, 1)], 1),
        ],
        line=1, program=True,
    )
    raw_exec = c.canonical_exec(synth_cd)
    return canonicalize(raw_exec)


def canonicalize(acc_text, contract_name=None, src="<acc>"):
    """The canonical text of a contract, of a function or of a program, and its ID."""
    consts, spec_fns, contracts = _parse_acc_ast(acc_text, src)
    if contract_name is None:
        if len(contracts) != 1:
            raise ValueError(f"expected 1 contract, found {len(contracts)}")
        contract_name = next(iter(contracts))
    elif contract_name not in contracts:
        raise ValueError(f"contract `{contract_name}` not found (have: {', '.join(sorted(contracts))})")
    for p in contracts[contract_name].params:
        if wide := number_as_u64(p.name, p.ty): raise ValueError(f"{src}: a number that a caller gives is a `u64`: write `{wide}`")

    c1 = _Canon2(consts, spec_fns, contracts)
    canon_text = c1.canonical(contract_name)
    c2s, f2s, k2s = _parse_acc_ast(canon_text)
    c2 = _Canon2(c2s, f2s, k2s)
    if c2.canonical(_SENTINEL) != canon_text:
        raise ValueError("internal error: contract canonicalizer is not idempotent")
    ode_fit.check(c2s, f2s, k2s[_SENTINEL], c1.glossary, streams=("stdin", "stdout") if k2s[_SENTINEL].program else ())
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
    if path.endswith(".acc") or re.search(r"(?m)^(contract|executable)\b", text):
        res = canonicalize(text, contract_name=contract_name, src=path)
        check_acc_filename(path, res["contract_id"])
        return res
    return canonicalize_ode(text, fn_name=contract_name, target=target, src=path, stores=stores)


@functools.lru_cache(maxsize=1024)
def contract_id(contract):
    """The ID of a contract, of a function or of a program, from the bytes of its text: their hash. The text has to be in canonical form. With
    names that somebody chose, one contract would have as many IDs as there are names."""
    try:
        text = contract.decode("utf-8")
        form = canonicalize(text)
    except Exception as exc:                # whatever a text from anywhere does to the parser, it has no ID then
        raise ValueError(f"not a contract: {exc}") from exc
    if form["canonical"] != text:
        raise ValueError(f"this contract is not in canonical form, so the hash of its text is not its ID. Its canonical form, which `accord id FILE` prints, has the ID {form['contract_id']}")
    return form["contract_id"]


def render_with_glossary(canonical_text, glossary):
    """Scope-aware AST renaming of canonical identifiers (`C0`, `f0`, `f0.a0`, `a0`, ...) using a reader glossary."""
    if not glossary:
        return canonical_text
    from ode2_parse import KEYWORDS
    try:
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

    def own(d, of):
        """What the parameters of a definition or of the contract are called: as the glossary says, if that is a name that nothing here has yet."""
        used, names = set(top_used) | {p.name for p in d.params}, {}
        for p in d.params:
            said = glossary.get(of + p.name)
            names[p.name] = said if valid(said) and (said == p.name or said not in used) else p.name
            used.add(names[p.name])
        return names

    blocks = [format_declaration(renamed_declaration(d, top_map)) for d in consts.values()]
    blocks += [format_declaration(renamed_declaration(d, top_map, own=own(d, f"{nm}."))) for nm, d in spec_fns.items()]
    blocks.append(format_declaration(renamed_declaration(replace(cd, name=None), top_map, own=own(cd, ""))))
    return "\n\n".join(blocks) + "\n"


def renamed_declaration(d, names, name=None, own=None):
    """The same constant, definition or contract with other names for what is defined outside it (`names`), for its parameters (`own`), and for itself."""
    if isinstance(d, ConstDecl):
        return replace(d, name=name or names.get(d.name, d.name), ty=renamed(d.ty, names), expr=renamed(d.expr, names))
    own = {p.name: p.name for p in d.params} | (own or {})
    new = lambda e: renamed(e, {**names, **own}, names)
    params = [replace(p, name=own[p.name], ty=new(p.ty)) for p in d.params]
    if isinstance(d, SpecFnDecl):
        return replace(d, name=name or names.get(d.name, d.name), params=params, ret_ty=new(d.ret_ty), decreases=new(d.decreases), body=new(d.body))
    return replace(d, name=name or d.name, params=params, ret=new(d.ret), contracts=[c if c.kind == "needs" else replace(c, items=[new(e) for e in c.items]) for c in d.contracts])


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
            for nm in names_in(contracts[hnm]):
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
        for nm in names_in(decl_by_name[cur]):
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
            blocks.append(format_declaration(renamed_declaration(cd, top_map)))
    for nm, sf in spec_fns.items():
        if nm in reachable:
            blocks.append(format_declaration(renamed_declaration(sf, top_map)))
    for nm, kdecl in contracts.items():
        if nm == exported_cname or nm not in helper_rename_map:
            continue
        blocks.append(format_declaration(renamed_declaration(kdecl, top_map, name=helper_rename_map[nm])))
    return "\n\n".join(blocks) + ("\n" if blocks else ""), dict(top_map)


def _place_field(line):
    """A clause taken apart: its tag, its operands, and what comes after them: of an array, the words `all` and `quiet`, which are no names."""
    return re.fullmatch(r'(\s*(?:fact|decreases|drop)\s+)(.*)(\n?)', line) or re.fullmatch(r'(\s*array\s+)(.*?=\s*\S.*?)((?:\s+all)?(?:\s+quiet)?\s*)', line)


_OPERAND = re.compile(r'(?<![.\w])([A-Za-z_]\w*)(\s*\()?')


_BINDING = re.compile(r'^(\s*(?:name|slot|at)\s+)(\w+)(\s*=.*)$')
_AT_BINDING = re.compile(r'^(\s*at\s+)(\w+)(\s*=\s*)(\w+|-\d+)(\s+\d+\s+\d+(?:\s+quiet)?\s*\n?)$')


def _place_sites(text):
    for block in re.split(r'(?m)(?=^(?:place|check) \+)', text):
        lines = block.splitlines(keepends=True)
        yield lines, dict.fromkeys(m[2] for line in lines if (m := _BINDING.match(line)))


def place_references(text):
    """Free references in source expressions, in the same scopes as remap_places."""
    for lines, local in _place_sites(text):
        for line in lines:
            if am := _AT_BINDING.match(line):
                if not am[4].startswith('-'):
                    yield am[4], False
            elif field := _place_field(line):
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
            if am := _AT_BINDING.match(line):
                yield am[1] + local[am[2]] + am[3] + names.get(am[4], am[4]) + am[5]
            elif _BINDING.match(line):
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
    if names:
        if m := re.match(r'( *at +[^ ]+ +)([^ ]+)', line):
            line = m[1] + names.get(m[2], m[2]) + line[m.end():]
        elif m := re.match(r' *(?:array +[^ ]+|drop_array .*)', line):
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
