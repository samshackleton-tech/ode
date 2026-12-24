#!/usr/bin/env python3
"""Pure Ode 2.0 module loader, content-addressed `use` linker, HL lowerer driver, and `.acc` extractor.

Every `.ode` source file is parsed strictly as Ode 2.0 via `ode2_parse.parse_ode2`:
  1. Resolve closed content-addressed `use alias = "<52-char BLAKE3>"` source modules (and
     separately audited compiled libraries) in topological post-order.
  2. Run definite compile-time staging (`ode2_proto.stage_file`) per module and hygienically merge
     imported declarations under deterministic prefixes (`m1__`, `m2__`, ...) at the AST level.
  3. Typecheck (`ode2_type.check_module`) and lower directly to `hl_ast` IR + pure Ode 2.0 `.acc`
     declarations (`ode2_lower.DirectLowerer`).
  4. Lower every HL function body via `ode_hl.lower_hl_stmts`, deriving exact stack budgets,
     hardware `needs(...)`, and Post-ABI `calling { args(...) ret(...) preserves(...) }` manifests.

Zero pre-2.0 syntax is accepted or produced anywhere in this file.
"""
import copy
import os
import platform
import re
import stat
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (HERE, os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "core")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import hl_ast as H
import ode_audit
import ode_canon
import ode_hl
import ode_lib
import ode2_parse as P
import ode2_proto
import ode2_type
import ode2_lower

TARGETS = ("x86_64", "arm64")
_FILE_DIGEST_CACHE = {}


class UnifiedErr(ValueError):
    """Error raised during Ode 2.0 module loading, linking, or lowering."""


def module_hash_file(path):
    """Return the 52-char lowercase base-32 BLAKE3-256 digest of a raw `.ode` module file."""
    with open(path, "rb") as f:
        return ode_canon.blake3_b32(f.read())


def _collect_param_names(params_text):
    out = []
    for part in (params_text or "").split(","):
        part = part.strip()
        if ":" in part:
            nm = part.split(":", 1)[0].strip().split()[-1]
            if nm:
                out.append(nm)
    return out


def _select_impl(fn_rec, target_key, src="<ode>"):
    impls = fn_rec.get("impls") or {}
    if target_key in impls:
        im = impls[target_key]
    elif target_key and ":" in target_key and target_key.split(":", 1)[0] in impls:
        im = impls[target_key.split(":", 1)[0]]
    elif not target_key and len(impls) == 1:
        im = next(iter(impls.values()))
    else:
        have = ", ".join(sorted(impls)) or "(none)"
        raise UnifiedErr(f"{src}: fn `{fn_rec['name']}` has no implementation for `{target_key}` (have: {have})")
    if im.get("hl_err"):
        raise UnifiedErr(im["hl_err"])
    return im


def _rewrite_item_names(it, pref, alias_maps, self_map, *, linked=frozenset(), src='<ode>'):
    it = copy.deepcopy(it)
    if pref and getattr(it, 'name', None):
        it.name = pref + it.name
    try:
        return ode2_proto.rewrite_names(it, alias_maps, self_map, linked=linked, src=src)
    except ode2_proto.Ode2ProtoErr as exc:
        raise UnifiedErr(str(exc)) from exc


def _index_dir(d, cache):
    if d in cache:
        return cache[d]
    idx = {}
    if os.path.isdir(d):
        for entry in sorted(os.listdir(d)):
            if not entry.endswith(".ode"):
                continue
            fp = os.path.join(d, entry)
            try:
                st = os.stat(fp)
            except OSError:
                continue
            if not stat.S_ISREG(st.st_mode):
                continue
            ckey = (fp, st.st_mtime_ns, st.st_size)
            cached = _FILE_DIGEST_CACHE.get(ckey)
            if cached is not None:
                h, raw_b = cached
            else:
                with open(fp, "rb") as f:
                    raw_b = f.read()
                h = ode_canon.blake3_b32(raw_b)
                if len(_FILE_DIGEST_CACHE) >= 4096:
                    _FILE_DIGEST_CACHE.clear()
                _FILE_DIGEST_CACHE[ckey] = (h, raw_b)
            if h not in idx:
                idx[h] = (fp, raw_b)
    cache[d] = idx
    return idx


def _resolve_use_target(use, cur_path, store_dirs, dir_cache):
    """The file that a `use` names, a module, or an `extern "C" fn NAME = ...`, a contract: (its path, its text)."""
    kind, ending, word = ("contract", ".acc", 'extern "C" fn') if use.function else ("module", ".ode", "use")
    target_s, where = use.target, f"{cur_path}: line {use.line}: `{word} {use.alias} = \"{use.target}\"`"
    search_dirs = []
    if cur_path and os.path.isfile(cur_path):
        search_dirs.append(os.path.dirname(os.path.abspath(cur_path)))
    for sd in store_dirs:
        if sd not in search_dirs:
            search_dirs.append(sd)
    dirs_s = ", ".join(search_dirs) if search_dirs else "(none)"

    # Support either 52-char BLAKE3 digest or explicit relative path `"file.ode"`.
    if ode_canon.B32_RE.fullmatch(target_s):
        for d in search_dirs:
            cand = os.path.join(d, target_s + ending)
            if os.path.isfile(cand):
                with open(cand, "rb") as f:
                    raw_b = f.read()
                got = ode_canon.blake3_b32(raw_b)
                if got != target_s:
                    raise UnifiedErr(f"{cur_path}: line {use.line}: integrity mismatch for `{cand}`: got `{got}`, expected `{target_s}`")
                return cand, raw_b.decode("utf-8")
        for d in search_dirs if not use.function else ():
            idx = _index_dir(d, dir_cache)
            if target_s in idx:
                fp, raw_b = idx[target_s]
                return fp, raw_b.decode("utf-8")
        raise UnifiedErr(f"{where}: {kind} digest not found in [{dirs_s}]")

    for d in search_dirs:
        cand = os.path.join(d, target_s)
        if os.path.isfile(cand):
            if cand.endswith(".acc") and not use.function:
                raise UnifiedErr(f'{where}: that is a contract, and a `use` names a module. To call a function that keeps it, '
                                 f'write `extern "C" fn {use.alias} = "{target_s}"`')
            with open(cand, "r", encoding="utf-8") as f:
                return cand, f.read()
    if re.fullmatch(r"[a-z2-7]{36,64}", target_s) and len(target_s) != 52:
        raise UnifiedErr(
            f'{where}: invalid BLAKE3 digest length '
            f'{len(target_s)} (expected exactly 52 lowercase base-32 chars `[a-z2-7]`; copy the exact pinned digest)'
        )
    raise UnifiedErr(f"{where}: {kind} file not found in [{dirs_s}]")


def _contract_file(path, text, where):
    """The contract in a file: (the name of a function that keeps it, its text). Its hash is that of the file."""
    if re.search(r"(?m)^executable\s*\{", text):
        raise UnifiedErr(f"{where}: this is the contract of a program, and only a function can be called")
    if not ode_canon.is_canonical(text):
        raise UnifiedErr(f"{where}: `{path}` is not a canonical contract; `ode canon` writes one")
    digest = ode_canon.blake3_b32(text.encode("utf-8"))
    ode_canon.check_acc_filename(path, digest)
    return ode_canon.accord_symbol(digest), text


def _contract_items(symbol, text, path):
    """What a contract declares: a function without a body, called the way C does, and the definitions it uses."""
    consts, fns, claims = ode_canon._parse_ocl_ast(text, src=path)
    claim = claims[ode_canon._SENTINEL]
    head = P.FnDecl(name=symbol, idx_params=[], params=claim.params, ret=claim.ret, contracts=claim.contracts,
                    calling=None, body=None, extern_abi="C", line=claim.line)
    names = {it.name: definition_name(symbol, it.name) for it in (*consts.values(), *fns.values())}
    out = []
    for it in (*consts.values(), *fns.values(), head):
        it = ode2_proto.rewrite_names(copy.deepcopy(it), {}, names, src=path)
        it.name = names.get(it.name, it.name)
        it._src = path
        out.append(it)
    return out


def definition_name(symbol, name):
    """The name that a definition of a contract in a file has here, until it is found to be one of ours."""
    return f"{symbol}__{name}"


def _calls_in_stmts(stmts, fn_names):
    found = set()
    def walk_e(e):
        if isinstance(e, H.Call):
            if e.name in fn_names:
                found.add(e.name)
            for a in e.args: walk_e(a)
        else:
            for ch in H.expr_children(e): walk_e(ch)
    def walk_s(ss):
        for st in ss:
            if isinstance(st, (H.LetStmt, H.AssignStmt, H.ExprStmt, H.ReturnStmt)) and st.expr is not None:
                walk_e(st.expr)
            elif isinstance(st, H.StoreStmt):
                walk_e(st.idx); walk_e(st.expr)
            elif isinstance(st, H.IfStmt):
                walk_e(st.cond); walk_s(st.then_body); walk_s(st.else_body)
            elif isinstance(st, H.WhileStmt):
                walk_e(st.cond); walk_s(st.body)
            elif isinstance(st, H.ForStmt):
                walk_e(st.lo); walk_e(st.hi); walk_s(st.body)
            elif isinstance(st, H.BlockStmt):
                walk_s(st.body)
    walk_s(stmts)
    return found


def _topo_sort_fns(fns):
    by_name = {f["name"]: f for f in fns}
    names = set(by_name)
    deps = {}
    for f in fns:
        ds = set()
        for im in f["impls"].values():
            if im.get("hl"):
                ds |= _calls_in_stmts(im.get("stmts") or (), names)
            else:
                for ln in im.get("lines") or ():
                    for m in re.finditer(r"\b(?:call|bl|jmp|b)\s+([A-Za-z_]\w*)", ln):
                        if m.group(1) in names:
                            ds.add(m.group(1))
        ds.discard(f["name"])
        deps[f["name"]] = ds
    ordered, seen, visiting = [], set(), set()
    def visit(nm):
        if nm in seen: return
        if nm in visiting: return
        visiting.add(nm)
        for d in sorted(deps.get(nm, ())):
            visit(d)
        visiting.discard(nm)
        seen.add(nm)
        ordered.append(by_name[nm])
    for f in fns:
        visit(f["name"])
    return ordered, deps


def _lower_all_hl(fns, src, c_abi_fn=None, file_consts=None, spec_def_names=None, root_names=None):
    ordered, deps = _topo_sort_fns(fns)
    by_name = {f["name"]: f for f in fns}
    fn_names = set(by_name)
    called_by_other = set()
    for ds in deps.values():
        called_by_other |= ds

    callee_clobbers = {a: {} for a in TARGETS}
    callee_arg_regs = {a: {} for a in TARGETS}
    callee_param_names = {f["name"]: [p[0] for p in f["hl_params"]] for f in fns}
    # The signature says whether a call supplies a scalar. A named result
    # need not have an equation spelled `ensures result == ...` below.
    callee_ret_specs = {}
    for f in fns:
        if not f['has_return']:
            continue
        cparams = [p[0] for p in f["hl_params"]]
        ret_e = None
        lo, hi = f['ret_interval']
        for cl in f.get("ocl_clauses") or ():
            m_re = re.match(r"^ensures\s+result\s*==\s*(.+)$", cl.strip())
            if m_re:
                e_s = m_re.group(1).strip()
                for pn, pk in f["hl_params"]:
                    if pk.endswith(" bytes") and pk[:-6].isidentifier():
                        e_s = re.sub(rf"\b{re.escape(pn)}\.len\b", pk[:-6], e_s)
                ret_e = e_s
                break
        callee_ret_specs[f["name"]] = (cparams, ret_e, (lo, hi))
    callee_needs = {a: {} for a in TARGETS}
    callee_stack = {a: {} for a in TARGETS}

    for fn_rec in ordered:
        is_priv = (not fn_rec.get("extern_c")) and (fn_rec["name"] != c_abi_fn) and (
            fn_rec["name"] in called_by_other or (root_names is not None and fn_rec["name"] not in root_names)
        )
        for arch in TARGETS:
            if not fn_rec['impls']:
                # A declared C interface contributes its full stack demand (None: it grows with its arguments)
                # and the features it needs, never private register or preservation facts from a body.
                callee_stack[arch][fn_rec['name']] = fn_rec['stack_budget']
                callee_needs[arch][fn_rec['name']] = set(fn_rec['base_needs'])
                continue
            im = fn_rec["impls"].get(arch)
            if im is None:
                continue
            impl_needs = set(fn_rec["base_needs"]).union(im.get('needs', ()))
            if not im.get("hl"):
                # A caller needs the written contract even when the
                # callee schedules its own instructions and frame.
                cap = fn_rec['stack_budget'] if fn_rec['explicit_stack'] else im['stack_budget']
                if cap is not None:
                    callee_stack[arch][fn_rec['name']] = cap
                callee_needs[arch][fn_rec['name']] = impl_needs
                continue
            calls = _calls_in_stmts(im['stmts'], fn_names) - {fn_rec['name']}
            for dnm in calls:
                impl_needs |= callee_needs[arch].get(dnm, set())
            def _lower_im(on_stack=(), budget=fn_rec["stack_budget"]):
                return ode_hl.lower_hl_stmts(
                    fn_rec["name"], fn_rec["hl_params"], im["stmts"], arch,
                    src=fn_rec.get("src", src), fn_names=fn_names,
                    explicit_stack=fn_rec["explicit_stack"],
                    callee_clobbers=callee_clobbers[arch],
                    needs=impl_needs,
                    writable_bufs=fn_rec["writable_bufs"],
                    allow_private_args=is_priv,
                    callee_arg_regs=callee_arg_regs[arch],
                    callee_param_names=callee_param_names,
                    callee_ret_specs=callee_ret_specs,
                    stack_budget=budget,
                    on_stack=on_stack,
                    param_storage=fn_rec.get("param_storage"),
                    fn_line=fn_rec["line"],
                    file_consts=file_consts,
                    spec_def_names=spec_def_names,
                    preserves_all=bool(fn_rec.get("preserves_all")),
                    has_return=bool(fn_rec.get("has_return")),
                )

            try:
                res = _lower_im()
            except ode_hl.HLErr as exc:
                # A failed private helper supplies no register list. Its
                # caller has not thereby exceeded the platform C limit.
                dep = by_name.get(getattr(exc, 'needs_convention', None))
                if dep and dep is not fn_rec and dep['impls']:
                    try:
                        _select_impl(dep, arch, dep.get('src', src))
                    except UnifiedErr as cause:
                        im['hl_err'] = f"{cause}\n  while calling `{dep['name']}` from `{fn_rec['name']}`"
                        continue
                if getattr(exc, "no_register", None) is not None:
                    moved, trial_res, then = ode_hl.without_a_register(
                        exc,
                        lambda where: _lower_im(on_stack=where, budget=None),
                    )
                    over = None
                    if trial_res is not None and fn_rec["stack_budget"] is not None:
                        need = trial_res["local_stack"]
                        if need > fn_rec["stack_budget"]:
                            over = (need, fn_rec["stack_budget"])
                    if moved:
                        im["hl_err"] = ode_hl.say_without_a_register(
                            exc, moved, then=then, over_stack=over,
                        )
                        continue
                im["hl_err"] = str(exc)
                if 'ABI register arguments' in str(exc):
                    if fn_rec['extern_c']:
                        why = 'declared `extern "C"`'
                    elif fn_rec['name'] == c_abi_fn:
                        why = 'selected as the C entry'
                    elif fn_rec['name'] in called_by_other:
                        why = 'called by another Ode function'
                    elif is_priv:
                        why = 'selected or imported as a helper'
                    else:
                        why = 'no caller in this module, so compiled as an entry'
                    im['hl_err'] += f"\n  calling convention: {why}"
                continue

            im["lines"] = list(res["lines"])
            im["hl_meta"] = res
            import odec as _odec
            asm_m = _odec._asm_mod(arch)
            ins_needs = set(asm_m.needed_features(res["lines"])) if hasattr(asm_m, "needed_features") else set()
            inferred_needs = ins_needs | set(res.get("needs") or ()) | impl_needs
            callee_needs[arch][fn_rec["name"]] = inferred_needs
            extra_cl = []
            import table as _isa_tab
            tab_p = os.path.join(ROOT, "arm64", "arm64.tab") if arch == "arm64" else os.path.join(ROOT, "core", "x86.tab")
            feat_map = _isa_tab.features(tab_p)
            base_set = set(fn_rec.get("base_needs") or ())
            # Keep only maximal features not already covered by declared `base_needs` or a stronger inferred feature.
            minimal_inf = [
                nf for nf in sorted(inferred_needs)
                if not _isa_tab.covers(feat_map, base_set, nf)
                and not any(other != nf and _isa_tab.covers(feat_map, {other}, nf) for other in inferred_needs)
            ]
            if minimal_inf:
                extra_cl.append(f"needs({', '.join(minimal_inf)})")
            # Total stack = local frame + max direct callee stack (hl_alloc already includes the x86-64 8 B call slot)
            dep_pairs = [(callee_stack[arch].get(dnm, 0), dnm) for dnm in calls]
            grows = [dnm for n, dnm in dep_pairs if n is None]
            if grows and not fn_rec["explicit_stack"]:
                im["hl_err"] = (f"{fn_rec.get('src', src)}: line {fn_rec['line']}: fn `{fn_rec['name']}` ({arch}): the stack of "
                                f"`{grows[0]}` grows with its arguments, so write the `stack(...)` of `{fn_rec['name']}`")
                continue
            sub_max, sub_nm = max([(n, dnm) for n, dnm in dep_pairs if n is not None], default=(0, None))
            local_stk = int(res["total_stack"])
            eff_stack = local_stk + sub_max
            callee_stack[arch][fn_rec["name"]] = fn_rec["stack_budget"] if fn_rec["explicit_stack"] else eff_stack
            if not fn_rec["explicit_stack"]:
                extra_cl.append(f"stack({eff_stack})")
            elif fn_rec["stack_budget"] is not None and eff_stack > fn_rec["stack_budget"]:
                detail = f" (local {local_stk} B + callee `{sub_nm}` {sub_max} B)" if sub_nm and sub_max > 0 else f" (local {local_stk} B)"
                im["hl_err"] = (
                    f"{fn_rec.get('src', src)}: line {fn_rec['line']}: fn `{fn_rec['name']}` ({arch}): lowered stack usage is {eff_stack} bytes{detail}, "
                    f"exceeding declared `stack({fn_rec['stack_budget']})`"
                )
            im["extra_clauses"] = extra_cl

            if is_priv:
                auto_call = ode_hl._build_auto_calling(
                    fn_rec["hl_params"], arch, res["clobbered"],
                    has_return=bool(fn_rec.get("has_return")),
                    arg_regs=res.get("arg_regs"),
                )
                if auto_call:
                    im["calling_text"] = auto_call
                callee_clobbers[arch][fn_rec["name"]] = res["clobbered"]
                if res.get("arg_regs"):
                    callee_arg_regs[arch][fn_rec["name"]] = list(res["arg_regs"])

    return ordered, deps


def parse_unified(text, src="<ode>", resolve_uses=True, c_abi_fn=None, stores=(), target=None, verifier="odeverify",
                  helper_names=(), *, declarations=(), root_parser=None):
    """Parse a pure Ode 2.0 `.ode` file (and content-addressed `use` imports), stage, typecheck, and lower."""
    store_dirs = ode_lib.default_stores(stores)
    dir_cache = {}
    ROOT_KEY = "__root__"
    mods = {}
    source_lines = {}
    order = []
    visiting = []
    contracts = {}  # of the functions that are called by their contracts: name -> (text, file)

    def load_mod(key, path, raw_text):
        if key in visiting:
            cyc = " -> ".join(visiting[visiting.index(key):] + [key])
            raise UnifiedErr(f"{path}: circular `use` dependency: {cyc}")
        if key in mods:
            return mods[key]
        visiting.append(key)
        source_lines[path] = raw_text.splitlines()
        try:
            ast = (
                root_parser(raw_text, src=path)
                if key == ROOT_KEY and root_parser is not None
                else P.parse_ode2(raw_text, src=path)
            )
            staged, mod_maps = ode2_proto.resolve_prototypes(ast)
        except (P.Ode2ParseErr, ode2_proto.Ode2ProtoErr) as exc:
            raise UnifiedErr(str(exc)) from exc
        dep_map, called = {}, {}
        if resolve_uses:
            for u in staged.uses:
                dep_path, dep_text = _resolve_use_target(u, path, store_dirs, dir_cache)
                if u.function:
                    symbol, dep_text = _contract_file(dep_path, dep_text, f"{path}: line {u.line}")
                    if any(getattr(it, "name", None) == u.alias for it in staged.items):
                        raise UnifiedErr(f"{path}: line {u.line}: `{u.alias}` names two things: a declaration here, and "
                                         f"the function that keeps the contract in \"{u.target}\"")
                    contracts.setdefault(symbol, (dep_text, dep_path))
                    called[u.alias] = symbol
                    continue
                dep_key = u.target if ode_canon.B32_RE.fullmatch(u.target) else os.path.abspath(dep_path)
                dep_map[u.alias] = load_mod(dep_key, dep_path, dep_text)
        visiting.pop()
        rec = {"key": key, "path": path, "ast": staged, "mod_maps": mod_maps, "dep_map": dep_map, "called": called, "prefix": ""}
        mods[key] = rec
        order.append(key)
        return rec

    load_mod(ROOT_KEY, src, text)

    idx = 1
    for mkey in order:
        if mkey != ROOT_KEY:
            mods[mkey]["prefix"] = f"m{idx}__"
            idx += 1

    pretty_names = {}
    export_maps = {}  # mkey -> {orig_name: prefixed_name}
    merged_items = []
    root_fn_names = set()

    linked = frozenset(rec['prefix'] + it.name for rec in mods.values()
                       for it in rec['ast'].items if getattr(it, 'name', None)).union(contracts)
    # A Workshop header is local to the root file from the start. An
    # imported module cannot borrow it to supply a missing declaration.
    for decl in declarations:
        if not isinstance(decl, P.FnDecl) or decl.body is not None or decl.name in linked:
            raise UnifiedErr(f'{src}: expected a distinct function header')
        linked = linked | {decl.name}
    headers = []
    for mkey in order:
        rec = mods[mkey]
        pref = rec["prefix"]
        alias_maps = {alias: export_maps[dep["key"]] for alias, dep in rec["dep_map"].items()}
        self_map = {}
        for it in rec["ast"].items:
            nm = getattr(it, "name", None)
            if nm:
                self_map[nm] = pref + nm
        if mkey == ROOT_KEY:
            self_map.update((d.name, d.name) for d in declarations)
            headers = [_rewrite_item_names(d, pref, alias_maps, self_map, linked=linked, src=src)
                       for d in declarations]
        export_maps[mkey] = self_map
        # A function called by its contract has a name in this file only; who uses this file does not see it.
        self_map = {**self_map, **rec["called"]}
        for it in rec["ast"].items:
            rew = _rewrite_item_names(it, pref, alias_maps, self_map, linked=linked, src=rec["path"])
            rew._src = rec["path"]
            merged_items.append(rew)
            if mkey == ROOT_KEY and isinstance(rew, P.FnDecl):
                root_fn_names.add(rew.name)

    root_rec = mods[ROOT_KEY]
    for alias, dep in root_rec["dep_map"].items():
        for orig, full in export_maps[dep["key"]].items():
            pretty_names[full] = f"{alias}.{orig}"
    for symbol, (text, path) in contracts.items():
        items = _contract_items(symbol, text, path)
        headers.extend(items)
        pretty_names[symbol] = next(a for rec in (root_rec, *mods.values()) for a, s in rec["called"].items() if s == symbol)
        pretty_names.update((it.name, f"{pretty_names[symbol]}.{it.name.partition('__')[2]}") for it in items[:-1])

    def source_names(message):
        location, sep, body = message.partition(': line ')
        if not sep:
            location, body = '', message
        return location + sep + re.sub(r'\b(m\d+|accord)_\w+\b', lambda m: pretty_names.get(m[0], m[0]), body)

    functions = {it.name for it in merged_items if isinstance(it, (P.FnDecl, P.InlineFnDecl))}.union(contracts)
    for it in merged_items:
        for clause in it.contracts if isinstance(it, P.FnDecl) else ():
            used = set()
            for e in clause.items if clause.kind != "needs" else ():
                ode_canon._collect_idents_in_node(e, used)
            for name in sorted(used & functions - {p.name for p in it.params}):
                raise UnifiedErr(f"{it._src}: line {clause.line}: `{pretty_names.get(name, name)}` is a function that runs, and a "
                                 "contract says what is computed by definitions: `spec fn`")

    merged_ast = P.FileAst(uses=[], items=merged_items, src=src)
    try:
        staged_all, mod_maps = ode2_proto.stage_file(merged_ast, target=target)
        # Headers have no body to stage. Type their signatures with the rest.
        staged_all.items.extend(headers)
        tm = ode2_type.check_module(staged_all, mod_maps=mod_maps)
        bundle = ode2_lower.DirectLowerer(tm, helper_names=helper_names).lower()
    except (ode2_proto.Ode2ProtoErr, ode2_type.Ode2TypeErr, ode2_lower.Ode2LowerErr) as exc:
        raise UnifiedErr(source_names(str(exc))) from exc
    # The definitions of these contracts come with their texts, and are not repeated among ours.
    bundle["ocl_decls"] = [d for d in bundle["ocl_decls"] if not any(re.match(rf"(const|spec fn) {symbol}__", d) for symbol in contracts)]

    spec_def_names = {sf.name: pretty_names.get(sf.name, sf.name) for sf in tm.spec_order}
    ordered_fns, deps = _lower_all_hl(
        bundle["fns"], src, c_abi_fn=c_abi_fn,
        file_consts=bundle["consts"], spec_def_names=spec_def_names,
        # Source checks can select a private helper before it has a caller.
        # Pack never passes this selection. An explicit C entry remains C.
        root_names=root_fn_names.difference(helper_names),
    )
    # A lowering error belongs to one target and may be reported only
    # when that target is selected. Preserve the same module spelling.
    for fn in ordered_fns:
        for impl in fn['impls'].values():
            if impl.get('hl_err'):
                impl['hl_err'] = source_names(impl['hl_err'])
    fns_by_name = {f["name"]: f for f in ordered_fns}
    root_fns = [f for f in ordered_fns if f["name"] in root_fn_names]

    return {
        "spec_defs": bundle["ocl_decls"],
        "source_lines": source_lines,
        "data": [],
        "template_lines": {it.name: it.line for it in root_rec['ast'].items if isinstance(it, P.InlineFnDecl)},
        "fns": ordered_fns,
        "fns_by_name": fns_by_name,
        "root_fns": root_fns,
        "pretty_names": pretty_names,
        "contracts": {symbol: text for symbol, (text, _) in contracts.items()},
        "deps": deps,
    }


def named_fn(parsed, name, src):
    """A template contributes instructions only at a call, never on its own."""
    fn = parsed['fns_by_name'].get(name)
    if fn is not None:
        return fn
    line = parsed.get('template_lines', {}).get(name)
    if line is not None:
        raise UnifiedErr(f'{src}: line {line}: `inline fn {name}` is a template. '
                         'Select its caller to inspect or prove the expansion.')
    have = ', '.join(f['name'] for f in parsed['root_fns']) or '(none)'
    raise UnifiedErr(f'{src}: no function {name}. Callable functions in this file: {have}')


def extract_spec(parsed, target_key=None, fn_name=None, include_calling=False, src="<ode>", fn_names=None):
    """Build pure Ode 2.0 `.acc` specification text from a parsed Ode 2.0 module."""
    blocks = list(parsed["spec_defs"])
    if fn_name is not None:
        fn_names = [fn_name]
    target_fns = parsed['fns'] if fn_names is None else [named_fn(parsed, n, src) for n in fn_names]
    last_sym = None
    for fn_rec in target_fns:
        sym = fn_rec["symbol"]
        last_sym = sym
        clauses = list(fn_rec['ocl_clauses'])
        impl = None
        if fn_rec['impls']:
            impl = _select_impl(fn_rec, target_key, src) if target_key is not None else next(iter(fn_rec['impls'].values()))
            clauses.extend(impl.get('extra_clauses') or ())
        lines = [f"contract {sym}({fn_rec['ocl_params_text']}){fn_rec['ocl_ret']} {{"]
        for cl in clauses:
            lines.append(f"    {cl}")
        if include_calling and impl and impl.get("calling_text"):
            for ln in impl["calling_text"].splitlines():
                lines.append(f"    {ln}")
        lines.append("}")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks) + "\n", last_sym


def target_source_view(parsed, target_key, src="<ode>", fn_names=None):
    """Select implementations from the intact module for `odec.py` assembly emission."""
    selected = parsed['fns'] if fn_names is None else [named_fn(parsed, n, src) for n in fn_names]
    if target_key:
        arch = target_key.split(":", 1)[0]
    else:
        host = "arm64" if platform.machine().lower() in ("arm64", "aarch64") else "x86_64"
        common = set(TARGETS).intersection(*(f['impls'] for f in selected))
        if not common:
            raise UnifiedErr(f'{src}: the selected functions have no common target')
        arch = host if host in common else sorted(common)[0]
    fns_out = []
    for fn_rec in selected:
        if arch not in fn_rec['impls'] and target_key not in fn_rec['impls']:
            name = parsed['pretty_names'].get(fn_rec['name'], fn_rec['name'])
            raise UnifiedErr(f"{src}: fn `{name}` has no implementation for `{arch}`")
        im = _select_impl(fn_rec, target_key or arch, src)
        fns_out.append((fn_rec["name"], fn_rec["symbol"], im["lines"], im["first_line"]))
    return arch, [], [], fns_out
