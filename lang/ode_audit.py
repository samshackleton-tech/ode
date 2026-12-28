"""What is in a file and whether it keeps its contract (`audit`), and how such a file is made (`pack`).

A contract has no name but its ID: the 52 characters `[a-z2-7]` of the BLAKE3 hash of its text. The function that keeps it is linked
under `accord_` and that ID. The text is in the file, in the section `.accord`, and the proof in `.accord.proof` (`delivered.py`).

`audit` gives the file, as it is, to the verifiers, with the contract that was chosen. What it says besides is for the reader; the
verdict is theirs. `pack` compiles, proves, and writes a file only if they accept it.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"),
          os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core"), os.path.join(ROOT, "advice")):
    if d not in sys.path:
        sys.path.insert(0, d)

import delivered
import ode
import ode_canon
import ode_fit
import statement
from delivered import File, PROOF_SECTION

VALID_VERIFIERS = ("odeverify", "verify2", "both")


def _find_odeverify(verify_bin=None):
    cand = verify_bin or os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
    if os.path.isfile(cand) and os.access(cand, os.X_OK):
        return cand
    raise FileNotFoundError(
        f"Lean verifier binary not found at `{cand}`; build it with `cd proof-core && lake build odeverify`"
    )


def _find_verify2(verify2_script=None):
    cand = verify2_script or os.path.join(
        ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2"
    )
    if os.path.isfile(cand):
        if cand.endswith(".py"):
            return [sys.executable, cand]
        if os.access(cand, os.X_OK):
            return [cand]
    raise FileNotFoundError(
        f"independent Rust verifier binary not found at `{cand}`; "
        f"build it with `cd proof-core/verify2-rs && cargo build --release`"
    )


def match_definitions(theirs, ours, private_prefix):
    """The names in `ours` for the definitions of `theirs`: ({their name: our name}, those that ours has not).

    Compare closed definitions with the contract canonicalizer, including
    their domains, constants and lexical bindings. Never resolve by spelling.
    When two of our definitions share the exact same closed canonical shape
    (e.g. identical helper `spec fn`s imported from two modules), disambiguate
    by structural position inside any uniquely-matched caller's canonicalization
    before falling back to an identical-shape representative.
    """
    def shapes(text):
        consts, fns, _ = ode_canon._parse_acc_ast(text)
        for name in fns:
            c = ode_canon._Canon2(consts, fns, {})
            shape, fn_map = c.canonical_fn_shape(name)
            yield name, shape, fn_map

    head = re.split(r"(?m)^\s*executable\s*\{", ours, maxsplit=1)[0]
    by_shape = {}
    carol_maps = {}
    for name, shape, fn_map in shapes(head):
        by_shape.setdefault(shape, []).append(name)
        carol_maps[name] = fn_map
    lib_items = list(shapes(theirs))
    # Collect exact structural callee mappings from uniquely-matched callers.
    by_caller = {}
    for name, shape, lib_map in lib_items:
        choices = by_shape.get(shape, [])
        if len(choices) == 1:
            carol_inv = {canon_nm: orig_nm for orig_nm, canon_nm in carol_maps[choices[0]].items()}
            for orig_callee, canon_nm in lib_map.items():
                if canon_nm in carol_inv:
                    by_caller.setdefault(orig_callee, set()).add(carol_inv[canon_nm])
    rename, private = {}, []
    for name, shape, _ in lib_items:
        choices = by_shape.get(shape, [])
        if len(choices) == 1:
            rename[name] = choices[0]
        elif len(choices) > 1:
            aligned = [c for c in choices if c in by_caller.get(name, ())]
            if aligned:
                rename[name] = aligned[0]
            else:
                rename[name] = choices[0]
        else:
            rename[name] = f"{private_prefix}_{name}"
            private.append(name)
    return rename, private


def assumed(contracts, spec_text):
    """How contracts that are assumed stand beside a specification: {symbol: (text, the names of its definitions here)}.

    A definition that says the same as one that is there already is that one. (Only a proposal: each verifier compares
    them.) The others have a name made of the contract's and their own.
    """
    said = lambda lines: {line.split()[1]: statement.definition_shape(line) for line in lines}
    have = said(statement.definitions(spec_text))
    out, text_so_far = {}, spec_text
    for symbol, text in sorted(contracts.items()):
        names, _ = match_definitions(text, text_so_far, symbol + "_")
        while True:
            taken, again = set(), []
            defs = said(statement.assumed_lines(symbol, text, names, False)[1].values())
            for theirs, ours in names.items():
                # The same text may be held there in another form, by words or by bytes: then it is another definition.
                if ours in taken or ours in have and have[ours] != defs[ours]:
                    again.append(theirs)
                taken.add(ours)
            if not again:
                break
            fresh = {theirs: f"{symbol}__{theirs}" for theirs in again}
            if any(names[theirs] == ours for theirs, ours in fresh.items()):
                raise ValueError(f"there is another definition with the name of one of {symbol}")
            names |= fresh
        consts, fns, _ = ode_canon._parse_acc_ast(text)
        here = names | {c: f"{symbol}__{c}" for c in consts}
        text_so_far = "\n\n".join([text_so_far] + [ode_canon._format_decl_ode2(d, top_map=here)
                                                   for n, d in (consts | fns).items() if here[n] not in have])
        have.update(defs)
        out[symbol] = (text, names)
    return out


# ---------------------------------------------------------------------------
# What is in a file, and whether it keeps its contract (`ode audit`)
# ---------------------------------------------------------------------------

def _extract_acc_obligations(canonical_acc):
    """Read caller obligations, result type and trace policy from the chosen contract."""
    import ode2_parse as o2p
    import ode2_acc as o2o
    from ode2_type import _is_trace_type

    reqs = []
    needs = []
    stack = None
    trace_items = []
    try:
        ast = o2p.parse_acc(canonical_acc or "", src="<acc>")
    except Exception as exc:
        raise ValueError(f"cannot extract obligations from malformed canonical `.acc`: {exc}") from exc
    cd = next((it for it in ast.items if isinstance(it, o2p.ContractDecl)), None)
    if cd is None:
        raise ValueError("cannot extract obligations: canonical `.acc` contains no `contract` block")
    for p in cd.params:
        b = p.ty.base
        if isinstance(b, o2p.PredType):
            reqs.append(o2o.format_expr(b.pred))
            b = b.base
        if isinstance(b, o2p.IntType):
            if b.lo is not None and not (isinstance(b.lo, o2p.IntLit) and b.lo.value == 0):
                reqs.append(f"{p.name} >= {o2o.format_expr(b.lo)}")
            if b.hi is not None:
                op = "<=" if b.inclusive else "<"
                reqs.append(f"{p.name} {op} {o2o.format_expr(b.hi)}")
            if _is_trace_type(p.ty):
                trace_items.append(p.name)
        elif isinstance(b, o2p.PrimType) and b.name == "bool":
            if _is_trace_type(p.ty):
                trace_items.append(p.name)
        elif isinstance(b, o2p.SliceType):
            if _is_trace_type(p.ty):
                trace_items.append(p.name)
            trace_items.append(f"{p.name}.len")
        elif isinstance(b, o2p.ArrayType):
            if _is_trace_type(p.ty):
                trace_items.append(p.name)
        elif isinstance(b, o2p.RefType):
            ib = b.inner.base
            if isinstance(ib, o2p.SliceType):
                if b.mode != "out" and _is_trace_type(p.ty):
                    trace_items.append(p.name)
                trace_items.append(f"{p.name}.len")
            elif b.mode != "out" and _is_trace_type(p.ty):
                trace_items.append(p.name)
    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in cl.items:
                reqs.append(o2o.format_expr(e))
        elif cl.kind == "needs":
            for feat in cl.items:
                if feat not in needs:
                    needs.append(feat)
        elif cl.kind == "stack" and cl.items:
            stack = o2o.format_expr(cl.items[0])
        elif cl.kind == "reveal":
            for e in cl.items:
                trace_items.append(o2o.format_expr(e))
    trace_dedup = list(dict.fromkeys(trace_items))
    return {
        "requires": reqs,
        "requires_count": len(reqs),
        "result_type": o2o.format_type(cd.ret) if cd.ret else None,
        "needs": needs,
        "stack": stack if stack is not None else "0",
        "trace": ", ".join(trace_dedup) if trace_dedup else "nothing",
    }


def _memory_promises(obs, text, arm):
    """Show the entry's actual layout requirements, including the ones implicit in word arrays and exclusive borrows."""
    lines, _ = statement.assumed_lines("f", text, {}, arm)
    alignments = {}
    for line in lines:
        kind, *rest = line.split()
        if kind == "align":
            alignments[rest[0]] = max(int(rest[1]), alignments.get(rest[0], 1))
        elif kind == "disjoint":
            obs["requires"].append(f"disjoint({rest[0]}, {rest[1]}, {rest[2]})")
    reqs = list(dict.fromkeys([*obs["requires"], *(f"aligned({a}, {n})" for a, n in alignments.items())]))
    obs.update(requires=reqs, requires_count=len(reqs), alignments=alignments)


def _program_obligations(text):
    """What the contract of a program asks for and promises, for the reader."""
    if not (block := re.search(r"(?ms)^\s*executable\s*\{(.*?)\}", text)):
        raise ValueError("the contract of a program has a block `executable { ... }`")
    body = block[1]
    needs = [w.strip() for m in re.finditer(r"(?m)^\s*needs\s*\(([^)]*)\)", body) for w in m[1].split(",") if w.strip()]
    reqs = re.findall(r"(?m)^\s*requires\s+(.+?)\s*$", body)
    stack = re.search(r"(?m)^\s*stack\s*\(\s*([^)]+?)\s*\)", body)
    return {"requires": reqs, "requires_count": len(reqs), "needs": needs, "stack": stack[1] if stack else "0",
            "trace": "Linux read(0)/write(1)/exit_group syscalls only"}


def ask(data, cid, *, requires=(), verifier="both", verify_bin=None, verify2_script=None):
    """Does the file with these bytes keep the contract with this ID? Each verifier's own answer: {verifier: {ok, returncode, output}}.
    `requires`: the texts of the contracts that functions which are not in it have to keep."""
    if verifier not in VALID_VERIFIERS:
        raise ValueError(f"unknown verifier {verifier!r}; expected one of {', '.join(VALID_VERIFIERS)}")
    commands = {}
    if verifier in ("odeverify", "both"):
        commands["odeverify"] = [_find_odeverify(verify_bin)]
    if verifier in ("verify2", "both"):
        commands["verify2"] = _find_verify2(verify2_script)
    requires = [*requires]
    answers, needs = {}, {ode_canon.blake3_b32(text) for text in requires}
    with tempfile.TemporaryDirectory(prefix="ode_audit_") as tmp:
        paths = []
        for name, body in (("file", data), *((f"required{k}", text) for k, text in enumerate(requires))):
            paths.append(os.path.join(tmp, name))
            with open(paths[-1], "wb") as f:
                f.write(body)
        for name, command in commands.items():
            r = subprocess.run([*command, cid, *paths], capture_output=True, text=True)
            said = (r.stdout + r.stderr).strip()
            word, *ids = said.split() or [""]
            ok = r.returncode == 0 and ((word, {*ids}) == ("requires", needs) if needs else word == "shown")
            answers[name] = {"ok": ok, "returncode": r.returncode, "output": said}
    return answers


def _inspect_bytes(data):
    """Read-only structural summary of a delivered Ode ELF object or executable (does not verify)."""
    res = {"binary_b32": ode_canon.blake3_b32(data)}
    file = File.of(data)
    contract = file.contract
    text = contract.decode("utf-8")
    program = file.functions[-1].name == "_start"
    res.update(
        target=file.target,
        symbol=file.functions[-1].name,
        contract_b32=ode_canon.contract_id(contract),
        canonical_acc=text,
        proof_bytes=len(file.proof),
        code={"functions": len(file.functions), "bytes": sum(len(f.code) for f in file.functions)},
        abi={
            ("x86-64", False): "SysV AMD64 (x86-64 C ABI)",
            ("arm64", False): "AAPCS64 (arm64 C ABI)",
            ("x86-64", True): "Linux x86-64 system calls",
            ("arm64", True): "Linux AArch64 system calls",
        }[file.target, program],
        requires=[n.removeprefix("accord_") for n in file.needs],
    )
    res["obligations"] = _program_obligations(text) if program else _extract_acc_obligations(text)
    if not program:
        _memory_promises(res["obligations"], text, file.target == "arm64")
    return file, res


def inspect_binary(bin_path):
    """Read-only metadata inspection of an Ode object or executable (runs no verifier, issues no verdict)."""
    with open(bin_path, "rb") as f:
        data = f.read()
    _, res = _inspect_bytes(data)
    res["binary"] = os.fspath(bin_path)
    return res


def format_inspect_report(res, show_contract=False, glossary=None):
    """Human-readable summary for `ode inspect` (read-only metadata; no verification performed)."""
    lines = [f"BINARY:   {res.get('binary', '?')} (not verified; run `ode audit --contract <ID>` to verify)"]
    say = lambda what, text: lines.append(f"  {what + ':':<18} {text}")
    for key, what in (("target", "TARGET"), ("abi", "ABI"), ("binary_b32", "BLAKE3(binary)")):
        if res.get(key):
            say(what, res[key])
    if res.get("contract_b32"):
        say("BLAKE3(contract)", res["contract_b32"])
    if res.get("symbol"):
        say("SYMBOL", res["symbol"])
    if obs := res.get("obligations"):
        reqs = obs["requires"]
        long_list = len(reqs) > 3 or len("; ".join(reqs)) > 80
        listed = " (listed below)" if long_list else f" ({'; '.join(reqs)})" if reqs else ""
        say("OBLIGATIONS", f"requires={obs['requires_count']}{listed}, needs={', '.join(obs['needs']) or 'none'}, stack={obs['stack']}")
        if long_list:
            lines.extend(f"                     {req}" for req in reqs)
        if obs.get("result_type"):
            say("RESULT TYPE", obs["result_type"])
        say("TRACE POLICY", obs["trace"])
    if code := res.get("code"):
        n = code["functions"]
        say("CODE", f"{n} function{'s' * (n > 1)}{f' ({n - 1} private)' if n > 1 else ''}, {code['bytes']} B")
        say("PROOF", f"{res['proof_bytes']} B in {PROOF_SECTION}")
    for cid in res.get("requires") or ():
        say("REQUIRES", cid)
    if show_contract and res.get("canonical_acc"):
        text, title = res["canonical_acc"], "--- EMBEDDED CONTRACT (.acc; not verified) ---"
        if glossary:
            text, title = ode_canon.render_with_glossary(text, glossary), "--- EMBEDDED CONTRACT (rendered with local glossary; not verified) ---"
        lines += ["", title, text.rstrip()]
    return "\n".join(lines)


def audit(data, cid, *, requires=(), verifier="both", verify_bin=None, verify2_script=None):
    """Check whether the file with these bytes keeps the contract with ID `cid`.

    `cid` is required (52-character lowercase base-32 BLAKE3 digest). `requires`: the texts of the
    contracts that functions which are not in it have to keep. If there are any, `verdict` is
    `"conditional"` and `requires` lists their IDs.
    """
    requires = [t.encode("utf-8") if isinstance(t, str) else t for t in requires]
    res = {"binary_b32": ode_canon.blake3_b32(data), "verdict": "refused", "errors": [], "verifiers": {}}
    if cid is None:
        res["errors"].append(
            "audit requires an explicit 52-character `--contract ID` "
            "(use `ode inspect FILE` to read an embedded contract without verifying)"
        )
        return res
    try:
        file = File.of(data)
        contract = file.contract
        text = contract.decode("utf-8")
        program = file.functions[-1].name == "_start"
        res.update(target=file.target, symbol=file.functions[-1].name, contract_b32=ode_canon.contract_id(contract), canonical_acc=text,
                   proof_bytes=len(file.proof), code={"functions": len(file.functions), "bytes": sum(len(f.code) for f in file.functions)})
        res["abi"] = {("x86-64", False): "SysV AMD64 (x86-64 C ABI)", ("arm64", False): "AAPCS64 (arm64 C ABI)",
                      ("x86-64", True): "Linux x86-64 system calls", ("arm64", True): "Linux AArch64 system calls"}[file.target, program]
    except (ValueError, UnicodeDecodeError) as exc:
        res["errors"].append(f"not a file that Ode writes: {exc}" if "contract_b32" not in res else str(exc))
        return res
    ids = [ode_canon.blake3_b32(t) for t in requires]
    if missing := [n for n in file.needs if n.removeprefix("accord_") not in ids]:
        res["errors"].append("it calls a function that is not in it, and has to keep the contract "
                             + ", ".join(n.removeprefix("accord_") for n in missing) + "; `--requires` gives the text")
        return res
    if extra := [i for i in ids if f"accord_{i}" not in file.needs]:
        res["errors"].append("it calls no function that has to keep the contract " + ", ".join(extra))
        return res
    res["obligations"] = _program_obligations(text) if program else _extract_acc_obligations(text)
    if not program:
        _memory_promises(res["obligations"], text, file.target == "arm64")
    res["verifiers"] = ask(data, cid, requires=requires, verifier=verifier, verify_bin=verify_bin, verify2_script=verify2_script)
    res["verifier_output"] = " | ".join(f"{k}: {v['output']}" for k, v in res["verifiers"].items())
    for name, v in res["verifiers"].items():
        if not v["ok"]:
            res["errors"].append(f"{name} refused (rc={v['returncode']}): {v['output']}")
    if res["errors"]:
        try:
            if where := delivered.difference(data):
                res["errors"].append(where)
        except ValueError as exc:
            res["errors"].append(str(exc))
    elif file.needs:
        res.update(verdict="conditional", requires=[n.removeprefix("accord_") for n in file.needs])
    else:
        res["verdict"] = "shown"
    return res


def audit_binary(bin_path, *, contract, verifier="both", verify_bin=None, verify2_script=None, requires=()):
    """`audit` of the file at a path against Carol's chosen 52-char `contract` ID."""
    res = {"binary": bin_path, "verdict": "refused", "errors": [], "chosen": contract}
    try:
        if not contract or not isinstance(contract, str) or not ode_canon.B32_RE.fullmatch(contract):
            raise ValueError(
                f"--contract must be a full 52-character lowercase base-32 BLAKE3 digest ([a-z2-7]{{52}}), "
                f"got {contract!r}"
            )
        with open(bin_path, "rb") as f:
            data = f.read()
        res.update(audit(data, contract, requires=requires, verifier=verifier, verify_bin=verify_bin, verify2_script=verify2_script))
    except (ValueError, OSError) as exc:
        res["errors"].append(str(exc))
    if res["errors"]:
        res["verdict"] = "refused"
        res.pop("requires", None)
    return res


def publish(path, file, *, requires=(), verifier="both", verify_bin=None, verify2_script=None):
    """Audits a file, and writes it only if it keeps its contract. `requires`: {name of a function: the contract it has to keep}."""
    data = file.bytes()
    cid = ode_canon.blake3_b32(file.contract)
    res = audit(data, cid, requires=dict(requires).values(), verifier=verifier, verify_bin=verify_bin, verify2_script=verify2_script)
    res["binary"] = os.fspath(path)
    if holds(res):
        delivered.publish(path, data, mode=0o777 if file.is_program else 0o666)
    return res


def holds(res):
    """Did an audit find what was asked, for the object alone or on the condition that it names?"""
    return res["verdict"] == "shown" or (res["verdict"] == "conditional" and bool(res.get("requires")))


def format_audit_report(res, show_contract=False, glossary=None):
    """The report of an audit, for the reader."""
    lines = [f"BINARY:   {res.get('binary', '?')}"]
    say = lambda what, text: lines.append(f"  {what + ':':<18} {text}")
    for key, what in (("target", "TARGET"), ("abi", "ABI"), ("binary_b32", "BLAKE3(binary)")):
        if res.get(key):
            say(what, res[key])
    if res.get("contract_b32"):
        say("BLAKE3(contract)", res["contract_b32"])
    if res.get("symbol"):
        say("SYMBOL", res["symbol"])
    if obs := res.get("obligations"):
        reqs = obs["requires"]
        long_list = len(reqs) > 3 or len("; ".join(reqs)) > 80
        listed = " (listed below)" if long_list else f" ({'; '.join(reqs)})" if reqs else ""
        say("OBLIGATIONS", f"requires={obs['requires_count']}{listed}, needs={', '.join(obs['needs']) or 'none'}, stack={obs['stack']}")
        if long_list:
            lines.extend(f"                     {req}" for req in reqs)
        if obs.get("result_type"):
            say("RESULT TYPE", obs["result_type"])
        say("TRACE POLICY", obs["trace"])
    if code := res.get("code"):
        n = code["functions"]
        say("CODE", f"{n} function{'s' * (n > 1)}{f' ({n - 1} private)' if n > 1 else ''}, {code['bytes']} B")
        say("PROOF", f"{res['proof_bytes']} B in {PROOF_SECTION}")
    if res.get("verifiers"):
        say("VERIFIERS", ", ".join(f"{k} ({v['output'].split()[0] if v['ok'] else 'refused'})" for k, v in res["verifiers"].items()))
    for cid in res.get("requires") or ():
        say("REQUIRES", cid)
    if res.get("requires"):
        say("VERDICT", "conditional (keeps its contract in every program where required contracts hold; `ode link` composes them)")
    else:
        say("VERDICT", res["verdict"])
    for err in res.get("errors") or ():
        say("ERROR", err)
    if show_contract and res.get("canonical_acc"):
        text, title = res["canonical_acc"], "--- CANONICAL CONTRACT (.acc) ---"
        if glossary:
            text, title = ode_canon.render_with_glossary(text, glossary), "--- CONTRACT (rendered with local glossary; hash is of canonical form) ---"
        lines += ["", title, text.rstrip()]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Hash-bound builder (`ode_tool.py pack`) & multi-object bundler
# ---------------------------------------------------------------------------

def _map_places_text(pl_text, canon_glossary, orig_sym, new_sym, is_export, extra_top_map=None):
    """Map definition calls and entry arguments in loop and check clauses."""
    if not pl_text:
        return pl_text
    definitions = {orig_sym: new_sym, **(extra_top_map or {})}
    values = {}
    for can, orig in canon_glossary.items():
        if can == 'contract' or '.' in can:
            continue
        if can.startswith('a'):
            if is_export:
                values[orig] = can
        else:
            definitions[orig] = can
    # Give explicit parameters precedence over generated slice lengths.
    for orig, can in list(values.items()):
        values.setdefault(orig + '_len', can + '_len')
    for orig, can in definitions.items():
        if can.startswith('C'):
            values.setdefault(orig, can)
    return ode_canon.remap_places(pl_text, definitions, values)


class PackProofError(SystemExit):
    """Structured prover refusal raised by `pack_verified` / `pack_bundle`, preserving exact
    original function name, bytecode offset, compile `line_map`, contract, and spec text."""

    def __init__(self, message, *, fn_sym=None, pc=None, reason="", info=None,
                 contract=None, spec_text=None, target="x86_64", extra_note="", also_failures=()):
        super().__init__(message)
        self.raw_message = message
        self.fn_sym = fn_sym
        self.pc = pc
        self.reason = reason
        self.info = info
        self.contract = contract
        self.spec_text = spec_text
        self.target = target
        self.extra_note = extra_note
        self.also_failures = list(also_failures)

    def format_diagnostic(self):
        """Render the full source-line, source-variable, multi-function proof diagnostic."""
        try:
            import ode_tool
            by_sym = {self.fn_sym: self.info} if (self.fn_sym and self.info) else {}
            diag, _ = ode_tool._source_stop(
                str(self), by_sym, self.pc, self.fn_sym, self.reason,
                self.target, self.contract, self.spec_text,
            )
            also_txt = ode_tool.format_also_proof_failures(
                self.also_failures, target=self.target, spec_text=self.spec_text,
            )
            parts = [s for s in (diag, self.extra_note, also_txt) if s]
            return "\n".join(parts) if parts else str(self)
        except Exception:
            return str(self)


_PREFILTER_FORK_CTX = None


def _prefilter_fork_worker(item):
    sym, ncases = item
    refute_conc, progs, full_spec_text, tgt, lines = _PREFILTER_FORK_CTX
    try:
        ref = refute_conc.refute_function(
            progs, sym, full_spec_text, tgt, cases=ncases, line_maps=lines,
        )
        return (sym, ref if ref.get("status") == "FALSE" else None)
    except Exception:
        return (sym, None)


def _prefilter_concrete(compiled_by_sym, export_sym, full_spec_text, target, orig_order=None):
    """Look for concrete counterexamples at the entry and all reachable helpers
    before running the symbolic prover. Checks entry first (preserving caller-attributed diagnostics),
    then every reachable helper in `orig_order`, reporting all concretely failing functions."""
    if os.environ.get("ODE_PREFILTER", "1") == "0":
        return
    if not compiled_by_sym or export_sym not in compiled_by_sym:
        return
    try:
        import estimate, refute_conc
        tgt = "x86_64" if target in ("x86-64", "x86_64") else "arm64"
        sp = ode.Spec(full_spec_text)
        progs = {}
        for sym, info in compiled_by_sym.items():
            elf = info.get("elf")
            if not elf:
                continue
            progs[sym] = estimate.decode_object(elf, sym)
        if export_sym not in progs:
            return
        lines = {sym: compiled_by_sym[sym]["line_map"] for sym in progs}
        check_order = [export_sym]
        for s_nm in (orig_order or ()):
            if s_nm != export_sym and s_nm in progs and s_nm not in check_order:
                check_order.append(s_nm)
        to_check = []
        for sym in check_order:
            c = sp.contracts.get(sym)
            if not c:
                continue
            if sym == export_sym and c.get("calling"):
                continue
            to_check.append((sym, c, 16 if sym == export_sym else 32))
        failing = []
        raw_jobs = os.environ.get("ODE_PROVE_JOBS", "").strip()
        try:
            pf_jobs = max(1, int(raw_jobs)) if raw_jobs else max(1, min(os.cpu_count() or 1, 16))
        except ValueError:
            pf_jobs = 1
        import threading
        if (pf_jobs > 1 and len(to_check) >= 4 and os.name == "posix" and hasattr(os, "fork")
                and threading.active_count() == 1):
            import multiprocessing
            from concurrent.futures import ProcessPoolExecutor
            global _PREFILTER_FORK_CTX
            _PREFILTER_FORK_CTX = (refute_conc, progs, full_spec_text, tgt, lines)
            try:
                with ProcessPoolExecutor(
                    max_workers=min(pf_jobs, len(to_check)),
                    mp_context=multiprocessing.get_context("fork"),
                ) as pool:
                    by_sym = dict(pool.map(_prefilter_fork_worker, [(s, n) for s, _, n in to_check]))
            finally:
                _PREFILTER_FORK_CTX = None
            for sym, c, _ in to_check:
                ref = by_sym.get(sym)
                if ref is not None:
                    failing.append((sym, c, ref))
        else:
            for sym, c, ncases in to_check:
                try:
                    ref = refute_conc.refute_function(
                        progs, sym, full_spec_text, tgt, cases=ncases, line_maps=lines,
                    )
                except Exception:
                    continue
                if ref.get("status") == "FALSE":
                    failing.append((sym, c, ref))
    except Exception:
        # Never block verification if concrete pre-filter cannot simulate a construct (e.g. vector/custom).
        return
    if not failing:
        return
    sym0, c0, ref0 = failing[0]
    # the counterexample, and for code that moves words through vector registers where each went
    note = [refute_conc.format_refutation(ref0, sym0)] + refute_conc.lane_trace(
        progs, sym0, full_spec_text, tgt, lines, numbers=ref0["numbers"])
    also = []
    for sym_i, c_i, ref_i in failing[1:]:
        also.append({
            "fn_sym": sym_i,
            "pc": None,
            "reason": f"refused with a proof: concrete execution disagrees with contract ({ref_i['reason']})",
            "info": compiled_by_sym.get(sym_i),
            "contract": c_i,
        })
    raise PackProofError(
        f"refused with a proof in {sym0}: {ref0['reason']}",
        fn_sym=sym0, pc=None,
        reason=f"refused with a proof: concrete execution disagrees with contract ({ref0['reason']})",
        info=compiled_by_sym.get(sym0), contract=c0, spec_text=full_spec_text,
        target=target, extra_note="\n".join(note), also_failures=also,
    )


def _raise_pack_proof_error(exc, stmt_path, proof_path, inv_rename, compiled_by_sym, full_spec_text, target, def_rename=None):
    """Locate the exact failing function & PC while `stmt_path` is still on disk and raise `PackProofError`."""
    import prove
    msg = str(exc)
    pc, can_sym, reason = prove.locate_failure(stmt_path, proof_path, msg)
    orig_sym = inv_rename.get(can_sym, can_sym)
    sym_map = {}
    if def_rename:
        sym_map.update({k: v for k, v in def_rename.items() if k and v and k != v})
    if inv_rename:
        sym_map.update({k: v for k, v in inv_rename.items() if k and v and k != v})
    if sym_map:
        def _demangle_syms(txt):
            # Replace canonical helper/export symbols (`h0`, ..., `accord_<52>`) and spec `def` names (`f0`, `f7`, ...).
            keys = sorted(sym_map.keys(), key=len, reverse=True)
            if not keys:
                return txt
            pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in keys) + r")\b")
            return pat.sub(lambda m: sym_map[m.group(1)], txt)
        if reason:
            reason = _demangle_syms(reason)
        if inv_rename:
            fn_keys = sorted((k for k, v in inv_rename.items() if k and v and k != v), key=len, reverse=True)
            if fn_keys:
                fpat = re.compile(r"\b(" + "|".join(re.escape(k) for k in fn_keys) + r")\b")
                msg = fpat.sub(lambda m: inv_rename[m.group(1)], msg)
    else:
        _demangle_syms = lambda txt: txt
    info = compiled_by_sym.get(orig_sym) if (compiled_by_sym and orig_sym) else None
    contract = None
    if full_spec_text and orig_sym:
        try:
            sp = ode.Spec(full_spec_text)
            contract = sp.contracts.get(orig_sym)
        except Exception:
            contract = None
    # The source report for both check and pack reads the counters from msg.
    extra_note = ("NOTE: the quick search stopped early; the full search found no proof."
                  if prove.BOTH_SEARCHES in msg else "")
    also_out = []
    sp_all = None
    if full_spec_text and getattr(exc, "also", None):
        try:
            sp_all = ode.Spec(full_spec_text)
        except Exception:
            sp_all = None
    for item in getattr(exc, "also", ()) or ():
        o_sym = inv_rename.get(item["can_sym"], item["can_sym"])
        also_out.append({
            "fn_sym": o_sym,
            "pc": item["pc"],
            "reason": _demangle_syms(item["reason"]) if item.get("reason") else item["reason"],
            "info": compiled_by_sym.get(o_sym) if compiled_by_sym else None,
            "contract": sp_all.contracts.get(o_sym) if sp_all else None,
        })
    raise PackProofError(
        msg, fn_sym=orig_sym, pc=pc, reason=reason, info=info,
        contract=contract, spec_text=full_spec_text, target=target, extra_note=extra_note,
        also_failures=also_out,
    ) from exc


_UNSET = object()


def inner_lines(lines, file):
    """What the proof section of a file says before the proof, from the lines of a statement: the contracts of its private functions, the
    names that the definitions of a required contract have here, and those definitions that its own contract does not have."""
    assumed, contracts, definitions, here = {}, {}, [], None
    for line in statement.for_verifiers(lines, file.contract.decode("utf-8")):
        kind, *rest = line.split()
        if kind == "assume":
            assumed[rest[0]] = line
        elif kind == "fn":
            here = contracts.setdefault(rest[0], [])
        elif kind == "def":
            definitions.append(line)
        elif kind not in ("i", "machine"):
            here.append(line)
    *private, last = file.functions
    return [*(line for f in private for line in (f"fn {f.name}", *contracts[f.name])), *(assumed[n] for n in file.needs), f"fn {last.name}", *definitions]


def pack_bundle(
    functions,
    full_spec_text,
    out_obj,
    *,
    target,
    places_by_sym=None,
    glossary_out=None,
    verify_bin=None,
    compiled_by_sym=None,
    verifier="both",
    verify2_script=None,
    contract_name=_UNSET,
    search=None,
    requires=None,
    proof=None,
):
    """Prove compiled functions, and write them with their contract and the proof to one file, if the verifiers accept it.

    - `functions`: each after those that it calls, the last the one that is exported, under the names that the source gives them.
    - `requires`: the contracts of the functions that are called and are not among these: {symbol: text}.
    - `proof`: the proof section of a file with these functions. Then none is searched for.
    """
    if search is not None:
        search.clear()  # Packing can stop before proof discovery starts.
    *private, export_orig_sym = [f.name for f in functions]
    cname = export_orig_sym if contract_name is _UNSET else contract_name
    canon = ode_canon.canonicalize(full_spec_text, contract_name=cname)
    hash_sym = canon["symbol"]
    helper_rename = {orig: f"h{idx}" for idx, orig in enumerate(private)}
    rename_map = helper_rename | {export_orig_sym: hash_sym}
    requires = dict(requires or {})
    if hash_sym in requires:
        raise ValueError(f"`{export_orig_sym}` relies on itself: it calls a function by the contract that is its own, "
                         f"{canon['contract_id']}. Call it by its name, with a `decreases` that shows that the calls end")
    file = File(target, tuple(f.renamed(rename_map) for f in functions), canon["canonical"].encode("utf-8"), proof or b"")
    if missing := [n for n in file.needs if n not in requires]:
        raise ValueError(f"call to external symbol `{missing[0]}` is missing from this bundle")
    if glossary_out and os.path.realpath(out_obj) == os.path.realpath(glossary_out):
        raise ValueError("object and glossary need distinct output paths")
    if os.path.lexists(out_obj) and not os.path.isfile(out_obj):
        raise ValueError("the output object must be a regular file")

    if proof is None:
        file = _proved(file, functions, canon, full_spec_text, rename_map, requires, places_by_sym or {}, compiled_by_sym, search)
    res = publish(out_obj, file, requires={n: requires[n] for n in file.needs}, verifier=verifier, verify_bin=verify_bin, verify2_script=verify2_script)
    res["glossary"] = canon["glossary"]
    if holds(res) and glossary_out:
        delivered.publish(glossary_out, (json.dumps({k: canon[k] for k in ("contract_id", "glossary")}, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    if helper_rename:
        res["helper_map"] = helper_rename
    return res


def _proved(file, functions, canon, full_spec_text, rename_map, requires, places_by_sym, compiled_by_sym, search):
    """The file with a proof."""
    target, orig_order, export_orig_sym, hash_sym = file.target, [f.name for f in functions], functions[-1].name, file.functions[-1].name
    bound_spec = ode_canon.bind_symbol(canon["canonical"], hash_sym)
    helper_spec, top_map = ode_canon.build_helper_spec(
        full_spec_text, export_orig_sym, {o: n for o, n in rename_map.items() if n != hash_sym}, canon,
        extra_place_texts=[*places_by_sym.values()],
    )
    combined_spec = bound_spec + ("\n" + helper_spec if helper_spec else "")
    given = assumed(requires, combined_spec)
    top_map.update((f"{symbol}__{theirs}", ours) for symbol, (_, names) in given.items() for theirs, ours in names.items())

    with tempfile.TemporaryDirectory(prefix="ode_pack_") as tmp:
        input_obj = os.path.join(tmp, "input.o")
        with open(input_obj, "wb") as f:
            f.write(file.bytes())
        prove_items = []
        for orig in orig_order:
            new_nm = rename_map[orig]
            pl = _map_places_text(
                places_by_sym.get(orig, ""), canon["glossary"], orig, new_nm, orig == export_orig_sym,
                extra_top_map=top_map,
            )
            prove_items.append((input_obj, new_nm, pl))
        inv_rename = {v: k for k, v in rename_map.items()}
        def_rename = {
            can: orig for can, orig in canon["glossary"].items()
            if isinstance(orig, str) and can != "contract" and "." not in can and not re.fullmatch(r"a\d+", can)
        }
        for orig_d, can_d in (top_map or {}).items():
            if isinstance(can_d, str) and can_d != orig_d:
                def_rename.setdefault(can_d, orig_d)
        # Validate every function's contract and ELF statement upfront BEFORE concrete simulation
        # or proving helper #1 so invalid `requires`/`ensures`/`disjoint` fail immediately.
        try:
            ordered_fns = statement.ordered([(obj, sym) for obj, sym, _ in prove_items], assumed=given)
            stmt_lines = statement.statement(combined_spec, ordered_fns, assumed=given)
        except SystemExit as exc:
            _raise_pack_proof_error(
                exc, "", "", inv_rename, compiled_by_sym, full_spec_text, target, def_rename=def_rename,
            )
        _prefilter_concrete(
            compiled_by_sym, export_orig_sym, full_spec_text, target,
            orig_order=(orig_order if len(orig_order) > 1 else None),
        )
        import prove
        stmt_path = os.path.join(tmp, "bundle.statement")
        raw_path = os.path.join(tmp, "bundle.raw.proof")
        try:
            prove.prove(
                combined_spec, prove_items, stmt_path, raw_path,
                collect_all=(len(orig_order) > 1),
                stmt_lines=stmt_lines,
                search=search,
                assumed=given,
            )
        except SystemExit as exc:
            _raise_pack_proof_error(
                exc, stmt_path, raw_path, inv_rename, compiled_by_sym, full_spec_text, target,
                def_rename=def_rename,
            )
        finally:
            if search is not None:
                for symbol, entry in search.items():
                    entry['function'] = inv_rename.get(symbol, symbol)
        with open(raw_path, "r", encoding="utf-8", newline="") as rf:
            raw_proof = rf.read()
    return file.with_proof(*inner_lines(stmt_lines, file), *statement.records(raw_proof.encode("utf-8")))


def pack_verified(
    source_path,
    out_obj,
    *,
    fn_name=None,
    target=None,
    glossary_out=None,
    verify_bin=None,
    proof_from=None,
    parsed_override=None,
    root_parser=None,
    stores=(),
    verifier="both",
    verify2_script=None,
    search=None,
):
    """Compile Ode 2.0 `.ode`, bind symbol to `accord_<52-char-b32>`, embed `.accord`, prove, and audit.

    Refuses contractless or non-`extern "C"` entries loudly. If `proof_from` is given, use the
    complete certificate in that object instead of proving, even for a single function. If supplied,
    the `search` dictionary receives only this invocation's attempts, even on early failure.
    """
    if search is not None:
        search.clear()
    import odec, ode_unified
    src_text = odec.read_source(source_path)
    parsed = parsed_override if parsed_override is not None else ode_unified.parse_unified(
        src_text, source_path,
        stores=stores, target=target, verifier=verifier, root_parser=root_parser,
    )
    # Type the module as a whole, but select a machine implementation
    # only for the entry and the functions its instructions actually call.
    roots = parsed['root_fns']
    selected = ode_unified.named_fn(parsed, fn_name, source_path) if fn_name else None
    if not roots:
        raise ValueError(f"{source_path}: no `fn` found for target {target!r}")
    if selected is not None:
        fn_rec = selected
        if not fn_rec.get("extern_c"):
            raise ValueError(
                f'{source_path}: cannot pack private `fn {fn_rec["name"]}`; '
                f'mark it `extern "C" fn` to export a C-ABI object'
            )
    else:
        c_roots = [f for f in roots if f.get("extern_c")]
        if not c_roots:
            raise ValueError(
                f'{source_path}: no `extern "C" fn` entry found to pack '
                f'(mark the exported entry `extern "C" fn`)'
            )
        fn_rec = c_roots[-1]
    chosen_fn = fn_rec['name']
    use_target = target or parsed['target']

    # Collect all lowering/stack/register errors across every reachable function in one pass
    # instead of aborting on the first failing helper in a multi-function module.
    deps_map = parsed.get("deps") or {}
    reach_order = []
    reach_seen = set()
    def _walk_reach(nm):
        if nm in reach_seen:
            return
        reach_seen.add(nm)
        for d in sorted(deps_map.get(nm, ())):
            _walk_reach(d)
        reach_order.append(nm)
    _walk_reach(chosen_fn)
    hl_errors = []
    for rnm in reach_order:
        rec_r = parsed["fns_by_name"].get(rnm)
        if not rec_r:
            continue
        im_r = (rec_r.get("impls") or {}).get(use_target)
        if im_r and im_r.get("hl_err"):
            hl_errors.append((rnm, im_r["hl_err"]))
    if hl_errors:
        # Filter out redundant cascading `while calling` wrappers whose callee error is already listed.
        root_errs = [
            (rnm, em) for rnm, em in hl_errors
            if not ("\n  while calling `" in em and any(
                f"\n  while calling `{cnm}` from `{rnm}`" in em for cnm, _ in hl_errors if cnm != rnm
            ))
        ] or hl_errors
        max_show = 12
        shown = root_errs[:max_show]
        combined = shown[0][1]
        for rnm, em in shown[1:]:
            combined += f"\n\nalso, in fn `{rnm}`:\n{em}"
        if len(root_errs) > max_show:
            combined += f"\n\n(... and {len(root_errs) - max_show} more error(s))"
        raise ode_unified.UnifiedErr(combined)

    impl = ode_unified._select_impl(fn_rec, use_target, source_path)
    if impl is not None and impl["calling_text"] is not None:
        raise ValueError(
            f"{source_path}: exported C-ABI function `{chosen_fn}` cannot declare custom `calling {{ ... }}`"
        )

    # Build symbol -> fn_name map and compile reachable local callees in topological order.
    sym_to_fn = {f["symbol"]: f["name"] for f in parsed["fns"]}
    compiled = {}
    functions = {}
    topo_fns = []
    requires = {}
    visiting = set()
    visited = set()

    def visit(name):
        if name in visited or name in visiting:
            return
        visiting.add(name)
        inf = odec.compile_info(source_path, name, target=use_target, parsed=parsed)
        compiled[name] = inf
        functions[name] = File.of(inf["elf"])
        for csym in delivered.called(inf["elf"]):
            if csym == inf["symbol"]:
                continue  # direct self-recursion
            if csym in parsed["contracts"]:
                requires[csym] = parsed["contracts"][csym]
                continue
            if csym not in sym_to_fn:
                pretty = (parsed.get("pretty_names") or {}).get(csym, csym)
                spec_defs = set()
                for raw_def in parsed.get("spec_defs") or ():
                    dm = re.match(r"^\s*spec\s+fn\s+([A-Za-z_]\w*)\b", raw_def or "")
                    if dm:
                        spec_defs.add(dm.group(1))
                if csym in spec_defs:
                    raise ValueError(
                        f"{source_path}: `{name}` calls `{pretty}`, which is a specification `spec fn`: the code calls "
                        f"only `fn`s. Write a `fn` that computes it, with a contract that `ensures result == {pretty}(...)`, "
                        f"and call that"
                    )
                raise ValueError(
                    f"{source_path}: `{name}` calls `{pretty}`, which is not defined in this `.ode` file"
                )
            visit(sym_to_fn[csym])
        visiting.remove(name)
        visited.add(name)
        topo_fns.append(name)

    visit(chosen_fn)

    several = len(topo_fns) > 1
    spec_text, cname = ode_unified.extract_spec(
        parsed, target_key=use_target, fn_name=None if several else chosen_fn, include_calling=several, src=source_path,
        **({"fn_names": topo_fns} if several else {}),
    )
    compiled_by_sym = {compiled[n]["symbol"]: compiled[n] for n in topo_fns}
    try:
        return pack_bundle(
            [f for n in topo_fns for f in functions[n].functions],
            spec_text,
            out_obj,
            target=functions[chosen_fn].target,
            places_by_sym={s: inf.get("places", {}).get(s, "") for s, inf in compiled_by_sym.items()},
            glossary_out=glossary_out,
            verify_bin=verify_bin,
            compiled_by_sym=compiled_by_sym,
            verifier=verifier,
            verify2_script=verify2_script,
            search=search,
            requires=requires,
            proof=None if proof_from is None else delivered.proof_of(proof_from),
            **({} if several else {"contract_name": cname}),
        )
    except ode_fit.Unfit as x: raise x.of(source_path, parsed["pretty_names"]) from None


# ---------------------------------------------------------------------------
# Concrete specification evaluator (`ode_tool.py spec-test`)
# ---------------------------------------------------------------------------

def run_spec_test(acc_path, fn_name, raw_args, glossary_path=None, stores=()):
    """Evaluate a `spec fn` inside an Accord `.acc` or Ode 2.0 `.ode` file on concrete JSON inputs."""
    import ode_unified
    with open(acc_path, "r", encoding="utf-8") as f:
        text = f.read()
    if acc_path.endswith(".acc") or re.search(r"(?m)^contract\b", text):
        if ode_canon.HASH_ACC_RE.fullmatch(os.path.basename(acc_path)):
            info = ode_canon.canonicalize(text)
            ode_canon.check_acc_filename(acc_path, info["contract_id"])
        sp = ode.Spec(text)
    else:
        parsed = ode_unified.parse_unified(text, acc_path, stores=stores)
        text = "\n\n".join(parsed["spec_defs"]) + "\n"
        sp = ode.Spec(text)
    target_fn = fn_name
    if target_fn not in sp.fns and glossary_path:
        with open(glossary_path, "r", encoding="utf-8") as f:
            gdata = json.load(f)
        g = gdata.get("glossary", gdata)
        inv = {v: k for k, v in g.items()}
        if target_fn in inv:
            target_fn = inv[target_fn]
    parsed_args = [json.loads(a) for a in raw_args]
    return sp.call(ode.Numbers(), target_fn, *parsed_args)
