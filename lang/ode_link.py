"""Several files become one (`ode link`), and archives of objects. Nothing here is relied on: what comes out is audited like any other
file, and an archive is only its members, each of which is audited by itself.
"""
import itertools
from pathlib import Path
import re

import delivered
import ode_audit
import ode_canon as canon
import statement
from delivered import File

MAGIC = b"!<arch>\n"


# -- archives: how a library of several functions is delivered to a C linker

def _header(i, size):
    # A short System V member name, zero timestamp and ownership, mode 0644.
    name = f"{i}.o/"
    if not 0 < size < 10**10 or len(name) > 16:
        raise ValueError("member does not fit in an ar header")
    return f"{name:16}{0:<12}{0:<6}{0:<6}{644:<8}{size:<10}`\n".encode("ascii")


def archive(members):
    data = bytearray(MAGIC)
    for i, member in enumerate(members):
        data += _header(i, len(member)) + member + b"\n" * (len(member) % 2)
    if data == MAGIC:
        raise ValueError("expected at least one object")
    return bytes(data)


def members(data):
    """Read every member, including its boundary, from one snapshot."""
    at = len(MAGIC)
    if not data.startswith(MAGIC) or at == len(data):
        raise ValueError("expected a nonempty archive of Ode objects")
    result = []
    while at < len(data):
        header = data[at:at + 60]
        size = header[48:58].rstrip(b" ")
        if not size.isdigit() or header != _header(len(result), int(size)):
            raise ValueError(f"invalid ar member header at byte {at}")
        at += 60
        end = at + int(size)
        if end > len(data) or end % 2 and data[end:end + 1] != b"\n":
            raise ValueError(f"incomplete ar member at byte {at}")
        result.append(data[at:end])
        at = end + end % 2
    return result


def orders(directory):
    """The contracts that were chosen: {name of the function: its text}, from a folder of `<contract ID>.acc` files, or one .acc file."""
    root = Path(directory)
    files = [root] if root.is_file() else sorted(root.iterdir()) if root.is_dir() else []
    if not files:
        raise ValueError("expected a folder of <contract ID>.acc files, or one .acc file")
    result = {}
    for p in files:
        if not p.is_file() or p is not root and not canon.HASH_ACC_RE.fullmatch(p.name):
            raise ValueError(f"expected only hash-named .acc files, found {p.name}")
        content = p.read_bytes()
        canon.check_acc_filename(p, canon.blake3_b32(content))
        try:
            cid = canon.contract_id(content)
        except ValueError as exc:
            raise ValueError(f"{p.name}: {exc}") from None
        result[canon.accord_symbol(cid)] = content
    return result


def audit(data, wanted, *, verifier="both"):
    """Audit an archive against the contracts that were chosen, by their IDs: exactly one member for each, which keeps it."""
    report = dict(kind="library", binary_b32=canon.blake3_b32(data), verdict="refused", members=[], errors=[])
    try:
        found, wanted = {}, set(wanted)
        for raw in members(data):
            cid = canon.blake3_b32(delivered.contract_of(raw))
            if cid in found:
                raise ValueError(f"duplicate contract: {cid}")
            if cid not in wanted:
                raise ValueError(f"library member differs from the chosen contracts: {cid}")
            found[cid] = raw
        if missing := wanted - found.keys():
            raise ValueError("missing library contracts: " + ", ".join(sorted(missing)))
        for cid, raw in found.items():
            r = ode_audit.audit(raw, cid, verifier=verifier)
            report.setdefault("target", r.get("target"))
            report["verifiers"] = r["verifiers"]
            if r["verdict"] != "shown":
                raise ValueError(f"{cid}: " + "; ".join(r["errors"]))
            if r["target"] != report["target"]:
                raise ValueError("members for different machines in the same archive")
            report["members"].append(r)
        report["verdict"] = "shown"
    except ValueError as exc:
        report["errors"].append(str(exc))
    return report


# -- one file from several

_CALLED = re.compile(r"(?<=\(call )[^ ()]+")


class Part:
    """A file taken apart: its functions, and what its proof section says, in lines."""

    def __init__(self, data):
        self.file = File.of(data)
        self.name = self.file.functions[-1].name
        self.text = self.file.contract.decode("utf-8")
        if self.name not in ("_start", canon.accord_symbol(canon.blake3_b32(self.file.contract))):
            raise ValueError(f"it exports `{self.name}`, which is not the name of its contract")
        head = re.split(r"(?m)^\s*executable\s*\{", self.text, maxsplit=1)[0]
        self.own = {line.split()[1]: line for line in statement.definitions(head)}   # the definitions of its contract
        self.definitions = dict(self.own)                                           # and those of its proof
        self.relies, self.contracts, self.proofs, self._says = {}, {}, {}, {}
        here = stray = []
        for line in statement.records(self.file.proof):
            word, *rest = line.split() or [""]
            if word == "for":
                here = self.proofs.setdefault(rest[0], [])
            elif self.proofs:
                here.append(line)
            elif word == "fn":
                here = self.contracts.setdefault(rest[0], [])
            elif word == "def":
                self.definitions[rest[0]] = line
            elif word == "assume":
                self.relies[rest[0]] = rest[1:]
            elif word:
                here.append(line)
        names = [f.name for f in self.file.functions]
        if stray or [*self.contracts] != names or [*self.proofs] != names or {*self.relies} != {*self.file.needs}:
            raise ValueError("its proof section is not of the functions that it has and requires")

    def says(self, name):
        """A definition with a mark wherever it uses another; and which those are."""
        if name not in self._says:
            used = []
            def mark(m):
                if m[0] not in self.definitions:
                    return m[0]                                                     # a function of the language
                used.append(m[0])
                return "#"
            self._says[name] = statement.definition_shape(_CALLED.sub(mark, self.definitions[name])), used
        return self._says[name]

    def means(self, name):
        """What a definition says, with all that it uses, whatever they are called."""
        number, found, out = {name: 0}, [name], []
        for f in found:                                                             # it grows meanwhile
            text, used = self.says(f)
            for g in used:
                if g not in number:
                    number[g] = len(number)
                    found.append(g)
            out.append((text, tuple(number[g] for g in used)))
        return tuple(out)


def name_definitions(parts):
    """Names for the definitions of all parts, those that call before those that are called: {part: {its name: the name here}},
    and the lines of those that the contract of the first does not have. Two that say the same are one."""
    first = parts[0]
    by_name = {p.name: p for p in parts}
    known, taken = {}, set(first.own)
    here = {first.name: {f: f for f in first.own}}
    for f in first.own:
        known.setdefault(first.means(f), f)
    fresh = []
    for part in parts:
        names = here.setdefault(part.name, {})
        used_in_part = set(names.values())
        for f in part.definitions:
            if f in names:
                continue
            meaning = part.means(f)
            # Never merge two distinct definitions from the same part: a verifier shortcut on equal
            # definition names can skip proof lines that the original proof still carries.
            if meaning not in known or known[meaning] in used_in_part:
                new_name = next(n for n in itertools.chain((f,), (f"{f}_{k}" for k in itertools.count(2))) if n not in taken)
                taken.add(new_name)
                known.setdefault(meaning, new_name)
                fresh.append((part, f))
                names[f] = new_name
            else:
                names[f] = known[meaning]
            used_in_part.add(names[f])
        for target_name, ours_list in part.relies.items():
            other = by_name.get(target_name)
            if other is None:
                continue
            mapped = {f: names[ours] for f, ours in zip(other.own, ours_list, strict=True)}
            if len(set(mapped.values())) != len(mapped):
                raise ValueError(f"non-injective definition mapping while linking `{other.name}`")
            existing = here.get(other.name)
            if existing is None:
                here[other.name] = mapped
            elif existing != mapped:
                raise ValueError(f"conflicting definition mappings while linking `{other.name}`")
    rename = lambda part, line: canon.remap_proof_expr(line, here[part.name], {})
    return here, [rename(part, part.definitions[f]).replace(f"def {f} ", f"def {here[part.name][f]} ", 1) for part, f in fresh]


def joined(files, *, requires=()):
    """One file from several: the function, or the program, of the first, with the functions of the others inside it.

    Each of the others keeps a contract that one of them requires. A contract that none of them keeps has to be among
    `requires`: then the result requires it.
    """
    given = {}
    for data in files:
        part = Part(data)
        if part.name in given:
            raise ValueError(f"two files keep the contract {part.name.removeprefix('accord_')}")
        given[part.name] = part
    first = next(iter(given.values()))
    if len({p.file.target for p in given.values()}) > 1:
        raise ValueError("files for different machines")
    parts, done = [], set()

    def visit(name, path):
        if name in path:
            ring = " -> ".join(n.removeprefix("accord_") for n in [*path[path.index(name):], name])
            raise ValueError(f"these contracts rely on each other, so nothing shows that a call ever ends: {ring}")
        if name not in given:
            if name not in requires:
                raise ValueError(f"no file keeps the contract {name.removeprefix('accord_')}, which {path[-1].removeprefix('accord_')} requires")
        elif name not in done:
            done.add(name)
            for other in given[name].file.needs:
                visit(other, [*path, name])
            parts.append(given[name])               # after those that it calls

    visit(first.name, [])
    if extra := given.keys() - {p.name for p in parts}:
        raise ValueError("nothing requires the contract " + ", ".join(sorted(n.removeprefix("accord_") for n in extra)))

    here, definitions = name_definitions(parts[::-1])
    arm = first.file.target == "arm64"
    functions, contracts, proofs, assumed = [], [], [], {}
    entry = {}                                      # the names of the functions that keep a contract
    for part in parts:
        names = here[part.name]
        rename = lambda line: canon.remap_proof_expr(line, names, {})
        local = {f.name: f"h{len(functions) + k}" for k, f in enumerate(part.file.functions)}
        if part is first:
            local[part.name] = part.name
        entry[part.name] = local[part.name]
        functions += [f.renamed(entry | local) for f in part.file.functions]
        for f in part.file.functions[:-1]:
            contracts += [f"fn {local[f.name]}", *map(rename, part.contracts[f.name])]
        if part is not first:                       # what it promised to others is now a step of the proof
            lines, _ = statement.assumed_lines(local[part.name], part.text, names, arm)
            contracts += [line for line in lines if not line.startswith(("assume ", "machine "))]
        for n, ours in part.relies.items():
            if n not in given:
                assumed.setdefault(n, " ".join(["assume", n, *(names[f] for f in ours)]))
        for f in part.file.functions:
            proofs += [f"for {local[f.name]}", *map(rename, part.proofs[f.name])]
    whole = File(first.file.target, tuple(functions), first.file.contract)
    return whole.with_proof(*contracts, *(assumed[n] for n in whole.needs), f"fn {first.name}", *definitions, *proofs)


def join(files, out, *, requires=(), verifier="both"):
    """Writes the file that is `joined` from these, if it passes an audit. `requires`: {name of a function: its contract}."""
    whole = joined(files, requires=requires)
    return ode_audit.publish(out, whole, requires={n: requires[n] for n in whole.needs}, verifier=verifier)
