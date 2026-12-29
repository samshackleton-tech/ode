"""Build a closed Accord order using equations from other chosen orders.

This is an authoring operation. It imports no calling convention, machine
code, proof, or promise that an implementation exists. The sole output
format is the ordinary canonical contract understood by either verifier.
"""
from collections import defaultdict

import ode_canon as canon


def compose(text, bindings, read):
    """Bind a local name to (full contract ID, canonical spec function).

    `read(id)` supplies that contract's bytes. Use `f0`, `f1`, ... as
    printed in that exact order, not a name supplied by its producer.
    Definitions within an order share a namespace; two orders never do.
    Like `canonicalize`, return the closed text, ID, symbol and glossary.
    """
    consts, fns, claims = canon._parse_acc_ast(text)
    if len(claims) != 1:
        raise ValueError('compose needs one contract')
    by_id = defaultdict(dict)
    for alias, (cid, fn) in bindings.items():
        if not canon.B32_RE.fullmatch(cid):
            raise ValueError('an equation reference needs a full contract ID')
        if (not alias.isascii() or not alias.isidentifier() or canon.tokenize(alias)[0].kind != 'IDENT'
                or alias in canon.BUILTINS or alias in consts or alias in fns):
            raise ValueError(f'expected a fresh local name for an equation: {alias!r}')
        if fn in by_id[cid]:
            raise ValueError(f'already selected {cid}:{fn}')
        by_id[cid][fn] = alias

    # Reserve even names that occur only inside the buyer's expressions.
    # An accidental reference to another order's helper must stay an error.
    taken = {t.val for t in canon.tokenize(text)} | set(bindings)
    local = [canon.format_declaration(d) for d in (*consts.values(), *fns.values())]
    blocks = []
    for i, (cid, selected) in enumerate(sorted(by_id.items())):
        raw = read(cid)
        if not isinstance(raw, bytes) or canon.blake3_b32(raw) != cid:
            raise ValueError(f'expected the bytes of {cid}')
        canon.contract_id(raw)              # it refuses a text that is not in canonical form
        order = raw.decode('utf-8')
        cs, fs, goals = canon._parse_acc_ast(order)
        for name in selected:
            if name not in fs:
                raise ValueError(f'no specification function {name} in {cid}')
        declarations = [*cs.values(), *fs.values()]
        prefix = f'eq{i}_'
        while any(prefix + d.name in taken for d in declarations):
            prefix += '_'
        names = {d.name: selected.get(d.name, prefix + d.name) for d in declarations}
        body = [canon.format_declaration(canon.renamed_declaration(d, names)) for d in declarations]
        # Rebuild the source order after rebinding, with the local
        # definitions in scope. Detect capture even in a transitive use.
        original = canon.format_declaration(canon.renamed_declaration(next(iter(goals.values())), names))
        if canon.canonicalize('\n'.join(local + body + [original]))['canonical'] != order:
            raise ValueError(f'local names change an equation from {cid}')
        blocks.extend(body)

    result = canon.canonicalize('\n'.join(blocks + [text]))
    live = {v for k, v in result['glossary'].items() if k.startswith('f') and '.' not in k}
    for name in bindings:
        if name not in live:
            raise ValueError(f'the contract does not use {name}')
    return result
