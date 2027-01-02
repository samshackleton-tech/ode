"""Accord 1: the reader of its contracts, their canonical text and ID, and what they ask in the terms of today's prover.

The language is that of `paper/ACCORD-LANGUAGE.pdf`. `source` takes an `.ode` text in which a function implements an
Accord 1 contract,

    extern "C" fn find(a, b) = "<ID>" { ... }

and gives the text that the rest of the compiler reads, with the contract restated in the terms of the prover. Nobody has to
rely on that step. A proof brings the restated contract with it, and a verifier finds whether that says what the contract says
(`proof-core/Accord1Same.lean`)."""
from dataclasses import replace
import os
import re

import ode_canon
TOK = re.compile(r'\s+|//[^\n]*|([a-z2-7]{52}(?!\w)|[0-9]+|[A-Za-z_]\w*|"(?:[^"\\\n]|\\[nt"\\]|\\x[0-9a-f]{2})*"|\.\.<|\+\+|\*\*|!=|<=|>=|[-+*<>=(){}\[\],:.])')
KEY = set('''accord definition procedure object program spec state storage takes returns may others requires ensures always
leaves creates ends where decreases if then else every some sum list in has of and or not xor bitand bitor div mod old true false
aligned bytes stack any change reveal everything use run forever open kind len int bool u8 u16 u32 u64 i8 i16 i32 i64'''.split())
KINDS = {'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64', 'int', 'bool'}
class Bad(Exception): pass
class NoValue(Bad): pass
def lex(s):
    if any(c != '\n' and not ' ' <= c <= '~' for c in s): raise Bad('only printable ASCII and line feeds')
    if re.search(r'(?<![A-Za-z0-9_])(?![a-z2-7]{52}(?!\w))[0-9]+[A-Za-z_]', re.sub(r'//[^\n]*|"(?:[^"\\\n]|\\.)*"', ' ', s)): raise Bad('a number runs into a letter')
    i, out = 0, []
    while i < len(s):
        m = TOK.match(s, i)
        if not m: raise Bad('character %r' % s[i])
        if m.group(1): out.append(m.group(1))
        i = m.end()
    return out + ['<end>']
COMP = ('=', '!=', '<', '<=', '>', '>=')
JOINS = COMP + ('+', '-', '*', 'div', 'mod', '**', '++', '..<', 'xor', 'bitand', 'bitor', 'and', 'or')
WORDS = ('if', 'every', 'some', 'sum', 'list')
class P:
    def __init__(s, t): s.t, s.i = t, 0
    def pk(s, n=0): return s.t[min(s.i + n, len(s.t) - 1)]
    def nx(s): s.i += 1; return s.t[s.i - 1]
    def eat(s, x):
        if s.pk() != x: raise Bad('expected %r, found %r after %s' % (x, s.pk(), ' '.join(s.t[max(0, s.i-6):s.i])))
        return s.nx()
    def opt(s, x): return s.pk() == x and bool(s.nx())
    def name(s):
        n = s.nx()
        if not re.match(r'[A-Za-z_]\w*$', n) or n in KEY or re.match(r'[a-z2-7]{52}$', n): raise Bad('%r is not a name, after %s' % (n, ' '.join(s.t[max(0, s.i-6):s.i-1])))
        return n
    def seq(s, f):
        r = [f()]
        while s.opt(','): r.append(f())
        return r
    def until(s, close, f):
        r = [] if s.pk() == close else s.seq(f); s.eat(close); return r
    def kind(s):
        if s.opt('['): n = None if s.pk() == ']' else s.expr(); s.eat(']'); return ('list', n, s.kind())
        if s.opt('{'): return ('rec', s.until('}', s.typed))
        return s.nx() if s.pk() in KINDS else s.name()
    def typed(s): n = s.name(); s.eat(':'); return n, s.kind()
    def path(s):
        r = [s.name()]
        while s.opt('.'): r.append(s.name())
        return tuple(r)
    def where(s):
        w = []
        if s.opt('where'):
            w.append((s.name(), s.eat('='), s.expr()))
            while s.pk() not in KEY and s.pk(1) == '=': w.append((s.name(), s.eat('='), s.expr()))
        return [(n, e) for n, _, e in w]
    def file(s):
        s.eat('accord'); s.eat('1'); d = {}
        while s.opt('definition'):
            n = s.name()
            if n in d or n == 'len': raise Bad('%s is defined twice' % n)
            ps = s.until(')', s.typed) if s.opt('(') else None; s.eat('=')
            if ps is None and s.opt('definition'):
                i = s.nx()
                if i not in STORE: raise Bad('no text was offered for definition ' + i)
                d[n] = ('from', i); continue
            if ps is None and s.opt('spec'):
                i = s.nx()
                if not re.match(r'[a-z2-7]{52}$', i): raise Bad('spec needs an ID')
                d[n] = ('use', i); continue
            if ps is None and s.opt('kind'): d[n] = ('kind', s.kind()); continue
            if ps == []: raise Bad('empty parentheses')
            e = s.expr(); w = s.where(); req = []
            while s.opt('requires'): req.append(s.expr())
           
            d[n] = ('def', ps, req, s.expr() if s.opt('decreases') else None, ('where', w, e))
        k = s.nx(); s.eat('spec')
        if k in ('procedure', 'program'): c = (k, s.clauses())
        elif k == 'object':
            st = []
            while s.opt('state'): st.append(s.typed())
            s.eat('storage'); size = s.expr(); s.eat('bytes'); s.eat('aligned'); al = s.expr(); ops = {}
            while s.opt('procedure'):
                n = s.name()
                if n in ops: raise Bad('two procedures %s' % n)
                ops[n] = s.clauses()
            c = ('object', st, size, al, ops)
        else: raise Bad('%s spec' % k)
        s.eat('<end>'); check(d, c); return d, c
    def exprs(s): return s.seq(s.expr)
    def clauses(s):
        c = dict(takes=[], returns=None, forever=False, change=[], reveal=[], use=[], others=[], requires=[], ensures=[], always=[], leaves=[], shared=[], life=None, where=[])
        once = set()
        while True:
            k = s.pk()
            if k in ('takes', 'returns', 'creates', 'ends', 'where'):
                if k in once: raise Bad('two %s' % k)
                once.add(k)
            if k == 'where': c['where'] = s.where(); continue
            if k not in KEY and s.pk(1) == ',':
                a = s.name(); s.eat(','); b = s.name(); s.eat('may')
                c['shared'].append((a, b, 'overlap' if s.opt('overlap') else ' '.join(map(s.eat, ('be', 'the', 'same'))))); continue
            if k not in ('takes', 'returns', 'may', 'others', 'requires', 'ensures', 'always', 'leaves', 'creates', 'ends'): return c
            s.nx()
            if k == 'takes': c[k] = s.seq(s.typed)
            elif k == 'returns': c[k] = s.typed()
            elif k in ('creates', 'ends'): s.eat('object'); c['life'] = k
            elif k == 'others': s.eat('may'); s.eat('use'); c[k] += s.seq(s.path)
            elif k == 'leaves': s.eat('open'); c[k] += s.seq(s.path)
            elif k in ('requires', 'ensures', 'always'): c[k].append(s.expr())
            else:
                v = s.nx()
                if v == 'change': c[v] += s.seq(s.path)
                elif v == 'reveal': c[v] += [s.nx()] if s.pk() == 'everything' else s.exprs()
                elif v == 'use': c[v] += s.seq(s.used)
                elif v == 'run': s.eat('forever'); c['forever'] = True
                else: raise Bad('may %s' % v)
    def used(s):
        if s.pk() == 'any': s.nx(); s.eat('stack'); return 'any stack'
        if s.pk(1) not in ('bytes', '*', '+', '-', '**', '('): return s.name()
        e = s.expr(); s.eat('bytes'); s.eat('of'); s.eat('stack'); return ('stack', e)
    # if and the four words that go through a list reach as far right as they can
    def expr(s):
        if s.pk() in WORDS: return s.word(s.expr, s.expr)
        a = s.comp(); op = s.pk()
        while op in ('and', 'or') and s.pk() == op: s.nx(); a = (op, a, s.comp())
        if s.pk() in ('and', 'or'): raise Bad('and and or together need parentheses')
        return a
    def word(s, value, test):
        k = s.nx()
        if k != 'if':
            v = s.name(); s.eat('in'); L = s.bits(); holds = k in ('every', 'some'); s.eat('has' if holds else 'of')
            return (k, v, L, test() if holds else value())
        c = s.expr(); s.eat('then')
        if s.pk() == 'if': raise Bad('an if after then needs parentheses')
        a = s.expr()
        if s.pk() != 'else' and value != s.expr: raise Bad('inside of an expression, an if without else needs parentheses')
        return (k, c, a, value() if s.opt('else') else ('lit', True))
    def comp(s):
        if s.opt('not'): return ('not', s.comp())
        a = s.bits(); r = []
        while s.pk() in COMP: op = s.nx(); b = s.bits(); r.append((op, a, b)); a = b
        if len(r) > 1 and not ({x[0] for x in r} <= {'<', '<='} or {x[0] for x in r} <= {'>', '>='}): raise Bad('a chain of comparisons goes one way')
        if not r: return a
        x = r[0]
        for y in r[1:]: x = ('and', x, y)
        return x
    def bits(s):
        n = s.i; a = s.rng(); op = s.pk()
        if op in ('xor', 'bitand', 'bitor'):
            s.plain(n, op)
            while s.pk() == op: s.nx(); n = s.i; a = (op, a, s.rng()); s.plain(n, op)
            if s.pk() in ('xor', 'bitand', 'bitor'): raise Bad('different bit operations need parentheses')
        return a
    def plain(s, n, op):
        k = 0
        for t in s.t[n:s.i]:
            k += (t in '([{') - (t in ')]}')
            if k == 0 and t in ('+', '-', '*', 'div', 'mod', '++', '..<'): raise Bad('%s beside arithmetic needs parentheses' % op)
    def rng(s):
        a = s.add(); return ('range', a, s.add()) if s.opt('..<') else a
    def add(s):
        a = s.mul()
        while s.pk() in ('+', '-', '++'): op = s.nx(); a = (op, a, s.mul())
        return a
    def mul(s):
        a = s.un(); op = s.pk()
        while s.pk() in ('*', 'div', 'mod'):
            if s.pk() != op: raise Bad('%s and %s together need parentheses' % (op, s.pk()))
            s.nx(); a = (op, a, s.un())
            if op != '*' and s.pk() == op: raise Bad('%s twice needs parentheses' % op)
        return a
    def un(s):
        if s.opt('-'): return ('neg', s.un())
        a = s.post()
        if s.opt('**'):
            a = ('**', a, s.post())
            if s.pk() == '**': raise Bad('** twice needs parentheses')
        return a
    def post(s):
        a = s.prim()
        while True:
            if s.opt('['): a = ('at', a, s.expr()); s.eat(']')
            elif s.opt('.'): a = ('dot', a, s.name())
            else: return a
    def prim(s):
        t = s.nx()
        if t[0].isdigit(): return ('num', int(t))
        if t[0] == '"': return ('lit', list(eval('b' + t)))
        if t in ('true', 'false'): return ('lit', t == 'true')
        if t == 'storage': return ('var', t)
        if t == 'old': return ('old', s.name())
        if t == '(': e = s.expr(); s.eat(')'); return e
        if t == '[': return ('lst', s.until(']', s.expr))
        if t == '{': return ('new', s.until('}', lambda: (s.name(), s.eat('='), s.expr())))
        s.i -= 1
        if t in WORDS:                                         # at the end of an expression, where nothing after it could be read as outside of it
            e = s.word(s.un, s.comp)
            if s.pk() in JOINS: raise Bad('parentheses have to say whether %s belongs to the %s: after %s' % (s.pk(), t, ' '.join(s.t[max(0, s.i-8):s.i])))
            return e
        n = s.nx() if t == 'len' and s.pk(1) == '(' else s.name()
        return ('call', n, s.until(')', s.expr)) if s.opt('(') else ('var', n)


def names(e):
    if isinstance(e, tuple) and e[:1] in (('var',), ('old',)) and len(e) == 2: return {e[1]}
    return set().union(*map(names, e)) if isinstance(e, (tuple, list)) else set()
def contents(e):
    """The names of what an expression reads as it is at the return. (How long an array is never changes.)"""
    if not isinstance(e, (tuple, list)) or e[:1] == ('old',) or e[:2] == ('call', 'len'): return set()
    return {e[1]} if e[:1] == ('var',) else set().union(*map(contents, e))


def check_shared(n, c):
    """Two arrays that may have bytes in common. What one of them holds afterwards that may not change can be what was written to the other one, so a promise says what it held."""
    arrays, change, pairs = {x for x, t in c['takes'] if t[0] == 'list'}, {p[0] for p in c['change']}, [{a, b} for a, b, _ in c['shared']]
    for a, b, how in c['shared']:
        if a == b or not {a, b} <= arrays or not {a, b} & change: raise Bad('%s: %s, %s may %s: these have to be two arrays, of which one may change' % (n, a, b, how))
        if pairs.count({a, b}) > 1: raise Bad('%s: two clauses about %s and %s' % (n, a, b))
    read, w = set().union(*pairs) - change, dict(c['where'])
    for e in c['ensures'] + c['always']:
        seen = contents(e)
        while more := set().union(*(contents(w[x]) for x in seen if x in w)) - seen: seen |= more
        if seen & read: raise Bad('%s: %s may have been written by then: say old %s' % (n, *2 * (min(seen & read),)))


def check(d, c):
    """Every place that may differ afterwards is spoken of, or left open."""
    for n, k in ({'': c[1]} if c[0] != 'object' else c[4]).items():
        said = names(k['ensures'] + k['always']) | {p[0] for p in k['leaves']}
        for _ in k['where']: said |= names([e for v, e in k['where'] if v in said])
        must = {p[0] for p in k['change']} | ({k['returns'][0]} if k['returns'] else set())
        if k['life'] == 'creates': must |= {x for x, _ in c[1]}
        if must - said: raise Bad('%s: nothing is said of %s' % (n or c[0], ', '.join(sorted(must - said))))
        known = {p for p, _ in k['takes']} | ({x for x, _ in c[1]} if c[0] == 'object' else set())
        if len({p for p, _ in k['takes']}) < len(k['takes']): raise Bad('one name for two parameters')
        for p in k['change'] + k['others']:
            if p[0] not in known: raise Bad('%s is not a place here' % p[0])
        check_shared(n or c[0], k)


class Later:
    def __init__(s, x): s.x = x


def split(e): return split(e[1]) + split(e[2]) if e[0] == 'and' else [e]
def canon(d, c, only=None):
    """The text that is hashed: words with one space between, one clause or definition to a line."""
    return written(d, c, only)[0]


def written(d, c, only=None):
    """The same, and the texts of the definitions that it uses, by their names."""
    seen, doing, texts = {}, [], {}
    def ref(n):
        if n in KINDS or n == 'len': return n
        if n not in d: raise Bad('no name ' + n)
        if d[n][0] in ('from', 'use'): return d[n][1]
        if n not in seen:
            seen[n] = 'self'; doing.append(n); t = one(d[n]); doing.pop(); seen[n] = digest(t); texts[n] = t
        elif seen[n] == 'self' and n != doing[-1]: raise Bad('definitions that use each other')
        return seen[n]
    def kd(t):
        if not isinstance(t, tuple): return ref(t)
        if t[0] == 'list': return '[ %s] %s' % (ex(t[1], {}) + ' ' if t[1] else '', kd(t[2]))
        return '{ ' + ' , '.join(sorted('%s : %s' % (n, kd(u)) for n, u in t[1])) + ' }'
    def lines(where, S, clauses):
        """Each `where` is known by the hash of its expression; one that is not used is refused."""
        S = dict(S); W = dict(where); done = {}
        class Name:
            def __init__(s, n): s.n = n
            def text(s):
                if s.n not in done:
                    done[s.n] = None; t = ex(W[s.n], S); done[s.n] = (digest(t), t)
                if done[s.n] is None: raise Bad('%s is defined by itself' % s.n)
                return done[s.n][0]
        for n in W:
            if n in S: raise Bad('%s is already a name here' % n)
            S[n] = Name(n)
        r = [k + ' ' + ex(e, S) for k, e in clauses]
        if set(done) != set(W): raise Bad('where: %s is not used' % ', '.join(set(W) - set(done)))
        return r, sorted({'where %s = %s' % x for x in done.values()})
    def one(x):
        if x[0] == 'kind': return 'accord 1\ndefinition kind ' + kd(x[1]) + '\n'
        S = {p: 'p%d' % i for i, (p, _) in enumerate(x[1] or [])}; _, w, e = x[4]
        cl = [('=', e)] + [('requires', y) for r in x[2] for y in split(r)] + ([('decreases', x[3])] if x[3] else [])
        r, w = lines(w, S, cl)
        head = 'accord 1\ndefinition' + (' ( ' + ''.join(kd(t) + ' , ' for _, t in x[1])[:-2] + ')' if x[1] is not None else '')
        return '\n'.join([head, r[0]] + w + sorted(set(y for y in r[1:] if y[0] == 'r')) + [y for y in r[1:] if y[0] == 'd']) + '\n'
    def ex(e, S):
        k = e[0]; g = lambda x: ex(x, S)
        if k == 'num': return str(e[1])
        if k == 'lit': return str(e[1]).lower() if isinstance(e[1], bool) else '[ ' + ''.join('%d , ' % b for b in e[1])[:-2] + ']'
        if k in ('var', 'old'):
            v = S.get(e[1])
            if v is None and k == 'old': raise Bad('no name ' + e[1])
            v = ref(e[1]) if v is None else v if isinstance(v, str) else v.text()
            return v if k == 'var' else 'old ' + v
        if k in ('every', 'some', 'sum', 'list'):
            if e[1] in S or e[1] in d: raise Bad('%s is already a name here' % e[1])
            v = 'v%d' % sum(isinstance(x, str) and x[0] == 'v' for x in S.values())
            return '( %s %s in %s %s %s )' % (k, v, g(e[2]), 'has' if k in ('every', 'some') else 'of', ex(e[3], {**S, e[1]: v}))
        if k == 'lst': return '[ ' + ''.join(g(x) + ' , ' for x in e[1])[:-2] + ']'
        if k == 'new': return '{ ' + ' , '.join(sorted('%s = %s' % (n, g(x)) for n, _, x in e[1])) + ' }'
        if k == 'dot': return g(e[1]) + ' . ' + e[2]
        if k == 'at': return g(e[1]) + ' [ ' + g(e[2]) + ' ]'
        if k == 'call': return ref(e[1]) + ' ( ' + ''.join(g(x) + ' , ' for x in e[2])[:-2] + ')'
        if k == 'if': return '( if %s then %s else %s )' % (g(e[1]), g(e[2]), g(e[3]))
        if k in ('not', 'neg'): return '( %s %s )' % ('not' if k == 'not' else '-', g(e[1]))
        if k in ('>', '>='): return '( %s %s %s )' % (g(e[2]), {'>': '<', '>=': '<='}[k], g(e[1]))
        return '( %s %s %s )' % (g(e[1]), '..<' if k == 'range' else k, g(e[2]))
    def cl(c, st):
        S = {n: '. ' + n for n, _ in st}; S['storage'] = 'storage'
        if len({n for n, _ in c['takes']} & set(S)): raise Bad('one name for two places')
        for i, (n, _) in enumerate(c['takes']): S[n] = 'p%d' % i
        if c['returns']: S[c['returns'][0]] = 'r'
        pa = lambda w, ps: sorted({w + ' ' + ' . '.join((S[p[0]],) + p[1:]) for p in ps})
        cs = [('may reveal', x) for x in c['reveal'] if x != 'everything'] + [('may use', x[1]) for x in c['use'] if isinstance(x, tuple)]
        for k in ('requires', 'ensures', 'always'): cs += [(k, y) for x in c[k] for y in split(x)]
        r, w = lines(c['where'], S, cs); q = lambda k: sorted({x for x in r if x.startswith(k + ' ')})
        return (['takes ' + ' , '.join(kd(t) for _, t in c['takes'])] if c['takes'] else []) + (['returns ' + kd(c['returns'][1])] if c['returns'] else []) \
            + ([c['life'] + ' object'] if c['life'] else []) + q('requires') + sorted('%s , %s may %s' % (*sorted((S[a], S[b])), how) for a, b, how in c['shared']) + pa('may change', c['change']) \
            + sorted(q('may reveal') + ['may reveal everything'] * ('everything' in c['reveal'])) + sorted(['may use ' + x for x in c['use'] if isinstance(x, str)] + [x + ' bytes of stack' for x in q('may use')]) + ['may run forever'] * c['forever'] \
            + pa('others may use', c['others']) + q('ensures') + q('always') + pa('leaves open', c['leaves']) + w
    if only: ref(only); return texts[only], texts
    r = ['accord 1', c[0]]
    if c[0] == 'object':
        r += sorted('state %s : %s' % (n, kd(t)) for n, t in c[1]) + ['storage %s bytes aligned %s' % (ex(c[2], {}), ex(c[3], {}))]
        for n, x in sorted(c[4].items()): r += ['procedure ' + n] + cl(x, c[1])
    else: r += cl(c[1], [])
    return '\n'.join(r) + '\n', texts

def digest(t): return ode_canon.blake3_b32(t.encode())
def read(text): return P(lex(text)).file()
def ident(text): return digest(canon(*read(text)))
def is_accord1(text): return lex_first(text) == ("accord", "1")
def lex_first(text): return tuple(re.sub(r"//[^\n]*", " ", text).split()[:2])


# --- What a file carries ---

def bundle(text):
    """Of a contract: its canonical text, and then those of the definitions that it uses, each behind an empty line."""
    main, definitions = written(*read(text))
    return "\n".join([main, *sorted(set(definitions.values()), key=digest)])


def with_names(text, said):
    """What a verifier says of a line of the canonical text (`ensures ( r <= len ( p0 ) )`), in the names of the source."""
    d, c = read(text); main, definitions = written(d, c)
    called = {digest(t): n for n, t in definitions.items()} | {"p%d" % i: n for i, (n, _) in enumerate(c[1]["takes"])} | ({"r": c[1]["returns"][0]} if c[1]["returns"] else {})
    given = dict(l[6:].split(" = ", 1) for l in main.split("\n") if l.startswith("where "))          # (a name that `where` gives is there as what it is)
    def words(line): return [w for x in line.split(" ") for w in (words(given[x]) if x in given else [x])]
    def clause(line):
        out, before = "", ""
        for w in words(line):
            close = before in ("", "(", "[") or w in (")", "]", ",") or w == "[" and before not in ("in", "of") or w == "(" and (before == "len" or before in definitions)
            out += ("" if close else " ") + called.get(w, w); before = called.get(w, w)
        return "`%s`" % out
    return re.sub("`(ensures [^`]*)`", lambda m: clause(m[1]), said)


def carried(data):
    """The canonical text of the contract that a file carries, if it is one of Accord 1, or None."""
    text = data.decode("utf-8", "replace")
    main, more, _ = text.partition("\n\n")
    return (main + "\n" * bool(more)) if text.startswith("accord 1\n") else None


def about(file, carries):
    """`file` is about the restated contract. This one is about the contract itself: it carries that one, and its proof begins with the
    restated contract."""
    restated = file.contract.decode("utf-8")
    old, new = file.functions[-1].name, ode_canon.accord_symbol(digest(carried(carries.encode())))
    proof = "restated %d\n%s%s" % (restated.count("\n"), restated, file.proof.decode("utf-8").replace(old, new))
    return replace(file, functions=tuple(f.renamed({old: new}) for f in file.functions), contract=carries.encode(), proof=proof.encode())


def restated(file):
    """The same file as if the restated contract, which its proof is about, were its own; and how many lines of the proof say that contract."""
    head, *lines = file.proof.decode("utf-8").split("\n"); n = int(head.removeprefix("restated "))
    return replace(file, contract="".join(l + "\n" for l in lines[:n]).encode(), proof="\n".join(lines[n:]).encode()), n + 1


def behind(file):
    """The file about the restated contract that one about a contract of Accord 1 has come from."""
    file, _ = restated(file); old, new = file.functions[-1].name, ode_canon.accord_symbol(digest(file.contract.decode()))
    return replace(file, functions=tuple(f.renamed({old: new}) for f in file.functions), proof=file.proof.replace(old.encode(), new.encode()))


def find_contract(cid, dirs):
    """The text with this ID, from whoever offers it: the hash decides."""
    for d in dirs:
        for n in sorted(os.listdir(d)) if os.path.isdir(d) else ():
            if n.endswith(".acc"):
                with open(os.path.join(d, n), encoding="utf-8") as f: text = f.read()
                if is_accord1(text):
                    try: same = ident(text) == cid
                    except Bad: continue
                    if same: return text
    raise Bad("no Accord 1 contract with the ID %s in %s" % (cid, ", ".join(dirs)))


# --- In the terms of today's prover ---

WIDTH = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}
UP = {"i8": 2**7, "i16": 2**15, "i32": 2**31, "i64": 2**63}              # no number is below 0 there: one with a sign is so many more
RAISED = {k: "%s(%%s +%%%% %d)" % ("" if k == "i64" else "u" + k[1:], up) for k, up in UP.items()}     # the text of such a number, by that of its bytes
SMALL = {"bool": ("result", 2), "u8": ("result", 2**8), "u16": ("result", 2**16), "i8": ("result +% 128", 2**8), "i16": ("result +% 32768", 2**16)}     # a result of fewer than 32 bits is there as a number of 32, which has to fit
NEG = {"=": "!=", "!=": "=", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}


def constant(e):
    """The number that an expression of numbers alone is, or None."""
    if e[0] == "num": return e[1]
    if e[0] == "neg": a = constant(e[1]); return None if a is None else -a
    if e[0] in ("+", "-", "*", "**", "div", "mod"):
        a, b = constant(e[1]), constant(e[2])
        if a is None or b is None or e[0] in ("div", "mod") and b <= 0 or e[0] == "**" and not 0 <= b <= 4096: return None
        return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "**": lambda: a ** b, "div": lambda: a // b, "mod": lambda: a % b}[e[0]]()
    return None


def two_to(n):
    """The first power of two from n up, or 0 for 0."""
    return n and 1 << (n - 1).bit_length()


def power(e):
    """k, where e is 2**k."""
    n = constant(e)
    return n.bit_length() - 1 if n and n > 0 and n & (n - 1) == 0 else None


def summed(e):
    """e as a sum: its parts, each with how many times it counts, and a number."""
    n, k = constant(e), e[0]
    if n is not None: return [], n
    if k == "neg": a, m = summed(e[1]); return [(-j, x) for j, x in a], -m
    if k == "-" or k == "+" and not Terms.rotation(*e[1:]):
        (a, m), (b, n) = summed(e[1]), summed(e[2] if k == "+" else ("neg", e[2])); return a + b, m + n
    if k == "*":
        for x, y in (e[1:], e[:0:-1]):
            if (n := constant(y)) is not None: a, m = summed(x); return [(n * j, z) for j, z in a], n * m
    return [(1, e)], 0


def farther(a, b):
    """How much more a is than b, where that is a number."""
    parts, n = summed(("-", a, b)); return n if all(sum(j for j, y in parts if y == x) == 0 for _, x in parts) else None


def added(parts, rest=0):
    """The sum of these texts, each with how many times it counts."""
    x = [t if j == 1 else "%s * %d" % (t, j) for j, t in parts] + [str(rest)] * (rest > 0 or not parts)
    while len(x) > 1: x[:2] = ["(%s + %s)" % (x[0], x[1])]
    return x[0]


def put(e, m):
    """e with what m gives in the places of names. A name that e binds is another name."""
    k = e[0]
    if k in ("num", "lit"): return e
    if k == "var": return m.get(e[1], e)
    if k == "old": return m.get("old " + e[1], e)
    if k in ("every", "some", "sum", "list"): return (k, e[1], put(e[2], m), put(e[3], {a: b for a, b in m.items() if a != e[1]}))
    if k == "lst": return (k, [put(x, m) for x in e[1]])
    if k == "new": return (k, [(n, q, put(x, m)) for n, q, x in e[1]])
    if k == "call": return (k, e[1], [put(x, m) for x in e[2]])
    if k == "dot": return (k, put(e[1], m), e[2])
    if k == "where":
        inner = {a: b for a, b in m.items() if a not in dict(e[1])}
        return (k, [(n, put(x, inner)) for n, x in e[1]], put(e[2], inner))
    return (k,) + tuple(put(x, m) for x in e[1:])


def kept(e, changed):
    """e, with the length of each array that may change as that of what it was: it is one number, and in a promise `old a` has a value as a whole.
    What may not change goes by its name alone: that is what it was."""
    if not isinstance(e, (tuple, list)): return e
    if e[:1] == ("old",) and e[1] not in changed: return ("var", e[1])
    if e[:2] == ("call", "len") and e[2][0][0] == "var" and e[2][0][1] in changed: return ("call", "len", [("old", e[2][0][1])])
    return type(e)(kept(x, changed) for x in e)


def ordered(where):
    """The names of a `where`, each after those that it uses."""
    left, out = dict(where), []
    while left:
        ready = [n for n, x in left.items() if not names(x) & set(left)]
        if not ready: raise Bad("names defined by each other: " + ", ".join(left))
        for n in ready: out.append((n, left.pop(n)))
    return out


class Terms:
    """One contract and its definitions as `spec fn`s and clauses."""

    def __init__(s, defs, contract, emitted):
        s.defs, s.contract, s.out, s.done, s.kinds, s.more, s.emitted = defs, contract, [], {}, {}, {}, emitted
        s.in_rec = 0
        s.alike = []                                        # the lengths of two arrays, where they are required to be equal
        s.still, s.longer = set(), set()                    # the names that no loop changes, and the words that a loop makes longer (`goes_up`)

    def called(s, n):
        """A definition has a name of its own beside the functions that run, and one name for all the contracts that have it."""
        return "%s_%s" % (n, digest(canon(s.defs, s.contract, n))[:8])

    def give(s, name, text):
        if name not in s.emitted: s.emitted.add(name); s.out.append(text)

    def kind(s, e, S):
        """What is known of an expression: a width, 'int', 'bool', or ('list', length or None, kind of an element)."""
        e = s.unfold(e); k = e[0]
        if k == "+" and s.rotation(e[1], e[2]): return "u32"
        if k == "+" and (lw := s.le_word(e, S)): return "u%d" % lw[0]
        if k in ("var", "old"): return S[e[1]][1] if e[1] in S else "int"
        if k == "lit": return "bool" if isinstance(e[1], bool) else ("list", len(e[1]), "u8")
        if k == "mod" and power(e[2]) in WIDTH.values(): return "u%d" % power(e[2])
        if k in ("xor", "bitand", "bitor"):
            a, b = s.kind(e[1], S), s.kind(e[2], S); return a if a == b else "int"
        if k == "at":
            a = s.kind(e[1], S)
            if e[2][0] != "range": return a[2]
            n = farther(e[2][2], e[2][1])
            return ("list", n if n is not None and n >= 0 else None, a[2])
        if k == "lst": ks = {s.kind(x, S) for x in e[1]}; return ("list", len(e[1]), ks.pop() if len(ks) == 1 else "int")
        if k == "list":
            n = constant(("-", e[2][2], e[2][1])) if e[2][0] == "range" else None
            return ("list", n, s.kind(e[3], {**S, e[1]: (e[1], "int")}))
        if k == "if": return s.kind(e[2], S) or s.kind(e[3], S)
        if k == "call" and e[1] in s.defs: return s.result(e[1])
        if k in ("=", "!=", "<", "<=", ">", ">=", "and", "or", "not", "every", "some"): return "bool"
        return "int"

    def type(s, x):
        """The type of a name there, by what S says of it."""
        k = x[1]
        if k == "int" or k in UP or any(x[2:]): return "nat"
        if isinstance(k, tuple): return "[%s]%s" % ("" if k[1] is None else k[1], "u" + k[2][1:] if k[2] in UP else s.type(("", k[2])))
        if k in WIDTH or k == "bool": return k
        raise Bad("a value of the kind %s is not compiled yet" % (k,))

    def resolve(s, t):
        """A kind as it is written, as `kind` gives it."""
        if isinstance(t, tuple) and t[0] == "list": return ("list", t[1] and constant(t[1]), s.resolve(t[2]))
        return t

    def opened(s, n):
        """A definition as (its parameters, its `where` in order, its expression)."""
        d = s.defs[n]
        if d[0] != "def": raise Bad("`%s` is not compiled yet: a definition given by its ID, or of a kind" % n)
        return [(p, s.resolve(t)) for p, t in d[1] or []], ordered(d[4][1]), d[4][2]

    def result(s, n):
        """The kind of what a definition is."""
        if n not in s.kinds:
            s.kinds[n] = None
            ps, where, e = s.opened(n); S = {p: (p, t) for p, t in ps}
            for w, x in where: S[w] = (w, s.kind(x, S))
            s.kinds[n] = s.kind(e, S)
        return s.kinds[n]

    def define(s, n, ups):
        """The name of the `spec fn` for a definition, and how much more that comes to. `ups`: how much more each of its parameters is there."""
        ps, where, e = s.opened(n); dec = s.defs[n][3]; name = s.called(n) + ("_" + digest(repr(ups))[:4]) * any(ups)
        if name in s.more: return name, s.more[name]
        S = {p: (p, t, up) for (p, t), up in zip(ps, ups)}; kind, lets = s.result(n), ""
        if dec is not None:
            if any(ups): raise Bad("a recursive definition with signed numbers is not compiled yet: `%s`" % n)
            e = put_where(e, dict(where))
            s.more[name] = 0
            s.in_rec += 1
            try:
                if s.below(e, S): raise Bad("a recursive definition whose result can be below 0 is not compiled yet: `%s`" % n)
                body_txt = s.value(e, S, 0)
                dec_txt = s.value(dec, S, 0)
            finally:
                s.in_rec -= 1
            s.give(name, "spec fn %s(%s) -> %s\n    decreases %s\n{\n    %s\n}" % (name, ", ".join("%s: %s" % (p, s.type((p, t, up))) for (p, t), up in zip(ps, ups)), s.type(("", kind, 0)), dec_txt, body_txt))
            return name, 0
        if isinstance(kind, tuple):                         # (a list of words of a cipher, each made of those before it)
            for w, x in where: lets += "    let %s = %s\n" % (w, s.value(x, S)); S[w] = (w, s.kind(x, S))
        else: e = put_where(e, dict(where))
        s.more[name] = more = two_to(s.below(e, S))
        s.give(name, "spec fn %s(%s) -> %s {\n%s    %s\n}" % (name, ", ".join("%s: %s" % (p, s.type((p, t, up))) for (p, t), up in zip(ps, ups)), s.type(("", kind, more)), lets, s.value(e, S, more)))
        return name, more

    def applied(s, e, S):
        """(a text for e, and how much more that is), where e is a definition of what it is applied to."""
        ps, _, _ = s.opened(e[1])
        if len(ps) != len(e[2]): raise Bad("`%s` takes %d arguments" % (e[1], len(ps)))
        ups = tuple(UP.get(t, 0) if t != "int" else two_to(s.below(x, S)) for (_, t), x in zip(ps, e[2])); name, more = s.define(e[1], ups)
        return "%s(%s)" % (name, ", ".join(s.given(x, S, up) for x, up in zip(e[2], ups))), more

    def array(s, said, S):
        """What `of_array` gives, as an equation."""
        a, part, x = said; return "%s%s == %s" % (a, "[%s..%s]" % tuple(s.value(y, S) for y in part) if part else "", s.value(x, S))

    def given(s, e, S, up=0):
        """What a definition is given."""
        return "(%s)" % s.test(e, S) if s.kind(e, S) == "bool" else s.value(e, S, up)

    def le_word(s, e, S=None):
        """(bits, arr, off) where e is a 2-, 4- or 8-byte little-endian sum of bytes of a `u8` array."""
        parts, more = summed(e)
        if more != 0 or len(parts) not in (2, 4, 8): return None
        by = {}
        for j, t in parts:
            if j <= 0 or j in by or t[0] != "at" or t[2][0] == "range": return None
            by[j] = t
        w = len(parts)
        if set(by) != {256 ** k for k in range(w)}: return None
        arr, idx0 = by[1][1], by[1][2]
        if S is not None:
            ak = s.kind(arr, S)
            if not (isinstance(ak, tuple) and ak[2] == "u8"): return None
        for k in range(1, w):
            if by[256 ** k][1] != arr or farther(by[256 ** k][2], idx0) != k: return None
        return 8 * w, arr, idx0

    def add32(s, e, S):
        """If e is a sum of 2+ non-negative terms of kind `u32` (or constants < 2^32), lower to nested `+%` (`+32`)."""
        if e[0] != "+" or s.below(e, S): return None
        def leaves(x):
            x = s.unfold(x)
            return leaves(x[1]) + leaves(x[2]) if x[0] == "+" else [x]
        xs = leaves(e)
        if len(xs) < 2: return None
        for x in xs:
            c = constant(x)
            if not (s.kind(x, S) == "u32" or (c is not None and 0 <= c < 2**32)): return None
        out = s.value(xs[0], S)
        for x in xs[1:]: out = "(%s +%% %s)" % (out, s.value(x, S))
        return out

    def unfold(s, e):
        """A word that is turned, or read little-endian from bytes, by a number written out, where a definition says it."""
        if e[0] == "call" and e[1] in s.defs and s.defs[e[1]][0] == "def" and any(constant(x) is not None for x in e[2]):
            _, ps, _, dec, body = s.defs[e[1]]; x = put(put(body[2], dict(ordered(body[1]))), {p: x for (p, _), x in zip(ps, e[2])})
            if dec is None and x[0] == "+" and (s.rotation(x[1], x[2]) or s.le_word(x)): return x
        return e

    # No number is below 0 there. So where one can be, its text is that of a number so many more: 2**63 more for an `i64`. In a comparison this
    # goes away again, since there each part of a sum stands on the side where it is added.

    def below(s, e, S):
        """How far below 0 e can be, if a number with a sign or one below 0 is seen in it. If none is, this is 0."""
        parts, more = summed(s.unfold(e))
        def part(e):
            k = e[0]; kind = s.result(e[1]) if k == "call" and e[1] in s.defs else None
            if k in ("var", "old"): return (S.get(e[1], ("", "int")) + (UP.get(s.kind(e, S), 0),))[2]
            if k == "if": return max(s.below(e[2], S), s.below(e[3], S))
            if k == "at": return UP.get(s.kind(e, S), 0)
            if k == "div" and (m := constant(e[2])): return -(-s.below(e[1], S) // m)
            return s.applied(e, S)[1] if kind == "int" or kind in UP else 0
        lows = [(j, part(x), x) for j, x in parts]
        if not any(low for _, low, _ in lows): return max(0, -more) if not parts else 0
        return max(0, sum(abs(j) * (low or (j < 0) * 2**WIDTH.get(s.kind(x, S), 64)) for j, low, x in lows) - more)

    def part(s, e, S, up):
        """(a text for e, and how much more that is), for one part of a sum. `up`: how much more it should be, where that can be chosen."""
        k, low = e[0], s.below(e, S)
        if k in ("var", "old") and low: return S[e[1]][0], low
        if k == "at" and low: return RAISED[s.kind(e, S)] % ("u64(%s[%s])" % (s.value(e[1], S), s.value(e[2], S))), low
        if k == "if" and low: up = max(up, two_to(low)); return "(%s)" % s.value(e, S, up), up
        if k == "call" and e[1] in s.defs: return s.applied(e, S)
        if k in ("div", "mod") and (n := s.below(e[1], S)) and (m := constant(e[2])):
            n = -(-n // m) * m; x = s.value(e[1], S, n)                  # (so many more as is a multiple of m)
            return s.divided(k, x, m), n // m if k == "div" else 0
        if k in ("*", "div", "mod", "xor", "bitand", "bitor") and any(s.below(x, S) for x in e[1:]): raise Bad("`%s` of a number that can be below 0 is not compiled yet" % k)
        return s.value(e, S), 0

    def sides(s, parts, more, S, up):
        """These parts of a sum and this number, as the text of what is added, and that of what is taken away, or None."""
        there = [(j, *s.part(x, S, up)) for j, x in parts]; more -= sum(j * low for j, _, low in there)
        minus = [(-j, t) for j, t, _ in there if j < 0]
        return added([(j, t) for j, t, _ in there if j > 0], max(more, 0)), added(minus, max(-more, 0)) if minus or more < 0 else None

    def compared(s, o, x, y, S):
        """A comparison of two numbers. Where one has a sign, or where something is taken away and they are not asked to be equal, each part stands on
        the side where it is added. So both sides have a value."""
        (a, m), (b, n) = summed(s.unfold(x)), summed(s.unfold(y)); parts = a + [(-j, z) for j, z in b]
        if not s.below(x, S) and not s.below(y, S) and (o in ("==", "!=") or min([m, n] + [j for j, _ in a + b]) >= 0): return "%s %s %s" % (s.value(x, S), o, s.value(y, S))
        plus, minus = s.sides(parts, m - n, S, max([0] + [UP.get(s.kind(z, S), 0) for _, z in parts])); return "%s %s %s" % (plus, o, minus or "0")

    @staticmethod
    def divided(k, x, m):
        """x div m, or x mod m."""
        w = power(("num", m))
        if k == "mod": return "u%d(%s)" % (w, x) if w in WIDTH.values() else "(%s %% %s)" % (x, m)
        return "(%s >> %d)" % (x, w) if w is not None else "(%s / %s)" % (x, m)

    def value(s, e, S, up=0):
        """A text for e, or for `up` more. A name in S stands for a text and a kind, and may say how much more that text is than the name here."""
        e = s.unfold(e); k = e[0]; g = lambda x: s.value(x, S); n = constant(e)
        if n is not None and n + up >= 0: return str(n + up)
        if n is not None: raise Bad("a number below 0 is not compiled yet here")
        if up or not isinstance(s.kind(e, S), tuple) and s.kind(e, S) != "bool" and s.below(e, S):
            if k == "if": return "if %s { %s } else { %s }" % (s.test(e[1], S), s.value(e[2], S, up), s.value(e[3], S, up))
            plus, minus = s.sides(*summed(e), S, up) if not up else s.sides(summed(e)[0], summed(e)[1] + up, S, up); return plus if minus is None else "(%s - %s)" % (plus, minus)
        if k == "lit": return str(e[1]).lower() if isinstance(e[1], bool) else "[" + ", ".join(map(str, e[1])) + "]"
        if k == "var":
            if e[1] in s.defs: raise Bad("`%s`, a definition without parameters, is not compiled yet" % e[1])
            if e[1] not in S: raise Bad("no name " + e[1])
            return S[e[1]][0]
        if k == "old": return "old(%s)" % e[1]
        if k == "call":
            if e[1] == "len": return (S[e[2][0][1]][0] if e[2][0][0] == "old" else g(e[2][0])) + ".len"
            return s.applied(e, S)[0]
        if k == "at":
            if e[2][0] == "range": return "%s[%s..%s]" % (g(e[1]), g(e[2][1]), g(e[2][2]))
            return "%s[%s]" % (g(e[1]), g(e[2]))
        if k == "lst": return "[" + ", ".join(map(g, e[1])) + "]"
        if k == "list":
            if e[2][0] != "range": raise Bad("`list` through what is no range is not compiled yet")
            item = s.chosen(e[1], e[3], S) if chooses(e[3], e[1]) and None in map(constant, e[2][1:]) else s.value(e[3], {**S, e[1]: (e[1], "int")})
            return "[%s for %s in %s..%s]" % (item, e[1], g(e[2][1]), g(e[2][2]))
        if k == "if":
            what = s.kind(e[2], S)
            if not s.in_rec and isinstance(what, tuple) and what[1] and what == s.kind(e[3], S) and not {e[2][0], e[3][0]} & {"lst", "list"}:
                v = "k"                                     # a choice of lists of one length, made for each element
                while v in S: v += "k"
                at = lambda x: s.value(("at", x, ("var", v)), {**S, v: (v, "int")})
                return "[if %s { %s } else { %s } for %s in 0..%d]" % (s.test(e[1], S), at(e[2]), at(e[3]), v, what[1])
            return "if %s { %s } else { %s }" % (s.test(e[1], S), g(e[2]), g(e[3]))
        if k == "sum": return s.through(e, S)
        if k == "+" and (r := s.rotation(e[1], e[2])): return "(u32(%s) >>> %d)" % (g(r[0]), r[1])
        if k == "+" and (lw := s.le_word(e, S)): return "%s.u%d(%s)" % (g(lw[1]), lw[0], g(lw[2]))
        if k == "mod" and constant(e[2]) == 2**32 and (a32 := s.add32(e[1], S)): return a32
        if k in ("div", "mod") and (m := constant(e[2])): return s.part(e, S, 0)[0] if s.below(e[1], S) else s.divided(k, g(e[1]), m)
        if k == "mod": return "(%s %% %s)" % (g(e[1]), g(e[2]))
        if k in ("xor", "bitand", "bitor", "+", "-", "*", "div"):
            return "(%s %s %s)" % (g(e[1]), {"xor": "^", "bitand": "&", "bitor": "|", "div": "/"}.get(k, k), g(e[2]))
        if s.kind(e, S) == "bool": return "(%s)" % s.test(e, S)
        raise Bad("`%s` is not compiled yet" % k)

    @staticmethod
    def rotation(a, b):
        """(x, k) where a + b is the 32-bit x turned right by k: a = (x * 2**(32 - k)) mod 2**32, b = x div 2**k."""
        if a[0] == "mod" and power(a[2]) == 32 and a[1][0] == "*" and b[0] == "div" and b[1] == a[1][1]:
            n, k = power(a[1][2]), power(b[2])
            if n is not None and k is not None and n + k == 32 and 0 < k < 32: return b[1], k
        return None

    def test(s, e, S, yes=True):
        """e, or where `yes` is false its opposite, as a test."""
        k = e[0]
        if k == "not": return s.test(e[1], S, not yes)
        if k in ("=", "!="):
            a, b = e[1:]; what = s.kind(a, S)
            if what == "bool": return s.test(("if", a, b, ("not", b)), S, yes == (k == "="))
            if isinstance(what, tuple):                     # as long as each other, and each element the same
                i = fresh("i", e, S); n = ("call", "len", [a]); there = ("num", what[1]) if what[1] is not None else n
                all_ = ("every", i, ("range", ("num", 0), there), ("=", ("at", a, ("var", i)), ("at", b, ("var", i))))
                return s.test(all_ if what[1] is not None and what[1] == s.kind(b, S)[1] else ("and", ("=", n, ("call", "len", [b])), all_), S, yes == (k == "="))
        if k in NEG: o = k if yes else NEG[k]; return s.compared({"=": "=="}.get(o, o), e[1], e[2], S)
        if k in ("and", "or"): return "(%s %s %s)" % (s.test(e[1], S, yes), "&&" if (k == "and") == yes else "||", s.test(e[2], S, yes))
        if k == "if":
            one, other = [x if yes else ("lit", not x[1]) if x[0] == "lit" else ("not", x) for x in e[2:]]       # (the opposite of a choice)
            if other == ("lit", True): return "(%s || %s)" % (s.test(e[1], S, False), s.test(one, S))
            return "(%s && %s || %s && %s)" % (s.test(e[1], S), s.test(one, S), s.test(e[1], S, False), s.test(other, S))
        if k == "lit" and isinstance(e[1], bool): return "0 == %d" % (e[1] != yes)
        if k in ("every", "some"):                          # (where it is not so of every one, it is not so of some)
            if not yes: return s.test(opposite(e), S)
            r = ranged(e, S); _, lo, hi = r[2]; parts, more = summed(hi); text = s.through(e, S) + " == 1"
            if s.goes_up(*r) or not s.below(hi, S) and min([more] + [j for j, _ in parts]) >= 0: return text
            return "(%s || %s)" % (s.compared("<=", hi, lo, S), text) if k == "every" else "(%s && %s)" % (s.compared("<", lo, hi, S), text)
        if k == "var" and S.get(e[1], (0, 0))[1] == "bool":      # (in a definition it is true or false, and elsewhere a number)
            x = S[e[1]][0]; return "%s == %s" % (x, str(yes).lower() if x.isidentifier() else int(yes))
        if k == "call" and s.kind(e, S) == "bool": return "%s == %s" % (s.value(e, S), str(yes).lower())
        raise Bad("`%s` as a test is not compiled yet" % k)

    @staticmethod
    def own(v, e, S):
        """For a definition of what e says of the number v: the names in e, the definition's own names for them, which are its parameters, and the one as the other."""
        own = [x for x in mentioned(e) if x != ("var", v) and (x[0] == "old" or x[1] in S)]
        inner = {"x%d" % i: ("x%d" % i, *S[x[1]][1:]) for i, x in enumerate(own)}; inner["n"] = ("n", "int")
        return own, inner, {" ".join(x[x[0] == "var":]): ("var", "x%d" % i) for i, x in enumerate(own)}

    def chosen(s, v, e, S):
        """Element number v of a list, where an `if` in e chooses it: by a definition, so that a proof has a name for it before it knows which one it is."""
        own, inner, to = s.own(v, e, S); e = put(put(e, {v: ("var", " ")}), {**to, " ": ("var", "n")})
        name = "item_%s" % digest(repr((sorted(inner.items()), e)))[:8]
        s.give(name, "spec fn %s(%s) -> %s {\n    %s\n}" % (name, ", ".join("%s: %s" % (x[0], s.type(x)) for x in inner.values()), s.type(("", s.kind(e, inner))), s.value(e, inner)))
        return "%s(%s)" % (name, ", ".join([s.given(x, S, s.below(x, S)) for x in own] + [v]))

    def through(s, e, S):
        """`every i in lo..<hi has P` is a definition that goes through the numbers one by one: 1 where it holds, and 0 where it does not or where
        a part of P has no value. And `sum i in lo..<hi of E` adds them up. It goes up from the first one, or down from the last one (`goes_up`)."""
        k, v, L, p = ranged(e, S); up = s.goes_up(k, v, L, p)
        start, end = (L[1], L[2]) if up else (L[2], L[1])
        own, inner, to = s.own(v, (p, end), S); this = ("var", "n") if up else ("-", ("var", "n"), ("num", 1))
        p = put(put(p, {v: ("var", " ")}), {**to, " ": this}); end = put(end, to); n = ("var", "n")
        if k == "sum" and s.below(p, inner): raise Bad("a `sum` of numbers that can be below 0 is not compiled yet")
        name = "%s_%s" % (k, digest(repr((up, sorted(inner.items()), end, p)))[:8])
        rest = "%s(%s)" % (name, ", ".join(list(inner)[:-1] + ["n + 1" if up else "n - 1"]))
        if name not in s.done:
            s.done[name] = True
            if k == "sum": one = "{ %s + %s }" % (rest, s.value(p, inner))
            else:
                there = ["if %s.len <= %s { 0 } else " % (s.value(a, inner), s.value(i, inner)) for a, i in places(p)]
                one = "%sif %s { %s } else { %s }" % ("".join(dict.fromkeys(there)), s.test(p, inner), *((rest, "0") if k == "every" else ("1", rest)))
            s.give(name, "spec fn %s(%s) -> nat\n    decreases %s\n{\n    if %s { %d } else %s\n}" % (
                name, ", ".join("%s: %s" % (x[0], s.type(x)) for x in inner.values()), s.sides(*summed(end), inner, 0)[0] + " - n" if up else "n",
                s.compared("<=", end, n, inner) if up else s.compared("<=", n, end, inner),
                k == "every", one))
        return "%s(%s)" % (name, ", ".join([s.given(x, S, s.below(x, S)) for x in own] + [s.value(start, S)]))

    def goes_up(s, k, v, L, p):
        """A loop that goes up makes `every i in 0..<k` longer at its end, which is a step of a definition that goes down; and `every i in k..<n`
        shorter at its beginning, which is a step of one that goes up. `longer` has those of the invariants that grow at their end."""
        still = lambda x: names(x) <= s.still
        return still(L[2]) and not (still(L[1]) and key(k, v, L, p) in s.longer)


def key(k, v, L, p): return repr((k, put(p, {v: ("var", " ")}), L[1]))


def mentioned(e):
    """Each name in e, as it is there, in order."""
    if isinstance(e, tuple) and e[:1] in (("var",), ("old",)) and len(e) == 2: return [e]
    return list(dict.fromkeys(x for y in e for x in mentioned(y))) if isinstance(e, (tuple, list)) else []


def words(e, yes=True):
    """Each `every` and `some` in e that has to hold where e does."""
    k = e[0]
    if k in ("every", "some"): return [e if yes else opposite(e)]
    if k == "not": return words(e[1], not yes)
    if k in ("and", "or"): return words(e[1], yes) + words(e[2], yes)
    if k == "if": return words(e[1]) + words(e[1], False) + words(e[2], yes) + words(e[3], yes)
    return []


def chooses(e, v):
    """Is there an `if` in e whose test speaks of v?"""
    return isinstance(e, (tuple, list)) and (e[:1] == ("if",) and v in names(e[1]) or any(chooses(x, v) for x in e))


def sums(e):
    """Each `sum` in e."""
    if not isinstance(e, (tuple, list)): return []
    return [e] if e[:1] == ("sum",) else [x for y in e for x in sums(y)]


def ranged(e, S):
    """The same through places, where it goes through a list; and with each `not` as far inside as it goes."""
    k, v, L, p = e; p = opposite(opposite(p))
    if L[0] == "range": return k, v, L, p
    i = fresh("i", e, S); return k, i, ("range", ("num", 0), ("call", "len", [L])), put(p, {v: ("at", L, ("var", i))})


def every_word(e, T, S):
    """The words that `test` makes of a promise, where it is an equation of two tests too."""
    if e[0] in ("=", "!=") and T.kind(e[1], S) == "bool": return [w for x in e[1:] for yes in (True, False) for w in words(x, yes)]
    return words(e)


def opposite(e):
    """`not e`, with the `not` as far inside as it goes."""
    k = e[0]
    if k == "not": return e[1]
    if k in NEG: return (NEG[k],) + e[1:]
    if k in ("and", "or"): return ({"and": "or", "or": "and"}[k], opposite(e[1]), opposite(e[2]))
    if k in ("every", "some"): return ({"every": "some", "some": "every"}[k], e[1], e[2], opposite(e[3]))
    return ("not", e)


def fresh(name, e, S):
    """A name that is not in e, nor in S."""
    while name in S or name in names(e): name += name[0]
    return name


def places(e):
    """Each `a[i]` in e that has a value only where i is a place of a. (A word that goes through a list sees to its own.)"""
    if not isinstance(e, (tuple, list)) or e[:1] in (("every",), ("some",)): return []
    here = [(e[1], e[2])] if e[:1] == ("at",) and e[2][0] != "range" else []
    return here + [p for x in e for p in places(x)]


HEAD = re.compile(r'extern\s+"C"\s+fn\s+(\w+)\s*\(([^)]*)\)\s*=\s*"([a-z2-7]{52})"\s*\{')


def source(text, dirs):
    """The `.ode` text that the rest of the compiler reads, and the contract that each such function implements."""
    made, out, new, at, emitted = {}, [], [], 0, set()
    for m in HEAD.finditer(text):
        name, given, cid = m[1], [x.strip() for x in m[2].split(",") if x.strip()], m[3]
        found = made[name] = find_contract(cid, dirs); d, c = read(found)
        if c[0] != "procedure": raise Bad("%s: an %s specification is not compiled yet" % (name, c[0]))
        end = closing(text, m.end()); terms = Terms(d, c, emitted); body = text[m.end():end]
        terms.still = set(given) - set(re.findall(r"(\w+)\s*:=", body)); terms.changes = {g for (n, _), g in zip(c[1]["takes"], given) if n in {p[0] for p in c[1]["change"]}}
        terms.longer = {key(*ranged(w, {})) for x in INVARIANT.finditer(body) for e in [kept(invariant(x[2]), terms.changes)] for w in words(e) + sums(e) if not names(ranged(w, {})[2][2]) <= terms.still}
        head, S = clauses(c[1], given, terms, name)
        out += [text[at:m.start()], head, "\n" * m[0].count("\n"), "{", invariants(body, S, terms)]; at = end; new += terms.out
    return "".join(out) + text[at:] + "\n" + "\n\n".join(new + [""]), made          # (every line stays where it was)


def closing(text, i):
    depth = 1
    for m in re.compile(r"//[^\n]*|[{}]").finditer(text, i):
        depth += (m[0] == "{") - (m[0] == "}")
        if depth == 0: return m.start()
    raise Bad("a function without its last `}`")


def clauses(c, given, T, name):
    """The head of the function, and what the names in its invariants stand for."""
    if len(given) != len(c["takes"]): raise Bad("%s: the contract takes %d arguments" % (name, len(c["takes"])))
    if c["life"] or c["others"] or c["forever"] or c["always"]: raise Bad("%s: a clause of this contract is not compiled yet" % name)
    changed, everything = {p[0] for p in c["change"]}, "everything" in c["reveal"]
    shown = {e[1] for e in c["reveal"] if e[0] == "var"} if not everything else {n for n, _ in c["takes"]}
    S, mine, params, asks, reveal = {}, {}, [], [], []
    wrap = {"u8": "u8(%s)", "u16": "u16(%s)", "u32": "u32(%s)", "u64": "%s", "bool": "u8(%s)", **RAISED}
    for (n, t), g in zip(c["takes"], given):
        k = T.resolve(t)
        if isinstance(k, tuple) and k[2] in WIDTH or isinstance(k, tuple) and k[2] in UP and n not in changed:
            of = "u" + k[2][1:]                                 # (the bytes of a number with a sign, as one without)
            params.append("%s%s: [%s]%s%s" % ("mut " if n in changed else "", g, "" if k[1] is None else k[1], "vartime " if n in shown else "", of))
            S[n] = mine[g] = (g, k)
            if k[1] is None: asks.append("%s.len < %d" % (g, 2**63 // (WIDTH[of] // 8)))
        elif k in wrap:
            full = everything or k == "u64" and n in shown
            params.append("%s: %su64" % (g, "vartime " if full else "")); S[n] = mine[g] = (wrap[k] % g, k)
            if k == "bool": asks.append("u8(%s) <= 1" % g)
            if n in shown and not full: reveal.append(wrap[k] % g)
        else: raise Bad("%s: an argument of the kind %s is not compiled yet" % (name, k))
    rename = {n: ("var", g) for (n, _), g in zip(c["takes"], given)}; rename.update({"old " + n: ("old", g) for (n, _), g in zip(c["takes"], given)})
    E = dict(mine)
    if c["returns"]:
        r, k = c["returns"]
        if k not in wrap: raise Bad("%s: a result of the kind %s is not compiled yet" % (name, k))
        wide = {"u8": "u32", "u16": "u32", "i8": "i32", "i16": "i32"}.get(k, k); E["result"] = (wrap[wide] % "result", k, UP.get(wide, 0)); rename[r] = ("var", "result")
    w = dict(ordered(c["where"])); full = lambda e: kept(put(put_where(e, w), rename), T.changes)
    lines = ["requires " + x for x in asks] + ["requires " + T.test(full(y), mine) for x in c["requires"] for y in split(x)]
    for a, b, how in c["shared"]:
        if {a, b} <= changed: raise Bad("%s: `%s, %s may %s`, where both may change, is not compiled yet" % (name, a, b, how))
    lines += ["requires %s(%s, %s)" % ("may_overlap" if how == "overlap" else "same_or_disjoint", S[a][0], S[b][0]) for a, b, how in c["shared"]]
    if c["returns"] and k in SMALL: lines.append("ensures u32(%s) < %d" % SMALL[k])
    T.alike = [tuple(y[1:]) for x in c["requires"] for y in map(full, split(x)) if y[0] == "=" and all(z[:2] == ("call", "len") for z in y[1:])]
    said = [(y, of_array(y, T.changes, mine, alike=T.alike)) for x in c["ensures"] for y in map(full, split(x))]
    lines += ["ensures " + T.array(s, E) for s in in_order([s for _, s in said if s])] + ["ensures " + T.test(y, E) for y, s in said if not s]
    T.whole = [w for y, s in said if not s for w in (ranged(w, mine) for w in every_word(y, T, E)) if names(w[2][1]) <= T.still and T.goes_up(*w)]
    lines += ["reveal " + x for x in reveal] + ["reveal " + T.value(full(e), mine, two_to(T.below(full(e), mine))) for e in c["reveal"] if isinstance(e, tuple) and e[0] != "var"]
    feats = [x for x in c["use"] if isinstance(x, str)]; stack = [T.value(full(x[1]), mine) for x in c["use"] if isinstance(x, tuple)]
    if "any stack" in feats: raise Bad("%s: `may use any stack` is not compiled yet" % name)
    lines += ["needs(%s)" % ", ".join(sorted(feats))] * bool(feats) + ["stack(%s)" % (stack[0] if stack else 0)]
    return 'extern "C" fn %s(%s)%s %s ' % (name, ", ".join(params), " -> u64" if c["returns"] else "", " ".join(lines)), mine


def of_array(e, may_change, S, loop=False, alike=()):
    """(a, part, x), where e says that the array a, which may change, is the list x; or, with `part`, that its elements from one place to before another are.
    (Of an array of a fixed length, only an invariant says that.) `alike` has the lengths that are required to be equal."""
    if e[0] == "=":
        for a, x in (e[1:], e[:0:-1]):
            if a[0] == "var" and a[1] in may_change: return a[1], None, x if S[a[1]][1][1] is not None else by_place(x, a, S)
    if e[0] == "every" and e[3][0] == "=":                   # each of its elements is this
        _, v, L, (_, *two) = e
        for a, x in (two, two[::-1]):
            if L[0] == "var" and L[1] in may_change and a == ("var", v) and v not in names(x): b, part = L[1], None
            elif L[0] == "range" and a[0] == "at" and a[1][0] == "var" and a[1][1] in may_change and a[2] == ("var", v): b, part = a[1][1], L[1:]
            else: continue
            n = S[b][1][1]; size = ("call", "len", [("old", b)])
            if part and ((part[1], size) in alike or (size, part[1]) in alike): part = part[0], size
            if part is None or constant(part[0]) == 0 and (part[1] == size or n is not None and constant(part[1]) == n):
                return b, None, ("list", v, ("range", ("num", 0), size if n is None else ("num", n)), x)
            if n is None or loop: return b, part, ("list", v, ("range", *part), x)
    return None


def by_place(x, a, S):
    """The list x, place by place, where it is as long as the array a."""
    if x[0] == "list": return x
    v = fresh("i", ("=", a, x), S); at = lambda x: ("if", x[1], at(x[2]), at(x[3])) if x[0] == "if" else ("at", x, ("var", v))
    return ("list", v, ("range", ("num", 0), ("call", "len", [("old", a[1])])), at(x))


def in_order(said):
    """What is said of arrays, where it is said of parts: each part of an array after the one that ends where it begins."""
    out, left = [], list(said)
    while left:
        a, part, x = left[0]; at = ("num", 0); mine = [s for s in left if s[0] == a]; left = [s for s in left if s[0] != a]
        while mine: s = next((s for s in mine if s[1] is None or farther(s[1][0], at) == 0), mine[0]); mine.remove(s); out.append(s); at = s[1] and s[1][1]
    return out


def put_where(e, w):
    for _ in w: e = put(e, w)
    return e


INVARIANT = re.compile(r"(?m)^([ \t]*)invariant\s+((?:[^\n{]|\n(?![ \t]*(?:invariant|decreases|\{)))+)\n")


def invariant(text):
    p = P(lex(text)); e = p.expr()
    if p.pk() != "<end>": raise Bad("an invariant goes on after its end: " + p.pk())
    return e


def invariants(body, S, T):
    """Each `invariant` is an expression of Accord. A name that the contract does not give is one of the code's own."""
    def one(m):
        e = kept(invariant(m[2]), T.changes); I = {**{n: (n, "u64") for n in names(e)}, **S}
        array = lambda y: y[0] == "=" and isinstance(T.kind(y[1], I), tuple)          # (which is an equation here too)
        def text(y):
            s = of_array(y, T.changes, I, True, T.alike); return T.array(s, I) if s else "%s == %s" % (T.value(y[1], I), T.value(y[2], I)) if array(y) else T.test(y, I)
        return m[1] + "invariant " + ", ".join(map(text, split(e))) + "\n" * m[0].count("\n")
    # A loop with a way out of the function: what the contract says of all the places is, as far as the loop has come, what it says of the rest.
    out, at = [], 0
    for m in re.finditer(r"\bfor\s+(\w+)\s+in\s+((?:(?!\.\.)[^{\n])+)\.\.[^{]*", body):
        if not re.search(r"\breturn\b", body[m.end():closing(body, m.end() + 1)]): continue
        try: low = P(lex(re.sub(r"(\w+)\.len\b", r"len(\1)", m[2]))).expr()
        except Bad: continue                                # (it begins at what Accord has no words for)
        I = {**S, m[1]: (m[1], "u64")}; more = []
        for k, v, L, p in T.whole:                          # (the loop may begin so many places after the first one)
            n = farther(low, L[1]); here = n is not None and (("-", ("var", m[1]), ("num", n)) if n > 0 else ("+", ("var", m[1]), ("num", -n)) if n else ("var", m[1]))
            if here: more.append("%s == %s" % (T.through((k, v, L, p), I), T.through((k, v, ("range", here, L[2]), p), I)))
        out += [body[at:m.end()], "".join("invariant %s " % x for x in dict.fromkeys(more))]; at = m.end()
    return INVARIANT.sub(one, "".join(out) + body[at:])
