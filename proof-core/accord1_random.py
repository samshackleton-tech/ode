"""Random contracts of Accord 1: do the two verifiers say the same of each?

Both compare a contract with what a proof says it is, and each has that from a code of its own (`Accord1Same.lean`, `verify2-rs/src/restated.rs`).
A contract is made at random here, and the compiler restates it. Then one of the two is changed at random, which may make it false, or leave it
right, or make it no contract at all. Each verifier is asked about each, and has to give the same answer.

    python3 proof-core/accord1_random.py SEED N      with N questions; it counts the answers, and shows where they differ

`test_accord1.py` has a short run."""
import collections
import concurrent.futures
import os
import random
import re
import sys
import tempfile
from dataclasses import replace

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(ROOT, "core"), os.path.join(ROOT, "lang")]

import accord1
import delivered
import ode_audit
import ode_canon

OTHER = "refused: the proof is about another contract than the one that was chosen"
NUMBERS, WORDS = ("u8", "u16", "u32", "u64"), ("+", "*", "+", "-")
SIGNED = ("i8", "i16", "i32", "i64")
LONG = tuple("[]" + k for k in NUMBERS + SIGNED)        # arrays of any length
COMPARED = ("<", "<=", "=", "!=", ">", ">=")
ROTL = "definition rotl(x: u32, n: int) = (x * 2**n) mod 2**32 + x div 2**(32 - n)\n    requires 0 <= n < 32\n\n"


class Random:
    """A random contract (`text`). Most of them say something; of a few the compiler says that they do not."""

    def __init__(self, seed):
        self.r = random.Random(seed)
        self.size, self.definitions, self.used = self.one(1, 2, 4, 5, 8), {}, set()
        signs = self.one((), (), SIGNED, ("i64", "i32"))                # (half of them have numbers with a sign)
        arrays = [self.one("[]u8", *("[]" + k for k in NUMBERS + signs * 2)) for _ in range(self.one(1, 1, 2))] + ["[%d]%s" % (self.size, k) for k in NUMBERS + signs]
        self.params = {n: self.one(*arrays, *NUMBERS, "u64", "bool", *signs * 2) for n in self.r.sample("abcd", self.r.randint(1, 4))}
        self.changed = [n for n, k in self.params.items() if k[0] == "[" and k.split("]")[1] in NUMBERS and self.chance(0.4)]       # (with a sign: read, so far)
        self.shared = []                                                # (two arrays that may have bytes in common: one of each two is only read)
        for a in self.changed * 2:
            others = [b for b in self.params if b not in self.changed and not any(b in p for p in self.shared)]
            if others and self.chance(0.2): b = self.one(*others); self.params[b] = self.params[a]; self.shared.append((*self.r.sample((a, b), 2), self.one("overlap", "be the same")))
        self.result = self.one(None, "u64", "u64", "bool", "bool", "u8", "u16", "u32", *signs * 2)
        self.where = {}
        for k in range(self.one(0, 0, 1, 2)):
            kind = self.one("number", "truth")
            self.where["w%d" % k] = (kind, self.number((), 1) if kind == "number" else self.truth((), 1))
        self.text = self.written()

    def one(self, *of): return self.r.choice(of)
    def chance(self, p): return self.r.random() < p
    def old(self, a): return ("old " if a in self.changed or any(a in p for p in self.shared) else "") + a
    def of_kind(self, *kinds): return [n for n, k in self.params.items() if k in kinds]
    def read(self): return [n for n, k in self.params.items() if k[0] == "[" and n not in self.changed]

    def written(self):
        requires = []
        promises = [p for a in self.changed for p in self.promised(a, requires)] + [self.truth((), 0, True) for _ in range(self.one(1, 2, 3))]
        if self.result: promises.append("res = " + (self.truth((), 1) if self.result == "bool" else self.number((), 1)))
        self.r.shuffle(promises)
        shown = [n for n in self.params if self.chance(0.5)] + ["%s mod %d" % (n, self.one(2, 8, 100)) for n in self.of_kind("u64") if self.chance(0.1)]
        lines = ["takes " + ", ".join("%s: %s" % p for p in self.params.items())] + (["returns res: " + self.result] if self.result else [])
        lines += ["may change " + ", ".join(self.changed)] * bool(self.changed) + ["%s, %s may %s" % p for p in self.shared] + ["may reveal " + n for n in shown]
        lines += ["may use %s bytes of stack" % self.one("16", "8 * 4", "2**5", "100 - 4")] * self.chance(0.3)
        lines += ["requires " + r for r in requires] + ["requires %s %s %s" % (self.passed(), self.one(*COMPARED), self.passed()) for _ in range(self.one(0, 0, 0, 1, 2))]
        lines += ["ensures " + p for p in promises]
        names = lambda text: {n for n in self.where if re.search(r"\b%s\b" % n, text)}
        used = names(" ".join(lines))
        for n in reversed(self.where): used |= names(self.where[n][1]) if n in used else set()
        where = ["%s = %s" % (n, self.where[n][1]) for n in self.where if n in used]
        lines += ["where " + "\n          ".join(where)] * bool(where)
        return "accord 1\n\n" + "".join(self.definitions.values()) + "procedure spec\n" + "".join("    %s\n" % l for l in lines)

    def passed(self):
        """A number that is known when the procedure is called."""
        x = self.one(*self.of_kind(*NUMBERS, *SIGNED) * 3, *("len(%s)" % a for a in self.of_kind(*LONG)), str(self.r.randrange(40)), "2**32 - 1", *["-1"] * bool(self.of_kind(*SIGNED)))
        return x if self.chance(0.8) else "(%s %s %d)" % (x, self.one("+", "-"), self.r.randrange(9))

    def leaf(self, near, result):
        """A number: what is passed or returned, an element, or one of the words around it that go through a list (`near`: name -> is it a place?)."""
        some = self.of_kind(*NUMBERS, *SIGNED) * 2 + ["(-1)"] * bool(self.of_kind(*SIGNED)) + ["len(%s)" % a for a in self.of_kind(*LONG)] + [str(self.r.randrange(40))] + [n for n, (k, _) in self.where.items() if k == "number"]
        places = [str(self.r.randrange(self.size))] + [v + end for v, place in near if place for end in ("", " - 1")] + self.of_kind("u64")[:1]
        if self.read(): some += ["%s[%s]" % (self.old(self.one(*self.read())), self.one(*places))] * 3
        return self.one(*some, *[v for v, _ in near] * 2, *["res"] * (result and self.result in NUMBERS + SIGNED))

    def number(self, near, depth, result=False):
        x, number = self.r.random() + (depth > 3), lambda: self.number(near, depth + 1, result)
        if x < 0.12: return "(if %s then %s else %s)" % (self.truth(near, depth + 1, result), number(), number())
        if x < 0.25: return "(%s %s %s)" % (number(), self.one(*WORDS), number())
        if x < 0.27 and self.of_kind(*SIGNED): return "(-%s)" % number()
        if x < 0.29: return "(%s * %d)" % (number(), self.r.randrange(1, 9))
        if x < 0.33: return "(%s %s %s)" % (number(), self.one("div", "mod"), self.one("1", "2", "3", "256", "2**32"))
        if x < 0.37: return "(%s %s %s)" % (number(), self.one("xor", "bitand", "bitor"), number())
        if x < 0.42: return self.defined("number", number(), number())
        if x < 0.48 and len(near) < 2:
            v = "ij"[len(near)]
            if self.read() and self.chance(0.4): return "(sum %s in %s of %s)" % (v, self.old(self.one(*self.read())), self.number((*near, (v, False)), depth + 1, result))
            ends = [str(self.size), *("len(%s)" % a for a in self.of_kind(*LONG)), *("%s%s" % (w, self.one("", " + 1")) for w, _ in near), number()]
            return "(sum %s in %s..<%s of %s)" % (v, self.one("0", "0", "0", "1", *self.of_kind("u64")), self.one(*ends), self.number((*near, (v, True)), depth + 1, result))
        return self.leaf(near, result)

    def truth(self, near, depth, result=False):
        x, number, truth = self.r.random() + (depth > 3), lambda: self.number(near, depth + 1, result), lambda: self.truth(near, depth + 1, result)
        if x < 0.16: return "(%s %s %s)" % (truth(), self.one("and", "or"), truth())
        if x < 0.22: return "(not %s)" % truth()
        if x < 0.30: return "(if %s then %s%s)" % (truth(), truth(), " else " + truth() if self.chance(0.6) else "")
        if x < 0.34: return "(%s %s %s)" % (truth(), self.one("=", "!="), truth())
        if x < 0.48 and len(near) < 2:
            v, word = "ij"[len(near)], self.one("every", "some")
            if self.read() and self.chance(0.35): return "(%s %s in %s has %s)" % (word, v, self.old(self.one(*self.read())), self.truth((*near, (v, False)), depth + 1, result))
            ends = [number(), str(self.size), *("len(%s)%s" % (a, self.one("", "", " - 1", " - 2")) for a in self.of_kind(*LONG)), *(v for v, _ in near), *["res"] * (result and self.result in NUMBERS + SIGNED)]
            return "(%s %s in %s..<%s has %s)" % (word, v, self.one("0", "0", "1", number()), self.one(*ends), self.truth((*near, (v, True)), depth + 1, result))
        if x < 0.52: return self.defined("truth", number(), number())
        alike = [(a, b) for a in self.read() for b in self.read() if a < b and self.params[a][-2:] == self.params[b][-2:]]
        if x < 0.58 and alike: return "(%s %s %s)" % (self.old(self.one(*alike)[0]), self.one("=", "!="), self.old(self.one(*alike)[1]))
        truths = self.of_kind("bool") + [n for n, (k, _) in self.where.items() if k == "truth"] + ["res"] * (result and self.result == "bool")
        if truths and self.chance(0.3): return self.one(*truths)
        return "(%s %s %s)" % (number(), self.one(*COMPARED), number())

    def defined(self, what, *of):
        """A definition of two numbers, applied to these."""
        mine = [n for n in self.definitions if n.startswith(what)]
        if len(mine) < 2:
            name, inside = what + str(len(mine)), object.__new__(Random)
            inside.r, inside.size, inside.definitions, inside.changed, inside.shared, inside.result, inside.where = self.r, self.size, {ROTL: ""}, [], [], None, {}
            inside.params = {"x": "u64", "y": "u64"}
            inside.defined = lambda kind, *_: "x" if kind == "number" else "(x < y)"
            body = inside.number((), 2) if what == "number" else inside.truth((), 2)
            self.definitions[name] = "definition %s(x: %s, y: %s) = %s\n\n" % (name, self.one("int", "u8", "u32", *["i32"] * bool(self.of_kind(*SIGNED))), self.one("int", "u8", "u32"), body)
            mine.append(name)
        return "%s(%s)" % (self.one(*mine), ", ".join(of))

    def promised(self, a, requires):
        """What is promised of an array that may change. Of one of any length, each element is said, in one piece or in two."""
        if self.params[a] not in LONG: return ["%s = %s" % (a, self.array(a))]
        bits = lambda b: int(self.params[b][3:])
        narrow, n, x = [b for b in self.of_kind(*LONG) if bits(b) <= bits(a)], "len(%s)" % a, self.r.random()
        requires += ["%s = len(%s)" % (self.one(n, n, "1 + " + n), b) for b in narrow if b != a and self.chance(0.9)]
        word = lambda: self.word(self.one("i", "i", "i", "%s - 1 - i" % n), bits(a), [self.old(b) for b in narrow], 0)
        if x < 0.2: return ["%s = %s" % (a, self.old(self.one(*(b for b in narrow if bits(b) == bits(a) or self.chance(0.2)))))]
        if x < 0.4: return ["%s = (list i in 0..<%s of %s)" % (a, n, word())]
        if x < 0.7: return ["every i in 0..<%s has %s[i] = %s" % (n, a, word())]
        k = self.one(*self.of_kind("u64"), "1", n + " div 2"); requires.append("%s <= %s" % (k, n))
        return ["every i in %s..<%s has %s[i] = %s" % (*ends, a, word()) for ends in ((0, k), (k, n))]

    def array(self, a):
        """What an array of a fixed length is that may change."""
        kind, width = self.params[a], int(self.params[a].split("u")[1])
        alike, x = [self.old(b) for b in self.of_kind(kind)], self.r.random()
        if x < 0.1: return self.one(*alike)
        if x < 0.3 and self.of_kind("bool"): return "(if %s then %s else %s)" % (self.one(*self.of_kind("bool")), self.one(*alike), self.one(*alike))
        if x < 0.6 and width == 32:
            items = ["s[%d]" % k for k in range(self.size)]; lets = {}
            for k in range(self.one(1, 2, 4)):
                x, y = self.one(*items), self.one(*items)
                lets["t%d" % k] = self.one("(%s + %s) mod 2**32" % (x, y), "rotl(%s xor %s, %d)" % (x, y, self.r.randrange(1, 32)))
                items.append("t%d" % k)
            body = "[%s]" % ", ".join(self.one(*items) for _ in range(self.size))
            for n in reversed(lets): body = re.sub(r"\b%s\b" % n, lambda _: "(%s)" % lets[n], body) if self.chance(0.3) else body
            text, used = body, []
            for n in reversed(lets):
                if re.search(r"\b%s\b" % n, text): used.insert(0, "%s = %s" % (n, lets[n])); text += lets[n]
            self.definitions = {"rotl": ROTL, **self.definitions, "mix" + a: "definition mix%s(s: %s) = %s\n%s\n" % (a, kind, body, "    where " + "\n          ".join(used) + "\n" if used else "")}
            return "mix%s(%s)" % (a, self.old(a))
        return "(list i in 0..<%d of %s)" % (self.size, self.word("i", width, alike, 0))

    def word(self, i, width, alike, depth):
        x = self.r.random() + (depth > 2)
        if x < 0.2 and i == "i":
            test = "%s %s %s" % (self.one(i, "%s[i]" % self.one(*alike)), self.one(*COMPARED), self.number(((i, True),), 3))
            return "(if %s then %s else %s)" % (test, self.word(i, width, alike, depth + 1), self.word(i, width, alike, depth + 1))
        if x < 0.35: return "((%s %s %s) mod 2**%d)" % (self.word(i, width, alike, depth + 1), self.one("+", "*"), self.word(i, width, alike, depth + 1), width)
        if x < 0.5: return "(%s %s %s)" % (self.word(i, width, alike, depth + 1), self.one("xor", "bitand", "bitor"), self.word(i, width, alike, depth + 1))
        return "%s[%s]" % (self.one(*alike), self.one(i, i, i, str(self.r.randrange(self.size))))


# --- Changes ---

TOKEN = re.compile(r"\w+(?:\.\w+)*|[^\sA-Za-z_0-9]+|\s+")
ALIKE = [re.compile(x) for x in (r"[0-9]+$", r"[apv][0-9]$", r"(==|!=|<|<=|>|>=|=)$", r"([-+*/%^&|]|div|mod|xor|bitand|bitor|>>>)$", r"(&&|\|\||and|or)$", r"[ui][0-9]+$|bool$|int$",
                                 r"(every|some|sum|list)$", r"[a-z2-7]{52}$", r"(result|r|old|len)$", r"(same_or_disjoint|may_overlap|disjoint)$")]
RESTATED = "0 1 2 8 32 2147483648 9223372036854775808 +% a0 a1 v0 result u8 u32 u64 == != < <= > >= + - * / % ^ & | && || if else f0 f1 >>> old requires ensures reveal vartime mut same_or_disjoint may_overlap .len [ ] ( ) { } , :".split()
CHOSEN = "0 1 2 8 32 i32 i64 p0 p1 v0 v1 r old len u8 u32 u64 i8 bool int [ ] ( ) , = != < <= + - * div mod ** xor bitand and or not if then else every some sum list in has of ..< true false ensures requires may reveal change".split()


def changed(r, text, words):
    """`text` with one word changed."""
    t = TOKEN.findall(text); real = [i for i, w in enumerate(t) if not w.isspace()]
    i, x = r.choice(real), r.random()
    like = next((c for c in ALIKE if c.match(t[i])), None)
    if like and x < 0.8: t[i] = r.choice([w for w in words + [t[j] for j in real] if like.match(w)])
    elif x < 0.88: t[i] = r.choice(words)
    elif x < 0.92: t[i] = ""
    elif x < 0.97: j = r.choice(real); t[i], t[j] = t[j], t[i]
    else: t[i] += " " + t[i]
    return "".join(t)


def rehashed(texts, ids):
    """Each `where` and each definition under its own hash again, after a change. `ids`: what the hashes were. (A change can make one stand for
    itself. There is no end to that, and no text either.)"""
    for _ in range(40):
        moved = False
        for k, t in enumerate(texts):
            for m in re.finditer(r"(?m)^where ([a-z2-7]{52}) = (.*)$", t):
                if accord1.digest(m[2]) != m[1]: texts[k] = t.replace(m[1], accord1.digest(m[2])); moved = True; break
        for k in range(1, len(texts)):
            if accord1.digest(texts[k]) != ids[k]:
                texts = [t.replace(ids[k], accord1.digest(texts[k])) for t in texts]; ids[k] = accord1.digest(texts[k]); moved = True
        if not moved: break
    return texts


# --- Questions ---

def restated(text):
    """The contract `text`, as the compiler says it in the terms of the proof."""
    with tempfile.TemporaryDirectory() as tmp:
        with open(os.path.join(tmp, "x.acc"), "w", encoding="utf-8") as f: f.write(text)
        code = 'extern "C" fn f(%s) = "%s" {\n%s}\n' % (", ".join(n for n, _ in accord1.read(text)[1][1]["takes"]), accord1.ident(text), "    return 0\n" * ("returns" in text))
        return ode_canon.canonicalize_ode(code, fn_name="f", target="x86_64", src=os.path.join(tmp, "x.ode"), stores=[tmp])["canonical"]


def compared(chosen, old):
    """What each verifier says of a file with this contract, and a proof about that one which shows nothing. They compare the two first."""
    with open(os.path.join(ROOT, "examples", "accord", "find.x86-64.o"), "rb") as f: file = delivered.File.of(f.read())
    cid = accord1.digest(accord1.carried(chosen.encode()) or chosen)
    file = replace(file, functions=(replace(file.functions[-1], name=ode_canon.accord_symbol(cid)),), contract=chosen.encode(),
                   proof=("restated %d\n%snothing\n" % (old.count("\n"), old)).encode())
    return [said["output"] for said in ode_audit.ask(file.bytes(), cid, verifier="both").values()]


def questions(seed, n):
    """Contracts with what they are restated as: [(what was changed, the contract with its definitions, the restated one)]; and why others have none."""
    r, made, without = random.Random(seed), [], collections.Counter()
    while len(made) < n:
        text = Random(r.random()).text
        try: chosen, old = accord1.bundle(text), restated(text)
        except ValueError as exc: without[re.sub(r".*: ", "", str(exc).split("\n")[0])[:80]] += 1; continue
        except accord1.Bad as exc: without[str(exc)[:80]] += 1; continue
        made.append(("nothing", chosen, old))
        for _ in range(6):
            new = old
            for _ in range(r.choice([1, 1, 1, 2, 3])): new = changed(r, new, RESTATED)
            made.append(("the restated one", chosen, new))
            main, *rest = chosen.split("\n\n"); texts = [main + "\n" * bool(rest), *(t.rstrip("\n") + "\n" for t in rest)]
            ids = [accord1.digest(t) for t in texts]
            for _ in range(r.choice([1, 1, 1, 2, 3])):
                k = r.randrange(len(texts)); head, *lines = texts[k].split("\n"); i = r.randrange(max(1, len(lines) - 1))
                lines[i] = changed(r, lines[i], CHOSEN) if lines[i] else lines[i]; texts[k] = "\n".join([head, *lines])
            made.append(("the contract", "\n".join(rehashed(texts, ids)), old))
    return made, without


def answer(said):
    """What kind of answer that is. The two compare one contract with the other in the same order, and so they name the same promise; what a text
    lacks that is no contract, each says in its own way, and also what a proof lacks that is about the right one."""
    if said.startswith(OTHER): return said
    return "shown" if said.startswith("shown") else "no contract" if said.startswith("refused: contract") else "the same contract" if said.startswith("refused: ") else "CRASHED: " + said


def compare(seed, n):
    """(how many answers there were of each kind, what the two verifiers differ in, why some contracts are not restated)"""
    asked, without = questions(seed, n)
    count, apart = collections.Counter(), []
    with concurrent.futures.ThreadPoolExecutor() as pool:
        for (what, chosen, old), said in zip(asked, pool.map(lambda q: compared(*q[1:]), asked)):
            one, other = map(answer, said)
            count[what, "another contract" if one.startswith(OTHER) else one.split(":")[0]] += 1
            if one != other or "CRASHED" in one: apart.append("\n".join(["changed: " + what, chosen, old, *said]))
    return count, apart, without


if __name__ == "__main__":
    if len(sys.argv) != 3: sys.exit(__doc__)
    count, apart, without = compare(int(sys.argv[1]), int(sys.argv[2]))
    for why, n in without.most_common(8): print("%6d  not restated: %s" % (n, why))
    for (what, kind), n in sorted(count.items()): print("%6d  changed: %-18s %s" % (n, what, kind))
    print(*apart[:4], sep="\n" + "=" * 40 + "\n")
    print("%d of %d are answered differently" % (len(apart), sum(count.values())))
    sys.exit(bool(apart))
