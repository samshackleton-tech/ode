"""The two verifiers on files that keep contracts of Accord 1: what they have to refuse.

A proof brings the contract that it is about, in terms of its own, and the maker of a file may have written anything there. So each
of these files has a proof that says something else than the chosen contract, in one place. What is tested is that each verifier finds
the difference, and says so.

`FALSE` is of the samples in `examples/accord`, and the proof that follows is the right one for the contract that was asked about. `FORMS`
has a small contract for each form that a promise can have, and its files have no proof at all: a verifier compares the two contracts first."""
import os
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "core"), os.path.join(ROOT, "lang")]

import accord1
import accord1_random
import built
import delivered
import ode_audit

from accord1_random import OTHER, compared, restated

SAMPLES = os.path.join(ROOT, "examples", "accord")
RUST = os.path.join(HERE, "verify2-rs", "target", "release", "accord-verify-rust")
FALSE = {  # what the restated contract says, and what it says here instead
    "find": [
        ("nothing of the element at the result", "    ensures a0.len <= result || a0[result] == u8(a1)\n", ""),
        ("nothing of the elements before it", "    ensures f0(a0, u8(a1), result) == 1\n", ""),
        ("nothing of its size", "    ensures result <= a0.len\n", ""),
        ("1 where an element is the byte", "{ f0(a0, a1, a2 - 1) } else { 0 }", "{ f0(a0, a1, a2 - 1) } else { 1 }"),
        ("1 where there is no element", "else if a0.len <= a2 - 1 { 0 }", "else if a0.len <= a2 - 1 { 1 }"),
        ("only the last element", "{ f0(a0, a1, a2 - 1) }", "{ 1 }"),
        ("not the first element", "if a2 <= 0 { 1 }", "if a2 <= 1 { 1 }"),
        ("equal instead of different", "a0[a2 - 1] != a1", "a0[a2 - 1] == a1"),
        ("always the first element", "a0[a2 - 1] != a1", "a0[0] != a1"),
        ("the whole register", "ensures f0(a0, u8(a1), result)", "ensures f0(a0, a1, result)"),
        ("the first half", "f0(a0, u8(a1), result) == 1", "f0(a0, u8(a1), result / 2) == 1"),
        ("that it does not hold", "f0(a0, u8(a1), result) == 1", "f0(a0, u8(a1), result) == 0"),
        ("that all of the register may show", "a1: u64) ->", "a1: vartime u64) ->"),
        ("more stack", "stack(0)", "stack(8)"),
        ("a demand on the caller", "-> u64 {\n", "-> u64 {\n    requires a0.len <= 100\n"),
        ("`or` for `and`", "ensures result <= a0.len", "ensures result <= a0.len || result == 7"),
        ("every other element", "a0, a1, a2 - 1) }", "a0, a1, a2 - 2) }"),
    ],
    "add_into": [
        ("the other array twice", "old(a0)[v0] +% a1[v0]", "a1[v0] +% a1[v0]"),
        ("the elements the other way round", "a1[v0]", "a1[7 - v0]"),
        ("sixteen bits of each", "old(a0)[v0] +% a1[v0]", "u16(old(a0)[v0] + a1[v0])"),
        ("that the other array may show", "a1: [8]u32)", "a1: [8]vartime u32)"),
    ],
    "choose": [
        ("the other one", "{ a2[v0] } else { a3[v0] }", "{ a3[v0] } else { a2[v0] }"),
        ("the one where the flag is 0", "u8(a1) == 1", "u8(a1) == 0"),
        ("always the first", "{ a3[v0] }", "{ a2[v0] }"),
        ("that the flag is 1", "u8(a1) <= 1", "u8(a1) == 1"),
        ("that the flag may show", "a1: u64,", "a1: vartime u64,"),
    ],
    "quarter_round": [
        ("another turn", ">>> 16", ">>> 15"),
        ("two words the other way round", "[v4, v7, v6, v5]", "[v4, v6, v7, v5]"),
        ("another word", "u32(v1 ^ v4)", "u32(v3 ^ v4)"),
        ("another element", "a0[3] ^ v0", "a0[2] ^ v0"),
        ("that the array may show", "(mut a0: [4]u32)", "(mut a0: [4]vartime u32)"),
    ],
}

FORMS = [  # a contract, and what is false of it: (what the restated one says, what is there, what is there instead)
    ("takes x: u64, lo: u64, hi: u64 | returns r: u64 | requires lo <= hi | ensures lo <= r <= hi | ensures if lo <= x <= hi then r = x", [
        ("nothing of the upper end", "    ensures result <= a2\n", ""),
        ("nothing of where x is at the lower end", "a0 < a1 || a2 < a0", "a0 <= a1 || a2 < a0"),
        ("more of the caller", "requires a1 <= a2", "requires a1 < a2")]),
    ("takes n: u64 | returns even: bool | ensures even = (n mod 2 = 0)", [
        ("the opposite", "u8(result) == 1 && a0 % 2 == 0 || u8(result) == 0", "u8(result) == 0 && a0 % 2 == 0 || u8(result) == 1"),
        ("nothing of where the answer is no", "u8(result) == 0 && (a0 % 2 < 0 || 0 < a0 % 2)", "u8(result) == 0"),
        ("the rest of another number", "a0 % 2 == 0", "a0 % 4 == 0"),
        ("that the answer may be something else than yes or no", "    ensures u32(result) < 2\n", ""),
        ("nothing of the 24 bits above it", "u32(result) < 2", "u8(result) < 2")]),
    ("takes a: u64, b: u64 | returns r: u8 | ensures r = (if a < b then 0 else if a = b then 1 else 2)", [
        ("0 where they are equal", "if a0 < a1 { 0 }", "if a0 <= a1 { 0 }"),
        ("2 and 1 the other way round", "{ 1 } else { 2 }", "{ 2 } else { 1 }"),
        ("nothing of the 24 bits above it", "    ensures u32(result) < 256\n", ""),
        ("that it may have 9 bits", "u32(result) < 256", "u32(result) < 512")]),
    ("takes x: i32 | returns s: i16 | ensures s = (if x < 0 then -1 else if x = 0 then 0 else 1)", [
        ("nothing of the 16 bits above it", "    ensures u32(result +% 32768) < 65536\n", ""),
        ("one number that has more bits", "u32(result +% 32768) < 65536", "u32(result +% 32768) < 65537"),
        ("other numbers", "result +% 32768", "result +% 32767")]),
    ("takes a: []u32 | returns n: u64 | ensures n = len(a)", [
        ("an array with a byte less", "a0.len < 2305843009213693952", "a0.len < 2305843009213693951")]),
    ("takes a: []u8, k: u8 | may change a | ensures every i in 0..<len(a) has a[i] = if old a[i] = 0 then k else old a[i]", [
        ("the one where the other one is", "{ a1 } else { a0[a2] }", "{ a0[a2] } else { a1 }"),
        ("another test", "a0[a2] == 0", "a0[a2] == 1"),
        ("the element beside it", "else { a0[a2] }", "else { a0[a2 + 1] }"),
        ("the choice for another element", "(old(a0), u8(a1), v0) for v0", "(old(a0), u8(a1), 0) for v0")]),
    ("takes r: []u8, a: []u8 | may change r | a, r may overlap | requires len(r) = len(a) | ensures every i in 0..<len(r) has r[i] = old a[i]", [
        ("that the two are apart", "    requires may_overlap(a0, a1)\n", ""),
        ("that they are apart or one array", "may_overlap", "same_or_disjoint")]),
    ("takes r: [4]u32, a: [4]u32, b: [4]u32 | may change r | r, a may be the same | r, b may be the same | ensures r = (list i in 0..<4 of old a[i] xor old b[i])", [
        ("that `b` is apart from it", "    requires same_or_disjoint(a0, a2)\n", ""),
        ("that `a` is apart from it", "same_or_disjoint(a0, a1)", "disjoint(a0, a1, 1)")]),
    ("takes x: u8 | returns digit: bool | ensures if digit then 48 <= x <= 57 else x < 48 or x > 57", [
        ("one digit less", "u8(a0) <= 57", "u8(a0) <= 58"),
        ("nothing of what is above", " || 57 < u8(a0)", " || 56 < u8(a0)"),
        ("the whole register", "48 <= u8(a0)", "48 <= a0")]),
    ("takes c: bool, d: bool | returns r: bool | ensures r = (c and not d)", [
        ("both", "u8(a0) == 1 && u8(a1) == 0", "u8(a0) == 1 && u8(a1) == 1"),
        ("no where only one of the two is no", "u8(a0) == 0 || u8(a1) == 1", "u8(a0) == 0 || u8(a1) == 1 || u8(a1) == 0")]),
    ("takes a: u64, b: u64 | returns r: u64 | ensures r = q * 2 | where q = (if a < b then a else b) div 2", [
        ("a quarter", ">> 1", ">> 2"),
        ("the larger one", "if a0 < a1 { a0 } else { a1 }", "if a0 < a1 { a1 } else { a0 }")]),
    ("takes a: []u8, i: u64 | returns r: u64 | may reveal i | ensures if i < len(a) and a[i] = 3 then r = 1 else r = 2", [
        ("nothing of a place that is not there", "a0.len <= a1 || (", "a0.len <= a1 - 1 || ("),
        ("1 where it is another number", "a0[a1] == 3 && result == 1", "a0[a1] == 4 && result == 1"),
        ("that the array may show", "(a0: []u8", "(a0: []vartime u8")]),
    ("takes a: []u8, i: u64 | returns r: u8 | requires i < len(a) - 3 | may reveal i | ensures r = a[i + 3]", [
        ("more of the caller", "a1 + 3 < a0.len", "a1 + 4 < a0.len"),
        ("an array with a byte less", "a0.len < 9223372036854775808", "a0.len < 9223372036854775807"),
        ("another element", "a0[a1 + 3]", "a0[a1 + 2]")]),
    ("takes a: []u8 | returns zero: bool | may reveal a | ensures zero = (every x in a has x = 0)", [
        ("all but the first", "f1(a0, 0) == 1", "f1(a0, 1) == 1"),
        ("yes at a byte that is another", "if a0[a1] == 0 { f1(a0, a1 + 1) } else { 0 }", "if a0[a1] == 0 { f1(a0, a1 + 1) } else { 1 }"),
        ("no for an array without elements", "if a0.len <= a1 { 0 } else", "if a0.len <= a1 { 1 } else"),
        ("only every other element", "{ f1(a0, a1 + 1) }", "{ f1(a0, a1 + 2) }")]),
    ("takes a: []u8 | returns sorted: bool | may reveal a | ensures sorted = (every i in 1..<len(a) has a[i - 1] <= a[i])", [
        ("nothing of the first two", "f0(a0, 1) == 1", "f0(a0, 2) == 1"),
        ("the other way round", "a0[a1 - 1] <= a0[a1]", "a0[a1] <= a0[a1 - 1]"),
        ("nothing of the last one", "if a0.len <= a1 { 1 }", "if a0.len <= a1 + 1 { 1 }")]),
    ("takes a: [8]u32 | returns m: u32 | ensures every x in a has x <= m | ensures some x in a has x = m", [
        ("nothing of whether it is there", "    ensures f1(a0, u32(result), 0) == 1\n", ""),
        ("that it is smaller than each", "a0[a2] <= a1", "a1 <= a0[a2]"),
        ("the whole register", "ensures f1(a0, u32(result), 0)", "ensures f1(a0, result, 0)")]),
    ("takes a: [8]u8 | returns r: bool | ensures r = (every i in 0..<8 has every j in 0..<i has a[i] != a[j])", [
        ("nothing of two that are side by side", "if f0(a0, a1, a1) == 1", "if f0(a0, a1, a1 - 1) == 1"),
        ("no where all are different", "if a2 <= 0 { 0 }", "if a2 <= 0 { 1 }")]),
    ("takes a: []u8, b: []u8 | returns same: bool | ensures same = (a = b)", [
        ("yes where one is the start of the other", "(a0.len == a1.len && f0(a0, a1, 0) == 1)", "f0(a0, a1, 0) == 1"),
        ("no where both are as long", "a0.len < a1.len || a1.len < a0.len", "a0.len <= a1.len || a1.len < a0.len"),
        ("nothing of the elements", "(a0.len == a1.len && f0(a0, a1, 0) == 1)", "a0.len == a1.len")]),
    ("takes a: [16]u8, b: u8 | may change a | ensures every i in 0..<16 has a[i] = b", [
        ("another number in each", "[u8(a1) for", "[u8(v0) for"),
        ("the old ones", "[u8(a1) for", "[old(a0)[v0] for")]),
    ("takes x: u32, to: [4]u8 | may change to | ensures to = [x mod 256, (x div 2**8) mod 256, (x div 2**16) mod 256, x div 2**24]", [
        ("one bit further", ">> 8)", ">> 9)"),
        ("two of them the other way round", "u8(u32(a0) >> 8), u8(u32(a0) >> 16)", "u8(u32(a0) >> 16), u8(u32(a0) >> 8)"),
        ("four times the lowest", "u32(a0) >> 24", "u8(u32(a0))")]),
    ("takes x: u8, y: u8 | returns r: bool | ensures r = (small(x, y = 3) or y = 7)", [
        ("the other number", "u8(a0), ", "u8(a1), "),
        ("one more", "a0 < 50", "a0 < 51"),
        ("the two bounds the other way round", "{ a0 < 50 } else { a0 < 100 }", "{ a0 < 100 } else { a0 < 50 }")]),
    # with a sign: no number is below 0 there, and so each is so many more
    ("takes a: i64, b: i64 | returns m: i64 | ensures m <= a and m <= b and (m = a or m = b)", [
        ("nothing of the sign", "<= a0 +% 9223372036854775808", "<= a0"),
        ("one that is moved by another number", "<= a0 +% 9223372036854775808", "<= a0 +% 9223372036854775807"),
        ("one that is larger", "<= a0 +%", "<= 1 + a0 +%")]),
    ("takes x: i32 | returns s: i32 | ensures s = (if x < 0 then -1 else if x = 0 then 0 else 1)", [
        ("0 for what is below 0", "{ 2147483647 }", "{ 2147483648 }"),
        ("that 0 is below 0", "< 2147483648 {", "<= 2147483648 {"),
        ("the sign of 16 bits", "u32(a0 +% 2147483648) < 2147483648", "u16(a0 +% 32768) < 32768")]),
    ("takes a: []u8, b: u8 | returns r: i64 | may reveal a, b | ensures if r = -1 then every x in a has x != b else a[r] = b | ensures every i in 0..<r has a[i] != b", [
        ("the place beside it", "a0[result +% 9223372036854775808 - 9223372036854775808]", "a0[result +% 9223372036854775808 - 9223372036854775807]"),
        ("that it is not there where r is 0", "== 9223372036854775807 &&", "== 9223372036854775808 &&"),
        ("nothing of the places before 1", "result +% 9223372036854775808 <= 9223372036854775808 ||", "result +% 9223372036854775808 <= 9223372036854775809 ||")]),
    # an array of them is there as its bytes
    ("takes a: [4]i16, k: u64 | returns x: i32 | requires k < 4 | may reveal k | ensures x = a[k]", [
        ("the number that the bytes are without a sign", "u16(u64(a0[a1]) +% 32768) + 2147450880", "a0[a1] + 2147483648"),
        ("one more", "2147450880", "2147450881"),
        ("the sign of another width", "u16(u64(a0[a1]) +% 32768) + 2147450880", "u8(u64(a0[a1]) +% 128) + 2147483520")]),
    ("takes a: []i32 | returns yes: bool | may reveal a | ensures yes = (every x in a has x < 0)", [
        ("that 0 is below 0 too", "+% 2147483648) < 2147483648 {", "+% 2147483648) <= 2147483648 {"),
        ("nothing of the sign", "u32(u64(a0[a1]) +% 2147483648) < 2147483648 {", "a0[a1] < 2147483648 {"),
        ("one that is moved by another number", "+% 2147483648) < 2147483648 {", "+% 2147483647) < 2147483648 {")]),
    ("takes a: [2]i64, b: [2]i64 | returns same: bool | ensures same = (a = b)", [
        ("the one without a sign and the other with", "u64(a1[a2]) +% 9223372036854775808 {", "u64(a1[a2]) {")]),
    ("takes a: u32, b: i16 | returns r: i64 | ensures r = a - 2 * b + 7", [
        ("one more", "9223372036854841351", "9223372036854841352"),
        ("b once", "u16(a1 +% 32768) * 2", "u16(a1 +% 32768) * 1")]),
    ("takes y: i32 | returns leap: bool | ensures leap = (y mod 4 = 0 and (y mod 100 != 0 or y mod 400 = 0))", [
        ("the remainder of the next year", "+ 52) % 100", "+ 53) % 100"),
        ("that of another number", "% 400 == 0", "% 200 == 0")]),
    ("takes c: i32 | returns f: i32 | requires -100 <= c <= 100 | ensures f = (c * 9) div 5 + 32", [
        ("one more", "* 9 + 3) / 5", "* 9 + 8) / 5"),
        ("a quotient that is rounded elsewhere", "* 9 + 3) / 5", "* 9 + 2) / 5")]),
    # where the last place may be below the first, and sums in which something is taken away
    ("takes a: []u8 | returns sorted: bool | may reveal a | ensures sorted = (every i in 0..<len(a) - 1 has a[i] <= a[i + 1])", [
        ("nothing of the last two", "if a0.len <= a1 + 1 { 1 }", "if a0.len <= a1 + 2 { 1 }"),
        ("nothing of the first two", "f0(a0, 0) == 1", "f0(a0, 1) == 1")]),
    ("takes a: []u8, n: u64 | returns k: u64 | requires n <= len(a) | ensures every i in 0..<k - n has a[i + n] = 0", [
        ("nothing where n is smaller than k", "result <= a1 ||", "a1 <= result ||"),
        ("one place less", "result - a1) == 1", "result - a1 - 1) == 1")]),
    # what is asked of the caller
    ("takes a: u64, b: u64 | returns q: u64 | requires b != 0 | ensures q = a div b", [
        ("more", "a1 < 0 || 0 < a1", "a1 < 0 || 1 < a1")]),
    ("takes x: u64, mode: u8, c: bool | returns r: u64 | requires mode = 0 or mode = 1 | requires if c then x < 5 else x != 7 | ensures r = x", [
        ("one of the two", "u8(a1) == 0 || u8(a1) == 1", "u8(a1) == 0"),
        ("another number", "u8(a1) == 0 || u8(a1) == 1", "u8(a1) == 0 || u8(a1) == 2"),
        ("the flag the other way round", "u8(a2) == 1 && a0 < 5", "u8(a2) == 0 && a0 < 5"),
        ("less where it is not set", "a0 < 7 || 7 < a0", "7 < a0")]),
    # sums
    ("takes a: []u8, b: u8 | returns n: u64 | may reveal a, b | ensures n = (sum x in a of (if x = b then 1 else 0))", [
        ("two for each", "{ 1 } else { 0 })", "{ 2 } else { 0 })"),
        ("those that are another", "a0[a2] == a1", "a0[a2] != a1"),
        ("every other one", "a2 + 1)", "a2 + 2)"),
        ("all but the first", "u8(a1), 0)", "u8(a1), 1)"),
        ("one too many", "{ 0 } else { f0", "{ 1 } else { f0"),
        ("the others twice", "a2 + 1) +", "a2 + 1) * 2 +")]),
    ("takes a: [8]u32 | returns t: u32 | ensures t = (sum i in 0..<8 of a[i]) mod 2**32", [
        ("sixteen bits", "== u32(", "== u16("),
        ("seven of them", "if 8 <= a1", "if 7 <= a1")]),
    ("takes a: [8]u32 | may change a | ensures every i in 0..<8 has a[i] = (sum j in 0..<i + 1 of old a[j]) mod 2**32", [
        ("without the one that is there", "v0 + 1)", "v0)"),
        ("the same one each time", "+ a0[a1 - 1]", "+ a0[0]")]),
    # arrays of any length that change
    ("takes a: []u8, b: u8 | may change a | ensures every i in 0..<len(a) has a[i] = b", [
        ("the next byte", "[u8(a1) for", "[u8(a1 +% 1) for"),
        ("the number of the place", "[u8(a1) for", "[u8(v0) for"),
        ("what was there", "[u8(a1) for", "[old(a0)[v0] for"),
        ("that the array may show", "(mut a0: []u8", "(mut a0: []vartime u8")]),
    ("takes to: []u8, from: []u8 | may change to | requires len(to) = len(from) | ensures to = from", [
        ("the place beside it", "[a1[v0] for", "[a1[v0 + 1] for"),
        ("always the first", "[a1[v0] for", "[a1[0] for"),
        ("what was there", "[a1[v0] for", "[old(a0)[v0] for"),
        ("more of the caller", "a0.len == a1.len", "a0.len == a1.len && a0.len < 100")]),
    ("takes a: []u8, k: u64 | may change a | may reveal k | requires k <= len(a) | ensures every i in 0..<len(a) - k has a[i] = old a[i + k] | ensures every i in len(a) - k..<len(a) has a[i] = 0", [
        ("one place less", "old(a0)[v0 + a1]", "old(a0)[v0 + a1 - 1]"),
        ("ones behind", "[0 for", "[1 for"),
        ("two parts that meet elsewhere", "a0[0..a0.len - a1] == [old(a0)[v0 + a1] for v0 in 0..a0.len - a1]\n    ensures a0[a0.len - a1..a0.len] == [0 for v0 in a0.len - a1..a0.len]",
         "a0[0..a1] == [old(a0)[v0 + a1] for v0 in 0..a1]\n    ensures a0[a1..a0.len] == [0 for v0 in a1..a0.len]")]),
    ("takes digits: []u8, to: []u8 | may change to | requires len(to) = len(digits) div 2 | ensures every i in 0..<len(to) has to[i] = (digits[2 * i] * 16 + digits[2 * i + 1]) mod 256", [
        ("the same digit twice", "a0[2 * v0 + 1]", "a0[2 * v0]"),
        ("the digits one place on", "a0[2 * v0] * 16", "a0[2 * v0 + 1] * 16"),
        ("as many as there are digits", "a0.len >> 1", "a0.len")]),
    ("takes a: []u8, b: []u8, c: bool | may change a | requires len(b) = len(a) | ensures a = (if c then b else old a)", [
        ("the one where the flag is 0", "u8(a2) == 1", "u8(a2) == 0"),
        ("one of the two each time", "{ old(a0)[v0] }", "{ a1[v0] }")]),
]
SMALL = "definition small(x: u8, half: bool) = (if half then x < 50 else x < 100)\n\n"


def source(clauses):
    return "accord 1\n\n" + SMALL * ("small" in clauses) + "procedure spec\n" + "".join(f"    {c.strip()}\n" for c in clauses.split("|"))


def identity(name):
    with open(os.path.join(SAMPLES, name + ".acc"), encoding="utf-8") as f: return accord1.ident(f.read())


@unittest.skipUnless(os.path.isfile(os.path.join(HERE, ".lake", "build", "bin", "odeprove")) and os.path.isfile(RUST), "the prover (odeprove) or accord-verify-rust is not built here")
class Files(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        built.built("accord-verify-lean")
        cls.tmp = tempfile.TemporaryDirectory()
        cls.files = {}
        for name in FALSE:
            path = os.path.join(cls.tmp.name, name)
            res = ode_audit.pack_verified(os.path.join(SAMPLES, name + ".ode"), path, target="x86_64", stores=[SAMPLES], verifier="both")
            assert res["verdict"] == "shown", res["errors"]
            with open(path, "rb") as f: cls.files[name] = delivered.File.of(f.read())

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def says(self, file, cid, *words):
        """Of a file with these parts each verifier says this: words that its answer begins with, and others that are in it."""
        for name, said in ode_audit.ask(file.bytes(), cid, verifier="both").items():
            self.assertTrue(said["output"].startswith(words[0]) and all(w in said["output"] for w in words), f"{name}: {said['output']}")

    def about(self, name, restated):
        """The file `name`, with a proof about this contract instead of the restated one."""
        file = self.files[name]
        was = accord1.behind(file)
        head = f"restated {was.contract.decode().count(chr(10))}\n{was.contract.decode()}"
        proof = file.proof.decode()
        self.assertTrue(proof.startswith(head))
        return replace(file, proof=(f"restated {restated.count(chr(10))}\n{restated}" + proof[len(head):]).encode())

    def test_each_form_of_a_promise(self):
        for clauses, changes in FORMS:
            text = source(clauses); was = restated(text)
            for said in compared(accord1.bundle(text), was):
                self.assertIn("is the one that was chosen, and the proof says more of it: nothing", said, (clauses, was))
            for what, a, b in changes:
                with self.subTest(contract=clauses, says=what):
                    self.assertGreaterEqual(was.count(a), 1, was)
                    for said in compared(accord1.bundle(text), was.replace(a, b, 1)): self.assertTrue(said.startswith(OTHER), said)

    def test_the_promise_that_is_missing_is_named(self):
        text = source("takes a: []u8, b: u8 | returns place: u64 | ensures place <= len(a) | ensures every i in 0..<place has a[i] != b")
        for said in compared(accord1.bundle(text), restated(text).replace("    ensures result <= a0.len\n", "")):
            self.assertEqual(said, OTHER + ": it does not show `ensures ( r <= len ( p0 ) )`")
            self.assertTrue(accord1.with_names(text, said).endswith(": it does not show `ensures (place <= len(a))`"))

    def test_random_contracts(self):
        count, apart, _ = accord1_random.compare(1, 400)
        self.assertEqual(apart, [])
        for kind in ("the same contract", "another contract"): self.assertGreater(sum(n for (_, k), n in count.items() if k == kind), 20)

    def test_a_proof_about_something_else(self):
        for name, changes in FALSE.items():
            was = accord1.behind(self.files[name]).contract.decode()
            self.says(self.about(name, was), identity(name), "shown")
            for what, a, b in changes:
                with self.subTest(contract=name, says=what):
                    self.assertGreaterEqual(was.count(a), 1)
                    self.says(self.about(name, was.replace(a, b, 1)), identity(name), OTHER)
            for other in FALSE:
                if other != name:
                    with self.subTest(contract=name, says=other):
                        self.says(self.about(name, accord1.behind(self.files[other]).contract.decode()), identity(name), OTHER)

    def test_a_proof_for_arrays_that_are_apart(self):
        """It says nothing of arrays that have bytes in common. So where the contract lets them, a verifier has to find out whether the code is still right."""
        spec = "accord 1\n\nprocedure spec\n    takes dst: []u8, src: []u8\n    may change dst\n%s    requires len(dst) = len(src)\n    ensures every i in 0..<len(dst) has dst[i] = old src[i]\n"
        loop = "    for i in 0..dst.len\n        invariant every j in 0..<i has dst[j] = old src[j]\n        invariant every j in i..<len(dst) has dst[j] = old dst[j]\n    {\n%s        dst[i] := src[i]\n    }\n"
        plain = accord1.ident(spec % "")
        for first, right in (("", ["be the same"]), ("        dst[i] := 0\n", [])):
            for target in ("x86_64", "arm64"):
                with tempfile.TemporaryDirectory() as tmp:
                    for name, text in (("c.acc", spec % ""), ("c.ode", 'extern "C" fn copy(dst, src) = "%s" {\n%s}\n' % (plain, loop % first))):
                        with open(os.path.join(tmp, name), "w", encoding="utf-8") as f: f.write(text)
                    path = os.path.join(tmp, "c.o"); res = ode_audit.pack_verified(os.path.join(tmp, "c.ode"), path, target=target, stores=[tmp], verifier="both")
                    self.assertEqual(res["verdict"], "shown", res["errors"])
                    with open(path, "rb") as f: file = delivered.File.of(f.read())
                for how, said in (("be the same", "same_or_disjoint"), ("overlap", "may_overlap")):
                    text = spec % ("    dst, src may %s\n" % how); cid = accord1.ident(text); head, rest = file.proof.decode().replace(plain, cid).split("\n", 1)
                    with self.subTest(first=first, may=how, target=target):
                        there = replace(file, contract=accord1.bundle(text).encode(), functions=tuple(replace(f, name=f.name.replace(plain, cid)) for f in file.functions))
                        self.says(there, cid, OTHER)
                        proof = "restated %d\n%s" % (int(head.split()[1]) + 1, rest.replace("    ensures", "    requires %s(a0, a1)\n    ensures" % said, 1))
                        self.says(replace(there, proof=proof.encode()), cid, *["shown"] if how in right else ["refused", "a read of an array that may have bytes in common with one that was changed there"])

    def test_what_asks_less_of_the_caller_is_right(self):
        # (The proof does not hold then: it uses what was asked. But it is about a contract that says all that the chosen one says.)
        was = accord1.behind(self.files["choose"]).contract.decode()
        less = self.about("choose", was.replace("    requires u8(a1) <= 1\n", "", 1))
        for name, said in ode_audit.ask(less.bytes(), identity("choose"), verifier="both").items():
            self.assertTrue(said["output"].startswith("refused: ") and not said["output"].startswith(OTHER), f"{name}: {said['output']}")

    def test_another_contract_or_another_text(self):
        file, cid = self.files["find"], identity("find")
        self.says(file, identity("choose"), "refused: the contract in this file is " + cid)
        text = file.contract.decode()
        self.says(replace(file, contract=text.replace("ensures ( r <= len ( p0 ) )\n", "").encode()), cid, "refused: the contract in this file is ")
        self.says(replace(file, contract=(text + "\naccord 1\ndefinition\n= 1\n").encode()), cid, "shown")  # (one that it does not use)

    def test_a_definition_under_another_hash(self):
        file, cid = self.files["quarter_round"], identity("quarter_round")
        text = file.contract.decode()
        self.assertEqual(text.count(", 16 )"), 1)
        self.says(replace(file, contract=text.replace(", 16 )", ", 15 )").encode()), cid, "refused: ", "another hash")
        at = text.index("\n\naccord 1\ndefinition")
        self.says(replace(file, contract=(text[:at] + "\n").encode()), cid, "refused: ", "names nothing that came with the contract")

    def test_no_program_and_no_other_name(self):
        file, cid = self.files["find"], identity("find")
        for name in ("_start", "find"):
            self.says(replace(file, functions=(replace(file.functions[-1], name=name),)), cid, "refused: ")

    def test_one_bit_of_the_code(self):
        file, cid = self.files["find"], identity("find")
        code = file.functions[-1].code
        for i in range(0, 8 * len(code), 7):
            changed = bytearray(code); changed[i // 8] ^= 1 << i % 8
            self.says(replace(file, functions=(replace(file.functions[-1], code=bytes(changed)),)), cid, "refused: ")


if __name__ == "__main__":
    unittest.main()
