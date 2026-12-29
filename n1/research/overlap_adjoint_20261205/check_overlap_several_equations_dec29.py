#!/usr/bin/env python3
"""Exact finite checks for several calibrated equation rows (Issue 305).

Only finite identities are tested here. The estimates and limits are in
overlap_several_equations_dec29.md and in the notes that it cites.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
import re

COUNT = Counter()
NOTE = "overlap_several_equations_dec29.md"


def check(name, fact, *data):
    if not fact:
        raise AssertionError((name, *data))
    COUNT[name] += 1


def inputs():
    root = Path(__file__).resolve().parent
    text = (root / NOTE).read_text()
    refs = re.findall(r"\]\(([^:()\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", text)
    check("reference count", len(refs) == text.count("\n* [") > 0, len(refs))
    for file, pin in refs:
        data = (root / file).read_bytes()
        check("input blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin, file)


# ---------------------------------------------------------------- slot rules
# Coordinates E1, E2, b1..b5, V, J_sharp, J_flat. The sixth part is eliminated
# by the summation by parts sum b - (E1-E2) = r J_sharp / Z.
DIM = 10


def vec(**kw):
    names = ["E1", "E2", "b1", "b2", "b3", "b4", "b5", "V", "Js", "Jf"]
    return [F(kw.get(n, 0)) for n in names]


def add(*terms):
    out = [F(0)] * DIM
    for c, v in terms:
        out = [x + c * y for x, y in zip(out, v)]
    return out


def slots():
    for q, r, Z, a1, a2 in product((F(5, 6), F(11, 7)), (F(2, 3), F(9, 8)),
                                   (F(7), F(1, 3)), (F(2, 5), F(-3)), (F(4, 7), F(0))):
        beta, lam = a1 + a2 / q, a2 / (Z * q)
        if not beta:
            continue
        E1, E2, V = vec(E1=1), vec(E2=1), vec(V=1)
        Js, Jf = vec(Js=1), vec(Jf=1)
        J = add((1, Js), (1, Jf))
        e = [F(2, 5), F(-5, 7), F(1, 13), F(0), F(-1, 8)]
        e.append(q - 1 - sum(e))
        s = [F(1, 9), F(-1, 3), F(7, 8), F(0), F(2, 5)]          # P_k = s_k J_sharp - l_k J_flat
        s.append(r - 1 - sum(s))
        l = [F(3, 7), F(1, 3), F(-1, 8), F(0), F(1, 5)]
        l.append(1 - sum(l))
        b = [vec(**{f"b{k+1}": 1}) for k in range(5)]
        b.append(add((1, E1), (-1, E2), (r / Z, Js), *((-1, x) for x in b)))
        P = [add((s[k], Js), (-l[k], Jf)) for k in range(6)]
        B0 = add((a1, E1), (a2, E2), (-1, V))
        B = [add((Z, b[k]), (-1, P[k]), (-e[k] * Z, E2)) for k in range(6)]
        S = add(*((1, x) for x in B))
        R = add((q * Z, E2), (-Z, E1))
        G0, C = add((beta, E1)), [add((Z, b[k]), (-e[k] * Z, E2)) for k in range(6)]
        K0 = add((1, V), (-lam, J))
        check("gauge row", R == add((1, J), (-1, S)))
        check("calibrated row", G0 == add((1, K0), (1, B0), (lam, S)))
        w = Z / beta
        kE1 = add((w, K0))
        kE2 = add((1 / q, J), (w / q, K0))
        kb = [add((1, P[k]), (e[k], kE2)) for k in range(6)]
        check("other rows", add((Z, E2)) == add((1 / q, R), (w / q, G0)))
        check("part rows", all(add((Z, b[k])) == add((1, C[k]), (e[k] / q, R), (e[k] * w / q, G0))
                               for k in range(6)))
        check("ordered sum of the columns",
              add(*((1, x) for x in kb), (-1, kE1), (1, kE2)) == add((r, Js)))
        # Both directions in every slot: matrix of (beta E1, R) on (Z E1, Z E2).
        m = ((beta / Z, F(0)), (F(-1), q))
        for n in (1, 2, 3):
            idx = list(product((0, 1), repeat=n))
            mat = [[prod(m[i][j] for i, j in zip(x, y)) for y in idx] for x in idx]
            check("tensor determinant", det(mat) == (beta * q / Z) ** (n * 2 ** (n - 1)))


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def det(a):
    a, out = [list(r) for r in a], F(1)
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if a[k][i]), None)
        if k is None:
            return F(0)
        if k != i:
            a[i], a[k], out = a[k], a[i], -out
        out *= a[i][i]
        for k in range(i + 1, len(a)):
            f = a[k][i] / a[i][i]
            a[k] = [x - f * y for x, y in zip(a[k], a[i])]
    return out


# ---------------------------------------------------------------- completion
# A finite model of the rule of section 4. Slots and one spectator live on a cycle.
# A row is (literal, current, field). The current acts on a difference of its test.
# The field is None except in a calibrated slot, where it is a pair (value part,
# part on the profile derivative). Every close pair of slots, and every slot close
# to the spectator, may be consumed. G is the site multiplier on final positions.
N = 4
SPECTATOR = [F(3), F(-1), F(2), F(5)]


def diff(f, i):
    return {x: F(f[x[:i] + ((x[i] + 1) % N,) + x[i+1:]] - f[x[:i] + ((x[i] - 1) % N,) + x[i+1:]], 2)
            for x in f}


def fill(f, i, row):
    out = Counter()
    for x, c in f.items():
        out[x[:i] + (None,) + x[i+1:]] += row[x[i]] * c
    return out


def plus(f, g, sign=1):
    return {x: f[x] + sign * g[x] for x in f}


def field(f, i, V):
    return plus(fill(f, i, V[0]), fill(diff(f, i), i, V[1]))


def start(p):
    """A test that couples all its arguments."""
    return {x: sum((k + 2) * y * y for k, y in enumerate(x)) + prod((2 * y * y - 3 * y + k + 1) for k, y in enumerate(x))
            for x in product(range(N), repeat=p + 1)}


def finish(f):
    return sum(SPECTATOR[x[-1]] * c for x, c in f.items())


def consume(f, i, lab, row):
    """The label acts on the test after the close factor. None if there is no such label."""
    lit, cur, V = row
    if lab == "C":
        return fill(f, i, cur)
    return None if V is None else field(f, i, V)


def completed(rows, near, pairs, G, drop=False):
    p, total = len(rows), F(0)
    for labels in product("DC", repeat=p):
        f = start(p)
        for i, lab in enumerate(labels):
            if lab == "C":
                f = diff(f, i)
        states = [(f, tuple(range(p)))]
        events = [(i, j) for i, j in combinations(range(p), 2) if any(pairs[i, j])]
        events += [(i, p) for i in range(p)]
        for i, j in events:
            bump = near[i] if j == p else pairs[i, j]
            new = []
            for f, live in states:
                if i not in live or (j < p and j not in live):
                    new.append((f, live))
                    continue
                new.append(({x: (1 - bump[(x[i] - x[j]) % N]) * c for x, c in f.items()}, live))
                g = {x: bump[(x[i] - x[j]) % N] * c for x, c in f.items()}
                for k in (i, j) if j < p else (i,):
                    if drop and labels[k] == "D":
                        g = None
                    g = None if g is None else consume(g, k, labels[k], rows[k])
                if g is not None:
                    new.append((g, tuple(k for k in live if k not in (i, j))))
            states = new
        for f, live in states:
            f = {x: prod(G[i][x[i]] for i in live) * c for x, c in f.items()}
            for i in live:
                lit, cur, V = rows[i]
                f = fill(f, i, cur) if labels[i] == "C" else \
                    plus(fill(f, i, lit), fill(diff(f, i), i, cur), -1)
            total += finish(f)
    return total


def columns(rows):
    f = start(len(rows))
    for i, (lit, cur, V) in enumerate(rows):
        g = fill(diff(f, i), i, cur)
        f = g if V is None else plus(field(f, i, V), g)
    return finish(f)


def literals(rows):
    f = start(len(rows))
    for i, row in enumerate(rows):
        f = fill(f, i, row[0])
    return finish(f)


def onto(cur):
    """The row acting as cur does on the central difference."""
    return [F(cur[(y - 1) % N] - cur[(y + 1) % N], 2) for y in range(N)]


def completion():
    one, zero = [F(1)] * N, [F(0)] * N
    lit = [[F(1), F(-2), F(3), F(1, 2)], [F(-1), F(1, 4), F(2), F(7)], [F(2), F(2), F(-5), F(1)]]
    cur = [[F(2), F(1), F(-1), F(4)], [F(0), F(3), F(1), F(-2)], [F(1), F(-1), F(5), F(2)]]
    fld = [([F(5), F(0), F(-2), F(1)], [F(1), F(2), F(0), F(-1)]),
           ([F(1), F(6), F(1), F(-3)], [F(0), F(1), F(1), F(3)]),
           ([F(0), F(2), F(9), F(-1)], [F(2), F(-1), F(4), F(0)])]
    near = [[F(1), F(1, 2), F(0), F(1, 2)], [F(1), F(0), F(1, 5), F(0)], [F(1), F(1, 3), F(1, 7), F(2, 3)]]
    mask = [[F(1), F(0), F(1, 2), F(1)], [F(0), F(1), F(1), F(2, 3)], [F(1, 4), F(1), F(0), F(1)]]
    pairs = {(0, 1): [F(1), F(1, 3), F(0), F(1, 4)], (0, 2): [F(1), F(0), F(1, 2), F(1, 6)],
             (1, 2): [F(1), F(2, 5), F(1, 9), F(0)]}
    for f in (cur[0], cur[1]):
        for y in range(N):
            unit = {(z,): F(int(z == y)) for z in range(N)}
            check("transposed difference", onto(f)[y] == sum(f[z] * c for (z,), c in diff(unit, 0).items()))
    for p in (1, 2, 3):
        for kinds in product((True, False), repeat=p):
            rows = [(lit[i], cur[i], fld[i] if k else None) for i, k in enumerate(kinds)]
            off = {k: zero for k in pairs}
            check("original rows without incidence", completed(rows, [zero] * p, off, [one] * p) == literals(rows))
            # A slot met by nothing keeps its literal row while the others are completed.
            for j in range(p):
                nr = [zero if i == j else near[i] for i in range(p)]
                pr = {k: zero if j in k else pairs[k] for k in pairs}
                G = [one if i == j else mask[i] for i in range(p)]
                bare = [(r[0], zero, None) if i == j else r for i, r in enumerate(rows)]
                check("untouched slot", completed(rows, nr, pr, G) == completed(bare, nr, pr, G), kinds, j)
            # Rows equal to their columns: the completed value is the product of columns.
            exact = [((onto(c) if V is None else
                       [v + d + e for v, d, e in zip(V[0], onto(V[1]), onto(c))]), c, V) for _, c, V in rows]
            value = columns(exact)
            check("columns through row-row and spectator events",
                  completed(exact, near, pairs, [one] * p) == value, kinds)
            if any(kinds):
                check("omitted consumed field labels are seen",
                      completed(exact, near, pairs, [one] * p, drop=True) != value, kinds)
            other = [([v + y for y, v in enumerate(r[0])],) + r[1:] if i == 0 else r for i, r in enumerate(exact)]
            check("a bracket is seen", completed(other, near, pairs, mask) != completed(exact, near, pairs, mask))
    # Lemma 4(b): the parts plus R leave one current label, beside each kind of row.
    parts = [(lit[0], cur[1], None), (lit[1], cur[2], None), (lit[2], [F(1), F(1), F(0), F(-3)], None)]
    J = cur[0]
    total = [sum(c) for c in zip(J, *(r[1] for r in parts))]
    R = [t - sum(r[0][y] for r in parts) for y, t in enumerate(onto(total))]
    for V in (fld[1], None):
        for slot in (0, 1):
            def value(row):
                pair = [row, (lit[1], cur[1], V)]
                return completed(pair if slot == 0 else pair[::-1], near, pairs, mask)
            left = sum(value(r) for r in parts) + value((R, J, None))
            check("ordered sum is one current label", left == value((onto(total), total, None)) != 0)


# ---------------------------------------------------------------- deletion
def sign(word):
    if len(set(word)) < len(word):
        return 0
    return (-1) ** sum(i > j for k, i in enumerate(word) for j in word[k+1:])


def deletions():
    """Lemma 2 on two of the two-line blocks of Words, coordinates 0-3 and 4-7.

    A block with c=0 has a vanishing vacuum coefficient. It is read only when the
    remaining word supplies all its four letters.
    """
    jmat = ((0, 1), (-1, 0))
    I8 = range(8)
    angles = (((F(3, 5), F(4, 5)), (F(5, 13), F(-12, 13))),
              ((F(0), F(1)), (F(3, 5), F(4, 5))),
              ((F(1), F(0)), (F(0), F(-1))))

    def inv(i, j):
        if i // 2 != j // 2:
            return 0
        return (1 if i % 4 < 2 else -1) * jmat[i % 2][j % 2]

    for blocks in angles:
        def d(i, j):
            if i % 2 != j % 2 or i // 4 != j // 4:
                return 0
            c, s = blocks[i // 4]
            return c * c if i // 2 == j // 2 else c * s * (1 if i % 4 < 2 else -1)

        dc = [[sum(d(i, h) * inv(h, j) for h in I8) for j in I8] for i in I8]
        rest = [[inv(i, j) - dc[i][j] for j in I8] for i in I8]
        mutual = [[sum(rest[i][h] * d(j, h) for h in I8) for j in I8] for i in I8]
        for i, j in product(I8, I8):
            check("mutual kernel", mutual[i][j] == sum(d(i, h) * rest[h][j] for h in I8))
            check("skew mutual kernel", mutual[i][j] == -mutual[j][i])

        def one_block(word, c, s):
            if not word:
                return c * c
            if len(word) == 2 and word[0] // 2 != word[1] // 2:
                return c * s * jmat[word[0] % 2][word[1] % 2]
            return -s * s * sign(word) if len(word) == 4 else 0

        def phi(word):
            # Each block is even, so only the shuffle sign couples them.
            lo, hi = [i for i in word if i < 4], [i - 4 for i in word if i > 3]
            if len(lo) % 2 or len(hi) % 2:
                return 0
            shuffle = (-1) ** sum(i > 3 and j < 4 for k, i in enumerate(word) for j in word[k+1:])
            return shuffle * one_block(lo, *blocks[0]) * one_block(hi, *blocks[1])

        def pair(x, y):
            (a, i), (b, j) = x, y
            if a in "up" and (b in "up" or b == "z") or b in "up" and a == "z":
                return 0
            if a in "up":
                return dc[i][j] if a == "u" else inv(i, j)
            if b in "up":
                return -pair(y, x)
            if a == b == "r":
                return inv(i, j) + 2 * (i - j)
            return 0 if a == b else inv(i, j)

        @lru_cache(None)
        def coefficient(unread, kept=()):
            if not unread:
                return phi(kept)
            x, tail = unread[0], unread[1:]
            a, i = x
            if a == "u":
                value = sum(d(i, h) * coefficient(tail, kept + (h,)) for h in I8 if d(i, h))
            else:
                value = 0 if a == "e" else coefficient(tail, kept + (i,))
            for k, y in enumerate(tail):
                v = pair(x, y)
                if v:
                    value += (-1) ** k * v * coefficient(tail[:k] + tail[k+1:], kept)
            return value

        def kernel(i, y):
            b, j = y
            return {"r": inv(i, j), "e": dc[i][j], "u": mutual[i][j]}.get(b, rest[i][j])

        def delete(i, word):
            return sum((-1) ** k * kernel(i, y) * coefficient(word[:k] + word[k+1:])
                       for k, y in enumerate(word) if kernel(i, y))

        # One spare letter in each block beyond a filled one, with every kind of row.
        first = (("p", 0), ("z", 1), ("p", 2), ("z", 3), ("r", 1), ("u", 2))
        second = (("u", 5), ("p", 4), ("r", 7), ("e", 6), ("z", 5), ("u", 7), ("p", 6))
        words = [v + w for m in range(3, 6) for v in combinations(first, m)
                 for n in range(0, 4) for w in combinations(second, n)]
        vacuum = "vanishing vacuum" if 0 in (blocks[0][0], blocks[1][0]) else "nonzero vacuum"
        for word in words:
            for i in I8:
                if len(word) % 2:
                    full = coefficient((("u", i),) + word)
                    check("one deletion beside other equations", full == delete(i, word), blocks, i, word)
                    COUNT[f"  nonzero, {vacuum}, one deletion"] += bool(full)
        for word in words:
            if len(word) % 2:
                continue
            for i, j in ((0, 5), (5, 6), (4, 7), (1, 3)):
                full = coefficient((("u", i), ("u", j)) + word)
                twice = mutual[i][j] * coefficient(word) - sum(
                    (-1) ** k * kernel(i, y) * delete(j, word[:k] + word[k+1:]) for k, y in enumerate(word))
                check("two extracted equations", full == twice, blocks, i, j, word)
                COUNT[f"  nonzero, {vacuum}, two equations"] += bool(full)
        coefficient.cache_clear()
    for kind in ("one deletion", "two equations"):
        for vacuum in ("vanishing vacuum", "nonzero vacuum"):
            check("nonzero values occur", COUNT[f"  nonzero, {vacuum}, {kind}"] > 20, kind, vacuum)


if __name__ == "__main__":
    for test in (inputs, slots, completion, deletions):
        test()
    for key, value in sorted(COUNT.items()):
        print(f"{key}: {value}")
    tests = {k: v for k, v in COUNT.items() if not k.startswith(" ")}
    print(f"PASS {sum(tests.values())} exact finite checks in {len(tests)} groups")
    print("Uniform and limiting claims require the written estimates.")
