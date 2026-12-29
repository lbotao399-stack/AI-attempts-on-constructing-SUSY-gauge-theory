#!/usr/bin/env python3
"""Exact finite checks for overlap_two_generator_degrees_dec29.md.

Rational arithmetic only. No estimate and no limit is tested.
Run: python3 -I -B check_overlap_two_generator_degrees_dec29.py
"""
import hashlib
import itertools
import random
import re
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "overlap_two_generator_degrees_dec29.md"
rng = random.Random(20261229)
COUNT = {}


def ok(cond, name):
    if not cond:
        raise SystemExit(f"FAIL: {name}")
    COUNT[name] = COUNT.get(name, 0) + 1


def pins():
    found = re.findall(r"\]\(([^)#:]+\.md)\)[^\n]*\n?\s*\*\*([0-9a-f]{40})\*\*",
                       NOTE.read_text())
    ok(len(found) == 15, "number of pinned inputs")
    for name, digest in found:
        data = (HERE / name).read_bytes()
        ok(hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == digest,
           "pinned input")
    return len(found)


# --- exterior algebra: {bitmask: coefficient}, generators in increasing order ---
def add(*ps):
    out = {}
    for c, p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v != 0}


def mul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            if a & b:
                continue
            s, t = 0, a >> 1
            while t:
                s += bin(t & b).count("1")
                t >>= 1
            out[a | b] = out.get(a | b, 0) + (-1) ** s * x * y
    return {k: v for k, v in out.items() if v != 0}


def der(i, p):
    out = {}
    for a, x in p.items():
        if a >> i & 1:
            out[a ^ (1 << i)] = (-1) ** bin(a & ((1 << i) - 1)).count("1") * x
    return out


def gen(i):
    return {1 << i: Q(1)}


def linear(row):
    return add(*[(c, gen(i)) for i, c in enumerate(row)])


def quad(m):
    n = len(m)
    return add(*[(m[i][j], mul(gen(i), gen(j))) for i in range(n) for j in range(n)])


def matmul(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def inverse(m):
    n = len(m)
    a = [list(map(Q, r)) + [Q(i == j) for j in range(n)] for i, r in enumerate(m)]
    for i in range(n):
        p = next(r for r in range(i, n) if a[r][i] != 0)
        a[i], a[p] = a[p], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for r in range(n):
            if r != i and a[r][i] != 0:
                a[r] = [x - a[r][i] * y for x, y in zip(a[r], a[i])]
    return [r[n:] for r in a]


def skew(n):
    m = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            m[i][j] = Q(rng.randint(-4, 4))
            m[j][i] = -m[i][j]
    return m


def poly(n, parity=None):
    return {a: Q(rng.randint(-3, 3)) for a in range(1 << n)
            if parity is None or bin(a).count("1") % 2 == parity}


def reorder(p, g, n):
    """exp(-1/2 sum g_ik d_k d_i): from words in X to words with raw products."""
    term, out, k = p, p, 1
    while term:
        nxt = {}
        for i in range(n):
            for j in range(n):
                if g[i][j]:
                    nxt = add((1, nxt), (-g[i][j] / 2, der(j, der(i, term))))
        term = {a: x / k for a, x in nxt.items()}
        out = add((1, out), (1, term))
        k += 1
    return out


def check_order(n=4, rounds=12):
    """Formulas (2): the extra terms of FE (16) are a change of ordering."""
    for _ in range(rounds):
        c = skew(n)
        while det(c) == 0:
            c = skew(n)
        ci = inverse(c)
        d, dd = matmul(ci, skew(n)), matmul(ci, skew(n))
        y = poly(n)
        k1 = matmul([[Q(i == j) - d[i][j] for j in range(n)] for i in range(n)], ci)
        b = matmul(dd, ci)
        ry = reorder(y, ci, n)
        for i in range(n):
            left = add((1, mul(linear(d[i]), y)),
                       *[(-k1[i][j], der(j, y)) for j in range(n)])
            right = add((1, mul(linear(d[i]), ry)),
                        *[(-ci[i][j], der(j, ry)) for j in range(n)])
            ok(reorder(left, ci, n) == right, "gluino row, raw order")
        force = add((Q(-1, 2), quad(matmul(c, dd))),
                    (Q(1, 2) * sum(dd[i][i] for i in range(n)), {0: Q(1)}))
        left = add((1, mul(force, y)),
                   *[(-1, mul(linear(dd[l]), der(l, y))) for l in range(n)],
                   *[(b[l][m] / 2, der(l, der(m, y))) for l in range(n) for m in range(n)])
        right = mul(add((Q(-1, 2), quad(matmul(c, dd)))), ry)
        ok(reorder(left, ci, n) == right, "gauge row, raw order")
        extra = add(*[(-1, mul(linear(dd[l]), der(l, quad(c)))) for l in range(n)])
        if dd != [[Q(0)] * n for _ in range(n)]:
            ok(extra != {}, "the ordering term alone does not vanish")


def det(m):
    m = [list(map(Q, r)) for r in m]
    n, s = len(m), Q(1)
    for i in range(n):
        p = next((r for r in range(i, n) if m[r][i] != 0), None)
        if p is None:
            return Q(0)
        if p != i:
            m[i], m[p], s = m[p], m[i], -s
        s *= m[i][i]
        for r in range(i + 1, n):
            f = m[r][i] / m[i][i]
            m[r] = [x - f * y for x, y in zip(m[r], m[i])]
    return s


# --- the six bilinears of weight three ---------------------------------------
def kron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def check_bilinears():
    one = [[1, 0], [0, 1]]
    s1, s2, s3 = [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]
    g = [kron(s2, s1), kron(s2, s2), kron(s2, s3), kron(s1, one)]
    unit = [[int(i == j) for j in range(4)] for i in range(4)]

    def mm(*ms):
        out = unit
        for m in ms:
            out = matmul(out, m)
        return out

    def tr(m):
        return [list(r) for r in zip(*m)]

    def sc(z, m):
        return [[z * x for x in r] for r in m]
    for i in range(4):
        for j in range(4):
            anti = [[x + y for x, y in zip(r, s)]
                    for r, s in zip(mm(g[i], g[j]), mm(g[j], g[i]))]
            ok(anti == sc(2 * (i == j), unit), "Clifford relations")
    words = [mm(*[g[i] for i in w]) for r in range(5)
             for w in itertools.combinations(range(4), r)]
    c = next(m for m in words if tr(m) == sc(-1, m) and
             all(tr(mm(m, x)) == mm(m, x) for x in g))
    ci = sc(-1, c) if mm(c, c) == sc(-1, unit) else c
    ok(mm(c, ci) == unit, "charge matrix")
    ok(all(mm(c, x, ci) == sc(-1, tr(x)) for x in g), "charge matrix")
    pairs = list(itertools.combinations(range(4), 2))

    def gam(f):
        out = sc(0, unit)
        for v, (m, n) in zip(f, pairs):
            out = [[x + v * y for x, y in zip(r, s)] for r, s in zip(out, mm(g[m], g[n]))]
        return out
    g5 = mm(*g)
    nonzero = {}
    for i, j in pairs:                       # a basis of the skew spin matrices S
        s = sc(0, unit)
        s[i][j], s[j][i] = 1, -1
        for _ in range(4):
            f = [[rng.randint(-3, 3) for _ in range(6)] for _ in range(3)]
            xi = [rng.randint(-3, 3) + 1j * rng.randint(-3, 3) for _ in range(4)]
            # twelve letters lambda^a_alpha, index 4a+alpha; O = 1/2 lambda^T S lambda
            o = add(*[(s[p][q] / 2, mul(gen(4 * a + p), gen(4 * a + q)))
                      for a in range(3) for p in range(4) for q in range(4) if s[p][q]])
            got, want = {}, {}
            for a in range(3):
                m = mm(c, gam(f[a]), ci)
                row = [sum(xi[k] * m[k][q] for k in range(4)) for q in range(4)]
                got = add((1, got), *[(-2 * row[q], der(4 * a + q, o)) for q in range(4)])
                mrow = [sum(row[k] * s[k][q] for k in range(4)) for q in range(4)]
                want = add((1, want), *[(-2 * mrow[q], gen(4 * a + q)) for q in range(4)])
            clean = {k: v for k, v in add((1, got), (-1, want)).items() if abs(v) > 1e-9}
            ok(clean == {}, "gluino shift of a weight 3 bilinear")
            ok(all(bin(k).count("1") == 1 for k in got), "the shift has one letter")
            nonzero[(i, j)] = nonzero.get((i, j), False) or got != {}
        ok(nonzero[(i, j)], "the shift is not zero")
    # S = C is the mass generator, Finite (4): -2 xi^T C gamma(F) lambda
    f = [rng.randint(-3, 3) for _ in range(6)]
    ok(mm(c, gam(f), ci, c) == mm(c, gam(f)), "mass generator")
    ok(mm(gam(f), g5) == mm(g5, gam(f)), "the shift keeps the chirality")


# --- weights -----------------------------------------------------------------
def check_weights():
    """(6) and the selection rules (7). Fields: k letters, weight 3k/2 + e, e >= 0."""
    kinds = [(k, e) for k in range(0, 7) for e in range(0, 7)
             if not (k == 0 and e < 4) and not (k == 1 and e < 2)]
    for size in (1, 2, 3):
        for label in itertools.combinations_with_replacement(kinds, size):
            n = sum(k for k, _ in label)
            exc = sum(e for _, e in label)
            top = Q(9, 2) + sum(Q(3 * k, 2) + e - 4 for k, e in label)
            degs = [k for k in range(n + 1, n + 12) if (k - n) % 2 and Q(3 * k, 2) <= top]
            ok((degs != []) == (exc >= 4 * size - 3), "raising outputs")
            low = [k for k in range(0, n) if (k - n) % 2]
            ok(n > 0 or low == [], "no lowering output without letters")
    top = Q(9, 2) + 3 - 4
    ok(top == Q(7, 2), "weight of the output of a bilinear")
    ok([(k, e) for k, e in kinds if k % 2 and Q(3 * k, 2) + e == top] == [(1, 2)],
       "one letter and one clover")


# --- graded complements, Lemma 1 ----------------------------------------------
def rank(rows):
    return len(echelon(rows))


def echelon(rows):
    rows, out = [list(map(Q, r)) for r in rows], []
    n = len(rows[0]) if rows else 0
    for col in range(n):
        p = next((r for r in rows if r[col] != 0), None)
        if p is None:
            continue
        rows.remove(p)
        p = [x / p[col] for x in p]
        rows = [[x - r[col] * y for x, y in zip(r, p)] for r in rows]
        out = [[x - r[col] * y for x, y in zip(r, p)] for r in out] + [p]
    return out


def leading(null, order):
    """Coordinates listed by decreasing order; pivots are the leading coordinates."""
    perm = [[r[i] for i in order] for r in null]
    piv = [next(i for i, x in enumerate(r) if x != 0) for r in echelon(perm)] if null else []
    return {order[i] for i in piv}


def check_complement(rounds=60):
    for _ in range(rounds):
        # coordinates (weight step w, degree k); the first m0 belong to the lower top
        coords = [(w, k) for w in range(3) for k in (0, 2, 4) for _ in range(rng.randint(1, 2))]
        dim = len(coords)
        upper = [i for i in range(dim)]
        order = sorted(upper, key=lambda i: coords[i], reverse=True)
        null = [[Q(rng.randint(-2, 2)) for _ in upper] for _ in range(rng.randint(1, dim - 2))]
        null = echelon(null)
        lead = leading(null, order)
        u = [i for i in upper if i not in lead]
        basis = null + [[Q(i == j) for j in upper] for i in u]
        ok(len(basis) == dim and rank(basis) == dim, "homogeneous complement")
        low = [i for i in upper if coords[i][0] < 2]
        # the null space of the lower top: elements supported on the lower coordinates
        hi = [i for i in order if i not in low]
        ech = echelon([[r[i] for i in hi + low] for r in null])
        lownull = [r[len(hi):] for r in ech if all(x == 0 for x in r[:len(hi)])]
        lcoord = {c: i for i, c in enumerate(low)}
        lorder = [lcoord[i] for i in order if i in lcoord]
        llead = {low[i] for i in leading(lownull, lorder)} if lownull else set()
        ok(llead == lead & set(low), "nested complements")


# --- the rule ------------------------------------------------------------------
def check_rule(rounds=200):
    for _ in range(rounds):
        n = rng.randint(0, 5)
        degs = [k for k in range(0, 9) if (k - n) % 2 for _ in range(2)]
        vec = lambda: [Q(rng.randint(-9, 9), rng.randint(1, 5)) for _ in degs]
        ku, kv = vec(), vec()
        z, beta, lam = (Q(rng.randint(1, 9), rng.randint(1, 9)) for _ in range(3))
        q = 1 + Q(rng.randint(1, 5), 17)
        kl = [z / beta * (a - lam * b) for a, b in zip(ku, kv)]
        kg = [-(b + a) / q for a, b in zip(kl, kv)]
        lo = [k < n for k in degs]
        delta = [Q(0) if s else a / q for a, s in zip(kl, lo)]
        delta = [x - (b if s else 0) for x, b, s in zip(delta, kg, lo)]
        hl = [a - q * x for a, x in zip(kl, delta)]
        hg = [b + x for b, x in zip(kg, delta)]
        ok(hl == [-v if s else 0 for v, s in zip(kv, lo)], "gluino block")
        ok(hg == [0 if s else -v / q for v, s in zip(kv, lo)], "gauge block")
        ok([-a - q * b for a, b in zip(hl, hg)] == kv, "the total is unchanged")
        other = [x + Q(rng.randint(1, 5)) for x in delta]
        ok(any((a - q * x != 0 and not s) or (b + x != 0 and s)
               for a, b, x, s in zip(kl, kg, other, lo)), "no other change has the property")
        # the six parts, Conditional (6), with K_G replaced by K_G + Delta
        e = [Q(rng.randint(-4, 4), 7) for _ in range(5)]
        e.append(q - 1 - sum(e))
        for a, b, x in zip(kl, kg, delta):
            kk, bs = Q(rng.randint(-5, 5)), [Q(rng.randint(-5, 5)) for _ in range(6)]
            tot = kk + x
            left = sum(y - w * tot for y, w in zip(bs, e)) - (a + b + (1 - q) * tot)
            ok(left == sum(bs) - a - b, "ordered sum of the six parts")


def check_marks():
    """The smaller blocks in Marks (4) remove exactly the terms that miss the marks."""
    for size in (1, 2, 3, 4):
        items = range(size)
        subsets = [frozenset(s) for r in range(1, size + 1)
                   for s in itertools.combinations(items, r)]
        for r in range(1, size + 1):
            for l0 in map(frozenset, itertools.combinations(items, r)):
                val = {a: Q(rng.randint(-9, 9)) for a in subsets}
                # the localized test has the jets of h at A if A meets l0, others arbitrary
                loc = {a: val[a] if a & l0 else Q(rng.randint(-9, 9)) for a in subsets}
                full = sum(loc.values())
                sub = sum(loc[a] for a in subsets if not a & l0)
                ok(full - sub == sum(val[a] for a in subsets if a & l0), "marked blocks")


def main():
    check_order()
    check_bilinears()
    check_weights()
    check_complement()
    check_rule()
    check_marks()
    n = pins() if NOTE.exists() else 0
    for name, k in COUNT.items():
        print(f"  {name:45s} {k}")
    print(f"PASS {sum(COUNT.values())} checks, {n} pinned inputs")


if __name__ == "__main__":
    main()
