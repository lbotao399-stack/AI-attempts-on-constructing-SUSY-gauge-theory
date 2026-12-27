#!/usr/bin/env python3
"""Exact finite tests for the six reconstruction estimates, issue 305.

Run with python3 -I -B -W error. Only the standard library is used.
Finite examples do not prove uniform estimates, limits, or a spectral gap.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import re


PINS = {
    "tied": "044669d66363ac6297c56219124327b2c4d32600",
    "flags": "20425d033cd506c5ce9755a855d68beb6de9c5d3",
    "windows": "fa426851e80e9e05ddf72b0c772392007ab00435",
    "release": "11b7924b4e19107648f7b350fa9fd15cd46f6103",
    "gauge": "fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a",
    "averages": "1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82",
}
COUNT = Counter()


def check(name, value):
    if not value:
        raise AssertionError(name)
    COUNT[name] += 1


def inputs():
    here = Path(__file__).resolve().parent

    def read(path, pin):
        data = path.read_bytes()
        check("proof or local source pin", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin)
        return data.decode()

    for label, pin in PINS.items():
        body = read(here / f"overlap_reconstruction_{label}_dec27.md", pin)
        refs = re.findall(r"^\* \[[^]]+\]\(([^)]+)\)\s+\*\*([a-f0-9]{40})\*\*", body, re.M)
        check("all cited local inputs", len(refs) == body.count("\n* [") and len(refs) >= 10)
        for target, expected in refs:
            read(here / target, expected)


def linear(row, v, creator):
    # Bit in position i means occupancy of the i-th physical basis mode.
    out = [0]*16
    for n, value in enumerate(v):
        for i, weight in enumerate(row):
            bit = 1 << i
            if weight and value and bool(n & bit) != creator:
                out[n ^ bit] += value*weight*(-1)**((n & (bit-1)).bit_count())
    return tuple(out)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def basis(n, size=16):
    return tuple(int(i == n) for i in range(size))


X = ((0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
OMEGA = basis(3)


def word(ops, v):
    for i, adjoint in reversed(ops):
        v = linear(X[i], v, (i < 2) != adjoint)
    return v


def normal(ops):
    # X^dagger goes to the left and annihilates the bra. Keep each contact.
    for r, ((i, a), (j, b)) in enumerate(zip(ops, ops[1:])):
        if not a and b:
            if i == j:
                yield from normal(ops[:r] + ops[r+2:])
            permuted = ops[:r] + (ops[r+1], ops[r]) + ops[r+2:]
            for s, reduced in normal(permuted):
                yield -s, reduced
            return
    yield 1, ops


def exterior():
    for i in range(4):
        check("annihilator on the right", not any(word(((i, False),), OMEGA)))
        check("adjoint survives on the right", any(word(((i, True),), OMEGA)))
    for code in product(range(4), repeat=4):
        # Two equal labels can be either a contact or a repeated centered slot.
        for kinds in ((0, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 0)):
            ops = tuple(zip(code, kinds))
            test = tuple((1+n)**2 for n in range(16))
            ordered = [tuple(s*c for c in word(seq, test)) for s, seq in normal(ops)]
            check("ordered adjoint and deletions", add(*ordered) == word(ops, test))
    for u, w, length in ((3, 4, 5), (12, -5, 13), (0, 1, 1)):
        # Projection on the filled pair (u e_i + w e_(i+2))/length.
        # Use the common multiple length^2 on both projected operators.
        lines = [(u, 0, w, 0), (0, u, 0, w)]
        P = [tuple(sum(t[i]*t[j] for t in lines) for j in range(4)) for i in range(4)]
        A = [tuple(length**2*int(i == j)-P[i][j] for j in range(4)) for i in range(4)]
        ops = [(row, True) for row in A]+[(row, False) for row in P]
        for ((a, c), (b, d)), n in product(product(ops, repeat=2), range(16)):
            x = linear(a, linear(b, basis(n), d), c)
            z = linear(b, linear(a, basis(n), c), d)
            check("projected excitations anticommute", not any(add(x, z)))


def squares():
    # Real paired rows of definite chirality, including dependent rows.
    # Integers suffice by homogeneity. Test rank zero, two and four.
    def one(j, epsilon, state):
        sign, a, b = j
        if epsilon:
            a, b = -b, a
        row = (-b, a, 0, 0) if sign == 1 else (0, 0, a, b)
        return linear(row, state, sign == 1)

    def paired(rows, state):
        for r in reversed(rows):
            state = one(r, 0, one(r, 1, state))
        return prod(r[0] for r in rows)*state[3]

    def coord(rows, choices, state):
        for j, epsilon in reversed(tuple(zip(rows, choices))):
            state = one(j, epsilon, state)
        return state[3]

    states = [basis(0), basis(15)]
    for u, w in ((0, 1), (1, 0), (3, 4), (5, -12)):
        states.append(linear((u, 0, w, 0), linear((0, u, 0, w), basis(0), True), True))
    rows = [(1, 1, 0), (1, 3, 4), (-1, 1, 0), (-1, -3, 2)]
    for k in range(5):
        for seq in product(rows, repeat=k):
            choices = list(product((0, 1), repeat=k))
            for v in states:
                values = [paired([r for r, bit in zip(seq, mask) if bit], v) for mask in choices]
                check("positive complementary readings", min(values) >= 0)
                x = sum(coord(seq, bits, v)**2 for bits in choices)
                check("sum of squares on the same history", x == sum(a*b for a, b in zip(values, values[::-1])))
    check("saturation at zero body", paired([], states[0]) == 0 < paired(rows[:1], states[0]))
    # The square roots are rational for these rows. Use the original vacuum mean.
    for a, b, c in product((3, 5, 7), (4, 12), (-1, 1)):
        weights = [1, 3, 2, 4, 11, 5]
        seq = [(1, a, 0), (-1, 0, b)]
        p = [paired(seq, v) for v in states]
        q = [paired([], v) for v in states]
        y = [Q(j*j+4*c*j, 73) for j in range(6)]
        mean = sum(w*k*t for w, k, t in zip(weights, q, y))/sum(w*k for w, k in zip(weights, q))
        check("nonzero exact roots", any(h*k for h, k in zip(p, q))
              and all(isqrt(n)**2 == n for n in p+q))
        for x, z in ((p, q), (q, p)):
            lhs = sum(w*abs(t-mean)*isqrt(h*k) for w, h, k, t in zip(weights, x, z, y))
            rhs = sum(w*(t-mean)**2*h for w, h, t in zip(weights, x, y))
            check("weighted inequality", 0 < lhs**2 <= rhs*sum(w*k for w, k in zip(weights, z)))


def flags():
    # Idempotent product, coefficient of a set of failures on one history.
    for hits in product(range(4), repeat=4):
        poly = {0: 1}
        for r, hit in enumerate(hits):
            for _ in range(hit):
                new = Counter(poly)
                for mask, c in poly.items():
                    new[mask | (1 << r)] -= c
                poly = new
        for bits in range(16):
            required = [i for i in range(4) if bits & (1 << i)]
            value = (-1)**len(required)*int(all(hits[i] for i in required))
            check("repeated flags pay once", poly.get(bits, 0) == value)
            # At the other levels set z=1 for the clean condition.
            clean = sum(v for m, v in poly.items() if m & bits == bits)
            check("mixed tests", clean == value*int(all(not h for i, h in enumerate(hits) if i not in required)))
    # Let R stand for exp(S^(3/2)). Raise one new radius to R^2.
    for R, cost in product((8, 9, 27, 100), (Q(0), Q(1, 57), Q(2, 125))):
        scaled = (2*cost+Q(1, R**4))*(Q(1, 16)+Q(1, R))
        check("radius after one seed", scaled <= cost/2+Q(1, R**4))
        check("difference contraction", 2*(Q(1, 16)+Q(1, R)) <= Q(1, 2))


def ancestry():
    # Vary the block ratios on periodic axes and center the descendants.
    # One axis for the signed grouping. Take the fourth power for the count.
    for ratios in ((3, 5, 3), (5, 3, 7), (3, 7, 5)):
        levels = [9*prod(ratios[:r]) for r in range(len(ratios)+1)]
        M = levels[-1]

        def site(r, x):
            side = M//levels[r]
            return ((x+side//2)//side) % levels[r]

        def far(r, x, centers):
            return all(min((site(r, x)-site(r, z)) % levels[r],
                           (site(r, z)-site(r, x)) % levels[r]) > 2 for z in centers)

        for centers in ((), (0,), (0, M//3+1, M-2)):
            first = Counter()
            for x in range(M):
                mask = [far(r, x, centers) for r in range(len(levels))]
                check("eligibility persists", mask == sorted(mask))
                r = next((i for i, b in enumerate(mask) if b), len(levels))
                first[r, site(min(r, len(ratios)), x)] += 1
            for (r, _), size in first.items():
                check("full child group", size == (M//levels[r] if r < len(levels) else 1))
            for seed in range(7):
                parts = Counter()
                expected = 0
                for x in range(M):
                    r = next((i for i in range(len(levels)) if far(i, x, centers)), len(levels))
                    value = (-1)**x*(3*x*x+x+seed)
                    expected += value
                    failed = 1
                    total = 0
                    for s in range(r, len(ratios)):
                        fail = int((site(s, x)+seed*s+seed) % (s+3) != 1)
                        total += failed*(1-fail)
                        parts[s, site(s, x)] += value*failed*(1-fail)
                        failed *= fail
                    parts[len(ratios), x] += failed*value
                    check("first clean or endpoint", total+failed == 1)
                # Recompute by including entire descendants of every selected site.
                for (s, i), actual in parts.items():
                    side = M//levels[s]
                    roots = [(i*side+l) % M for l in range(-(side//2), side//2+1)]
                    selected = all(not far(j, roots[0], centers) or
                                   (site(j, roots[0])+seed*j+seed) % (j+3) != 1 for j in range(s))
                    selected &= (s == len(ratios) or (far(s, roots[0], centers)
                                 and (i+seed*s+seed) % (s+3) == 1))
                    check("signed grouping", actual == selected*sum(
                        (-1)**x*(3*x*x+x+seed) for x in roots))
                check("all leaves", sum(parts.values()) == expected)
        for r in range(len(levels)):
            suppression = [Q(1, 2*L**4) for L in ratios[r:]]
            charge = sum((levels[s]//levels[r])**4*prod(suppression[:s-r])
                         for s in range(r, len(levels)))
            check("nonuniform four-axis descendant count", charge < 2)
        # Deterministic restrictions also apply to the subtracted mean.
        for s, seed in product(range(len(levels)), range(5)):
            v = [Q(((j+seed)**2+3*j) % 31, 31) for j in range(M)]
            weight = [Q((-1)**j*(j+1)*far(s, j, (seed,)), M**2) for j in range(M)]
            mean = [Q((j+1) % 7, 8) for j in range(M)]
            lhs = sum(w*(b-a) for w, b, a in zip(weight, v, mean))
            check("censored means", lhs == sum(w*b for w, b in zip(weight, v))
                  - sum(w*a for w, a in zip(weight, mean)))


def transport():
    # Quaternion group as a finite noncommuting test of the Haar operations.
    group = tuple(range(1, 5))+tuple(range(-4, 0))
    table = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))

    def mul(a, b):
        return (-1 if a*b < 0 else 1)*table[abs(a)-1][abs(b)-1]

    def inv(a):
        return a if abs(a) == 1 else -a

    def join(*args):
        out = 1
        for a in args:
            out = mul(out, a)
        return out

    for a, b, c in product(group, repeat=3):
        check("oriented composition", join(a, b, c) == mul(a, mul(b, c))
              and inv(join(a, b, c)) == join(inv(c), inv(b), inv(a)))
    # A descent with a side branch, holding the full descent endpoint.
    # Rotate at the two internal sites and the free leaf.
    for a, b, c, d in product(group, repeat=4):
        g = join(a, b, c)
        for h, k, l in ((2, 3, 4), (4, -4, 2), (-3, 4, -1)):
            e, f, u, v = mul(a, inv(h)), join(h, b, inv(k)), mul(k, c), join(h, d, inv(l))
            check("fixed descent", join(e, f, u) == g and join(e, v, inv(v), f, u) == g)
        check("triangular change", join(inv(b), inv(a), g) == c)
    for g in group:
        # Each retained g distributes all other coordinates exactly once.
        a, b, c, d = 3, -2, join(inv(-2), inv(3), g), -4
        orbit = Counter()
        for h, k, l in product(group, repeat=3):
            e, f, u, v = mul(a, inv(h)), join(h, b, inv(k)), mul(k, c), join(h, d, inv(l))
            orbit[e, f, u, v] += 1
        check("uniform conditional tree", orbit == Counter(
            (e, f, join(inv(f), inv(e), g), v) for e, f, v in product(group, repeat=3)))
    # A long run is one random variable shared by all its occurrences.
    def graph(g, h):
        return mul(g, h), join(inv(h), inv(g)), join(g, h, g), inv(g)
    direct = Counter(graph(mul(a, b), mul(c, d)) for a, b, c, d in product(group, repeat=4))
    reduced = Counter(graph(g, h) for g, h in product(group, repeat=2))
    check("shared edge law", direct == Counter({k: 64*v for k, v in reduced.items()}))
    wrong = {graph(g, h)[:3] + (inv(u),) for g, h, u in product(group, repeat=3)}
    check("independent repetitions fail", len(wrong) > len(reduced))
    for width in (27, 81, 243):
        for cut in range(1, width):
            for limit in (2, 5, 12):
                check("at most one short edge", int(cut < limit)+int(width-cut < limit) <= 1)
    for k in range(5):
        for positions in combinations(range(8, 8*(k+2)+1, 2), k):
            check("empty width interval", any(
                all(w <= b or w >= b+8 for w in positions) for b in range(8, 8*(k+2), 8)))


def exponents():
    eps = Q(1, 10**9)
    theta = 3-2*eps
    check("charged square root", Q(14, 5)/2 == Q(7, 5) < (3-eps)/2)
    check("regenerated column", -Q(3, 2)+Q(1, 10)+Q(1, 2) == -Q(9, 10))
    check("mixed parity", [Q(1, 2)-Q(7, 5)*(1-p) for p in range(2)] == [-Q(9, 10), Q(1, 2)])
    check("after interpolation", Q(1, 2)-Q(7, 10) == -Q(1, 5))
    check("late release", -Q(9, 10)/2 == -Q(9, 20))
    check("line gain", theta/32-2*eps-Q(1, 16) == Q(1, 32)-33*eps/16 > 0)
    check("short cover", -Q(1, 2)+Q(2, 40) < -Q(2, 5) and Q(4, 3)-Q(2, 5) == Q(14, 15))
    check("short covariance", Q(1, 40)+(-3+Q(1, 40))/5 == -Q(57, 100) < -Q(1, 2))
    check("Haar split", Q(4, 256)-Q(1, 32) == -Q(4, 256) < -Q(1, 128))
    check("separation of powers", Q(1, 100) < Q(1, 40) < Q(1, 20) < Q(1, 5) < 1)
    check("segment reserve", 1+Q(1, 5) < Q(4, 3))
    check("pair radius cost", Q(1, 20)+1-8 == -Q(139, 20))


if __name__ == "__main__":
    for run in (inputs, exterior, squares, flags, ancestry, transport, exponents):
        run()
    for name, n in sorted(COUNT.items()):
        print("PASS", name, n)
    print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
