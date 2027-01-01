"""The SU(2) secondary normalization from Ward equations on small jet spaces.

Inputs are the charge and X. The program derives S and x2. No product kernels or partner polynomials are used.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations, product
import json
from math import comb

import quantum_q as Q
from detector import solve, dot, eliminate
from upper import dimension, odd

B = {(("be12", 0, 0), ("be21", 0, 0)): 2, (("bh1", 0, 0),) * 2: F(1, 2)}


def q(n, z):
    out = Q.plus(((-2) ** n, Q.fan(n, z)))
    Q.validate(out)
    return out


def mul(*args):
    out = {(): 1}
    for p in args:
        z = defaultdict(F)
        for (u, a), (v, b) in product(out.items(), p.items()):
            w, s = Q.canonical(u + v)
            if s:
                z[w] += s * a * b
        out = {w: c for w, c in z.items() if c}
    return out


def cols(r):
    if r == 2:
        for (a, b), (d, k) in Q.BR.items():
            yield ("b" + d, "c" + a, "c" + b), k
    if r == 3:
        for a, b in product(Q.COLORS, repeat=2):
            d, k = Q.DUAL[b]
            yield ("b" + a, "c" + a, "c" + b, "c" + d), F(1) / k


def basis(r, fixed):
    ans = []
    for edges in combinations_with_replacement(combinations(range(int(fixed), r + 1), 2), r):
        if not set(range(1, r + 1)) <= set(sum(edges, ())):
            continue
        z = defaultdict(F)
        for mask in product((0, 1), repeat=r):
            indices = [[0, 0] for _ in range(r + 1)]
            for bit, (i, j) in zip(mask, edges):
                indices[i][bit] += 1
                indices[j][1 - bit] += 1
            for colors, coeff in cols(r):
                key, s = Q.canonical(tuple((l, *ij) for l, ij in zip(colors, indices)))
                if s:
                    z[key] += s * coeff * (-1) ** sum(mask)
        z = {w: c for w, c in z.items() if c}
        if z and solve(ans + [z], [F(0)] * (len(ans) + 1))[1] > len(ans):
            ans.append(z)
    return ans


def prep():
    S = scalarpair(1)
    aa = pure_primitive_space(2)
    assert len(aa) == dimension(4, 3, 0, 2) == 1
    a = lift(aa, [q(0, z) for z in aa], mul(S, S))
    x, m, n = [Q.read_polynomial(z) for z in json.loads((Q.HERE / "x.json").read_text())]
    assert q(0, a) == mul(S, S)
    assert x == Q.plus((-F(1, 4), mul(S, B)))
    return S, a, x, m, n


def lift(basis, cols, rhs):
    pivots = []
    for z, c in zip(basis, cols):
        z, c = dict(z), dict(c)
        for w, m, n in pivots:
            if w in c:
                v = c[w]
                eliminate(c, m, v)
                eliminate(z, n, v)
        if c:
            w = min(c)
            v = F(1) / c[w]
            pivots.append((w, Q.plus((v, c)), Q.plus((v, z))))
    t = {}
    r = dict(rhs)
    for w, m, n in pivots:
        if w in r:
            v = r[w]
            eliminate(r, m, v)
            eliminate(t, n, -v)
    assert not r, len(r)
    return t


def one(i):
    """Covariant replacement on axis i. Use 2 for undifferentiated b."""
    z = defaultdict(F)
    for (l, r), (a, c) in Q.BR.items():
        a, f = Q.DUAL[a]
        c = F(c) / f
        for j in range(3):
            key, s = Q.canonical((("c" + l, 2 - j + (i == 0), j + (i == 1)), ("c" + r, j, 2 - j)))
            if s:
                z[((("b" + a, 0, 0) if i == 2 else ("b" + a, int(i == 0), int(i == 1)))), key] += (
                    s * c * (-1) ** j * comb(2, j)
                )
    return {k: v for k, v in z.items() if v}


def sub(z, p):
    out = defaultdict(F)
    for w, c in p.items():
        for i, v in enumerate(w):
            for (u, ww), d in z.items():
                if v == u:
                    k, s = Q.canonical(w[:i] + ww + w[i + 1 :])
                    if s:
                        out[k] += c * d * s
    return {k: v for k, v in out.items() if v}


def scalarpair(order):
    z = defaultdict(F)
    for col, (other, k) in Q.DUAL.items():
        for i in range(order + 1):
            key, s = Q.canonical((("c" + col, order - i, i), ("c" + other, i, order - i)))
            if s:
                z[key] += F(s * (-1) ** i * comb(order, i)) / k
    return {w: c for w, c in z.items() if c}


def pure_primitive_space(edges_count):
    # Three ghosts. Each edge supplies one index of either type.
    ans = []
    for edges in combinations_with_replacement([(0, 1), (0, 2), (1, 2)], edges_count):
        if not set(range(3)) <= set(sum(edges, ())):
            continue
        z = defaultdict(F)
        for mask in product((0, 1), repeat=edges_count):
            indices = [[0, 0] for _ in range(3)]
            for bit, (i, j) in zip(mask, edges):
                indices[i][bit] += 1
                indices[j][1 - bit] += 1
            for (a, b), (d, k) in Q.BR.items():
                c, g = Q.DUAL[d]
                key, s = Q.canonical(tuple(("c" + l, *ij) for l, ij in zip((a, b, c), indices)))
                if s:
                    z[key] += F(k) / g * s * (-1) ** sum(mask)
        z = {w: c for w, c in z.items() if c}
        if z and rank(ans + [z]) > len(ans):
            ans.append(z)
    return ans


def rank(bb):
    return solve(bb, [F(0)] * len(bb))[1]


def check(p, grade):
    Q.validate(p)
    assert all(Q.grade(w) == grade for w in p)
    assert not Q.rotation(p, 0) and not Q.rotation(p, 1)


def main():
    S, a, x, m, n = prep()
    check(a, (2, 2, 3))
    assert not Q.iterate({(0, 0): x, (0, 1): m, (0, 2): n})
    ops = [one(2), {**one(0), **one(1)}]

    def comm(z, p):
        return Q.plus((1, q(0, sub(z, p))), (-1, sub(z, q(0, p))))

    def target(p):
        return Q.plus((-1, q(1, mul(S, p))), (1, mul(S, q(1, p))))

    coefficients = (F(2, 3), F(1, 2))
    for i, p in enumerate([B, m]):
        cols = [comm(z, p) for z in ops]
        assert cols[i] and not cols[1 - i]
        assert target(p) == Q.plus((coefficients[i], cols[i]))

    def theta(p):
        return Q.plus(*[(c, sub(z, p)) for c, z in zip(coefficients, ops)])

    print("first-join coefficients from the charge", *[str(c) for c in coefficients])
    assert not comm(ops[0], q(1, B)) and not comm(ops[1], q(1, B))
    assert not target(q(1, B))
    T = theta(B)
    check(T, (3, 3, 2))
    U0 = Q.plus((2, mul(S, T)), (-1, q(1, mul(a, B))), (-1, mul(a, q(1, B))))
    uh = basis(3, True)
    fixed = sum(sign * (odd(6, 3, 3, z) - odd(6, 3, 2, z)) for z, sign in [(1, 1), (2, -1)])
    assert len(uh) == fixed == rank([q(0, p) for p in uh]) == 4
    U = lift(uh, [q(0, p) for p in uh], U0)
    check(U, (4, 4, 3))
    assert q(0, U) == U0
    V0 = Q.plus((1, theta(q(1, B))), (1, mul(S, q(2, B))), (-1, q(1, T)), (-1, q(2, mul(S, B))))
    assert dimension(6, 2, 0, 3) == 1 and q(0, scalarpair(3))
    V = lift([scalarpair(3)], [q(0, scalarpair(3))], V0)
    check(V, (3, 3, 2))
    assert q(0, V) == V0
    print("theta(B), eta(B), L2(B) terms", len(T), len(U), len(V))

    w0 = Q.plus((-F(1, 4), mul(B, a)))
    assert q(0, w0) == mul(S, x)
    w1rhs = Q.plus((1, mul(S, m)), (-F(1, 4), mul(S, T)), (-1, q(1, w0)))
    w2rhs = Q.plus((1, mul(S, n)), (1, theta(m)), (-F(1, 4), mul(S, V)), (-1, q(2, w0)))
    wh = basis(3, False)
    gh = pure_primitive_space(4)
    assert len(wh) == dimension(8, 3, 1, 4) == 11 and len(gh) == dimension(8, 3, 0, 4) == 3
    for p in wh + gh:
        check(p, (4, 4, 3))
    first = [q(0, p) for p in wh]
    assert rank(first) == 7
    coeff = [Q.partner_dual(mul(S, p))[0] for p in wh]
    augmented = [Q.plus((1, z), (v, {(): 1})) for z, v in zip(first, coeff)]
    assert rank(augmented) == 8
    # Both equations are encoded together, distinguished by even count.
    combined = [Q.plus((1, q(0, p)), (1, q(1, p))) for p in wh + gh]
    rhs = Q.plus((1, w1rhs), (1, w2rhs))
    dual, r = solve(combined, coeff + [F(0)] * len(gh))
    assert r == 11
    print("primitive joint rank, test terms", r, len(dual))
    w12 = lift(wh + gh, combined, rhs)
    w1 = {w: c for w, c in w12.items() if len(w) == 4}
    w2 = {w: c for w, c in w12.items() if len(w) == 3}
    assert q(0, w1) == w1rhs
    assert Q.plus((1, q(1, w1)), (1, q(0, w2))) == w2rhs
    print("primitive terms", len(w0), len(w1), len(w2))
    assert Q.partner_dual(mul(S, w1))[0] == dot(dual, rhs) == F(1, 15)
    terms = [
        mul(a, m),
        Q.plus((-F(1, 4), mul(S, U))),
        Q.plus((-1, mul(S, w1))),
        Q.plus((F(1, 4), mul(T, a))),
    ]
    y = Q.plus(*[(1, t) for t in terms])
    check(y, (5, 5, 5))
    assert not q(0, y)
    values = [Q.partner_dual(p)[0] for p in terms]
    print("secondary summands", *[str(v) for v in values])
    assert values == [0, F(16, 15), -F(1, 15), 0]
    assert Q.partner_dual(y) == (1, 0) and y[Q.CARTAN] == -60
    print("secondary leading Cartan coefficient, pairing", y[Q.CARTAN], sum(values))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
