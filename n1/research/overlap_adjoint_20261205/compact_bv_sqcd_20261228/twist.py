"""Finite-colour relative jet calculator, in the unit triangle convention.

Letters (kind, colour, derivative multi-index) with kinds b,c,p (beta),g (gamma).
Coefficients are in Q for the examples. Only W=0 is implemented.
The derivative labels are ordinary derivatives, not divided derivatives.
References, signs and the distinction between a jet and a physical source: twist.md.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial

ZERO = (0, 0)
E1, E2 = (1, 0), (0, 1)
ODD = {"c", "p"}


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def splits(j):
    for a in product(*(range(d+1) for d in j)):
        b = j[0]-a[0], j[1]-a[1]
        yield a, b, comb(j[0], a[0])*comb(j[1], a[1])


def collect(out, key, coeff):
    value = out.get(key, 0) + coeff
    if value:
        out[key] = value
    else:
        out.pop(key, None)


@cache
def moment(a, b, c, d):
    """Integral (1-s)^a t^b s^c (1-t)^d ds dt on the unit triangle."""
    return sum(F((-1)**h * comb(d, h) * factorial(c) * factorial(a+b+h+1),
                 (b+h+1)*factorial(a+b+c+h+2)) for h in range(d+1))


@cache
def kernel(i, j):
    """Coefficient triples (left output jet, right output jet, multiplier)."""
    out = {}
    for a, b, u in splits(i):
        for c, d, v in splits(j):
            x, y = plus(a, c), plus(b, d)
            coeff = u*v*moment(sum(a), sum(b), sum(c), sum(d))
            collect(out, (plus(x, E1), plus(y, E2)), coeff)
            collect(out, (plus(x, E2), plus(y, E1)), -coeff)
    return tuple((x, y, coeff) for (x, y), coeff in sorted(out.items()))


def literal(k, index, jet=ZERO):
    return k, index, jet


def put(out, word, coeff):
    if not coeff:
        return
    odd = tuple(f for f in word if f[0] in ODD)
    if len(set(odd)) != len(odd):
        return
    sign = (-1)**sum(f > g for f, g in combinations(odd, 2))
    collect(out, tuple(sorted(word)), sign*coeff)


def monomial(*letters):
    out = {}
    put(out, letters, 1)
    return out


def lin(*terms):
    """Linear combination supplied as pairs (scalar, operator)."""
    out = {}
    for coeff, op in terms:
        for word, c in op.items():
            collect(out, word, coeff*c)
    return out


def multiply(left, right):
    out = {}
    for a, u in left.items():
        for b, v in right.items():
            put(out, a+b, u*v)
    return out


def derivative(op, axis):
    out = {}
    for w, coeff in op.items():
        for i, (k, a, d) in enumerate(w):
            put(out, w[:i]+((k, a, plus(d, axis)),)+w[i+1:], coeff)
    return out


class Twist:
    """f[a,b,c] totally antisymmetric. T[a][i,j] acts on column gamma.

    T is a list of sparse matrices including all flavours. The dual row beta
    is in the contragredient. No gauge-invariance or finite-rank quotient is
    presumed. Equality means equality in the component superalgebra.
    """

    def __init__(self, dim, f, ts=None):
        self.ad = range(dim)
        self.f = f
        self.ts = [{} for a in self.ad] if ts is None else ts
        self.tt = {}
        for a, b in product(self.ad, repeat=2):
            mat = self.tt[a, b] = {}
            for (i, k), u in self.ts[a].items():
                for (l, j), v in self.ts[b].items():
                    if k == l:
                        collect(mat, (i, j), u*v)

    @cache
    def tree(self, k, a):
        """List of (coefficient, unshifted left letter, unshifted right letter)."""
        out = []
        if k in ("b", "c"):
            for (i, j, l), t in self.f.items():
                if i == a:
                    out.append((t*(F(1, 2) if k == "c" else 1), ("c", j), (k, l)))
            if k == "b":
                for (i, j), t in self.ts[a].items():
                    out.append((-t, ("p", i), ("g", j)))
        elif k in ("p", "g"):
            for b in self.ad:
                for (i, j), t in self.ts[b].items():
                    if k == "g" and i == a:
                        out.append((t, ("c", b), ("g", j)))
                    if k == "p" and j == a:
                        out.append((t, ("p", i), ("c", b)))
        else:
            raise ValueError(k)
        return tuple(out)

    @cache
    def triangle(self, k, a, l, b):
        # Equations (3.11), (3.13)-(3.20) of Budzik--Kulp, W=0.
        out = []
        if k == "b" and l in ("b", "c"):
            for (i, j, d), u in self.f.items():
                if i != a:
                    continue
                for e in self.ad:
                    t = u*self.f.get((b, j, e), 0)
                    if t:
                        out.append((t, ("c", d), (l, e)))
                        if l == "b":
                            out.append((-t, ("b", d), ("c", e)))
            if l == "b":
                for (i, j), t in self.tt[b, a].items():
                    out.append((t, ("g", j), ("p", i)))
                for (i, j), t in self.tt[a, b].items():
                    out.append((-t, ("p", i), ("g", j)))
        elif k == "p" and l == "g":
            for i, j in product(self.ad, repeat=2):
                t = self.tt[j, i].get((b, a), 0)
                if t:
                    out.append((-t, ("c", i), ("c", j)))
        elif k == "b" and l == "g":
            for (i, j, d), u in self.f.items():
                if i == a:
                    for (m, n), t in self.ts[j].items():
                        if m == b:
                            out.append((u*t, ("c", d), ("g", n)))
            for j in self.ad:
                for (m, n), t in self.tt[j, a].items():
                    if m == b:
                        out.append((-t, ("g", n), ("c", j)))
        elif k == "p" and l == "b":
            for (i, j, d), u in self.f.items():
                if i == b:
                    for (m, n), t in self.ts[j].items():
                        if n == a:
                            out.append((-u*t, ("p", m), ("c", d)))
            for j in self.ad:
                for (m, n), t in self.tt[b, j].items():
                    if n == a:
                        out.append((t, ("c", j), ("p", m)))
        return tuple(out)

    @cache
    def one_field(self, f):
        k, a, i = f
        out = {}
        for coeff, u, v in self.tree(k, a):
            for d, e, binom in splits(i):
                put(out, (u+(d,), v+(e,)), coeff*binom)
        return tuple(out.items())

    @cache
    def two_fields(self, f, g):
        k, a, i = f
        l, b, j = g
        if (k, l) in (("c", "b"), ("g", "p"), ("g", "b"), ("b", "p")):
            return self.two_fields(g, f)  # each swap involves an even field
        out = {}
        for coeff, u, v in self.triangle(k, a, l, b):
            for d, e, value in kernel(i, j):
                put(out, (u+(d,), v+(e,)), coeff*value)
        return tuple(out.items())

    def q0(self, op):
        out = {}
        for word, coeff in op.items():
            sign = 1
            for i, f in enumerate(word):
                for term, c in self.one_field(f):
                    put(out, term+word[:i]+word[i+1:], coeff*(sign if f[0] in ODD else 1)*c)
                if f[0] in ODD:
                    sign = -sign
        return out

    def q1(self, op):
        out = {}
        for word, coeff in op.items():
            for i, j in combinations(range(len(word)), 2):
                f, g = word[i], word[j]
                rest = word[:i]+word[i+1:j]+word[j+1:]
                crossings = ((f[0] in ODD)*sum(u[0] in ODD for u in word[:i])
                             + (g[0] in ODD)*sum(u[0] in ODD for u in rest[:j-1]))
                for term, c in self.two_fields(f, g):
                    put(out, term+rest, coeff*((-1)**crossings)*c)
        return out
