"""Polynomial divergence inverses for two-point-ward.md, in z = i p.

A monomial key is the sorted tuple of coordinate indices, with multiplicity.
Coefficients use rational arithmetic. Empty dict means zero.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as multisets

axes = range(4)
pairs = tuple(multisets(axes, 2))


def combine(a, b, c=1):
    out = dict(a)
    for m, v in b.items():
        k = out.get(m, 0)+c*v
        if k:
            out[m] = k
        else:
            out.pop(m, None)
    return out


def times(i, f):
    return {tuple(sorted(m+(i,))): v for m, v in f.items()}


def diff(i, f):
    return {m[:m.index(i)] + m[m.index(i)+1:]: v*m.count(i)
            for m, v in f.items() if i in m}


def divide(f, n):
    return {m: Q(v, n) for m, v in f.items()}


def dot(v):
    out = {}
    for i in axes:
        out = combine(out, times(i, v[i]))
    return out


def current(b, r):
    return [divide(diff(i, b), r) for i in axes]


def stress(b, r):
    if r < 1:
        raise ValueError("constant obstruction")
    if r == 1:
        if any(diff(i, b[j]) != diff(j, b[i]) for i, j in pairs):
            raise ValueError("angular obstruction")
        return [[diff(i, b[j]) for j in axes] for i in axes]
    trace = dot(b)
    return [[divide(combine(combine(diff(i, b[j]), diff(j, b[i])),
                            diff(i, diff(j, trace)), Q(-1, r)), r-1)
             for j in axes] for i in axes]


def currents(b, c, r):
    """b and c both use the positive z contraction, on opposite slots."""
    if r < 2 or dot(b) != dot(c):
        raise ValueError("check degree and double divergence")
    u = [[divide(diff(i, b[j]), r) for j in axes] for i in axes]
    h = [combine(c[i], dot(u[i]), -1) for i in axes]
    a = [[divide(combine(diff(k, h[i]), diff(i, h[k]), -1), r+1)
          for k in axes] for i in axes]
    for i in axes:
        for j in axes:
            u[i][j] = combine(u[i][j], dot([diff(j, f) for f in a[i]]),
                              Q(1, r-1))
    return u


def tensor_column(key):
    """Divergence of a basis element of Sym^2(Sym^2) times a monomial."""
    a, b, m = key
    out = {}
    for left, right in {(a, b), (b, a)}:
        for i, j in {left, left[::-1]}:
            k = j, right, tuple(sorted(m+(i,)))
            out[k] = out.get(k, 0)+1
    return out


class Stresses:
    """Exact column reduction for a fixed odd degree of the two-stress RHS."""
    def __init__(self, r):
        if r not in (1, 3, 5):
            raise ValueError("expected 1, 3 or 5")
        self.pivots = {}
        self.size = 0
        for a, b in multisets(pairs, 2):
            for m in multisets(axes, r-1):
                key = a, b, m
                self.size += 1
                v, u = self.reduce(tensor_column(key), {key: 1})
                if v:
                    p = max(v)
                    self.pivots[p] = divide(v, v[p]), divide(u, v[p])

    def reduce(self, v, u):
        while v and max(v) in self.pivots:
            p = max(v)
            w, x = self.pivots[p]
            u = combine(u, x, -v[p])
            v = combine(v, w, -v[p])
        return v, u

    def solve(self, b):
        remainder, u = self.reduce(b, {})
        if remainder:
            raise ValueError("outside the symmetric tensor image")
        return {key: -v for key, v in u.items()}
