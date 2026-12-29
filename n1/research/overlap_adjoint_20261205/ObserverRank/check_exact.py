#!/usr/bin/env python3
"""Finite tests in rational arithmetic, including the imaginary components."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import runpy

PREVIOUS = runpy.run_path(str(Path(__file__).resolve().parents[1] / "PositiveHistory/check_exact.py"))
mm, tr, mv, dot, norm2, add, diag, blocks, combine, frame, top = (
    PREVIOUS[k] for k in "mm transpose mv dot norm2 add diagonal block_diag combine frame top".split())
COUNTS = Counter()
RNG = Random(3051669)


def check(group, ok):
    if not ok:
        raise AssertionError(group)
    COUNTS[group] += 1


class Gauss:
    """a+ib over Q."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = a, b

    def __add__(self, z):
        if isinstance(z, Gauss):
            return Gauss(self.a+z.a, self.b+z.b)
        return Gauss(self.a+z, self.b)

    __radd__ = __add__

    def __neg__(self):
        return Gauss(-self.a, -self.b)

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return z + (-self)

    def __mul__(self, z):
        if isinstance(z, Gauss):
            return Gauss(self.a*z.a-self.b*z.b, self.a*z.b+self.b*z.a)
        return Gauss(self.a*z, self.b*z)

    __rmul__ = __mul__

    def __eq__(self, z):
        return not (self-z)

    def __bool__(self):
        return bool(self.a or self.b)

    def conj(self):
        return Gauss(self.a, -self.b)

    def sq(self):
        return self.a**2+self.b**2


def partner(v):
    return tuple(v[i ^ 1].conj()*(1 if i % 2 else -1) for i in range(len(v)))


def chiral(n, plus):
    return tuple(Gauss(RNG.randrange(-3, 4), RNG.randrange(-3, 4)) if (i % 4 < 2) == plus
                 else Gauss(0) for i in range(n))


def pf4(pair, x, y, z, t):
    return pair(x, y)*pair(z, t)-pair(x, z)*pair(y, t)+pair(x, t)*pair(y, z)


def four_slots():
    data = ((Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(1), Q(0)), (Q(4, 5), Q(3, 5)))
    for length in (1, 2, 3, 4):
        for m in (Q(1, 17), Q(2, 5)):
            a, _, ci, raw, _, k = frame(data[:length], m)
            cov = combine(1, raw, -1, ci)
            ck = combine(1-m, mm(k, ci), 0, ci)
            check("physical centering", cov == ck)
            n = 4*length
            rows = [(chiral(n, False), chiral(n, True)) for _ in range(5)]
            # Cache the left action to make the Pfaffian expansion independent
            # of the complete-reading simplifications.
            left = {tuple((z.a, z.b) for z in v): mv(tr(cov), v)
                    for f, g in rows for v in (f, g, partner(f), partner(g))}

            def pair(v, w):
                return dot(left[tuple((z.a, z.b) for z in v)], w)

            def strength(v):
                return m*(1-m)*sum(z.sq() for z in mv(tr(k), v))

            def complete(f, g):
                return -pf4(pair, f, partner(f), g, partner(g))

            for f, g in rows:
                check("opposite contact", pair(f, g) == dot(f, mv(raw, g)))
                check("quaternionic", partner(partner(f)) == tuple(-z for z in f))
                check("quaternionic", pair(partner(f), partner(g)) == pair(f, g).conj())
                check("quaternionic", pair(partner(f), g) == -pair(f, partner(g)).conj())
                check("complete signs", pair(f, partner(f)) == -strength(f))
                check("complete signs", pair(g, partner(g)) == strength(g))
                for h, l in rows:
                    z, y = pair(f, l), pair(f, partner(l))
                    p, q = complete(f, l), complete(h, g)
                    check("complete signs", p == strength(f)*strength(l)+z.sq()+y.sq())
                    check("quadratic", p.a >= z.sq() and p.b == 0)
                    w = pf4(pair, f, g, partner(h), partner(l))
                    e = w-pair(f, g)*pair(h, l).conj()
                    check("crossed signs", e == y*pair(h, partner(g)).conj() -
                          pair(f, partner(h))*pair(g, partner(l)))
                    check("interlaced", 4*e.sq() <= (p.a+q.a)**2)
    # Independent exterior multiplication with the auxiliary -C block.
    # No Pfaffian identity or division by a massless numerator in this check.
    for m in (Q(1, 9), Q(3, 7)):
        for block in data:
            a, _, ci, raw, _, _ = frame([block], m)
            for f, g in [(chiral(4, False), chiral(4, True)) for _ in range(3)]:
                u = (f, partner(f), g, partner(g))
                ext = blocks((a, ci))
                vac = top(ext, ())
                cov = combine(1, raw, -1, ci)
                z = dot(f, mv(cov, g))
                check("auxiliary exterior", top(ext, (f+f, g+g)) == -vac*z)
                value = pf4(lambda v, w: dot(v, mv(cov, w)), *u)
                check("auxiliary exterior", top(ext, tuple(v+v for v in u)) == vac*value)
                check("one Pfaffian", vac == block[0]**2 + m*m*block[1]**2)


def projection(cols):
    basis = []
    for col in cols:
        x = col
        for v in basis:
            x = add(x, v, -dot(x, v)/norm2(v))
        if norm2(x):
            basis.append(x)

    def project(v):
        y = (Q(0),)*len(v)
        for b in basis:
            y = add(y, b, dot(v, b)/norm2(b))
        return y
    return basis, project


def regular_cuts():
    # Repeated heights, zero, a unit contact and exact half-open cuts.
    m = Q(1, 19)
    data = ((Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(4, 5)),
            (Q(4, 5), Q(3, 5)), (Q(1), Q(0)))
    _, e, _, raw, _, _ = frame(data, m)
    n = len(raw)
    for lo, hi in combinations([*e, Q(2)], 2):
        cut = diag([0]*n)
        rank = 0
        for c in e:
            if lo <= c < hi:
                rank += 4*sum(v == c for v, _ in data)
                cut = combine(1, cut, 1, e[c])
        check("half open repeated cut", sum(row[i] for i, row in enumerate(cut)) == rank)
        check("half open repeated cut", mm(cut, cut) == cut == tr(cut))
        check("whole cut", mm(cut, raw) == mm(raw, cut))
        for k in range(1, 8):
            v = tuple(tuple(Q(RNG.randrange(-2, 3)) for _ in range(n)) for _ in range(k))
            x = tuple(mv(raw, tuple(Q(RNG.randrange(-2, 3)) for _ in range(n))) for _ in range(k))
            z = tuple(mv(v, y) for y in x)
            w = tuple(mv(v, mv(cut, y)) for y in x)
            basis, project = projection(tr(mm(v, cut)))
            check("range", len(basis) <= min(k, rank))
            check("range", all(project(y) == y for y in w))
            projected = [project(row) for row in diag([Q(1)]*k)]
            check("trace", sum(norm2(y) for y in projected) == len(basis))
            for j in range(k):
                err = add(z[j], w[j], -1)
                check("projection", abs(z[j][j]-dot(projected[j], z[j]))**2 <= norm2(err))
                check("projection", dot(projected[j], z[j])**2 <= norm2(projected[j])*norm2(z[j]))
            # Use the larger L1 deletion cost for this rational check.
            rem = sum(abs(a-b) for u, y in zip(z, w, strict=True) for a, b in zip(u, y, strict=True))
            signal = sum(abs(z[j][j]) for j in range(k))
            h = sum(norm2(y) for y in z)
            for u in map(Q, (0, 1, 7, 23, 131)):
                check("rank inequality", 2*u*(signal-rem) <= h+u*u*len(basis))


def laws():
    for k in range(1, 11):
        for _ in range(18):
            weights = [RNG.randrange(1, 11) for _ in range(6)]
            prob = tuple(Q(w, sum(weights)) for w in weights)
            states = []
            for _w in weights:
                r = RNG.randrange(k+1)
                # A diagonal retained signal with an independent deletion.
                on = set(RNG.sample(range(k), r))
                z = [Q(RNG.randrange(1, 12), 3) * RNG.choice((-1, 1)) for _ in range(k)]
                rem = sum(abs(x) for j, x in enumerate(z) if j not in on)
                states.append((r, sum(z), sum(map(abs, z)), norm2(z), rem))

            def mean(f):
                return sum(p*f(*x) for p, x in zip(prob, states, strict=True))

            m = mean(lambda r, s, d, h, e: s)
            h = mean(lambda r, s, d, h, e: h)
            b = mean(lambda r, s, d, h, e: d-e)
            e = mean(lambda r, s, d, h, e: e)
            var = mean(lambda r, s, d, h, e: (s-m)**2)
            check("variance", var == mean(lambda r, s, d, h, e: s*s)-m*m)
            for cap in range(k):
                small = mean(lambda r, s, d, h, e: int(r <= cap))
                if b > 0:
                    check("mass lower bound", (b*b/h-cap)/(k-cap) <= 1-small)
                check("concentration", small*m*m/2 <= var+(cap+1)*h+abs(m)*e)
                for rank, s, _d, cost, rem in states:
                    if rank <= cap:
                        check("localized", m*m/2 <= (s-m)**2+(cap+1)*cost+abs(m)*rem)
    # Sharpness of the weaker probability bound. Rank k on mass p, zero otherwise.
    for k in range(1, 25):
        for j in range(1, 20):
            p = Q(j, 20)
            b, h = p*k, p*k
            check("attained lower bound", b*b/(h*k) == p)
            check("variance needed", p*(1-p)*k*k == p*k*k-(p*k)**2)


def budgets():
    for _ in range(120):
        L = [RNG.choice((16, 81, 256, 625)) for _ in range(RNG.randrange(1, 15))]
        v = Q(1)
        total = Q(0)
        for step in reversed(L):
            w = v/step
            check("extensive telescope", w <= v-w)
            total += w
            v = w
        check("extensive telescope", total <= 1)
        seq = [Q(RNG.randrange(1, 5), 3)]
        forces = [Q(RNG.randrange(20), 5) for _ in L]
        for f in forces:
            seq.append(seq[-1]/2+f)
        check("localized recurrence", sum(seq[1:]) <= seq[0]+2*sum(forces))


if __name__ == "__main__":
    four_slots()
    regular_cuts()
    laws()
    budgets()
    for label, n in sorted(COUNTS.items()):
        print(f"{n:5d} {label}")
    print(f"PASS {sum(COUNTS.values())} exact checks in {len(COUNTS)} groups")
