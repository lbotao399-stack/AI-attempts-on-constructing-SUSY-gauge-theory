#!/usr/bin/env python3
"""Exact finite controls for gap_finite_magnetic_dec28.md, issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026.
Run with python3 -I -B -W error. No sampling or floating point.
"""

from collections import Counter
from fractions import Fraction
from itertools import product


COUNTS = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] += 1


# Rows use Gaussian integer entries. Restore their common denominator
# when testing the inequalities.
def norm(z):
    x, y = z
    return x*x + y*y


def inner(u, v):
    return (sum(a*c + b*d for (a, b), (c, d) in zip(u, v, strict=True)),
            sum(a*d - b*c for (a, b), (c, d) in zip(u, v, strict=True)))


def partner(u):
    return tuple((s*x, -s*y) for s, (x, y) in
                 zip((-1, 1, -1, 1), (u[1], u[0], u[3], u[2]), strict=True))


def frame(scale):
    # Two orthogonal quaternionic lines in each block.
    rows = []
    for k in range(36):
        a, b = [(3, 4), (0, 5), (-4, 3), (5, 0)][k % 4]
        for x, y in ((a, b), (-b, a)):
            v = [(x*scale, 0), (0, 0), (0, 0), (0, y*scale)]
            if k % 3:
                v[0], v[1] = v[1], v[0]
            if k % 5:
                v[2], v[3] = v[3], v[2]
            w = partner(v)
            check("J squared", partner(w) == tuple((-r, -s) for r, s in v))
            check("paired rows", inner(v, w) == (0, 0) and inner(v, v) == inner(w, w))
            rows.extend((tuple(v), w))
    return rows


def check_frame(scale):
    rows = frame(scale)
    d = (5*6*16)**2
    columns = list(zip(*rows, strict=True))
    for i, j in product(range(4), repeat=2):
        check("column contraction", inner(columns[i], columns[j]) ==
              ((5*6*scale)**2 if i == j else 0, 0))

    xset = range(len(rows))
    sites = range(len(rows)//2)
    w = [inner(u, u)[0] for u in rows]
    overlap = [[norm(inner(u, v)) for v in rows] for u in rows]
    for x in xset:
        check("row sum", sum(overlap[x]) <= w[x]*d)
        for y in xset:
            check("two row Bessel", overlap[x][y]+overlap[x][y ^ 1] <= w[x]*w[y])
    check("unpaired sign failure", w[0]**2 - 2*overlap[0][0] < 0)

    # Each site contributes to two adjacent profiles. Omit a band
    # of seven possible partners on the cyclic index set.
    def distance(i, j):
        return min((i-j) % len(sites), (j-i) % len(sites))

    profiles = [{2*((i+t) % len(sites))+j: f
                 for t, f in enumerate((3, 1)) for j in (0, 1)}
                for i in sites]
    for x in xset:
        check("partition", sum(p.get(x, 0) for p in profiles) == 4)
    # Denominators are 8d for t and 64d^2 for the minor. Compute
    # the trace a second way using the column Gram matrices.
    t = [sum(f*w[x] for x, f in p.items()) for p in profiles]
    check("trace floor", 14*d <= sum(t) <= 16*d)
    gram = [[inner([rows[x][i] for x in p],
                   [(f*rows[x][j][0], f*rows[x][j][1]) for x, f in p.items()])
             for i, j in product(range(4), repeat=2)] for p in profiles]
    retained = []
    full = 0
    for i in sites:
        bad = [j for j in sites if distance(i, j) <= 3]
        union = set().union(*(profiles[j] for j in bad))
        check("discarded cover", sum(t[j] for j in bad) <= 4*len(union)*max(w) <= 2*d)
        subtotal = loss = 0
        for j in sites:
            u = sum(f*g*overlap[x][y] for x, f in profiles[i].items()
                    for y, g in profiles[j].items())
            check("Gram trace", inner(gram[i], gram[j]) == (u, 0))
            minor = t[i]*t[j]-2*u
            check("paired sign", minor >= 0)
            loss += 2*u
            full += minor
            if j not in bad:
                check("separated supports", profiles[i].keys().isdisjoint(profiles[j]))
                retained.append(minor)
                subtotal += minor
        check("overlap loss", loss <= 8*d*t[i])
        check("outside row", subtotal >= 4*d*t[i])

    total = sum(retained)
    check("all pairs normalization", full*16**4 == 2*(8*d)**2*scale**4)
    check("outside lower bound", total >= 56*d*d)
    epsilon = Fraction(1, 8*len(retained))
    observed = sum(Fraction(a, (8*d)**2)-epsilon for a in retained)
    check("saturated error", observed >= Fraction(3, 4))
    # Nonconstant input integrals require weights proportional to I_i I_j.
    masses = [(i+1)*(j+1) for i in sites for j in sites if distance(i, j) > 3]
    factor = Fraction(3, 17)
    denominator = 7
    mass = sum(masses)
    weighted = sum(Fraction(h, mass)*factor*(Fraction(a, (8*d)**2)-epsilon)
                   / (denominator*h) for h, a in zip(masses, retained, strict=True))
    check("unit integral weights", weighted == factor*observed/(denominator*mass))
    check("doubled factor fails", weighted != factor**2*observed/(denominator*mass))


def torus():
    # Count along one coordinate for arbitrary centers and raise to
    # the fourth power. Check across seams and with unrelated mesh sizes.
    for m in range(11, 40):
        for n in (m, m+1, 2*m-1, 3*m+2):
            for i in range(m):
                dist = [min(abs(i*n-j*m), m*n-abs(i*n-j*m)) for j in range(n)]
                count = sum(x <= 4*n for x in dist)
                check("grid count", (m*count)**4 <= (8*n+2*m)**4 <= (10*n)**4)
                for a in range(-3, 4):
                    k = (i+a) % m
                    for j in range(n):
                        if min(abs(k*n-j*m), m*n-abs(k*n-j*m)) <= n:
                            check("bad support", dist[j] <= 4*n)
            for j in range(n):
                k = min(abs(i*n-j*m) for i in range(m+1))
                check("bump covering", 2*k <= n)


def frozen_readings():
    # Model Q(x,y)=x and d(z)=(0,z), with m_N(x,y)=x+y/N.
    # Even exact y components can diverge at small r.
    for k in range(2, 150):
        r = Fraction(1, k)
        x, y = r, k*k
        detector = (1-r)*x
        check("stable detector", abs(x) <= 2*abs(detector))
        check("premature diagonal", x + Fraction(y, k*k) > 1)
        for n in (k**3, k**4, k**5):
            check("frozen exact part", abs(x + Fraction(y, n)) <= 2*r)
        # If the limiting detector has a kernel, a vanishing reading
        # alone need not make the distance to exact fields small.
        check("degenerate detector", abs(r*r*k) <= r < abs(r*k))


if __name__ == "__main__":
    for c in (15, 16):
        check_frame(c)
    torus()
    frozen_readings()
    print(f"{sum(COUNTS.values())} finite checks across {len(COUNTS)} groups")
    print("Arithmetic only. The Ward and construction estimates remain inputs.")
