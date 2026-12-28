#!/usr/bin/env python3
"""Finite checks for gap_bare_slope_dec28.md, issue 305.

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
Run with python3 -I -B -W error. No continuum estimates are tested.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


COUNTS = Counter()


def check(group, condition):
    if not condition:
        raise AssertionError(group)
    COUNTS[group] += 1


def transport():
    # Choose perfect powers so all test coefficients are rational.
    L, root, decay = 2**30, 2**15, F(1, 2**12)
    for n in (3, 7, 14, 32):
        for shift in range(3):
            lam = [(root//2, root, 2*root)[(s+shift) % 3] for s in range(n)]
            nu = [81*prod(lam[:s]) for s in range(n+1)]
            for i in range(n+1):
                c, rem = F(3, 5), F(2, 5)
                error = 0
                for s in reversed(range(i)):
                    z = (-1)**s*decay*rem
                    c, rem = lam[s]*c+z, decay*rem
                    error += nu[s]*z
                    check("telescoping", nu[s]*c == nu[i]*F(3, 5)+error)
                    check("complement", nu[s]*(abs(c)+abs(rem)) <= nu[i])
            # Compare the high and low recurrences with their envelope.
            k = n//2
            e = F(1, L**k)

            def source(j):
                return F(2, root)**j

            a = F(0)
            for j in range(k):
                a = 2*decay*a + e + source(j)
                # The first birth is O(1). Absorb L^(1/4) in C_L.
                check("high", (max(a-2*e, F(0))/4)**4 * L**j <= 1)
            q = n-k
            predicted = a*nu[q]
            for s in reversed(range(q)):
                a = lam[s]*a + source(n-1-s)
                predicted += nu[s]*source(n-1-s)
                check("low", a*nu[s] == predicted)
            check("relative", predicted <= 5*nu[n]*F(2, root)**k)
            p, r, mesh = (2*L)**n, 4**n, F(1, L**n)
            check("Taylor", mesh**3*p*r == F(8, L**2)**n)
            check("lost factor", mesh**3*p*r > mesh**3*8**n)
            check("measured", mesh*p*r*r == 32**n)


def flat():
    # Nonconstant four-dimensional output, only block-periodic on a lift.
    for length in (3, 4, 5, 9):
        cell = tuple(product(range(length), repeat=4))

        def row(o, dx, ap=False):
            z = tuple(x+d for x, d in zip(o, dx))
            sign = (-1)**(z[0]//length) if ap else 1
            a, b, c, d = (x % length for x in z)
            return sign*(1 + a*a + b + d + 2*b*d + 3*c + a*b*c*d)

        for axis in range(4):
            diff = tuple(int(mu == axis) for mu in range(4))
            back = tuple(-v for v in diff)
            checks = [row(o, diff)-row(o, back) for o in cell]
            check("periodic", sum(checks) == 0)
            check("partial block", sum(checks[1:]) != 0)
            if axis == 0:
                check("seam", sum(row(o, diff, True)-row(o, back, True)
                                  for o in cell) != 0)
        # Zero row sum without parity or nearest-neighbor restrictions.
        offsets = [(3, -1, 0, 1), (1, 0, 5, -2), (0, 0, 0, 0)]
        sums = [sum(row(o, d) for o in cell) for d in offsets]
        check("zero sum", 3*sums[0]-7*sums[1]+4*sums[2] == 0)
        check("nonzero symbol", 3*sums[0]-7*sums[1]+5*sums[2] != 0)


def total(*terms):
    out = Counter()
    for k, p in terms:
        for w, x in p.items():
            out[w] += k*x
    return {w: x for w, x in out.items() if x}


def wedge(p, q):
    return total(*((x*y*(-1)**sum(i > j for i in a for j in b),
                    {tuple(sorted(a+b)): 1})
                   for a, x in p.items() for b, y in q.items()
                   if not set(a).intersection(b)))


def delete(p, i, right=False):
    out = {}
    for w, k in p.items():
        if i in w:
            j = w.index(i)
            out[w[:j]+w[j+1:]] = k*(-1)**(len(w)-1-j if right else j)
    return out


def contacts():
    # Four active and two separated slots. C^{-1} = -C.
    slots, active = range(6), range(4)
    x = [{(i,): 1} for i in slots]
    c = [[(1, -1, -1, 1, 1, -1)[i]*int(j == i ^ 1) for j in slots]
         for i in slots]
    cx = [total(*((c[i][j], x[j]) for j in slots)) for i in slots]
    b = total(*((F(1, 2), wedge(x[i], cx[i])) for i in slots))
    for i, j in product(slots, repeat=2):
        check("left", delete(b, i) == cx[i])
        check("order", delete(delete(b, j), i) == total((c[j][i], {(): 1})))

    def raw(y, j):
        # Row against the empty bra, multiplied by X_j-(C^-1 X^dagger)_j.
        return total((1, wedge(y, x[j])),
                     *((c[j][k], delete(y, k, True)) for k in active))

    for u, v in product(active, repeat=2):
        if u >= v:
            continue
        h = [[int((i, j) == (u, v))-int((i, j) == (v, u))
              for j in active] for i in active]
        dot = [[sum(h[i][k]*c[k][j] for k in active)
                for j in active] for i in active]
        dx = [total(*((dot[i][j], x[j]) for j in active)) for i in active]
        a = [[sum(c[i][k]*dot[k][j] for k in active)
              for j in active] for i in active]

        def action(y):
            return total(*((-F(a[j][k], 2), raw(raw(y, j), k))
                           for j, k in product(active, repeat=2)))

        for i in active:
            local = total(*((-1, wedge(x[i], wedge(dx[j], cx[j]))) for j in active),
                          *((-h[i][j], cx[j]) for j in active),
                          *((F(h[j][k]*c[k][j], 2), x[i])
                            for j, k in product(active, repeat=2)))
            for probe in x[4:]:
                w = wedge(b, probe)
                diff = total((1, action(wedge(x[i], w))),
                             (-1, wedge(action(x[i]), w)))
                check("gauge", diff == wedge(local, probe))
                # Also use dot as a sample local D for (20).
                row = [sum((dot[i][k]-int(i == k))*c[k][j] for k in active)
                       for j in active]
                check("gluino", total(*((row[j], delete(w, j)) for j in active))
                      == wedge(total((1, x[i]), (-1, dx[i])), probe))


def slope():
    for k, c, tau, n in product((F(3, 5), F(-4, 5)), (-2, -5), (3, -7), range(1, 15)):
        delta = F(1, 8**n)
        u, alpha = k+delta, -delta
        measured = alpha+delta**2
        s = -2*k*c/u-alpha*tau
        m = -(s+measured*tau)/c
        check("sign", m == 2*k/u-delta**2*tau/c)
        check("slope", abs(m-2) <= 6*delta)


if __name__ == "__main__":
    transport()
    flat()
    contacts()
    slope()
    print(dict(COUNTS))
    print(sum(COUNTS.values()), "finite checks in", len(COUNTS), "groups")
