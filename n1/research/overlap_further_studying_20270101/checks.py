"""Finite checks of the algebraic countermodel and sector identities."""
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def algebra():
    nr = dict(I=(0, 0), S=(2, 2), X=(6, 2), Y=(10, 5),
              C=(10, 2), Z=(12, 4), U=(14, 5), V=(16, 7),
              D=(14, 2), E=(16, 4))
    swap = dict(zip("ISCZUVDE", "SIZCVUED"))

    def q(a):
        return "X" if a == "Y" else None

    def mul(a, b):
        if a == "I":
            return b
        if b == "I":
            return a
        if a == "S":
            return swap.get(b)
        if b == "S":
            return swap.get(a)
        return None

    def hom(a, b, c):
        if (a, b, c) == ("S", "S", "X"):
            return 1, "Y"
        if (a, b, c) == ("X", "S", "S"):
            return -1, "Y"
        return 0, None

    def check_grades(args, out, j):
        if out is None:
            return
        dn = sum(nr[x][0] for x in args) - nr[out][0]
        dr = sum(nr[x][1] for x in args) - nr[out][1]
        assert dn >= 0 and dn % 4 == 0 and dr == dn-j

    def zero(*terms):
        v = Counter()
        for sign, out in terms:
            if out is not None:
                v[out] += sign
        assert not any(v.values()), v

    for a in nr:
        check_grades((a,), q(a), 1)
        assert q(q(a)) is None
    for a, b in product(nr, repeat=2):
        check_grades((a, b), mul(a, b), 0)
        zero((1, mul(a, b)), (-(-1)**(nr[a][1]*nr[b][1]), mul(b, a)))
        zero((1, q(mul(a, b))), (-1, mul(q(a), b)),
             (-(-1)**nr[a][1], mul(a, q(b))))
    for a, b, c in product(nr, repeat=3):
        v, y = hom(a, b, c)
        check_grades((a, b, c), y, -1)
        terms = [(1, mul(mul(a, b), c)), (-1, mul(a, mul(b, c))), (-v, q(y))]
        args = [a, b, c]
        for i in range(3):
            v, y = hom(*args[:i], q(args[i]), *args[i+1:])
            terms.append((-v * (-1)**sum(nr[x][1] for x in args[:i]), y))
        zero(*terms)
    print("countermodel: all 100 products and 1000 associator equations PASS")


def sectors():
    # A commuting kernel model, with each diagonal mode independently
    # placing a mark in one of five sites. Modes can share a site.
    L = 5
    sites = [(0,0,0,0), (1,0,0,0), (4,0,0,0), (2,2,1,2), (3,3,1,1)]
    rows = [[1,2,0,0,1], [2,0,1,1,0], [0,3,0,1,0], [1,1,1,0,1]]
    weights = [[F(x, sum(row)) for x in row] for row in rows]
    side = 2
    total = F(0)
    for origin in product(range(L), repeat=4):
        inside = [i for i, x in enumerate(sites)
                  if all((u-v) % L < side for u,v in zip(x, origin))]
        lam = [sum((row[i] for i in inside), F(0)) for row in weights]
        total += (sum(lam)**2 - sum(z*z for z in lam)) / 2
    J = total / side**4
    # Since the sites and side are integral, almost every translated cube
    # has the membership of exactly one integer shift.
    p = small = tent = F(0)
    for marks in product(range(len(sites)), repeat=4):
        prob = F(1)
        for row, i in zip(weights, marks):
            prob *= row[i]
        distances = []
        for i,j in combinations(marks, 2):
            ds = [min(abs(x-y), L-abs(x-y)) for x,y in zip(sites[i], sites[j])]
            distances.append(max(ds))
            w = F(1)
            for dist in ds:
                w *= max(0, 1-F(dist, side))
            tent += prob*w
        p += prob * (min(distances) < side)
        small += prob * (2*min(distances) < side)
    assert tent == J and J / 6 <= p and small <= 16*J and small > 0
    assert [F(2**k, factorial(2*k)) for k in (2,3,4)] == [F(1,6), F(1,90), F(1,2520)]
    print("translated cube: 625 shifts and 625 mark tuples PASS, J =", J)


def collision_defect():
    # Uniform iid marks of total normalized mass one, plus a uniformly
    # translated full diagonal of mass 0 or 2. Only equality counts here.
    for V in (5, 19, 101, 1009):
        M, off, prob = {}, {}, {}
        for k, extra in ((1, 0), (2, 2)):
            d = 2*k
            M[k] = 1+extra
            off[k] = F(factorial(V), factorial(V-d)*V**d)
            prob[k] = (1-off[k]+extra)/M[k]
            assert (1-prob[k])*M[k] == off[k]
            assert 1-off[k] <= F(d*(d-1),2*V)
        assert M[2] == 3*M[1]**2 and prob[2] >= F(2,3)
        assert (1-prob[1])**2/(1-prob[2]) == 3*off[1]**2/off[2]
    print("fixed-distance defect: independent-event ratio with diagonal mass PASS")


if __name__ == "__main__":
    algebra()
    sectors()
    collision_defect()
