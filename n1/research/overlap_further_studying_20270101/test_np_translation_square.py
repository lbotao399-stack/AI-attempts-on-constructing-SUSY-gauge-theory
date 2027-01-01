"""Cut and sign checks of translation-square.md. No loop or gauge input."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q


LINES = {"1": (0, 0), "S": (2, 2), "X": (6, 2), "Y": (10, 5),
         "C": (10, 2), "Z": (12, 4), "U": (14, 5), "V": (16, 7),
         "C6": (14, 2), "Z6": (16, 4)}


def hits(bound, two_n, charge):
    return {name for name, (order, ghost) in LINES.items()
            if order <= bound and order-ghost == two_n and (ghost+charge) % 4 == 0}


def cuts():
    # N, twice weight, charge on the residual at form degree zero
    for order, wt, charge, expected in (
        (2, -1, -3, [set(), set(), set()]),
        (6, 3, -3, [set(), set(), set()]),
        (4, 0, -4, [{"1"}, set(), {"X"}]),
        (8, 4, -4, [set(), set(), {"C"}]),
        (10, 4, -6, [{"X"}, set(), {"Z"}]),
    ):
        for j, target in enumerate(expected):
            assert hits(order+j, wt+2*j, charge+j) == target
            if j == 1:
                assert not hits(order+j, wt+2*j+1, charge+j+1)
    for order, wt, charge in ((4, 1, 1), (8, 5, 1), (4, 4, 0), (8, 8, 0)):
        assert not hits(order, wt, charge)
    assert hits(10, 5, 3) == {"Y"}


def combine(*pairs):
    out = Counter()
    for s, a in pairs:
        for key, val in a.items():
            out[key] += s*val
    return {k: v for k, v in out.items() if v}


def diff(a, axis):
    # q = left derivative in e, p_i = derivative in position i.
    out = {}
    for (i, j, e), x in a.items():
        if (i, j, e)[axis]:
            z = [i, j, e]
            z[axis] -= 1
            out[tuple(z)] = x*(i, j, e)[axis]
    return out


def total(a):
    f, g, h, b = a
    return (diff(f, 2), combine((1, diff(f, 0)), (-1, diff(g, 2))),
            combine((1, diff(f, 1)), (-1, diff(h, 2))),
            combine((1, diff(b, 2)), (1, diff(h, 0)), (-1, diff(g, 1))))


def poly(k, e):
    return {(i, j, e): Q(k*i-j+2, i+j+1) for i, j in product(range(4), repeat=2)}


def descent():
    for k in range(1, 32):
        xi = Q(k+1, k+3)
        a = tuple(poly(k+i, e) for i, e in enumerate((1, 0, 0, 1)))
        assert not any(total(total(a)))
        # Y = -xi times an arbitrary total primitive of X.
        x = total(a)
        y = tuple(combine((-xi, v)) for v in a)
        r = total(y)
        assert all(not combine((1, f), (xi, g)) for f, g in zip(r, x))
        for shift in (a, (dict(), poly(k+4, 0), poly(k-2, 0), poly(k+6, 1))):
            b = total(shift)
            y2 = tuple(combine((1, f), (1, g)) for f, g in zip(y, b))
            assert total(y2) == r
        # Drop the two-form primitive. The change is a q boundary.
        curl = total((*y[:3], {}))[3]
        assert not combine((1, curl), (xi, x[3]), (1, diff(y[3], 2)))


def associator():
    # Distinguish the two parenthesizations until the homotopy is applied.
    for k, ell, xi, u, p in product(range(-2, 3), repeat=5):
        a = {"(SS)X": 1, "X": -xi, "tZ": -k*p}
        b = {"S(SX)": 1, "tZ": -ell*u}
        h = {"(SS)X": 1, "S(SX)": -1}
        r = combine((1, a), (-1, b), (-1, h))
        assert r.get("X", 0) == -xi and r.get("tZ", 0) == ell*u-k*p
        assert not (set(r) - {"X", "tZ"})
        if xi and u and not p:
            assert r.get("tZ", 0) == ell*u


if __name__ == "__main__":
    cuts()
    descent()
    associator()
    print("Translation square: 15 cuts, 31 exterior differentials, 3125 coefficient checks passed")
