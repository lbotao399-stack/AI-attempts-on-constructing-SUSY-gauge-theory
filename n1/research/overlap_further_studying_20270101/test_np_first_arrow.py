"""Exact checks on changes of units and the cancellation in first-arrow.md."""
from fractions import Fraction as Q
from itertools import product


def change(xi, a, d, p, u, k, ell, s, x, y, c, z, g, m):
    t = g*m
    return (s*s*xi, g*y/x*a, y/z*d/(m*m*g), x*x/z*p, s*c/z*u,
            s*s/(t*t*x)*k, s*x/(t*t*c)*ell)


def identity(row):
    xi, a, d, p, u, k, ell = row
    assert ell*u != k*p
    assert a*(ell*u-k*p) == -xi*d


def run():
    count = 0
    for p, u in product(range(-3, 4), repeat=2):
        k, ell, d, xi = Q(-1), Q(-3, 4), Q(1), Q(7, 9)
        denom = ell*u-k*p
        if not denom:
            continue
        fixed = (xi, -xi*d/denom, d, Q(p), Q(u), k, ell)
        identity(fixed)
        for n in range(2, 17):
            for phase in (1, -1):
                s, x, y, c, z = [Q(phase**i*(i*n+1), n+i) for i in range(1, 6)]
                m, g = Q(3**n), Q(phase*n, 3**n)
                moved = change(*fixed, s, x, y, c, z, g, m)
                identity(moved)
                inv = [1/v for v in (s, x, y, c, z, g, m)]
                assert change(*moved, *inv) == fixed
                factor = s*s*x/((g*m)**2*z)
                assert moved[5]*moved[3] == factor*k*p
                assert moved[6]*moved[4] == factor*ell*u
                count += 1

        # M is a square. alpha=1/n. x and c ensure the two limits
        # with independent errors. Both ordinary products are small.
        for n in (100, 120, 200):
            m = Q(4**n)
            g = n/Q(2**n)
            s = m**-3
            x = s*s/(m*g)**2*(1+Q(1, n))
            c = s*x/(m*g)**2*(1-Q(1, n))
            z = m**-14
            y = z*m*m*g
            xij, aj, dj, pj, uj, kj, lj = change(*fixed, s, x, y, c, z, g, m)
            identity((xij, aj, dj, pj, uj, kj, lj))
            assert dj == 1
            approx = pj+Q(1, 2**(n+1))
            h = approx-Q(3, 4)*(uj-1/m)
            assert abs(xij/(h*aj)+1) <= Q(30, n)
            assert (abs(approx) > 1/Q(2**n)) == bool(p)
            assert abs(approx/h-p/denom) <= Q(350, n)
    print("First lift: %d independent exact changes of basis and near-cancellation tests passed" % count)


if __name__ == "__main__":
    run()
