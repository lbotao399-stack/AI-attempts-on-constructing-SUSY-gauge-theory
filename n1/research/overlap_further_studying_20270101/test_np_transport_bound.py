"""Exact identities used for separated-regularity.md and volume-transport.md."""
from fractions import Fraction as Q
from math import comb, prod


def moments():
    for m in range(1, 17):
        nodes = range(1, m+1)
        at_zero = [(-1)**(j-1)*comb(m, j) for j in nodes]
        for t in (Q(0), Q(1, 11), Q(1, 2), Q(1)):
            coeff = [prod((t-i)/(j-i) for i in nodes if i != j) for j in nodes]
            if t == 0:
                assert coeff == at_zero
            for k in range(m):
                assert sum(a*j**k for j, a in zip(nodes, coeff)) == t**k
        for x in (Q(1, 3), Q(99, 100), Q(1)):
            # Time derivative up to the positive factor -log(x).
            n = 2*m+10
            values = [x**j-x**(n-j) for j in nodes]
            lifted = sum(a*d for a, d in zip(at_zero, values))
            levels = []
            while values:
                levels.append(values[0])
                values = [d-e for d, e in zip(values, values[1:])]
            assert min(levels) >= 0 and lifted == sum(levels)
            assert lifted >= levels[0] >= x**(m+2)-x**(n-m-2)


def shape():
    # In frequency space the output multiplier about p on a line
    # p + s u is [-(2 p.u s + u.u s^2)/w^2]^H.
    for p in ((3, 4, 0, 0), (2, -4, 4, 1), (0, 0, 0, 17)):
        w2 = sum(v*v for v in p)
        for direction in (p, (1, -2, 3, -5), (0, 0, 1, 0)):
            b = -2*sum(v*z for v, z in zip(p, direction))
            c = -sum(z*z for z in direction)
            for h in range(1, 9):
                mult = [0]*h + [comb(h, j)*b**(h-j)*c**j for j in range(h+1)]
                for s in range(-2, 2*h+1):
                    norm = sum((v+s*z)**2 for v, z in zip(p, direction))
                    assert (w2-norm)**h == sum(a*s**j for j, a in enumerate(mult))
                assert mult[0] == 0 and mult[-1] != 0


def window():
    # Finite autocorrelations. For a clipped diagonal spike the exact
    # changing-axis cost is a transverse sup times a one-axis mass.
    for dim in (2, 3, 4):
        for r in (3, 8, 19):
            n = 3*r+1
            def density(m):
                return [Q(sum((i+j) % n < m for j in range(m)), m*m)
                        for i in range(n)]
            windows = [density(m) for m in (r, 2*r, n)]
            assert all(sum(k) == 1 and max(k) <= Q(1, r) for k in windows)
            for k, larger in zip(windows, windows[1:]):
                costs = [larger[0]**i*k[0]**(dim-i-1)*(k[0]-larger[0])
                         for i in range(dim)]
                assert sum(costs) == k[0]**dim-larger[0]**dim
                assert max(costs) <= Q(1, r**dim)
        # Transverse localization times one macroscopic interval.
        ratio = Q(2, 2**(dim-1))
        assert (ratio < 1) == (dim > 2)


if __name__ == "__main__":
    moments()
    shape()
    window()
    print("Profile cancellation, reflected differences and window bounds passed")
