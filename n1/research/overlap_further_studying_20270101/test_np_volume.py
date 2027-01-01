"""Ordered saturated moments, scalar removal and labelled collisions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial as fac, prod


def matchings(labels):
    if not labels:
        yield ()
        return
    i, *rest = labels
    yield from matchings(rest)
    for n, j in enumerate(rest):
        for p in matchings(rest[:n]+rest[n+1:]):
            yield ((i, j),)+p


def count(k, m):
    return fac(2*k)//(fac(2*k-2*m)*2**m*fac(m))


def shift(moment, lam):
    return [sum(count(k, m)*lam**m*moment[k-m] for m in range(k+1))
            for k in range(len(moment))]


def check():
    for k in range(6):
        assert Counter(map(len, matchings(range(2*k)))) == {
            m: count(k, m) for m in range(k+1)}
    # The argument of the Gaussian term is half the covariance.
    # A finite periodic bump makes mass and volume factors observable.
    bump = [Q(1, 3), Q(2, 3), 0]
    V = len(bump)
    xi, c = 7, 5
    lam = Q(2*c, V)
    kernel = [[V*sum(bump[i-x]*bump[i-y] for i in range(V))
               for y in range(V)] for x in range(V)]
    assert all(sum(row) == V for row in kernel)
    profiles = [(2, -1, 0), (0, 1, 2), (1, 1, 1)]
    for k in range(1, 4):
        graph = list(matchings(range(2*k)))
        pol = {f: 0 for f in profiles}
        for x in product(range(V), repeat=2*k):
            density = sum(xi**(k-len(p))*lam**len(p) *
                          prod(kernel[x[i]][x[j]] for i, j in p) for p in graph)
            for f in profiles:
                pol[f] += density*prod(f[i] for i in x)
        for f in profiles:
            g = [sum(f[x]*bump[i-x] for x in range(V)) for i in range(V)]
            assert pol[f] == sum(count(k, m)*(2*c*sum(a*a for a in g))**m *
                                 (xi*sum(g)**2)**(k-m) for m in range(k+1))
    for lam in (Q(0), Q(1, 9), Q(2), Q(10**40)):
        for base in ([Q(xi)**j for j in range(13)],
                     [Q((-3)**j, j+1) for j in range(13)]):
            assert shift(shift(base, lam), -lam) == base
        raw = shift([Q(xi)**j for j in range(13)], lam)
        ratios = [Q(2**j, fac(2*j))*v/raw[1]**j for j, v in enumerate(raw)]
        assert 2*ratios[2] == 1-Q(2, 3)*(xi/raw[1])**2
        assert raw[2]/24-raw[1]**2/8 == -Q(xi**2, 12)
        if not lam:
            assert ratios[2:5] == [Q(1, n) for n in (6, 90, 2520)]
        for k in range(13):
            assert Q(2**k*count(k, k), fac(2*k)) == Q(1, fac(k))
    print("Volume moments through 24 marks and 819 spatial tuples passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
