"""Exact sector fluxes, rooted-frame tangents, reflection and binomial filters."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt

import sympy as sp


def sector(k):
    a = isqrt(abs(k))
    b, r = divmod(abs(k), a)
    orientation = 1 if k > 0 else -1
    return {(0, 1): orientation*a, (2, 3): b, (0, 2): orientation, (1, 3): -r}


def exponent(site, axis, n, flux):
    """Fundamental eigenphase in units pi/N^2."""
    power = 0
    for (i, j), value in flux.items():
        if axis == j:
            power += value*site[i]
        elif axis == i and site[i] == n-1:
            power -= value*n*site[j]
    return power


def shifted(site, axis, n):
    return tuple((x+(i == axis)) % n for i, x in enumerate(site))


def flux_checks():
    for k in range(-512, 513):
        if k == 0:
            continue
        f = sector(k)
        assert f[0, 1]*f[2, 3] - f[0, 2]*f[1, 3] == k
        assert sum(x*x for x in f.values()) <= 8*abs(k)
    faces = 0
    for n, k in product((3, 4, 6), (-11, -1, 1, 7)):
        f = sector(k)
        sheets = 0
        for site in product(range(n), repeat=4):
            for i, j in combinations(range(4), 2):
                power = (exponent(site, i, n, f) + exponent(shifted(site, i, n), j, n, f)
                         - exponent(shifted(site, j, n), i, n, f) - exponent(site, j, n, f))
                mismatch = (power-f.get((i, j), 0)) % (2*n**2)
                assert mismatch in (0, n**2)
                sheets += int(mismatch != 0)
                faces += 1
        assert sheets <= 4*n**2
    return faces


def check_spin():
    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz = sp.diag(1, -1)
    gamma = [sp.kronecker_product(sx, x) for x in (sx, sy, sz)]
    gamma += [sp.kronecker_product(sy, sp.eye(2))]
    chirality = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    for i in range(4):
        spin = chirality*gamma[i]
        assert spin.H*spin == sp.eye(4)
        assert spin*chirality*spin.H == -chirality
        for j in range(4):
            assert spin*gamma[j]*spin.H == (-1 if i == j else 1)*gamma[j]
    for axis in gamma:
        assert (chirality*axis).trace() == 0
    assert chirality.trace() == 0
    # Rotate sigma_3 H + sigma_1 P into a chiral off-diagonal matrix.
    basis = sp.Matrix([[1, 1], [sp.I, -sp.I]]) / sp.sqrt(2)
    assert basis.H*sz*basis == sx and basis.H*sx*basis == sy


def filter_checks():
    count = 0
    for x in (Q(j, 16) for j in range(-16, 17)):
        partial = 0
        for n in range(9):
            partial += x*Q(comb(2*n, n), 4**n)*(1-x*x)**n
            assert abs(partial) <= 1
            if x:
                assert 1-abs(partial) <= (1-x*x)**(n+1)/abs(x)
            count += 1
    return count


if __name__ == "__main__":
    print(f"1024 index sectors and {flux_checks()} fundamental/adjoint flux plaquettes")
    check_spin()
    print(f"4 exact spin reflections, Hermitian doubling, {filter_checks()} binomial filter bounds")
