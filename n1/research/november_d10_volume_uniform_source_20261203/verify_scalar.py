"""Exact scalar contact diagnostics. Requires SymPy. Run directly with Python."""

from itertools import combinations, product
from math import comb

import sympy as sp


def periodic_kernel():
    """One-mode ring with twisted shift, translated to make row sums constant."""
    decay_checks = 0
    polarized_checks = 0
    for size, phase, mass in product(
        range(3, 8), (1, -1, sp.I), (sp.Integer(1), sp.Rational(9, 8))
    ):
        shift = sp.zeros(size)
        for site in range(size):
            shift[(site + 1) % size, site] = phase if site == size - 1 else 1
        inverse = ((mass + 1) * sp.eye(size) - (shift + shift.H) / 2).inv()
        inverse = inverse.applyfunc(sp.expand)
        # D = B^-1/2 R^T B^-1/2. Taking 0<=C<=xI<=B guarantees 0<=R<=I.
        middle = sp.diag(*(mass if i % 2 else mass / 3 for i in range(size)))
        density = (inverse * middle * inverse).applyfunc(sp.expand)
        kernel = sp.zeros(size)
        slope = sp.Integer(0)
        for offset, y in product(range(size), repeat=2):
            i = (y + offset) % size
            slope += mass * density[i, i] / size**2
            for z in range(size):
                j = (z + offset) % size
                entry = sp.expand(mass**2 * (
                    density[j, i] * inverse[i, j] + density[i, j] * inverse[j, i]
                ) / 2)
                distance = min((i - j) % size, (j - i) % size)
                assert abs(entry) <= (3 / (mass + 3)) ** distance
                kernel[y, z] += entry / size
                decay_checks += 1
        sites = list(product(range(size), repeat=2))
        assert all(kernel[y, z] == kernel[0, (z - y) % size] for y, z in sites)
        contact = slope - sum(kernel[0, z] for z in range(size))
        assert 0 <= contact <= slope <= 1
        for degree in range(1, 4):
            def test(y, z):
                return (y - degree)**2 * (z - 1)**degree

            diagonal = sum(test(y, y) for y in range(size))
            original = slope * diagonal - sum(kernel[y, z] * test(y, z) for y, z in sites)
            mixed = sum(kernel[y, z] *
                        (test(y, y) + test(z, z) - test(y, z) - test(z, y))
                        for y, z in sites)
            assert 2 * (original - contact * diagonal) == mixed
            polarized_checks += 1
    return decay_checks, polarized_checks


def hole_probabilities():
    """Full occupation enumeration and Chebyshev leading coefficients."""
    p = sp.Symbol("p")
    cases = 0
    for degree in range(1, 8):
        residual = sp.chebyshevt(degree, 2 * p - 1).expand() / 2**(2 * degree - 1)
        assert sp.Poly(p**degree - residual, p).degree() < degree
        assert residual.subs(p, 1) == sp.Rational(1, 2**(2 * degree - 1))
        assert abs(residual.subs(p, 0)) == residual.subs(p, 1)
        for size in range(degree, 8):
            eigenvalues = [sp.Rational((i + 1)**2, i + 2) for i in range(size)]

            def elementary(holes):
                return sum(sp.prod(eigenvalues[i] for i in subset)
                           for subset in combinations(holes, degree))

            values = [sum(elementary(holes) for holes in combinations(range(size), count))
                      for count in range(size + 1)]
            for prob in (0, sp.Rational(1, 7), sp.Rational(1, 2), sp.Rational(6, 7), 1):
                expected = sum(value * prob**k * (1 - prob)**(size - k)
                               for k, value in enumerate(values))
                assert expected == elementary(range(size)) * prob**degree
                cases += 1
    return cases


def time_strips():
    """All tuples, including coincident ones, in the time-band count."""
    cases = 0
    for size in range(1, 12):
        for width in range(size):
            for degree in range(2, 5):
                pairs = list(combinations(range(degree), 2))
                count = sum(any(abs(t[i] - t[j]) <= width for i, j in pairs)
                            for t in product(range(size), repeat=degree))
                assert count <= comb(degree, 2) * (2 * width + 1) * size**(degree - 1)
                cases += 1
    return cases


if __name__ == "__main__":
    decay, polar = periodic_kernel()
    print(f"one-mode kernel decay {decay}; four-value polarizations {polar}")
    print(f"hole probabilities {hole_probabilities()}; monic Chebyshev degrees 7")
    print(f"complete time-strip counts {time_strips()}")
