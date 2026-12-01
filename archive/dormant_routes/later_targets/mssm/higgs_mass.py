"""One-loop top-Yukawa contribution with nearest-neighbor scalars and an overlap quark."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt


def check_polynomials():
    # Each identity has degree at most two in each d_mu. Three distinct rational
    # values on every axis suffice to verify polynomial equality identically.
    for d in product((Fraction(0), Fraction(1), Fraction(2)), repeat=4):
        total = sum(d)
        mass = total - 1
        sine_squared = sum(x * (2-x) for x in d)
        norm_squared = mass**2 + sine_squared
        assert norm_squared == 1 + 2*sum(a*b for a, b in combinations(d, 2))
        variance = sum((a-b)**2 for a, b in combinations(d, 2))
        assert 4*sum(x*x for x in d) - total**2 == variance
        assert total*(8-total) - 4*sine_squared == variance


def two_site_coefficient():
    # Gamma_1 is the one-loop effective ACTION. Divide by 2^4 to obtain
    # the effective potential in lattice units; each of three colors has
    # two complex squarks and one four-component Dirac quark.
    modes = []
    for signs in product((1, -1), repeat=4):
        total = sum(1-c for c in signs)
        if total == 0:
            continue  # the massive common zero-mode factors cancel exactly
        mass = total - 1
        omega = isqrt(mass**2)
        fermion_kernel = 2 * (1 + Fraction(mass, omega))
        gauge_free_scalar_kernel = 2 * total
        response = (Fraction(1, gauge_free_scalar_kernel)
                    - 1 / fermion_kernel + Fraction(1, 4))
        assert response >= Fraction(1, 16)
        assert (response == Fraction(1, 16)) == (signs == (-1, -1, -1, -1))
        modes.append(response)
    coefficient = Fraction(6, 16) * sum(modes)
    from_radial_shells = Fraction(6, 16) * sum(Fraction(comb(4, j), 4*j) for j in range(1, 5))
    assert coefficient == from_radial_shells == Fraction(103, 128)
    return coefficient


def enclose_grid_coefficient(cosines):
    # Three- and four-site periodic grids have half-integral cosines, hence
    # 4*omega^2 is an integer. Bound omega without floating-point operations.
    lower = upper = Fraction(0)
    scale = 10**9
    for mode in product(cosines, repeat=4):
        total = sum(1-c for c in mode)
        if total == 0:
            continue
        mass = total - 1
        sine_squared = sum(1-c*c for c in mode)
        radicand = 4 * (mass**2 + sine_squared)
        assert radicand.denominator == 1
        floor = isqrt(radicand.numerator * scale**2)
        lo = Fraction(floor, 2*scale)
        hi = Fraction(floor+1, 2*scale)
        assert lo + mass > 0
        # The subtracted fermion response decreases as omega increases.
        lower += Fraction(1, 2) / total - sine_squared / (4*(lo + mass)**2)
        upper += Fraction(1, 2) / total - sine_squared / (4*(hi + mass)**2)
    return tuple(x * Fraction(6, len(cosines)**4) for x in (lower, upper))


if __name__ == "__main__":
    check_polynomials()
    print("Verified both polynomial identities in the pointwise lower-bound proof.")
    print(f"Periodic 2^4 lattice: a^2 delta_m_Hu^2 / |y_t|^2 = {two_site_coefficient()}")
    grids = [
        ((Fraction(1), Fraction(-1, 2), Fraction(-1, 2)), 737916),
        ((1, 0, -1, 0), 728081),
    ]
    for cosines, expected in grids:
        lower, upper = enclose_grid_coefficient(cosines)
        assert Fraction(expected, 10**6) < lower <= upper < Fraction(expected+1, 10**6)
        print(f"Periodic {len(cosines)}^4 lattice: coefficient in "
              f"({expected}/1000000, {expected+1}/1000000)")
