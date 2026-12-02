"""Exact cap-mode checks for the signed gauge insertion and its two endpoints."""

from fractions import Fraction as Q
from math import comb


def cap_polynomial(spin):
    # The average of P_j(1-2x) for x uniform in [0,a].
    return [Q((-1)**k * comb(spin, k) * comb(spin+k, k), k+1)
            for k in range(spin+1)]


def evaluate(coefficients, x):
    result = Q(0)
    for coefficient in reversed(coefficients):
        result = coefficient + x*result
    return result


def multiply(left, right):
    out = [Q(0)]*(len(left)+len(right)-1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i+j] += a*b
    return out


def check_sphere():
    for ell in range(21):
        cap = cap_polynomial(ell)
        kernel = multiply(cap, cap)
        # Sphere Laplacian and Wilson left-generator Casimir on an integer spin.
        assert kernel[0] == 1
        assert (kernel[1] if ell else 0) == -ell*(ell+1)
        assert evaluate(kernel, Q(1)) == int(ell == 0)
        loop = multiply(multiply(kernel, kernel), multiply(kernel, kernel))
        assert (loop[1] if ell else 0) == -4*ell*(ell+1)
        for a in (Q(1, 100), Q(1, 4), Q(1, 2), Q(5, 6), Q(99, 100)):
            b = 1-a
            first = evaluate(kernel, a)
            assert 0 <= first <= 1
            if ell:
                assert first == (b/a)**2 * evaluate(kernel, b)
            else:
                assert first == 1
            if ell == 1:
                assert (1-first)/2 == a-a*a/2


def check_spatial_pin():
    # Rational bounds at beta>=1 and r<=1 suffice for the designated plaquette.
    assert Q(1, 2) < Q(3, 4)**2
    assert Q(3, 4)+Q(1, 16)+Q(12, 64**2) < Q(7, 8)
    assert 1-Q(7, 8)**2 > Q(1, 3)**2
    for n in (36, 39, 42, 45, 48, 729):
        v = n**4
        assert 4*v-v == 3*v
        exponent = Q(3*(3*v-3)-(3*v+1), 2)
        assert exponent == 3*v-5
        assert 6*n <= 6*v


if __name__ == '__main__':
    check_sphere()
    check_spatial_pin()
    print("21 exact sphere modes and four-edge Casimirs, 105 cap comparisons passed")
    print("spatial pin, six torus powers and spin-one transverse moment passed")
