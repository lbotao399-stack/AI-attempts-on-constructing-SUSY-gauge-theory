#!/usr/bin/env python3
"""Exact all-source Berezin checks; no gauge quadrature or physical truncation.

The variables are ordered with every external odd source before every
original Majorana variable.  The original oriented Gaussian convention is
fixed by integral exp(-lambda^T A lambda/2) = Pf(A).
"""

import json
from fractions import Fraction
from math import comb

import sympy as sp


def mul(left, right):
    result = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            inversions = 0
            remaining = first
            while remaining:
                low = remaining & -remaining
                inversions += (second & (low - 1)).bit_count()
                remaining -= low
            mask = first | second
            result[mask] = result.get(mask, 0) + (-1 if inversions % 2 else 1) * a * b
    return {key: sp.cancel(value) for key, value in result.items() if value != 0}


def add(left, right):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = result.get(mask, 0) + value
    return {key: sp.cancel(value) for key, value in result.items() if value != 0}


def even_exponential(terms):
    """Product of the commuting even factors, carrying an exact derivative."""
    value, derivative = {0: sp.Integer(1)}, {}
    for mask, coefficient, differentiated in terms:
        old = value
        value = add(value, mul(old, {mask: coefficient}))
        derivative = add(add(derivative, mul(derivative, {mask: coefficient})),
                         mul(old, {mask: differentiated}))
    return value, derivative


def integrate_majorana(polynomial, count):
    full = ((1 << count) - 1) << count
    orientation = (-1) ** (count // 2)
    return {mask ^ full: orientation * coefficient
            for mask, coefficient in polynomial.items() if mask & full == full}


def generating(A, dA, F, dF):
    count = A.rows
    terms = []
    for i in range(count):
        for j in range(i + 1, count):
            terms.append(((1 << (count+i)) | (1 << (count+j)), -A[i, j], -dA[i, j]))
    for i in range(count):
        for j in range(count):
            terms.append(((1 << i) | (1 << (count+j)), F[i, j], dF[i, j]))
    value, derivative = even_exponential(terms)
    return integrate_majorana(value, count), integrate_majorana(derivative, count)


def contact(K, dK):
    return even_exponential([((1 << i) | (1 << j), -K[i, j], -dK[i, j])
                             for i in range(K.rows) for j in range(i+1, K.rows)])


def pfaffian(A):
    if A.rows == 0:
        return sp.Integer(1)
    return sum((-1) ** (j+1) * A[0, j] *
               pfaffian(A.extract([k for k in range(A.rows) if k not in (0, j)],
                                  [k for k in range(A.rows) if k not in (0, j)]))
               for j in range(1, A.rows))


def canonical(matrix):
    return matrix.applyfunc(lambda entry: sp.cancel(sp.expand(entry)))


def fixture(count, rank, complex_entries=False):
    block = sp.zeros(count)
    for i in range(0, rank, 2):
        block[i, i+1] = sp.Rational(i+2, i+3) + (sp.I/sp.Integer(i+5) if complex_entries else 0)
        block[i+1, i] = -block[i, i+1]
    change = sp.eye(count)
    for i in range(count):
        for j in range(i):
            change[i, j] = ((i + 2*j) % 3) - 1 + (sp.I*sp.Rational(i+j+1, 7) if complex_entries else 0)
    A = canonical(change * block * change.T)
    raw = sp.Matrix(count, count, lambda i, j: sp.Rational((2*i + 3*j) % 7 - 3, 5) +
                    (sp.I*sp.Rational((i+2*j) % 5 - 2, 9) if complex_entries else 0))
    dA = raw - raw.T
    V = sp.diag(*[sp.Rational(i+1, 3) for i in range(count)])
    dV = sp.diag(*[sp.Rational(1 if i % 2 else -1, 7) for i in range(count)])
    inverse = canonical((A.H * A + V).inv())
    dinverse = canonical(-inverse * (dA.H*A + A.H*dA + dV) * inverse)
    Q = canonical(inverse * A.H)
    dQ = canonical(dinverse * A.H + inverse * dA.H)
    L = canonical(sp.eye(count) - Q*A)
    dL = canonical(-dQ*A - Q*dA)
    K = canonical(Q - Q.T + Q*A*Q.T)
    dK = canonical(dQ - dQ.T + dQ*A*Q.T + Q*dA*Q.T + Q*A*dQ.T)
    assert canonical(K + K.T) == sp.zeros(count)
    assert canonical(dK + dK.T) == sp.zeros(count)
    assert canonical(L - inverse*V) == sp.zeros(count)
    if complex_entries:
        assert A.H != A.T
        assert Q.H != Q.T
        assert canonical(A*Q-Q*A) != sp.zeros(count)

    F = sp.Matrix(count, count, lambda i, j: (1 if i == j else 0) +
                  sp.Rational((i+3*j) % 5 - 2, 7) +
                  (sp.I*sp.Rational((2*i+j) % 3 - 1, 13) if complex_entries else 0))
    dF = sp.Matrix(count, count, lambda i, j: sp.Rational((3*i+j) % 3 - 1, 11) +
                   (sp.I*sp.Rational((i+2*j) % 3 - 1, 17) if complex_entries else 0))
    left, dleft = generating(A, dA, F, dF)
    residual, dresidual = generating(A, dA, canonical(F*L), canonical(dF*L+F*dL))
    paired, dpaired = contact(canonical(F*K*F.T), canonical(dF*K*F.T + F*dK*F.T + F*K*dF.T))
    right = mul(paired, residual)
    dright = add(mul(dpaired, residual), mul(paired, dresidual))
    assert add(left, {key: -value for key, value in right.items()}) == {}, (count, rank, "complete source polynomial")
    assert add(dleft, {key: -value for key, value in dright.items()}) == {}, (count, rank, "complete differentiated polynomial")
    assert sp.cancel(left.get(0, 0) - pfaffian(A)) == 0
    assert all(mask.bit_count() % 2 == 0 for mask in left)
    if rank < count:
        assert left.get(0, 0) == 0
        assert any(value != 0 for value in left.values())
    return {"original_majorana_variables": count, "rank": rank, "complex_entries": complex_entries,
            "all_source_degrees_through": count,
            "nonzero_source_coefficients": len(left),
            "density_and_row_derivative_coefficients": len(dleft), "passed": True}


def scalar_certificates():
    # The four-dimensional count uses two interval axes and two point axes.
    count_per_plane = 4*(comb(10, 4) + 2*comb(9, 4) + comb(8, 4))
    assert count_per_plane == 2128
    assert 6*count_per_plane*4 == 51072
    assert 900*count_per_plane*4 == 7660800
    # Exact bound at Nv=100, using exp(800/27)>2^29.
    assert Fraction(10 + 16*100, 2**29) < Fraction(1, 2)
    # Threshold support gap g^2 - (1-1/sqrt(3))/16 > g^2/2.
    assert 7**2 * 3 > 11**2
    # Uniform quantized-flux fixture: N=s^2 >= 2^31, s a multiple of six.
    assert Fraction(7660800*40, 2**31) < Fraction(1, 4)
    assert 7660800*16*Fraction(2, 5) > 100
    return {"radius_six_plaquettes_per_plane_in_four_dimensions": 2128,
            "all_six_plane_chord_square_sum_upper_bound": 51072,
            "uniform_flux_coefficient": 7660800,
            "threshold_supported_repair_positive_gap": True,
            "both_arc_residual_fraction_at_least_half_when_Nv_ge_100": True}


def exact_pole_and_flux_checks():
    h, v = sp.symbols('h v', positive=True)
    assert sp.cancel(v**2/(h*(h+v)**2) - (1/h - 1/(h+v) - v/(h+v)**2)) == 0
    cosh = sp.Rational(5, 4) + v
    sinh = sp.sqrt(cosh**2 - 1)
    assert sp.simplify(sp.diff((sp.Rational(1, 2)-cosh)/sinh, v) -
                       (1-cosh/2)/sinh**3) == 0

    # Integer link exponents in units theta.  The period in these units is N^2
    # whenever theta*N^2 is an integer multiple of the generator's 4*pi period.
    for period in (6, 12, 36):
        for first in range(period):
            for second in range(period):
                U1 = lambda i, j: -period*j if i == period-1 else 0
                U2 = lambda i, j: i
                exponent = (U1(first, second) + U2((first+1) % period, second)
                            - U1(first, (second+1) % period) - U2(first, second))
                assert (exponent-1) % (period**2) == 0
                if first == period-1 and second == period-1:
                    assert exponent == 1-period**2

    # Both images and the derivative of their common denominator, all rational.
    period, time = 1080, 360
    v_exact = sp.Rational(7, 72)
    sinh_exact, cosh_exact = sp.Rational(65, 72), sp.Rational(97, 72)
    assert cosh_exact - sp.Rational(5, 4) == v_exact
    assert cosh_exact + sinh_exact == sp.Rational(9, 4)
    assert period*v_exact == 105
    forward = sp.Rational(4, 9)**time
    backward = sp.Rational(4, 9)**(period-time)
    thermal = sp.Rational(4, 9)**period
    coefficient = (sp.Rational(1, 2)-cosh_exact)/sinh_exact
    differentiated = (1-cosh_exact/2)/sinh_exact**3
    dforward = -time/sinh_exact*forward
    dbackward = -(period-time)/sinh_exact*backward
    dthermal = -period/sinh_exact*thermal
    scalar = coefficient*(forward-backward)/(1+thermal)
    gamma = (forward+backward)/(1+thermal)
    dscalar = (differentiated*(forward-backward)/(1+thermal) +
               coefficient*(dforward-dbackward)/(1+thermal) -
               coefficient*(forward-backward)*dthermal/(1+thermal)**2)
    dgamma = ((dforward+dbackward)/(1+thermal) -
              (forward+backward)*dthermal/(1+thermal)**2)
    forward0, backward0, thermal0 = (sp.Rational(1, 2)**power for power in (time, period-time, period))
    scalar0 = (-forward0+backward0)/(1+thermal0)
    gamma0 = (forward0+backward0)/(1+thermal0)
    residual_scalar = scalar0-scalar+v_exact*dscalar
    residual_gamma = gamma0-gamma+v_exact*dgamma
    # The complete four-spinor Frobenius square is four times the sum below.
    assert 4*(residual_scalar**2+residual_gamma**2) > scalar0**2+gamma0**2
    assert 4*((scalar-v_exact*dscalar)**2 + (gamma-v_exact*dgamma)**2) < scalar0**2+gamma0**2
    return {'partial_fraction_symbolic': True, 'spin_coefficient_derivative_symbolic': True,
            'periodic_flux_all_plaquettes_including_corner': True,
            'exact_two_image_fixture': {'N': period, 't': time, 'exp_Ev': '9/4', 'v': '7/72',
                'Nv': 105, 'full_spinor_residual_ratio_strictly_above_half': True,
                'full_spinor_contact_ratio_strictly_below_half': True}}


if __name__ == "__main__":
    result = {"kind": "exact finite Berezin algebra; not interacting integration",
              "fixtures": ([fixture(count, rank) for count in (2, 4, 6)
                            for rank in range(0, count+1, 2)] +
                           [fixture(2, 2, True), fixture(4, 2, True)]),
              "scalar_certificates": scalar_certificates(),
              "exact_pole_and_flux_checks": exact_pole_and_flux_checks()}
    print(json.dumps(result, indent=2))
