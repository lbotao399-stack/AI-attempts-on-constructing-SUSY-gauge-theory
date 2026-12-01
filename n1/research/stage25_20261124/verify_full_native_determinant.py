#!/usr/bin/env python3
"""Exact checks of the full-link Taylor formulas, not an analytic UV proof.

The finite examples retain the structural form L=D+2 B^T B and an
antisymmetric Majorana matrix C L. D may have zero modes; L is gapped.
Independent recursive Pfaffians check every coefficient through degree six.
"""
from functools import lru_cache
import json

import sympy as sp


def pfaffian(matrix):
    @lru_cache(None)
    def rec(indices):
        if not indices:
            return sp.Integer(1)
        answer = 0
        for position in range(1, len(indices)):
            remainder = indices[1:position] + indices[position+1:]
            answer += ((-1)**(position+1) * matrix[indices[0], indices[position]]
                       * rec(remainder))
        return sp.expand(answer)
    return rec(tuple(range(matrix.rows)))


def log_coefficients(polynomial, variable, order):
    """From p'=p*(log p)', without the matrix trace-log identity."""
    p = sp.Poly(polynomial, variable)
    derivative = []
    for n in range(order):
        value = (n+1)*p.nth(n+1)
        value -= sum(p.nth(j)*derivative[n-j] for j in range(1, n+1))
        derivative.append(sp.cancel(value / p.nth(0)))
    return [sp.cancel(derivative[n-1] / n) for n in range(1, order+1)]


def matrix_product_series(left, right, order):
    n = left[0].rows
    return [sum((left[j]*right[k-j] for j in range(k+1)), sp.zeros(n))
            for k in range(order+1)]


def antisymmetric3(seed):
    return sp.Matrix([[0, seed+1, 2-seed],
                      [-seed-1, 0, seed-3],
                      [seed-2, 3-seed, 0]]) / 7


def main():
    s = sp.symbols('s')
    j = sp.Matrix([[0, 1], [-1, 0]])
    gamma1 = sp.diag(1, -1)
    gamma2 = sp.Matrix([[0, 1], [1, 0]])
    charge = sp.kronecker_product(sp.eye(3), j)
    records = []
    for seed in (1, 3, 6):
        b1 = sp.Matrix(3, 3, lambda i, k: sp.Rational(((i+1)*(k+seed+2)) % 7 - 3, 11))
        b2 = sp.Matrix(3, 3, lambda i, k: sp.Rational(((i+2)*(k+seed+1)) % 5 - 2, 13))
        b3 = sp.Matrix(3, 3, lambda i, k: sp.Rational(((i+3)*(k+seed+1)) % 5 - 2, 17))
        bsite = sp.eye(3) + s*b1 + s**2*b2 + s**3*b3
        block = sp.kronecker_product(bsite, sp.eye(2))
        dirac = (sp.kronecker_product(antisymmetric3(seed) + s*antisymmetric3(seed+2), gamma1)
                 + sp.kronecker_product(antisymmetric3(seed+1), gamma2))
        fine = dirac + 2*block.T*block
        majorana = charge*fine
        assert dirac.T == -dirac
        assert (majorana.T + majorana).applyfunc(sp.expand) == sp.zeros(6)
        assert sp.expand(dirac.det()) == 0
        assert fine.subs(s, 0).det() != 0
        exact = log_coefficients(pfaffian(majorana), s, 6)

        zero = fine.subs(s, 0)
        inverse = zero.inv()
        coefficients = [sp.zeros(6)]
        for degree in range(1, 7):
            coefficients.append(inverse * fine.applyfunc(lambda e: sp.expand(e).coeff(s, degree)))
        power = [sp.eye(6)] + [sp.zeros(6) for _ in range(6)]
        trace_coefficients = [sp.Integer(0) for _ in range(7)]
        low_operator = [sp.Integer(0) for _ in range(7)]
        for length in range(1, 7):
            power = matrix_product_series(power, coefficients, 6)
            for degree in range(1, 7):
                contribution = sp.Rational((-1)**(length+1), 2*length)*sp.trace(power[degree])
                trace_coefficients[degree] += contribution
                if length <= 4:
                    low_operator[degree] += contribution
        for degree in range(1, 7):
            assert sp.cancel(trace_coefficients[degree] - exact[degree-1]) == 0
        assert sp.cancel(low_operator[5]) != 0
        degree5_det5 = sp.trace(coefficients[1]**5) / 10
        assert sp.cancel(exact[4] - low_operator[5] - degree5_det5) == 0
        assert sp.cancel(exact[4] - degree5_det5) != 0
        records.append({'seed': seed,
                        'massless_dirac_determinant': 0,
                        'fine_block_invertible': True,
                        'full_link_coefficients_1_to_6': [str(sp.cancel(x)) for x in exact],
                        'degree5_from_operator_degrees_1_to_4': str(sp.cancel(low_operator[5])),
                        'degree5_det5_part': str(sp.cancel(degree5_det5))})

    # The one existing F^2 heat counterterm is nonlinear in link coordinates.
    t1 = sp.Matrix([[0, -sp.I/2], [-sp.I/2, 0]])
    t2 = sp.Matrix([[0, -sp.Rational(1, 2)], [sp.Rational(1, 2), 0]])
    a1 = (s+s**2)*t1
    a2 = s*t2
    curvature = a1*a2-a2*a1
    curvature_square = sp.expand(-2*sp.trace(curvature*curvature))
    assert curvature_square == s**4 + 2*s**5 + s**6

    # Exact factors in coercivity, complex-time smoothing, and Taylor's formula.
    assert 1 - 2*sp.Rational(1, 8) - sp.Rational(1, 8)**2 == sp.Rational(47, 64)
    assert sp.Rational(3, 4)*sp.Rational(47, 64)-sp.Rational(1, 4)*sp.Rational(17, 64) == sp.Rational(31, 64)
    assert sp.Rational(1151, 8128) < sp.Rational(1, 2)
    assert sp.integrate((1-s)**4, (s, 0, 1)) / sp.factorial(4) == sp.Rational(1, 120)

    result = {'status': 'PASS', 'independent_pfaffian_coefficients': 18,
              'unblocked_model_dirac_zero_modes_retained': True,
              'nonlinear_average_degree5_low_operator_contribution_required': True,
              'nonlinear_curvature_counterterm': str(curvature_square),
              'complex_form_coercivity': '47/64', 'complex_time_bound': '31/64',
              'local_remainder_factor': '1/120', 'cases': records}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
