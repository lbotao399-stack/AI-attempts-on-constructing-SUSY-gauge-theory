#!/usr/bin/env python3
"""Exact algebraic checks for the higher-degree Majorana locality proof.

The all-volume locality result is proved in the companion note. These checks
test its derivative, signs, the varying perturbation term, and summation factors
by an independent Pfaffian expansion; finite matrices do not prove locality.
"""
from fractions import Fraction
from functools import lru_cache
import json

import sympy as sp


def pfaffian_polynomial(matrix):
    """Recursive Pfaffian, independent of trace/determinant identities."""
    n = matrix.rows

    @lru_cache(None)
    def descend(indices):
        if not indices:
            return sp.Integer(1)
        first = indices[0]
        result = sp.Integer(0)
        for position in range(1, len(indices)):
            second = indices[position]
            remainder = indices[1:position] + indices[position + 1 :]
            result += (-1) ** (position + 1) * matrix[first, second] * descend(remainder)
        return sp.expand(result)

    return descend(tuple(range(n)))


def formal_quotient(numerator, denominator, variable, order):
    numerator = sp.Poly(numerator, variable)
    denominator = sp.Poly(denominator, variable)
    constant = denominator.nth(0)
    assert constant != 0
    result = []
    for degree in range(order + 1):
        coefficient = numerator.nth(degree)
        coefficient -= sum(denominator.nth(j) * result[degree - j]
                           for j in range(1, degree + 1))
        result.append(sp.cancel(coefficient / constant))
    return result


def skew(seed, scale=1):
    out = sp.zeros(6)
    for i in range(6):
        for j in range(i + 1, 6):
            value = sp.Rational(((i + 2) * (j + 3) * (seed + 1) + 7*i + 11*j + seed*seed) % 13 - 6, scale)
            out[i, j] = value
            out[j, i] = -value
    return out


def main():
    s, t = sp.symbols("s t")
    records = []
    for seed in (1, 3, 7):
        base = skew(seed)
        assert base.det() != 0
        background_change = skew(seed + 1, 5)
        perturbation = skew(seed + 2, 7)
        perturbation_change = skew(seed + 4, 11)
        inverse = base.inv()
        product = inverse * perturbation
        assert product * inverse * background_change != inverse * background_change * product

        # Independent route: d_s log Pf(base+s*W+t*(V+s*V1)).
        polynomial = pfaffian_polynomial(base + s*background_change + t*(perturbation + s*perturbation_change))
        denominator = sp.expand(polynomial.subs(s, 0))
        numerator = sp.expand(sp.diff(polynomial, s).subs(s, 0))
        coefficients = formal_quotient(numerator, denominator, t, 8)

        for degree in range(5, 9):
            inverse_term = sp.Rational((-1) ** degree, 2) * sp.trace(product**degree * inverse * background_change)
            varying_term = sp.Rational((-1) ** (degree + 1), 2) * sp.trace(product**(degree - 1) * inverse * perturbation_change)
            expected = sp.cancel(inverse_term + varying_term)
            assert coefficients[degree] == expected
            assert inverse_term != 0
            assert varying_term != 0
            # Both common implementation omissions give wrong exact answers.
            assert coefficients[degree] != inverse_term
            assert coefficients[degree] != varying_term
            records.append({"seed": seed, "degree": degree,
                            "coefficient": str(expected),
                            "inverse_term": str(inverse_term),
                            "varying_perturbation_term": str(varying_term)})

    # Root marking cancels 1/r; the remaining r marks give this exact sum.
    first_series = t**5 / (1 - t)
    marked_series = sp.factor(t * sp.diff(first_series, t))
    assert sp.cancel(marked_series - t**5 * (5 - 4*t) / (1 - t)**2) == 0
    for degree in range(5, 12):
        assert sp.expand(sp.series(marked_series, t, 0, 12).removeO()).coeff(t, degree) == degree

    # Physical blocks of side ell: five inverse powers and four-volume count.
    ell, volume, v, constant = sp.symbols("ell volume v constant", positive=True)
    assert sp.simplify(volume / ell**4 * constant * (ell*v)**5 - constant*volume*ell*v**5) == 0
    assert sum(Fraction(1, 3)**j for j in range(8)) + Fraction(1, 3)**8 * Fraction(3, 2) == Fraction(3, 2)

    # The deterministic dimensionless envelope has a summable local tail.
    assert sp.simplify(sp.diff((5 - 4*t)/(1-t)**2, t) - (6 - 4*t)/(1-t)**3) == 0
    assert ((5 - 4*t)/(1-t)**2).subs(t, sp.Rational(1, 2)) == 12
    x, cutoff = sp.symbols("x cutoff", positive=True)
    assert sp.integrate(x**sp.Rational(-5, 2), (x, cutoff, sp.oo)) == sp.Rational(2, 3)*cutoff**sp.Rational(-3, 2)

    result = {"status": "PASS", "independent_pfaffian_derivative_checks": len(records),
              "degrees": [5, 6, 7, 8], "seeds": [1, 3, 7],
              "both_derivative_contributions_required": True,
              "rooted_derivative_series": str(marked_series),
              "scale_sum": "3/2", "dimensionless_envelope_integral_constant": "2/3",
              "dimensionless_envelope_factor_at_half_radius": 12, "checks": records}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
