#!/usr/bin/env python3
"""Independent exact two-state and Hilbert--Schmidt recentering checks.

This checks an algebraic diagnostic of the stated hypotheses, not the
original interacting integral. It keeps the complete two-state example.
"""

import json
import sympy as s


checks = 0


def equal(left, right):
    global checks
    if isinstance(left, s.MatrixBase):
        assert all(s.simplify(entry) == 0 for entry in left - right)
    else:
        assert s.simplify(left - right) == 0, (left, right)
    checks += 1


ratio = s.symbols("ratio", positive=True)
source_entry = s.symbols("source_entry", real=True)
first_arc, second_arc, shift = s.symbols("first_arc second_arc shift", real=True)
source = s.Matrix([[source_entry, 1], [1, 0]])
multiplier = s.Matrix([[2, 1 + s.I], [1 - s.I, 3]])
assert multiplier.det() == 4 and multiplier[0, 0] > 0
checks += 1


def power(exponent):
    return s.diag(1, ratio**exponent)


def column(left, right):
    return power(left / 2) * source * power(right / 2)


original_shifted_form = s.trace(
    power(second_arc) * source.H * power(first_arc / 2 + shift)
    * multiplier * power(first_arc / 2 - shift) * source
)
first_column = column(first_arc + 2 * shift, second_arc - 2 * shift)
second_column = column(first_arc - 2 * shift, second_arc + 2 * shift)
equal(original_shifted_form, s.trace(first_column.H * multiplier * second_column))
equal(s.trace(column(first_arc, second_arc).H * column(first_arc, second_arc)),
      source_entry**2 + ratio**first_arc + ratio**second_arc)
equal(s.trace(source.H * power(-1) * source),
      source_entry**2 + 1 + 1 / ratio)
equal(s.trace(source * power(-1) * source.H),
      source_entry**2 + 1 + 1 / ratio)
equal((source_entry**2 + 2) / ratio - (source_entry**2 + 1 + 1 / ratio),
      (source_entry**2 + 1) * (1 - ratio) / ratio)

growing, remainder = s.symbols("growing remainder", nonnegative=True)
first_normalized = 1 + 1 / growing + remainder
second_normalized = 1 + growing + remainder / growing**2
positive_difference = s.Poly(s.expand(growing**3 * (first_normalized * second_normalized - growing)),
                             growing, remainder)
assert all(coefficient >= 0 for coefficient in positive_difference.coeffs())
checks += 1
equal(positive_difference.as_expr(),
      growing**4 * remainder + growing**3 * remainder + 2 * growing**3
      + growing**2 + growing * remainder**2 + growing * remainder + remainder)

period = s.symbols("period", positive=True)
equal(period / 3 - 2 - 2 * (period / 12 - 1), period / 6)
equal(6 - (period - 4) / (period / 6), 24 / period)
equal((s.Rational(36) - 4) / (s.Rational(36) / 3 - 2), s.Rational(16, 5))

print(json.dumps({
    "status": "PASS",
    "checks": checks,
    "scope": "Exact noncommuting multiplier recentering, complete two-state source norm, both inverse forms, positive growing-factor polynomial, and shifted interpolation constants.",
    "remaining_relative_factor": "sqrt[Z(a+2k,b-2k) Z(a-2k,b+2k)] / Z(a,b)",
    "positive_difference_coefficients": [str(value) for value in positive_difference.coeffs()],
    "interacting_integral_evaluated": False,
}, indent=2))
