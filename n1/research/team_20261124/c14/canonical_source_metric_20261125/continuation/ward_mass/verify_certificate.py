"""Replay of the exact Haar/Ward-quotient certificate.

The executed root is an explicitly labelled twelve-Majorana algebraic SU(2)
control. It is not an executed four-dimensional Wilson Ward-root certificate.
"""
from __future__ import annotations
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import importlib.util
import json
from math import factorial
from pathlib import Path
import sys
import sympy as sp

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("ward_certificate_engine",
                                            HERE / "certify_ward_root.py")
engine = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = engine
spec.loader.exec_module(engine)


def rational(value):
    numerator, denominator = sp.Rational(value).as_numer_denom()
    return Q(int(numerator), int(denominator))


def symbolic_integrand(expression, mass, quaternion):
    result = {}
    for powers, coefficient in sp.Poly(sp.expand(expression),
                                       mass, *quaternion).terms():
        mass_degree, gauge_powers = powers[0], tuple(powers[1:])
        result.setdefault(mass_degree, {})[gauge_powers] = rational(coefficient)
    return result


def sparse_variable(dimensions, index):
    powers = [0] * dimensions
    powers[index] = 1
    return {tuple(powers): Q(1)}


def quaternion_multiply(left, right):
    mul, add, neg = engine.gauge_multiply, engine.gauge_add, lambda p: engine.gauge_scale(p, -1)
    result = [add(add(mul(left[0], right[0]), neg(mul(left[1], right[1]))),
                  add(neg(mul(left[2], right[2])), neg(mul(left[3], right[3]))))]
    for i, j, k in [(1, 2, 3), (2, 3, 1), (3, 1, 2)]:
        result.append(add(add(mul(left[0], right[i]), mul(left[i], right[0])),
                          add(mul(left[j], right[k]), neg(mul(left[k], right[j])))))
    return result


# Haar moments: all four coordinates, normalization identities, and a
# noncommuting two-link word, not merely a one-variable quadrature check.
coordinates = [sparse_variable(4, i) for i in range(4)]
unit_square = {}
for coordinate in coordinates:
    unit_square = engine.gauge_add(unit_square, engine.gauge_multiply(coordinate, coordinate))
power = {(0, 0, 0, 0): Q(1)}
for exponent in range(9):
    assert engine.haar_integral(power) == 1
    power = engine.gauge_multiply(power, unit_square)
for powers in product(range(4), repeat=4):
    if any(power % 2 for power in powers):
        assert engine.haar_monomial(powers) == 0
left = [sparse_variable(8, i) for i in range(4)]
right = [sparse_variable(8, i + 4) for i in range(4)]
left_inverse = [left[0]] + [engine.gauge_scale(p, -1) for p in left[1:]]
right_inverse = [right[0]] + [engine.gauge_scale(p, -1) for p in right[1:]]
commutator = quaternion_multiply(
    quaternion_multiply(quaternion_multiply(left, right), left_inverse), right_inverse)
assert engine.haar_integral(commutator[0]) == Q(1, 4)

# Complete twelve-coordinate Majorana control, with every coordinate present.
mass = sp.Symbol("m", real=True)
quaternion = sp.symbols("u0:4", real=True)
shift = sp.Rational(1, 4096)
pair_masses = [mass + 1, mass + 2 - shift * quaternion[0],
               mass + 3, mass + 4, mass + 5, mass + 6]
matrix = sp.zeros(12)
for index, value in enumerate(pair_masses):
    matrix[2 * index, 2 * index + 1] = value
    matrix[2 * index + 1, 2 * index] = -value


@lru_cache(None)
def complementary_pfaffian(indices):
    if len(indices) % 2:
        return sp.Integer(0)
    if not indices:
        return sp.Integer(1)
    first = indices[0]
    result = sp.Integer(0)
    for offset in range(1, len(indices)):
        entry = matrix[first, indices[offset]]
        if entry != 0:
            rest = indices[1:offset] + indices[offset + 1:]
            result += (-1) ** (offset + 1) * entry * complementary_pfaffian(rest)
    return sp.expand(result)


nonzero_subsets = 0
for mask in range(1 << 12):
    selected = {index for index in range(12) if mask & (1 << index)}
    complement = tuple(index for index in range(12) if index not in selected)
    actual = complementary_pfaffian(complement)
    complete_pairs = all(((2 * pair in selected) == (2 * pair + 1 in selected))
                         for pair in range(6))
    expected = sp.prod(pair_masses[pair] for pair in range(6)
                       if 2 * pair not in selected) if complete_pairs else 0
    assert sp.expand(actual - expected) == 0
    nonzero_subsets += int(actual != 0)
assert nonzero_subsets == 64
assert complementary_pfaffian(()) == 1  # saturated source coefficient

first_minor = complementary_pfaffian(tuple(range(2, 12)))
second_minor = complementary_pfaffian((0, 1) + tuple(range(4, 12)))
source_expressions = {
    "c1": first_minor,
    "c2": second_minor,
    "tau1": -second_minor,
    "tau2": sp.Integer(0),
    "s1": sp.Integer(0),
    "s2": first_minor - 2 * second_minor,
}
integrands = {name: symbolic_integrand(expression, mass, quaternion)
              for name, expression in source_expressions.items()}
energy = {(0, 0, 0, 0): Q(1), (1, 0, 0, 0): Q(-1)}
beta, upper_energy, order = Q(1), Q(2), 24
tail = engine.exponential_tail(beta * upper_energy, order)
exp_upper = engine.exponential_upper(beta * upper_energy, order)
weight = engine.shifted_weight(energy, upper_energy, beta, order)
amplitudes = {name: engine.integrate_mass_polynomial(poly, weight, tail)
              for name, poly in integrands.items()}
certificate = engine.certify_root(
    amplitudes, Q(-1, 4096), Q(0), beta, upper_energy, exp_upper,
    slope_floor=Q(1, 2), subdivision_depth=0)
root_lower, root_upper = engine.isolate_center_root(certificate, iterations=24)
domain_certificate = engine.certify_root(
    amplitudes, Q(-1, 4096), Q(0), beta, upper_energy, exp_upper,
    slope_floor=Q(1, 2), subdivision_depth=0, beta_floor=Q(1023, 1024))
assert domain_certificate["beta_radius"] == Q(1, 2048)
assert beta - domain_certificate["beta_radius"] > Q(1023, 1024)

# Independent positive Haar series for the exact ratio I1/I0. The scalar
# exp(beta) removed from this series cancels from that ratio.
terms0 = [Q(1, 4**k * factorial(k) * factorial(k + 1)) for k in range(31)]
terms1 = [Q(1, 2**(2 * k + 1) * factorial(k) * factorial(k + 2))
          for k in range(31)]
first0 = Q(1, 4**31 * factorial(31) * factorial(32))
first1 = Q(1, 2**63 * factorial(31) * factorial(33))
i0 = engine.Interval(sum(terms0), sum(terms0) + first0 / (1 - Q(1, 4 * 32 * 33)))
i1 = engine.Interval(sum(terms1), sum(terms1) + first1 / (1 - Q(1, 4 * 32 * 34)))
exact_root = -Q(1, 4096) * (i1 * i0.reciprocal())
assert root_lower <= exact_root.lo <= exact_root.hi <= root_upper

# The actual quotient, not merely its root, is independently checked.
I0, I1 = sp.symbols("I0 I1", positive=True)
common = sp.prod(mass + j for j in range(3, 7))
exact_amplitudes = {
    "c1": common * ((mass + 2) * I0 - shift * I1),
    "c2": common * (mass + 1) * I0,
    "tau1": -common * (mass + 1) * I0,
    "tau2": sp.Integer(0),
    "s1": sp.Integer(0),
    "s2": common * (-mass * I0 - shift * I1),
}
exact_delta = sp.expand(exact_amplitudes["c1"] * exact_amplitudes["tau2"]
                        - exact_amplitudes["c2"] * exact_amplitudes["tau1"])
exact_P = sp.expand(exact_amplitudes["s2"] * exact_amplitudes["tau1"]
                    - exact_amplitudes["s1"] * exact_amplitudes["tau2"])
quotient = (mass + shift * I1 / I0) / (mass + 1)
assert sp.cancel(exact_P / exact_delta - quotient) == 0
assert sp.cancel(sp.diff(exact_P / exact_delta, mass)
                 - (1 - shift * I1 / I0) / (mass + 1)**2) == 0
assert Q(4095, 4096) > Q(1, 2)

# Independent series also checks each computed coefficient enclosure.
e1_lower = sum((Q(1, factorial(k)) for k in range(61)), Q(0))
e1 = engine.Interval(e1_lower, e1_lower + engine.exponential_tail(Q(1), 60))
shifted_i0, shifted_i1 = e1 * i0, e1 * i1
for name, expression in exact_amplitudes.items():
    polynomial = sp.Poly(sp.expand(expression), mass)
    for degree, enclosure in enumerate(amplitudes[name]):
        coefficient = polynomial.nth(degree)
        coefficient0 = rational(coefficient.coeff(I0))
        coefficient1 = rational(coefficient.coeff(I1))
        true_enclosure = coefficient0 * shifted_i0 + coefficient1 * shifted_i1
        assert enclosure.base.lo <= true_enclosure.lo
        assert true_enclosure.hi <= enclosure.base.hi
for derivative_order in range(7):
    for poly in integrands.values():
        assert engine.mass_derivative_error(poly, tail, derivative_order, Q(1, 4096)) >= 0

# Endpoint signs alone must not pass when the quotient derivative turns negative.
def exact_polynomial(values):
    return [engine.Tracked.point(Q(value)) for value in values]


endpoint_only = {
    "c1": exact_polynomial([0]), "c2": exact_polynomial([1]),
    "tau1": exact_polynomial([-1]), "tau2": exact_polynomial([0]),
    "s1": exact_polynomial([0]), "s2": exact_polynomial([0, Q(1, 4), 0, -1]),
}
rejected_endpoint_only = False
try:
    engine.certify_root(endpoint_only, -1, 1, 1, 2, exp_upper,
                        slope_floor=Q(1, 2), subdivision_depth=3)
except ValueError:
    rejected_endpoint_only = True
assert rejected_endpoint_only

zero_denominator = dict(endpoint_only)
zero_denominator["c2"] = exact_polynomial([0, 1])
zero_denominator["s2"] = exact_polynomial([0, 0, -1])
rejected_zero_denominator = False
try:
    engine.certify_root(zero_denominator, -1, 1, 1, 2, exp_upper,
                        slope_floor=Q(1, 2), subdivision_depth=3)
except ValueError:
    rejected_zero_denominator = True
assert rejected_zero_denominator

output = {
    "status": "PASS",
    "physical_Wilson_lattice_certificate_executed": False,
    "scope": "Full twelve-Majorana algebraic SU(2) control; no B08 closure",
    "original_majorana_coordinates": 12,
    "source_subsets_checked": 4096,
    "nonzero_source_subsets": nonzero_subsets,
    "haar_commutator_normalized_trace": "1/4",
    "beta_center": str(beta),
    "beta_radius": str(certificate["beta_radius"]),
    "domain_floor_control": {
        "beta_floor": "1023/1024",
        "certified_beta_radius": str(domain_certificate["beta_radius"]),
        "whole_interval_above_floor": True,
    },
    "mass_interval": ["-1/4096", "0"],
    "slope_lower_bound": str(certificate["slope_floor"]),
    "root_interval_at_beta_center": [str(root_lower), str(root_upper)],
    "root_interval_width": str(root_upper - root_lower),
    "exponential_polynomial_order": order,
    "uniform_exponential_tail_bound": str(tail),
    "bernstein_and_endpoint_conditions": certificate["tests"],
    "all_continued_sign_margins_positive": certificate["minimum_continued_margin"] > 0,
    "independent_exact_quotient": "(m + (I1/I0)/4096)/(m+1)",
    "independent_exact_mass_derivative": "(1 - (I1/I0)/4096)/(m+1)^2",
    "endpoint_only_false_positive_rejected": rejected_endpoint_only,
    "zero_denominator_false_positive_rejected": rejected_zero_denominator,
    "finite_replay_does_not_prove": [
        "A root certificate on any four-dimensional Wilson lattice",
        "An admissible running-coupling trajectory",
        "Critical physical-source normalization or B08 completion"
    ],
}
(HERE / "certificate.json").write_text(json.dumps(output, indent=2) + "\n")
print(json.dumps(output, indent=2))
