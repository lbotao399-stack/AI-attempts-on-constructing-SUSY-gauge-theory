#!/usr/bin/env python3
"""Independent exact word-algebra check; no finite gauge integral is evaluated."""

from fractions import Fraction
from itertools import combinations
import json


def reduce_word(word):
    reduced = []
    for letter in word:
        if reduced and reduced[-1] == -letter:
            reduced.pop()
        else:
            reduced.append(letter)
    return tuple(reduced)


def gamma_product(left, right):
    swaps = sum(
        1
        for i in range(4)
        for j in range(4)
        if (left >> i) & 1 and (right >> j) & 1 and i > j
    )
    return (-1) ** swaps, left ^ right


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for monomial, coefficient in polynomial.items():
            result[monomial] = result.get(monomial, 0) + coefficient
    return {m: c for m, c in result.items() if c}


def scale(coefficient, polynomial):
    return {m: coefficient * c for m, c in polynomial.items() if coefficient * c}


def multiply(left, right):
    result = {}
    for (left_gamma, left_word), left_coefficient in left.items():
        for (right_gamma, right_word), right_coefficient in right.items():
            sign, mask = gamma_product(left_gamma, right_gamma)
            monomial = (mask, reduce_word(left_word + right_word))
            result[monomial] = result.get(monomial, 0) + (
                sign * left_coefficient * right_coefficient
            )
    return {m: c for m, c in result.items() if c}


def adjoint(polynomial):
    result = {}
    for (gamma, word), coefficient in polynomial.items():
        degree = gamma.bit_count()
        sign = (-1) ** (degree * (degree - 1) // 2)
        monomial = (gamma, tuple(-x for x in reversed(word)))
        result[monomial] = result.get(monomial, 0) + sign * coefficient
    return {m: c for m, c in result.items() if c}


def commutator(left, right):
    return add(multiply(left, right), scale(-1, multiply(right, left)))


def anticommutator(left, right):
    return add(multiply(left, right), multiply(right, left))


identity = {(0, ()): Fraction(1)}
half = Fraction(1, 2)
shifts = [{(0, (i + 1,)): Fraction(1)} for i in range(4)]
gammas = [{(1 << i, ()): Fraction(1)} for i in range(4)]
hermitian = [
    add(identity, scale(-half, add(shift, adjoint(shift)))) for shift in shifts
]
antihermitian = [
    scale(half, add(shift, scale(-1, adjoint(shift)))) for shift in shifts
]

# This checks the literal identity with no commuting-shift relation.
for mu, nu in combinations(range(4), 2):
    shift = shifts[mu]
    other = hermitian[nu]
    difference = add(identity, scale(-1, shift))
    right = add(
        scale(half, multiply(multiply(adjoint(difference), other), difference)),
        scale(half, multiply(multiply(difference, other), adjoint(difference))),
        other,
        scale(-half, multiply(multiply(adjoint(shift), other), shift)),
        scale(-half, multiply(multiply(shift, other), adjoint(shift))),
    )
    assert anticommutator(hermitian[mu], other) == right

wilson = add(
    scale(-1, identity),
    *hermitian,
    *(multiply(gammas[mu], antihermitian[mu]) for mu in range(4)),
)
right = add(
    identity,
    *(anticommutator(hermitian[mu], hermitian[nu])
      for mu, nu in combinations(range(4), 2)),
    *(scale(-1, multiply(multiply(gammas[mu], gammas[nu]),
                         commutator(antihermitian[mu], antihermitian[nu])))
      for mu, nu in combinations(range(4), 2)),
    *(multiply(gammas[nu], commutator(hermitian[mu], antihermitian[nu]))
      for mu in range(4) for nu in range(4) if mu != nu),
)
assert multiply(adjoint(wilson), wilson) == right
assert adjoint(right) == right
for _, word in right:
    displacement = [sum(1 if x == mu else -1 if x == -mu else 0 for x in word)
                    for mu in range(1, 5)]
    assert all(abs(x) <= 1 for x in displacement)
for gamma in gammas:
    assert not multiply(add(identity, gamma), add(identity, scale(-1, gamma)))
    assert not multiply(add(identity, scale(-1, gamma)), add(identity, gamma))

assert 2 * (6 + 6 + 12) == 48
assert Fraction(1, 2592) - Fraction(48, 311040) == Fraction(1, 4320)
assert Fraction(1, 2592) - Fraction(1, 8640) - Fraction(48, 311040) == Fraction(1, 8640)
assert (Fraction(8) - Fraction(1, 4320)) / (Fraction(8) + Fraction(1, 4320)) == Fraction(34559, 34561)
assert Fraction(12) / (1 - Fraction(34559, 34561)) == 207366

print(json.dumps({
    "status": "passed",
    "scope": "independent exact noncommutative unitary-shift/Clifford algebra",
    "anticommutator_pairs": 6,
    "full_wilson_square_terms": len(right),
    "per_coordinate_wilson_square_displacement_at_most_one": True,
    "both_same_direction_double_hop_clifford_products_zero": True,
    "lower_bound_cost_terms": {"anticommutator": 6, "antihermitian_commutator": 6, "mixed_commutator": 12},
    "endpoint_gap": "1/4320",
    "one_sided_mass_window_gap": "1/8640",
    "chebyshev_ratio": "34559/34561",
    "log_absolute_pfaffian_prefactor": 207366,
    "physical_gauge_integration_performed": False,
    "formal_proof_assistant_verification": False
}, indent=2))
