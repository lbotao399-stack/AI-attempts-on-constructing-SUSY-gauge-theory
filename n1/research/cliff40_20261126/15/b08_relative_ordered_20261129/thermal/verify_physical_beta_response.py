#!/usr/bin/env python3
"""Exact full-source response checks, not a physical norm estimate.

Words stand for complete operator insertions or complete spinor columns.
No matrix representation, gauge restriction or Fock selection is used.
The beta derivative acts on both kinetic factors, the complete potential
and the explicit inverse beta. Fractional thermal exponents are checked
symbolically for both original parities, not at sampled lattice sizes.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
RESEARCH_15 = HERE.parents[1]
INPUT_COMMIT = "6e6b8a885167a7d4005d531344b4b8f713c34380"
INPUT_HASHES = {
    "b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md":
        "54c1a980dc3183029521d52fbb06ac174574f5e8da338b9f4f9a23781c4b1081",
    "b08_current_transport_20261129/exact_kinetic_placement.md":
        "e9f8d1749b1fddeccd31f37e01eeb3f70a2318e54cdce45e8b77e759cabed920",
}
BETA = sp.Symbol("beta", positive=True)
SHIFT = sp.Symbol("complete_kinetic_scale_tangent", real=True)


def clean(polynomial):
    result = {}
    for word, coefficient in polynomial.items():
        value = sp.expand(coefficient)
        if value != 0:
            result[word] = value
    return result


def atom(token):
    return {(token,): sp.S.One}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for word, coefficient in polynomial.items():
            result[word] = result.get(word, sp.S.Zero) + coefficient
    return clean(result)


def scale(coefficient, polynomial):
    return clean({word: coefficient * value
                  for word, value in polynomial.items()})


def multiply(*polynomials):
    result = {(): sp.S.One}
    for polynomial in polynomials:
        next_result = {}
        for left, first in result.items():
            for right, second in polynomial.items():
                word = left + right
                next_result[word] = next_result.get(word, sp.S.Zero) + first * second
        result = clean(next_result)
    return result


def anti(first, second):
    return add(multiply(first, second), multiply(second, first))


def normal(polynomial):
    """Only central kinetic factors commute with the Haar generators.

    K is the complete kinetic half-power. Q is the complete centered
    kinetic score. Neither crosses a density/source token. L and R
    need not be interchanged for any check.
    """
    ranks = {"K": 0, "Q": 1, "L": 2, "R": 2}
    result = {}
    for word, coefficient in polynomial.items():
        ordered = list(word)
        changed = True
        while changed:
            changed = False
            for position in range(len(ordered) - 1):
                first, second = ordered[position:position + 2]
                if (first in ranks and second in ranks and
                        (first in {"K", "Q"} or second in {"K", "Q"}) and
                        ranks[first] > ranks[second]):
                    ordered[position:position + 2] = [second, first]
                    changed = True
        key = tuple(ordered)
        result[key] = result.get(key, sp.S.Zero) + coefficient
    return clean(result)


def assert_equal(first, second, label, use_kinetic_relations=True):
    difference = add(first, scale(-1, second))
    if use_kinetic_relations:
        difference = normal(difference)
    if difference:
        raise AssertionError(f"{label}: exact nonzero residual {difference}")


def derivative(polynomial, rules, differentiate_beta=True):
    result = {}
    for word, coefficient in polynomial.items():
        if differentiate_beta:
            result = add(result, {word: sp.diff(coefficient, BETA)})
        for position, token in enumerate(word):
            if token in rules:
                result = add(result, scale(coefficient, multiply(
                    {word[:position]: sp.S.One}, rules[token],
                    {word[position + 1:]: sp.S.One})))
    return clean(result)


def adjoint(polynomial):
    pairs = {
        "electric": "electric_dagger", "electric_dagger": "electric",
        "magnetic": "magnetic_dagger", "magnetic_dagger": "magnetic",
        "electric_dot": "electric_dot_dagger",
        "electric_dot_dagger": "electric_dot",
        "magnetic_dot": "magnetic_dot_dagger",
        "magnetic_dot_dagger": "magnetic_dot",
    }
    return {tuple(pairs.get(token, token) for token in reversed(word)):
            sp.conjugate(coefficient) for word, coefficient in polynomial.items()}


def main():
    actual_inputs = {}
    for relative, expected in INPUT_HASHES.items():
        actual = hashlib.sha256((RESEARCH_15 / relative).read_bytes()).hexdigest()
        if actual != expected:
            raise AssertionError(f"immutable input changed: {relative}")
        actual_inputs[relative] = actual

    # Group 1: independent product differentiation of the entire physical
    # current. S and M include the complete density and original source.
    # V is the full spatial plaquette sum. H is the outer T^(1/2).
    kinetic, score = atom("K"), atom("Q")
    source, magnetic_source, potential = atom("S"), atom("M"), atom("V")
    outer, outer_dot = atom("H"), atom("Hdot")
    haar = add(atom("L"), atom("R"))
    primitive = multiply(kinetic, source, kinetic)
    magnetic_middle = multiply(kinetic, magnetic_source, kinetic)
    electric_middle = scale(1 / BETA, anti(haar, primitive))
    middle = add(magnetic_middle, electric_middle)
    physical_rules = {
        "K": add(scale(sp.Rational(1, 2), multiply(score, kinetic)),
                 scale(SHIFT / 2, kinetic)),
        "S": scale(-1, multiply(potential, source)),
        "M": scale(-1, multiply(potential, magnetic_source)),
        "H": outer_dot,
    }
    expected_middle_dot = add(
        scale(sp.Rational(1, 2), anti(score, middle)),
        scale(SHIFT, middle),
        scale(-1 / BETA**2, anti(haar, primitive)),
        scale(-1, multiply(kinetic, potential, magnetic_source, kinetic)),
        scale(-1 / BETA, anti(haar,
              multiply(kinetic, potential, source, kinetic))),
    )
    assert_equal(derivative(middle, physical_rules), expected_middle_dot,
                 "complete physical middle derivative")
    marked = multiply(outer, middle, outer)
    assert_equal(derivative(marked, physical_rules), add(
        multiply(outer_dot, middle, outer),
        multiply(outer, expected_middle_dot, outer),
        multiply(outer, middle, outer_dot)), "both outer derivatives")
    # The differentiated potential remains inside the Haar
    # anticommutator; it cannot be pulled to its left.
    potential_electric = anti(haar,
        multiply(kinetic, potential, source, kinetic))
    incorrect_potential_electric = multiply(potential, anti(haar, primitive))
    if not normal(add(potential_electric, scale(-1, incorrect_potential_electric))):
        raise AssertionError("the ordered potential/source contact disappeared")

    # Group 2: original integer/half-integer arc powers for every
    # symbolic t, not a finite list of lattices. The divided-difference
    # identity verifies the noncommutative product rule for a half power.
    integer = sp.Symbol("positive_integer", integer=True, positive=True)
    first, second = sp.symbols("positive_sqrt_x positive_sqrt_y", positive=True)
    half_product = ((first**(2 * integer) - second**(2 * integer)) /
                    (first**2 - second**2) * second +
                    first**(2 * integer) / (first + second))
    half_direct = ((first**(2 * integer + 1) - second**(2 * integer + 1)) /
                   (first**2 - second**2))
    if sp.simplify(half_product - half_direct) != 0:
        raise AssertionError("symbolic half-integer divided difference failed")
    parity_results = []
    for original_t in (2 * integer, 2 * integer + 1):
        original_n = 3 * original_t
        right_arc = (original_n - original_t - 2) / 2
        if sp.simplify(right_arc - (original_t - 1)) != 0:
            raise AssertionError("the right arc is not the original integer")
        if original_t == 2 * integer:
            if sp.simplify((original_t - 2) / 2 - (integer - 1)) != 0:
                raise AssertionError("even-t left arc failed")
            parity_results.append("even t: left exponent k-1, right exponent 2k-1")
        else:
            left_integer = (original_t - 3) / 2
            if sp.simplify(left_integer - (integer - 1)) != 0:
                raise AssertionError("odd-t integer part failed")
            if sp.simplify(left_integer + sp.Rational(1, 2) -
                           (original_t - 2) / 2) != 0:
                raise AssertionError("odd-t original half power failed")
            if sp.simplify((original_t - 5) / 2 - (left_integer - 1)) != 0:
                raise AssertionError("odd-t product-rule upper index failed")
            if sp.simplify((original_t - 4) / 2 -
                           (left_integer - 1 + sp.Rational(1, 2))) != 0:
                raise AssertionError("odd-t right power in each derivative failed")
            parity_results.append("odd t: left exponent k-1/2, right exponent 2k")

    # Group 3: the full marked current has kinetic degree two. Both
    # arcs make the column degree N/2. Its squared norm and the
    # original partition function therefore have identical degree N.
    degrees = {"H": sp.Rational(1, 2), "K": sp.Rational(1, 2)}
    if {sum(degrees.get(token, 0) for token in word) for word in marked} != {2}:
        raise AssertionError("the full marked current lost kinetic degree two")
    lattice_n, cut_t = sp.symbols("N t", integer=True, positive=True)
    column_degree = (cut_t - 2) / 2 + 2 + (lattice_n - cut_t - 2) / 2
    if sp.simplify(column_degree - lattice_n / 2) != 0:
        raise AssertionError("full two-arc kinetic degree failed")
    full_shift = 3 * lattice_n**3 * sp.Symbol("lambda0_log_derivative")
    if sp.simplify(2 * column_degree * full_shift -
                   lattice_n * full_shift) != 0:
        raise AssertionError("partition centering did not cancel")

    # Group 4: the Hilbert--Schmidt norm is differentiated as one
    # complete spinor column with E+B inside it. This checks every
    # ordered derivative and both mixed terms before taking a trace.
    left, right = atom("left_arc"), atom("right_arc")
    electric, magnetic = atom("electric"), atom("magnetic")
    full_column = multiply(left, add(electric, magnetic), right)
    thermal_rules = {
        "left_arc": atom("left_arc_dot"),
        "right_arc": atom("right_arc_dot"),
        "electric": atom("electric_dot"),
        "magnetic": atom("magnetic_dot"),
        "electric_dagger": atom("electric_dot_dagger"),
        "magnetic_dagger": atom("magnetic_dot_dagger"),
    }
    expected_column_dot = add(
        multiply(atom("left_arc_dot"), add(electric, magnetic), right),
        multiply(left, add(atom("electric_dot"), atom("magnetic_dot")), right),
        multiply(left, add(electric, magnetic), atom("right_arc_dot")),
    )
    assert_equal(derivative(full_column, thermal_rules, False), expected_column_dot,
                 "three full column derivative placements", False)
    complete_norm = multiply(adjoint(full_column), full_column)
    if len(complete_norm) != 4:
        raise AssertionError("an electric/magnetic norm term disappeared")
    mixed = [word for word in complete_norm
             if ("electric_dagger" in word and "magnetic" in word) or
                ("magnetic_dagger" in word and "electric" in word)]
    if len(mixed) != 2:
        raise AssertionError("both ordered interference terms are required")
    complete_norm_dot = derivative(complete_norm, thermal_rules, False)
    twice_real_pairing = add(multiply(adjoint(full_column), expected_column_dot),
                            multiply(adjoint(expected_column_dot), full_column))
    assert_equal(complete_norm_dot, twice_real_pairing,
                 "full squared-norm derivative equals twice the real pairing", False)
    if len(complete_norm_dot) != 24:
        raise AssertionError("a full norm derivative placement disappeared")

    result = {
        "input_commit": INPUT_COMMIT,
        "author": "ChatGPT, GPT-6 Astra Pro, /root/thermal_interference",
        "exact_check_groups": 4,
        "groups": [
            "full noncommutative beta product rule, potential, both source orders and outer factors",
            "symbolic integer and half-integer original arc identities for both parities",
            "complete current degree two, column degree N/2, partition scale cancellation",
            "complete spinor-column norm derivative and both signed interference terms",
        ],
        "original_arc_parities": parity_results,
        "complete_norm_terms": len(complete_norm),
        "mixed_interference_terms": len(mixed),
        "complete_norm_derivative_words": len(complete_norm_dot),
        "input_sha256": actual_inputs,
        "proof_sha256": hashlib.sha256(
            (HERE / "physical_beta_response_at_original_cut.md").read_bytes()).hexdigest(),
        "relative_bound_proved": False,
        "tangent_positivity_asserted": False,
        "ledger_modified": False,
        "scope": "Exact source and thermal response identities only; no physical norm estimate.",
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
