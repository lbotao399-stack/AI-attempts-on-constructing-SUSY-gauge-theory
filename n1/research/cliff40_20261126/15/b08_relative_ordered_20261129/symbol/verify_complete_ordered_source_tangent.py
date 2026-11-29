#!/usr/bin/env python3
"""Exact universal-enveloping-algebra checks; no physical norm estimate.

The token S stands for ONE COMPLETE ordered density/source insertion.
No relation moves any generator, score or kinetic square root through S.
All coefficients are fractions. No finite representation, gauge sector,
occupation, source sign, or physical thermal mode is selected.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
RESEARCH_15 = HERE.parents[1]
INPUT_COMMIT = "6e6b8a885167a7d4005d531344b4b8f713c34380"
INPUT_HASHES = {
    "b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md":
        "54c1a980dc3183029521d52fbb06ac174574f5e8da338b9f4f9a23781c4b1081",
    "b08_current_transport_20261129/exact_kinetic_placement.md":
        "e9f8d1749b1fddeccd31f37e01eeb3f70a2318e54cdce45e8b77e759cabed920",
}


def cleaned(polynomial):
    return {word: coefficient for word, coefficient in polynomial.items()
            if coefficient}


def atom(token):
    return {(token,): Fraction(1)}


def plus(*polynomials):
    result = {}
    for polynomial in polynomials:
        for word, coefficient in polynomial.items():
            result[word] = result.get(word, Fraction(0)) + coefficient
    return cleaned(result)


def times(coefficient, polynomial):
    return cleaned({word: Fraction(coefficient) * value
                    for word, value in polynomial.items()})


def product(*polynomials):
    result = {(): Fraction(1)}
    for polynomial in polynomials:
        next_result = {}
        for first, first_coefficient in result.items():
            for second, second_coefficient in polynomial.items():
                word = first + second
                next_result[word] = next_result.get(word, Fraction(0)) + (
                    first_coefficient * second_coefficient)
        result = cleaned(next_result)
    return result


def commutator(first, second):
    return plus(product(first, second), times(-1, product(second, first)))


def anticommutator(first, second):
    return plus(product(first, second), product(second, first))


def epsilon(first, second, third):
    if len({first, second, third}) != 3:
        return 0
    inversions = sum((first, second, third)[left] >
                     (first, second, third)[right]
                     for left in range(3) for right in range(left + 1, 3))
    return -1 if inversions % 2 else 1


def rank(token):
    # S is deliberately absent: neither adjacent side may cross it.
    if token == "Khalf":
        return 0
    if token == "P":
        return 1
    if token.startswith("G"):
        return 2 + int(token[1:])
    raise AssertionError(f"unexpected algebra token: {token}")


@lru_cache(maxsize=None)
def normal_word(word, lie_sign):
    """PBW order, with [G_i,G_j]=lie_sign epsilon_ijk G_k.

    P and Khalf commute with each G_i and with each other, but never
    with S. Reordering G_i G_j retains the exact Lie bracket term.
    """
    for position in range(len(word) - 1):
        first, second = word[position:position + 2]
        if "S" in (first, second) or rank(first) <= rank(second):
            continue
        exchanged = word[:position] + (second, first) + word[position + 2:]
        result = dict(normal_word(exchanged, lie_sign))
        if first.startswith("G") and second.startswith("G"):
            first_index, second_index = int(first[1:]), int(second[1:])
            for third_index in range(3):
                coefficient = lie_sign * epsilon(
                    first_index, second_index, third_index)
                if coefficient:
                    bracket = word[:position] + (f"G{third_index}",) + (
                        word[position + 2:])
                    result = plus(result, times(coefficient,
                        dict(normal_word(bracket, lie_sign))))
        return tuple(sorted(cleaned(result).items()))
    return ((word, Fraction(1)),)


def normal(polynomial, lie_sign):
    return plus(*(times(coefficient, dict(normal_word(word, lie_sign)))
                  for word, coefficient in polynomial.items()))


def equal(first, second, lie_sign, label):
    difference = normal(plus(first, times(-1, second)), lie_sign)
    if difference:
        raise AssertionError(f"{label}: nonzero exact residual {difference}")


def adjoint_casimir(polynomial):
    return plus(*(commutator(atom(f"G{index}"),
        commutator(atom(f"G{index}"), polynomial)) for index in range(3)))


def main():
    actual_hashes = {}
    for relative_path, expected in INPUT_HASHES.items():
        actual = hashlib.sha256((RESEARCH_15 / relative_path).read_bytes()).hexdigest()
        if actual != expected:
            raise AssertionError(f"immutable input hash mismatch: {relative_path}")
        actual_hashes[relative_path] = actual

    source = atom("S")
    score = atom("P")
    kinetic_half = atom("Khalf")
    all_checks = []

    for lie_sign, orientation in ((-1, "outgoing_left"), (1, "incoming_right")):
        for color in range(3):
            generator = atom(f"G{color}")
            electric = anticommutator(generator, source)
            two_sided_epsilon = plus(*(times(epsilon(first, second, color),
                product(atom(f"G{first}"), source, atom(f"G{second}")))
                for first in range(3) for second in range(3)))
            symmetric_epsilon = plus(*(times(epsilon(first, second, color),
                anticommutator(atom(f"G{second}"),
                    commutator(atom(f"G{first}"), source)))
                for first in range(3) for second in range(3)))

            casimir_commutator = plus(adjoint_casimir(electric), times(-1,
                anticommutator(generator, adjoint_casimir(source))))
            equal(casimir_commutator, times(-4 * lie_sign, two_sided_epsilon),
                lie_sign, f"{orientation} color {color}: Casimir commutator")

            equal(symmetric_epsilon,
                plus(times(-lie_sign, electric), times(2, two_sided_epsilon)),
                lie_sign, f"{orientation} color {color}: scalar absorption")

            centered_tangent = times(Fraction(1, 2),
                anticommutator(generator, anticommutator(score, source)))
            double_commutator = commutator(score, commutator(generator, source))
            native_score = plus(product(score, source, generator),
                                product(generator, source, score))
            equal(native_score,
                plus(centered_tangent, times(Fraction(-1, 2), double_commutator)),
                lie_sign, f"{orientation} color {color}: both native score orders")

            # beta^-2 and beta^-1 are independent scalar powers. Checking
            # their coefficients separately proves the whole equality for
            # every positive beta, without sampling a parameter value.
            equal(times(-2 * lie_sign, two_sided_epsilon),
                times(Fraction(1, 2), casimir_commutator), lie_sign,
                f"{orientation} color {color}: whole beta^-2 coefficient")
            equal(times(-1, native_score), plus(times(-1, centered_tangent),
                times(Fraction(1, 2), double_commutator)), lie_sign,
                f"{orientation} color {color}: whole beta^-1 coefficient")

            # The preceding unabsorbed symmetric epsilon row contains one
            # complete electric anticommutator in either orientation.
            equal(plus(times(-lie_sign, symmetric_epsilon), times(-1, electric)),
                times(-2 * lie_sign, two_sided_epsilon), lie_sign,
                f"{orientation} color {color}: no additional scalar shift")
            all_checks.append({"orientation": orientation, "color": color,
                "casimir_commutator": "exact", "four_score_orders": "exact",
                "whole_remainder_coefficients": "exact",
                "inherited_scalar_absorption": "exact"})

        complete_primitive = product(kinetic_half, source, kinetic_half)
        centered_product_derivative = times(Fraction(1, 2), plus(
            product(score, kinetic_half, source, kinetic_half),
            product(kinetic_half, source, score, kinetic_half)))
        equal(centered_product_derivative,
            times(Fraction(1, 2), anticommutator(score, complete_primitive)),
            lie_sign, f"{orientation}: frozen complete-source kinetic derivative")

    # P must not commute with the source: the exact correction is retained
    # as four nonzero, distinct source-ordered words.
    retained = normal(commutator(score, commutator(atom("G0"), source)), -1)
    if len(retained) != 4:
        raise AssertionError("the complete score/source commutator was lost")

    # Likewise the second Casimir composition cannot be silently erased.
    retained_casimir_source = normal(adjoint_casimir(source), -1)
    if len(retained_casimir_source) != 9:
        raise AssertionError("the complete adjoint-source Casimir was lost")

    result = {
        "input_commit": INPUT_COMMIT,
        "author": "ChatGPT, GPT-6 Astra Pro, /root/ordered_symbol",
        "exact_check_groups": 3,
        "groups": [
            "both Lie signs, three colors, Casimir and scalar absorption",
            "frozen full-source derivative and all four ordered score terms",
            "whole remainder assembly and retention of source derivatives",
        ],
        "orientation_color_checks": all_checks,
        "retained_score_double_commutator_word_count": len(retained),
        "retained_adjoint_source_casimir_word_count": len(retained_casimir_source),
        "input_sha256": actual_hashes,
        "relative_bound_proved": False,
        "ledger_modified": False,
        "scope": "Exact complete-source operator algebra only; no physical norm estimate.",
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
