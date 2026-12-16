#!/usr/bin/env python3
"""Exact checks for overlap_chiral_quartet_mark_dec16.md."""

from fractions import Fraction
from itertools import product


def quartet_mark(kernel_quartets, positive_low_quartets):
    raw_low_rank = 4 * positive_low_quartets
    improved = int(kernel_quartets > 0) + raw_low_rank // 4
    raw = int(kernel_quartets > 0) + raw_low_rank
    return raw_low_rank, improved, raw


def check_pointwise_states():
    for kernel_quartets, positive_low_quartets in product(range(7), range(9)):
        raw_low_rank, improved, raw = quartet_mark(
            kernel_quartets, positive_low_quartets
        )
        assert raw_low_rank % 4 == 0
        assert improved == int(kernel_quartets > 0) + positive_low_quartets
        assert improved <= raw
        assert (improved == 0) == (
            kernel_quartets == 0 and positive_low_quartets == 0
        )
        if positive_low_quartets > 0:
            assert improved < raw


def check_rational_laws():
    states = list(product(range(4), range(5)))
    for seed in range(1, 121):
        weights = [Fraction(((seed + 3) * (index + 5)) % 17 + 1, 1)
                   for index in range(len(states))]
        total = sum(weights)
        probabilities = [weight / total for weight in weights]
        good_probability = sum(
            probability
            for probability, state in zip(probabilities, states)
            if state == (0, 0)
        )
        expected_improved = sum(
            probability * quartet_mark(*state)[1]
            for probability, state in zip(probabilities, states)
        )
        expected_raw = sum(
            probability * quartet_mark(*state)[2]
            for probability, state in zip(probabilities, states)
        )
        assert good_probability >= 1 - expected_improved
        assert expected_improved <= expected_raw


def check_strict_example():
    good_probability = Fraction(7, 10)
    one_quartet_probability = Fraction(3, 10)
    expected_improved = one_quartet_probability
    expected_raw = 4 * one_quartet_probability
    assert expected_improved == Fraction(3, 10)
    assert expected_raw == Fraction(6, 5)
    assert good_probability == 1 - expected_improved
    assert expected_raw > 1


def check_terminal_constants():
    for size in (96, 288, 864, 2592):
        reduced_strength = Fraction(64, size + 32)
        for threshold_integer in range(1, 25):
            threshold = Fraction(threshold_integer, 10)
            inverse_bound = Fraction(size, 1) / threshold
            assert reduced_strength * inverse_bound < Fraction(64, 1) / threshold


def main():
    check_pointwise_states()
    check_rational_laws()
    check_strict_example()
    check_terminal_constants()
    print("overlap chiral quartet mark checks: PASS")


if __name__ == "__main__":
    main()
