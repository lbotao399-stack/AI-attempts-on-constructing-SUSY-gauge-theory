#!/usr/bin/env python3
"""Exact checks for the two-loop safe-arc normalization handoff."""

from fractions import Fraction
from itertools import product


def check_constants() -> int:
    checks = 0
    assert Fraction(1, 124) - Fraction(1, 684) == Fraction(35, 5301)
    checks += 1
    assert Fraction(35, 5301) > Fraction(1, 152)
    checks += 1
    assert 152**2 == 23104
    checks += 1
    assert Fraction(1, 124) - Fraction(1, 248) == Fraction(1, 248)
    checks += 1
    assert 248**2 == 61504
    checks += 1
    assert Fraction(1, 375) - Fraction(1, 750) == Fraction(1, 750)
    checks += 1
    for b in range(3, 3000):
        s_b = Fraction(b + 1, 2 * b)
        assert Fraction(1, 2) < s_b <= Fraction(2, 3)
        checks += 1
    return checks


def check_event_arithmetic() -> int:
    """Verify the exact safe-arc union/Markov arithmetic on rational fixtures."""
    checks = 0
    flat_values = [Fraction(1, 124) + Fraction(k, 10_000) for k in range(1, 8)]
    actual_values = [Fraction(k, 1368) for k in range(0, 13)]
    thresholds = [(684, 23104), (248, 61504)]
    for flat, actual, (denominator, coefficient) in product(
        flat_values, actual_values, thresholds
    ):
        displacement = max(flat - actual, Fraction(0))
        if actual < Fraction(1, denominator):
            assert displacement**2 > Fraction(1, coefficient)
        checks += 1

    # If score loss plus the Markov loss is at most 1/750, the inherited
    # 1/375 reference mass leaves at least 1/750.
    for score_numerator in range(0, 101):
        for displacement_numerator in range(0, 101 - score_numerator):
            score_loss = Fraction(score_numerator, 75_000)
            markov_loss = Fraction(displacement_numerator, 75_000)
            assert score_loss + markov_loss <= Fraction(1, 750)
            lower_probability = Fraction(1, 375) - score_loss - markov_loss
            assert lower_probability >= Fraction(1, 750)
            checks += 1
    return checks


def check_product_handoff() -> int:
    """Enumerate exact top-law fixtures for the #749 product implication."""
    checks = 0
    values = [Fraction(k, 8) for k in range(9)]
    probabilities = [Fraction(k, 16) for k in range(17)]
    for representative_count in range(1, 6):
        for threshold_denominator in (248, 684):
            threshold = Fraction(1, threshold_denominator**2)
            for good_probability in probabilities:
                # A two-atom fixture: every representative is at threshold
                # on the good atom and zero on the bad atom.
                expectation = good_probability * threshold**representative_count
                if good_probability:
                    quotient = Fraction(1, 1) / expectation
                    bound = Fraction(1, 1) / (
                        good_probability * threshold**representative_count
                    )
                    assert quotient == bound
                checks += 1

            # General finite fixtures.  Each tuple is a list of Kramers
            # representatives; the pointwise product is at least g_*^M.
            for tuple_values in product(values, repeat=representative_count):
                g_min = min(tuple_values)
                product_value = Fraction(1, 1)
                for value in tuple_values:
                    product_value *= value
                assert product_value >= g_min**representative_count
                checks += 1
    return checks


def check_scalar_replacement() -> int:
    """Check that replacing displacement variance by its scalar budget weakens safely."""
    checks = 0
    for displacement_numerator in range(0, 128):
        displacement = Fraction(displacement_numerator, 100_000)
        for extra_numerator in range(0, 64):
            scalar_budget = displacement + Fraction(extra_numerator, 100_000)
            assert displacement <= scalar_budget
            for coefficient in (23104, 61504):
                assert coefficient * displacement <= coefficient * scalar_budget
                checks += 1
    return checks


def main() -> None:
    checks = 0
    checks += check_constants()
    checks += check_event_arithmetic()
    checks += check_product_handoff()
    checks += check_scalar_replacement()
    assert Fraction(1, 750) * Fraction(1, 248 ** (2 * 3)) > 0
    checks += 1
    print(f"PASS {checks}")


if __name__ == "__main__":
    main()
