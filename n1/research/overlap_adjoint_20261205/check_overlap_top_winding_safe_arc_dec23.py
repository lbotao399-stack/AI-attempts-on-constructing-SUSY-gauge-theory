"""Exact finite checks for the fixed-grid winding and normalization argument."""

from fractions import Fraction
from itertools import product
from math import prod


def entropy_factorization():
    # Equal-sign cross terms must cancel even for arbitrary interacting
    # line weights, including zeros. Exponentiate the unnormalized log
    # identities with integer powers to keep the calculation exact.
    checks = 0
    states = tuple(product(range(2), repeat=2))
    for counts in product(range(5), repeat=4):
        total = sum(counts)
        if not total:
            continue
        marginals = tuple(
            tuple(sum(c for c, state in zip(counts, states) if state[line] == choice) for choice in range(2))
            for line in range(2)
        )
        for ref in ((1, 1), (1, 3), (2, 1)):
            reference = tuple(Fraction(c, sum(ref)) for c in ref)
            joint_cost = prod(
                (Fraction(c, total) / prod(reference[s] for s in state))**c
                for c, state in zip(counts, states) if c
            )
            marginal_cost = prod(
                (Fraction(c, total) / reference[value])**c
                for marginal in marginals
                for value, c in enumerate(marginal) if c
            )
            joint_to_marginals = prod(
                Fraction(c * total, marginals[0][state[0]] * marginals[1][state[1]])**c
                for c, state in zip(counts, states) if c
            )
            assert joint_cost == marginal_cost * joint_to_marginals
            assert joint_to_marginals >= 1
            checks += 2
    return checks


def cyclic_starts():
    checks = 0
    for period in range(12, 50, 2):
        for length in range(4, period // 2 + 1):
            incident = tuple(
                sum(
                    any((start + step) % period in (face, (face + 1) % period) for step in range(length - 1))
                    for start in range(period)
                )
                for face in range(period)
            )
            assert max(incident) <= 2 * length
            for start, root_parity in product(range(period), range(2)):
                assert sum((start + step) % 2 == root_parity for step in range(length - 1)) >= Fraction(length - 2, 2)
                checks += 1
    return checks


def gap_and_pressure_stress():
    checks = 0
    threshold = Fraction(1, 248)
    flat_gap = Fraction(1, 120)
    for error in (Fraction(0), Fraction(1, 500), Fraction(1, 48)):
        assert Fraction(3, 8) - (Fraction(1, 3) + error) >= Fraction(1, 48)
        checks += 1
    for good, bad in product(range(1, 51), repeat=2):
        normalization = Fraction(good + bad, good)
        probability_good = Fraction(good, good + bad)
        probability_bad = 1 - probability_good
        for bad_gap in (0, threshold / 7, threshold):
            # An exactly independent safe-arc label does not control
            # the response. The zero mode is allowed positive top mass.
            safe_and_bad = probability_bad / 3
            displacement = safe_and_bad * (flat_gap - bad_gap)**2
            assert displacement >= safe_and_bad * threshold**2
            assert probability_good >= Fraction(1, 3) - displacement / threshold**2
            good_mass = normalization * probability_good
            assert good_mass <= threshold**-2
            assert normalization <= 4 * (threshold**-2 + normalization * displacement / threshold**2)
            checks += 4
    return checks


if __name__ == "__main__":
    print(f"PASS {entropy_factorization() + cyclic_starts() + gap_and_pressure_stress()} exact checks")
