"""Exact finite checks of the backward vacuum lower envelope and prediction."""

from fractions import Fraction
from itertools import product
from math import prod


def backward(values, reduced_square):
    return prod(reduced_square + (1 - reduced_square) * value for value in values)


def positive(value):
    return max(Fraction(0), value)


def fieldwise_checks():
    checks = 0
    grid = (Fraction(0), Fraction(1, 10**10), Fraction(2, 7), Fraction(1, 2), Fraction(1))
    for number in range(1, 7):
        for values in product(grid, repeat=number):
            for reduced_square in (Fraction(1, 101), Fraction(1, 2), Fraction(49, 50)):
                weight = backward(values, reduced_square)
                lower = positive(weight - reduced_square) / (1 - reduced_square)
                vacuum = prod(values)
                assert 0 <= lower <= vacuum <= min(values)
                assert vacuum - lower <= reduced_square
                checks += 2
                if number == 1 or values.count(1) == number - 1:
                    assert lower == vacuum
                    checks += 1
    return checks


def conditional_mean(values, weights, labels):
    return tuple(
        sum(weight * value for value, weight, label in zip(values, weights, labels) if label == here)
        / sum(weight for weight, label in zip(weights, labels) if label == here)
        for here in labels
    )


def mixed_and_conditional_checks():
    checks = 0
    spectral_states = ((1, 1), (Fraction(2, 3), 1), (0, 0), (0, Fraction(1, 3)))
    finer_labels = (0, 1, 2, 2)
    coarse_labels = (0, 0, 1, 1)
    for counts in product(range(1, 7), repeat=4):
        probabilities = tuple(Fraction(count, sum(counts)) for count in counts)
        vacuum = sum(probability * prod(state) for probability, state in zip(probabilities, spectral_states))
        normalization = 1 / vacuum
        for reduced_square in (Fraction(1, 20), Fraction(1, 2), Fraction(4, 5)):
            weights = tuple(backward(state, reduced_square) for state in spectral_states)
            finer_means = conditional_mean(weights, probabilities, finer_labels)
            coarse_means = conditional_mean(weights, probabilities, coarse_labels)
            predictors = (Fraction(9, 10), Fraction(9, 10), Fraction(1, 10), Fraction(1, 10))
            for event in ((1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)):
                restricted = tuple(probability * kept for probability, kept in zip(probabilities, event))
                total = sum(w * (value - guess)**2 for w, value, guess in zip(restricted, weights, predictors))
                finer = sum(w * (value - mean)**2 for w, value, mean in zip(restricted, weights, finer_means))
                discarded = sum(w * (fine - coarse)**2 for w, fine, coarse in zip(restricted, finer_means, coarse_means))
                bias = sum(w * (mean - guess)**2 for w, mean, guess in zip(restricted, coarse_means, predictors))
                assert total == finer + discarded + bias
                actual = sum(w * positive(value - reduced_square) for w, value in zip(restricted, weights))
                predicted = sum(w * positive(guess - reduced_square) for w, guess in zip(restricted, predictors))
                assert positive(predicted - actual)**2 <= sum(restricted) * total
                error = normalization * total
                assert positive(predicted * normalization - (1 - reduced_square))**2 <= sum(restricted) * error * normalization
                checks += 3
            epsilon = sum(
                probability * positive(value - reduced_square) / (1 - reduced_square)
                for probability, value in zip(probabilities, weights)
            )
            good_probability = sum(
                probability for probability, state in zip(probabilities, spectral_states) if min(state) > epsilon / 2
            )
            assert 0 < epsilon <= vacuum
            assert good_probability >= epsilon / (2 - epsilon)
            checks += 2
    assert Fraction(1, 4) + Fraction(3, 4) * Fraction(1, 4) == Fraction(7, 16)
    assert Fraction(7, 16) < Fraction(1, 2)
    return checks + 2


if __name__ == "__main__":
    print(f"PASS {fieldwise_checks() + mixed_and_conditional_checks()} exact checks")
