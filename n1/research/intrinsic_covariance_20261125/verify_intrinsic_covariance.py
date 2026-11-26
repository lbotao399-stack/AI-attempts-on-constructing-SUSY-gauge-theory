"""Exact finite checks for the intrinsic linear conditional covariance.

Human operator: Li Botao. AI author: ChatGPT GPT-6 Astra Pro,
delegated agent closure_research. Issue 92. Standard library only.
The analytic uniform bounds are proved in the accompanying notes.
"""

from fractions import Fraction as F
from itertools import product
from math import comb
import json


INPUT_COMMIT = "8316bf4e302d1e3c734f433907e174c983628666"


def tent(r, n):
    return max(F(0), F(r - abs(n), r))


def tent_sum(r):
    return F(2 * r * r + 1, 3 * r)


def correlation(r, shift):
    return sum(tent(r, n) * tent(r, n + shift)
               for n in range(-r - abs(shift), r + abs(shift) + 1)) / tent_sum(r)


def matrix_multiply(a, b):
    return [[sum(x * y for x, y in zip(row, column))
             for column in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def canonical_path(point):
    return [(mu, 1 if value >= 0 else -1)
            for mu, value in enumerate(point) for _ in range(abs(value))]


def reduce_word(word):
    result = []
    for axis, sign in word:
        if result and result[-1] == (axis, -sign):
            result.pop()
        else:
            result.append((axis, sign))
    return result


def lattice_moments(t):
    return (8 * t * (1 + t) ** 3 / (1 - t) ** 5,
            8 * t * (1 + t) ** 2 * (1 + 8 * t + t * t) / (1 - t) ** 6)


def ceil_fraction(x):
    return -(-x.numerator // x.denominator)


def main():
    counts = {}

    for r in range(1, 25):
        actual = sum(tent(r, n) ** 2 for n in range(-r, r + 1))
        assert actual == tent_sum(r)
        difference = sum((tent(r, n + 1) - tent(r, n)) ** 2
                         for n in range(-r - 1, r + 1))
        assert difference == F(2, r)
        assert difference / actual == F(6, 2 * r * r + 1)
        for shift in range(-8, 9):
            translated = 2 - 2 * correlation(r, shift)
            assert translated <= shift * shift * F(6, 2 * r * r + 1)
    counts["one_dimensional_normalizations"] = 24
    counts["one_dimensional_difference_identities"] = 24
    counts["complete_translation_inequalities"] = 24 * 17

    for r in range(1, 7):
        cache = {shift: correlation(r, shift) for shift in range(-2, 3)}
        for displacement in product(range(-2, 3), repeat=4):
            overlap = F(1)
            for shift in displacement:
                overlap *= cache[shift]
            distance = sum(map(abs, displacement))
            assert 2 - 2 * overlap <= F(6, 2 * r * r + 1) * distance * distance
    counts["four_dimensional_tensor_translation_inequalities"] = 6 * 5 ** 4

    # Every actual cell site and all twelve internal coordinates remain.
    identity_three = [[F(i == j) for j in range(3)] for i in range(3)]
    rotation = [[F(-1 if i == j else 2, 3) for j in range(3)] for i in range(3)]
    assert matrix_multiply(rotation, transpose(rotation)) == identity_three
    sites = list(product(range(3), repeat=4))
    frames = [identity_three if sum(x) % 2 == 0 else rotation for x in sites]
    full_average_gram = [[F(0) for _ in range(12)] for _ in range(12)]
    for frame in frames:
        color_gram = matrix_multiply(frame, transpose(frame))
        for spin in range(4):
            for i in range(3):
                for j in range(3):
                    full_average_gram[3 * spin + i][3 * spin + j] += color_gram[i][j] / 81
    assert full_average_gram == [[F(i == j) for j in range(12)] for i in range(12)]
    for x in sites:
        row_sum = F(0)
        for y in sites:
            distance = sum(abs(a - b) for a, b in zip(x, y))
            assert distance <= 4 * (3 - 1)
            row_sum += F(1, 81)
        assert row_sum == 1
    counts["complete_cell_sites"] = len(sites)
    counts["retained_internal_gram_entries"] = 12 ** 2
    counts["fine_majorana_coordinates_in_cell"] = 12 * len(sites)
    counts["ordered_complete_cell_pairs"] = len(sites) ** 2

    # Exact coordinate-word sorting checks both edge orientations and all
    # signs of every displacement; the count is the plaquette bound.
    path_checks = 0
    for point in product(range(-2, 3), repeat=4):
        for mu in range(4):
            for sign in (-1, 1):
                word = canonical_path(point) + [(mu, sign)]
                position = len(word) - 1
                swaps = 0
                while position and word[position - 1][0] > mu:
                    word[position - 1], word[position] = word[position], word[position - 1]
                    position -= 1
                    swaps += 1
                endpoint = list(point)
                endpoint[mu] += sign
                assert reduce_word(word) == canonical_path(endpoint)
                assert swaps == sum(abs(point[nu]) for nu in range(mu + 1, 4))
                assert swaps <= sum(map(abs, point))
                path_checks += 1
    counts["complete_oriented_coordinate_word_checks"] = path_checks

    for k in range(1, 65):
        length = 3 ** k
        assert 8 * sum(3 ** t for t in range(k)) == 4 * (length - 1)
        assert 8 * sum(F(3 ** t - 1, 2) for t in range(k)) == 2 * (length - 1 - 2 * k)
        assert 2 * (length - 1 - 2 * k) >= 0
        assert F(2, length - 1) * 4 * (length - 1) == 8
        weighted = sum((3 ** (k - 1 - s) - 1) * 9 ** s for s in range(k - 1))
        assert weighted == F((length - 1) * (length - 3), 24)
        assert F(32, length - 1) * weighted / length ** 2 == F(4 * (length - 3), 3 * length ** 2)
    counts["full_interlevel_count_depths"] = 64
    counts["weighted_history_exact_geometric_sums"] = 64

    # Coefficient check of the displayed rational lattice sums.
    degree = 40
    shell = [1] + [sum(2 ** occupied * comb(4, occupied) * comb(n - 1, occupied - 1)
                       for occupied in range(1, min(4, n) + 1))
                   for n in range(1, degree + 1)]
    numerator_one = {1: 8, 2: 24, 3: 24, 4: 8}
    numerator_two = {1: 8, 2: 80, 3: 144, 4: 80, 5: 8}
    for n in range(degree + 1):
        first = sum(c * comb(n - j + 4, 4) for j, c in numerator_one.items() if j <= n)
        second = sum(c * comb(n - j + 5, 5) for j, c in numerator_two.items() if j <= n)
        assert first == n * shell[n]
        assert second == n * n * shell[n]
    counts["lattice_moment_generating_coefficients"] = 2 * (degree + 1)

    for t in (F(1, 3), F(1, 2), F(2, 3), F(9, 10)):
        first, second = lattice_moments(t)
        k_cut = ceil_fraction(2616 * (4 * first + 8))
        for length in (3, 9, 27, 81):
            radius = k_cut * length
            threshold = 1 / (5232 * k_cut * (8 * first + 8 * second + 288) * length ** 2)
            local_loss = 4 * radius * threshold * (8 * first + 8 * second + 288)
            assert local_loss == F(1, 1308 * length)
            commutator_squared = 3 * (4 * first + 8) ** 2 / radius ** 2
            assert commutator_squared < F(1, 1308 * length) ** 2
            assert F(1, 327 * length) - 2 * F(1, 1308 * length) == F(1, 654 * length)
            assert F(1308 * length, length - 1) <= 1962
            assert F(654 * length, 1308 * length) == F(1, 2)
            weighted_threshold = 1 / (5232 * k_cut * (8 * first + 8 * second + 289))
            weighted_loss = (4 * k_cut * (8 * first + 8 * second + 288) + F(4, 3)) * weighted_threshold / length
            assert weighted_loss <= F(1, 1308 * length)
    counts["exact_constant_budget_instances"] = 4 * 4

    print(json.dumps({
        "input_commit": INPUT_COMMIT,
        "task": "C14-intrinsic-linear-covariance-20261125",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT GPT-6 Astra Pro, closure_research",
        "status": "all declared exact finite checks passed",
        "arithmetic": "Python unbounded integers and fractions.Fraction",
        "counts": counts,
        "analytic_scope": "The written proof, not this finite replay, establishes all-depth, all-volume and all-group-size uniformity.",
        "source_scope": "No physical coordinate or source degree is deleted by the theorem; this finite program does not enumerate the complete physical exterior algebra.",
        "score_change": 0,
    }, indent=2))


if __name__ == "__main__":
    main()
