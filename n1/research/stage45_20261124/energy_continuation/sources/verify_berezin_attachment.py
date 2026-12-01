#!/usr/bin/env python3
"""Exact finite Berezin replay; no claim of cutoff/volume uniformity.

All six fine coordinates and all six original sources of this finite
algebra are retained. The analytic bounds are proved in the companion
notes, not by this program.
"""
from fractions import Fraction
from pathlib import Path
import json


def add(*values):
    out = {}
    for value in values:
        for key, coefficient in value.items():
            out[key] = out.get(key, Fraction(0)) + coefficient
            if out[key] == 0:
                del out[key]
    return out


def scale(value, coefficient):
    coefficient = Fraction(coefficient)
    return {key: coefficient * number for key, number in value.items()
            if coefficient * number}


def mul(left, right):
    out = {}
    for a, ca in left.items():
        for b, cb in right.items():
            if a & b:
                continue
            inversions = sum((b & ((1 << i) - 1)).bit_count()
                             for i in range(a.bit_length()) if a & (1 << i))
            key = a | b
            value = ca * cb * (-1 if inversions % 2 else 1)
            out[key] = out.get(key, Fraction(0)) + value
            if out[key] == 0:
                del out[key]
    return out


def product(values):
    out = {0: Fraction(1)}
    for value in values:
        out = mul(out, value)
    return out


def exp(value):
    assert value.get(0, 0) == 0
    out = {0: Fraction(1)}
    term = out
    for degree in range(1, 14):
        term = scale(mul(term, value), Fraction(1, degree))
        out = add(out, term)
        if not term:
            return out
    raise AssertionError("Exterior exponential did not terminate")


def integrate(value, coordinates):
    coordinates = sorted(coordinates)
    assert len(coordinates) % 2 == 0
    mask = sum(1 << i for i in coordinates)
    orientation = (-1) ** (len(coordinates) // 2)
    out = {}
    for key, coefficient in value.items():
        if key & mask != mask:
            continue
        remaining = key ^ mask
        crossings = sum((remaining & ((1 << i) - 1)).bit_count()
                        for i in coordinates)
        out[remaining] = (coefficient * orientation
                          * (-1 if crossings % 2 else 1))
    return out


def substitute(value, images):
    out = {}
    for key, coefficient in value.items():
        factors = [images[i] for i in range(12) if key & (1 << i)]
        out = add(out, scale(product(factors), coefficient))
    return out


def inverse(matrix):
    size = len(matrix)
    aug = [[Fraction(v) for v in row]
           + [Fraction(i == j) for j in range(size)]
           for i, row in enumerate(matrix)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if aug[j][i])
        aug[i], aug[pivot] = aug[pivot], aug[i]
        pivot_value = aug[i][i]
        aug[i] = [v / pivot_value for v in aug[i]]
        for j in range(size):
            if j != i:
                value = aug[j][i]
                aug[j] = [a - value * b for a, b in zip(aug[j], aug[i])]
    return [row[size:] for row in aug]


def matrix_product(left, right):
    return [[sum((Fraction(a) * Fraction(b) for a, b in zip(row, column)),
                 Fraction(0))
             for column in zip(*right)] for row in left]


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def quadratic(matrix, variables):
    return add(*(scale(mul(variables[i], variables[j]), -matrix[i][j])
                 for i in range(len(matrix))
                 for j in range(i + 1, len(matrix))))


def linear(sources, variables):
    return add(*(mul(source, variable)
                 for source, variable in zip(sources, variables)))


generators = [{1 << i: Fraction(1)} for i in range(12)]
fine, sources = generators[:6], generators[6:]
good = [[0, 2, 1, 0], [-2, 0, 0, 1],
        [-1, 0, 0, 3], [0, -1, -3, 0]]
cross = [[1, 2], [0, 1], [2, -1], [1, 0]]
good_inverse = inverse(good)
cross_correction = matrix_product(
    transpose(cross), matrix_product(good_inverse, cross))
good_gaussian = exp(quadratic(good, fine[:4]))
good_pfaffian = integrate(good_gaussian, range(4))[0]
assert good_pfaffian == 5
interaction = add(
    scale(product([fine[0], fine[2], fine[4], fine[5]]), Fraction(1, 5)),
    scale(product([fine[1], fine[3], sources[0], sources[4]]), Fraction(2, 7)),
    scale(product(fine), Fraction(1, 11)),
    scale(mul(fine[2], sources[5]), Fraction(3, 13)),
)
complete_interaction = exp(interaction)
records = []

for name, rough_value in [
        ("singular_interior", Fraction(0)),
        ("singular_schur", -cross_correction[0][1]),
        ("nonzero_schur", Fraction(7, 3))]:
    rough = [[0, rough_value], [-rough_value, 0]]
    matrix = [list(map(Fraction, row)) + list(map(Fraction, cross[i]))
              for i, row in enumerate(good)]
    matrix += [[-Fraction(cross[j][i]) for j in range(4)]
               + list(map(Fraction, rough[i])) for i in range(2)]
    whole_gaussian = exp(add(quadratic(matrix, fine), linear(sources, fine)))

    source_contact = {}
    for i in range(4):
        for j in range(4):
            source_contact = add(
                source_contact,
                scale(mul(sources[i], sources[j]),
                      -good_inverse[i][j] / 2))
    schur = [[rough[i][j] + cross_correction[i][j]
              for j in range(2)] for i in range(2)]
    rough_sources = [
        add(sources[i + 4], *(
            scale(sources[l], sum(Fraction(cross[j][i]) * good_inverse[j][l]
                                  for j in range(4)))
            for l in range(4))) for i in range(2)
    ]
    translated = list(generators)
    for i in range(4):
        translated[i] = add(fine[i], *(
            scale(add(sources[j], *(
                scale(fine[d + 4], cross[j][d]) for d in range(2))),
                  -good_inverse[i][j])
            for j in range(4)))
    rough_after_good = exp(add(quadratic(schur, fine[4:]),
                               linear(rough_sources, fine[4:])))

    for with_interaction, polynomial in [
            (False, {0: Fraction(1)}), (True, complete_interaction)]:
        whole = integrate(mul(whole_gaussian, polynomial), range(6))
        rough_first = integrate(
            mul(whole_gaussian, polynomial), (4, 5))
        rough_first = integrate(rough_first, range(4))
        shifted_polynomial = substitute(polynomial, translated)
        good_expectation = scale(
            integrate(mul(good_gaussian, shifted_polynomial), range(4)),
            1 / good_pfaffian)
        schur_result = scale(
            mul(exp(source_contact),
                integrate(mul(rough_after_good, good_expectation), (4, 5))),
            good_pfaffian)
        assert whole == rough_first == schur_result, (name, with_interaction)
        if not with_interaction:
            all_sources = sum(1 << i for i in range(6, 12))
            assert whole[all_sources] == 1
            if name == "singular_schur":
                assert whole.get(0, 0) == 0
                assert whole[(1 << 10) | (1 << 11)] == 5
        records.append({
            "case": name,
            "complete_interaction": with_interaction,
            "nonzero_output_coefficients": len(whole),
            "all_coefficients_agree": True,
        })

certificate = {
    "scope": "Exact finite exterior algebra, not a uniform analytic proof",
    "fine_coordinates": 6,
    "original_sources": 6,
    "good_coordinates": 4,
    "rough_coordinates": 2,
    "good_pfaffian": str(good_pfaffian),
    "higher_interactions": "Complete nilpotent exponential; degrees 2, 4, 6 and odd fine/external parity",
    "cases": records,
    "singular_schur_empty_coefficient": "0",
    "singular_schur_selected_saturated_coefficient": "5",
    "gaussian_fully_saturated_original_source_coefficient": "1",
}
destination = Path(__file__).with_name("berezin_attachment_certificate.json")
destination.write_text(json.dumps(certificate, indent=2) + "\n")
print(json.dumps(certificate, indent=2))
