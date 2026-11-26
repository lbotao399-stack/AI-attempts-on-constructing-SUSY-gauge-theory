#!/usr/bin/env python3
"""Exact auxiliary checks for the complete canonical curvature theorem.

Every Fourier mode and every source label of the stated finite controls is
retained. These controls do not evaluate the interacting Wilson integral or
certify a critical mass. Only the Python standard library is used.
"""

from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
PROOF = HERE / "complete_canonical_curvature_bound.md"
CERTIFICATE = HERE / "complete_canonical_curvature_certificate.json"
SOURCE_DIGEST = sha256()
COUNTS = {
    "complete_fourier_momenta": 0,
    "fourier_green_sums": 0,
    "small_period_rational_bounds": 0,
    "source_labels_across_families_and_centers": 0,
    "independent_exponential_pfaffian_coefficients": 0,
    "pointwise_paired_source_bounds": 0,
    "canonical_radius_two_bounds": 0,
    "complete_mass_coefficient_bounds": 0,
    "beyond_source_saturation_zero_coefficients": 0,
    "odd_source_zero_coefficients": 0,
    "partition_mass_coefficients": 0,
    "signed_integrated_value_bounds": 0,
    "signed_integrated_derivative_bounds": 0,
    "curvature_second_moment_bounds": 0,
    "full_external_contact_coefficients": 0,
    "full_external_contact_derivative_coefficients": 0,
}


def record(*values):
    SOURCE_DIGEST.update(("|".join(map(str, values)) + "\n").encode("ascii"))


class Field:
    """A rational number field, represented in its full power basis."""

    def __init__(self, modulus):
        self.modulus = tuple(map(F, modulus))
        self.degree = len(self.modulus) - 1
        assert self.modulus[-1] == 1
        self.zero = (F(0),) * self.degree
        self.one = self.scalar(1)

    def scalar(self, value):
        return (F(value),) + (F(0),) * (self.degree - 1)

    def element(self, *coefficients):
        assert len(coefficients) <= self.degree
        return tuple(map(F, coefficients)) + (F(0),) * (
            self.degree - len(coefficients)
        )

    def add(self, left, right):
        return tuple(a + b for a, b in zip(left, right))

    def scale(self, value, scalar):
        return tuple(F(scalar) * a for a in value)

    def multiply(self, left, right):
        coefficients = [F(0)] * (2 * self.degree - 1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                coefficients[i + j] += a * b
        for power in range(len(coefficients) - 1, self.degree - 1, -1):
            leading = coefficients[power]
            for j in range(self.degree):
                coefficients[power - self.degree + j] -= (
                    leading * self.modulus[j]
                )
        return tuple(coefficients[: self.degree])

    @lru_cache(maxsize=None)
    def inverse(self, value):
        assert value != self.zero
        columns = []
        for column in range(self.degree):
            basis = tuple(F(i == column) for i in range(self.degree))
            columns.append(self.multiply(value, basis))
        matrix = [
            [columns[j][i] for j in range(self.degree)]
            + [F(i == 0)]
            for i in range(self.degree)
        ]
        for column in range(self.degree):
            pivot = next(
                row for row in range(column, self.degree)
                if matrix[row][column]
            )
            matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
            divisor = matrix[column][column]
            matrix[column] = [a / divisor for a in matrix[column]]
            for row in range(self.degree):
                if row != column:
                    multiple = matrix[row][column]
                    matrix[row] = [
                        a - multiple * b
                        for a, b in zip(matrix[row], matrix[column])
                    ]
        result = tuple(matrix[i][-1] for i in range(self.degree))
        assert self.multiply(value, result) == self.one
        return result

    def rational(self, value):
        assert all(a == 0 for a in value[1:]), value
        return value[0]


def exact_fourier_checks():
    rational = Field((0, 1))
    sqrt_two = Field((-2, 0, 1))
    sqrt_three = Field((-3, 0, 1))
    sqrt_five = Field((-5, 0, 1))
    seventh = Field((-1, -2, 1, 1))
    specifications = {
        3: (rational, [((1,), 1), ((F(-1, 2),), 2)]),
        4: (rational, [((1,), 1), ((0,), 2), ((-1,), 1)]),
        5: (sqrt_five, [
            ((1,), 1), ((F(-1, 4), F(1, 4)), 2),
            ((F(-1, 4), F(-1, 4)), 2),
        ]),
        6: (rational, [
            ((1,), 1), ((F(1, 2),), 2),
            ((F(-1, 2),), 2), ((-1,), 1),
        ]),
        7: (seventh, [
            ((1,), 1), ((0, F(1, 2)), 2),
            ((-1, 0, F(1, 2)), 2),
            ((F(1, 2), F(-1, 2), F(-1, 2)), 2),
        ]),
        8: (sqrt_two, [
            ((1,), 1), ((0, F(1, 2)), 2), ((0,), 2),
            ((0, F(-1, 2)), 2), ((-1,), 1),
        ]),
        12: (sqrt_three, [
            ((1,), 1), ((0, F(1, 2)), 2),
            ((F(1, 2),), 2), ((0,), 2),
            ((F(-1, 2),), 2), ((0, F(-1, 2)), 2), ((-1,), 1),
        ]),
    }
    results = []
    for period, (field, raw_groups) in specifications.items():
        volume = period**4
        groups = [(field.element(*value), count) for value, count in raw_groups]
        assert sum(count for _, count in groups) == period
        sums = [field.zero, field.zero, field.zero]
        count = zero_count = 0
        for coordinates in product(groups, repeat=4):
            dispersion = field.scalar(4)
            multiplicity = 1
            for cosine, number in coordinates:
                dispersion = field.add(dispersion, field.scale(cosine, -1))
                multiplicity *= number
            count += multiplicity
            if dispersion == field.zero:
                zero_count += multiplicity
            else:
                sums[0] = field.add(
                    sums[0], field.scale(field.inverse(dispersion), multiplicity)
                )
            for index, mass in ((1, F(64, volume)), (2, F(2, volume))):
                denominator = field.add(dispersion, field.scalar(mass))
                sums[index] = field.add(
                    sums[index],
                    field.scale(field.inverse(denominator), multiplicity),
                )
        assert count == volume and zero_count == 1
        values = [field.rational(value) / volume for value in sums]
        assert values[0] <= F(505, 384)
        assert values[1] <= F(511, 384)
        assert values[2] <= F(697, 384)
        assert F(1, volume) / F(64, volume) == F(1, 64)
        assert F(1, volume) / F(2, volume) == F(1, 2)
        COUNTS["complete_fourier_momenta"] += count
        COUNTS["fourier_green_sums"] += 3
        results.append({
            "period": period,
            "all_momenta": count,
            "nonzero_green": str(values[0]),
            "full_green_mass_64_over_volume": str(values[1]),
            "full_green_mass_2_over_volume": str(values[2]),
        })
        record("fourier", period, *values)
    small_bounds = []
    for period, denominator, expected in (
        (3, 8, F(13, 27)), (4, 8, F(381, 512)),
        (5, 8, F(16, 15)), (6, 18, F(5015, 7776)),
        (7, 18, F(124, 147)),
    ):
        bound = sum(
            F(comb(4, j) * (period - 1)**j, j) for j in range(1, 5)
        ) / (denominator * period**2)
        assert bound == expected and bound < F(505, 384)
        COUNTS["small_period_rational_bounds"] += 1
        small_bounds.append({"period": period, "bound": str(bound)})
    return results, small_bounds


def polynomial_trim(polynomial):
    polynomial = list(polynomial)
    while len(polynomial) > 1 and not polynomial[-1]:
        polynomial.pop()
    return tuple(polynomial)


ZERO = (F(0),)
ONE = (F(1),)


def polynomial_add(left, right):
    result = [F(0)] * max(len(left), len(right))
    for index, value in enumerate(left):
        result[index] += value
    for index, value in enumerate(right):
        result[index] += value
    return polynomial_trim(result)


def polynomial_scale(polynomial, scalar):
    return polynomial_trim([scalar * value for value in polynomial])


def polynomial_multiply(left, right):
    if left == ZERO or right == ZERO:
        return ZERO
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, value in enumerate(left):
        for j, other in enumerate(right):
            result[i + j] += value * other
    return polynomial_trim(result)


def polynomial_at(polynomial, mass):
    result = F(0)
    for value in reversed(polynomial):
        result = result * mass + value
    return result


def polynomial_taylor(polynomial, mass):
    return tuple(
        sum(
            (polynomial[j] * comb(j, order) * mass**(j - order)
             for j in range(order, len(polynomial))), F(0)
        ) for order in range(7)
    )


def wedge_sign(left, right):
    assert left & right == 0
    inversions = 0
    while left:
        bit = left & -left
        inversions += (right & (bit - 1)).bit_count()
        left ^= bit
    return -1 if inversions % 2 else 1


def matrix_product(left, right):
    return [
        [sum((left[i][k] * right[k][j] for k in range(12)), F(0))
         for j in range(12)]
        for i in range(12)
    ]


def complete_skew_family(name, shift, include_first):
    """Full 12-generator affine skew form with noncommuting Hermitian part."""
    kinetic = tuple(shift + F(i, 7) for i in range(6)) * 2
    first = 0 if include_first else 1
    x = [[F(0) for _ in range(6)] for _ in range(6)]
    y = [[F(0) for _ in range(6)] for _ in range(6)]
    for index in range(first, 5):
        x[index][index + 1] = F(1, 50)
        x[index + 1][index] = F(-1, 50)
    for index in range(first, 4):
        y[index][index + 2] = F(1, 60)
        y[index + 2][index] = F(-1, 60)
    hopping = [[F(0) for _ in range(12)] for _ in range(12)]
    charge = [[F(0) for _ in range(12)] for _ in range(12)]
    for i in range(6):
        charge[i][i + 6] = 1
        charge[i + 6][i] = -1
        for j in range(6):
            hopping[i][j] = x[i][j]
            hopping[i][j + 6] = y[i][j]
            hopping[i + 6][j] = y[i][j]
            hopping[i + 6][j + 6] = -x[i][j]
    assert any(
        (kinetic[i] - kinetic[j]) * hopping[i][j]
        for i in range(12) for j in range(12)
    )
    assert all(
        hopping[i][j] == -hopping[j][i]
        for i in range(12) for j in range(12)
    )
    dirac = [
        [hopping[i][j] + (kinetic[i] if i == j else 0) for j in range(12)]
        for i in range(12)
    ]
    skew = matrix_product(charge, dirac)
    assert all(
        skew[i][j] == -skew[j][i]
        for i in range(12) for j in range(12)
    )
    affine = [
        [polynomial_trim((skew[i][j], F(charge[i][j]))) for j in range(12)]
        for i in range(12)
    ]

    # Exact product of EVERY nonzero quadratic exponential. Each pair squares
    # to zero, and all even factors commute. No degree cutoff is applied.
    exponential = {0: ONE}
    for i in range(12):
        for j in range(i + 1, 12):
            if affine[i][j] == ZERO:
                continue
            pair = (1 << i) | (1 << j)
            factor = polynomial_scale(affine[i][j], -1)
            additions = {}
            for mask, coefficient in exponential.items():
                if mask & pair:
                    continue
                value = polynomial_scale(
                    polynomial_multiply(coefficient, factor),
                    wedge_sign(mask, pair),
                )
                additions[mask | pair] = polynomial_add(
                    additions.get(mask | pair, ZERO), value
                )
            for mask, coefficient in additions.items():
                exponential[mask] = polynomial_add(
                    exponential.get(mask, ZERO), coefficient
                )

    @lru_cache(maxsize=None)
    def pfaffian(mask):
        if not mask:
            return ONE
        first_bit = mask & -mask
        first_index = first_bit.bit_length() - 1
        remaining = mask ^ first_bit
        result = ZERO
        sign = 1
        while remaining:
            bit = remaining & -remaining
            other_index = bit.bit_length() - 1
            result = polynomial_add(
                result,
                polynomial_scale(
                    polynomial_multiply(
                        affine[first_index][other_index],
                        pfaffian(mask ^ first_bit ^ bit),
                    ), sign
                ),
            )
            sign = -sign
            remaining ^= bit
        return result

    sources = []
    full = (1 << 12) - 1
    for insertion in range(1 << 12):
        complement = full ^ insertion
        if insertion.bit_count() % 2:
            expected = ZERO
        else:
            expected = polynomial_scale(
                pfaffian(complement),
                (-1)**(complement.bit_count() // 2),
            )
        actual = exponential.get(complement, ZERO)
        assert actual == expected
        # Pf(C)=-1, with the same orientation for every family and mass.
        source = polynomial_scale(actual, -wedge_sign(insertion, complement))
        sources.append(source)
        for order in range(7):
            first_value = actual[order] if order < len(actual) else F(0)
            second_value = expected[order] if order < len(expected) else F(0)
            assert first_value == second_value
            COUNTS["independent_exponential_pfaffian_coefficients"] += 1
            record(name, insertion, order, first_value)
    assert sources[full] == (F(-1),)
    assert len(sources[0]) == 7 and sources[0][-1] == 1
    if not include_first:
        assert sources[0][0] == 0
        assert any(sources[insertion][0] for insertion in range(1, 1 << 12))
    return {"name": name, "kinetic": kinetic, "sources": sources}


def full_majorana_checks():
    families = [
        complete_skew_family("signed_kernel", F(0), False),
        complete_skew_family("positive_mixed", F(2), True),
    ]
    centers = (F(-1, 10), F(0), F(1, 10))
    paired_constant = F(511, 128)
    results = []
    for family in families:
        for mass in centers:
            comparison = abs(mass) + F(9, 16)
            displacement = comparison - mass
            paired_ratio = 1 + displacement / comparison
            assert 0 <= displacement <= 2 * comparison
            assert paired_ratio / comparison <= F(32, 9) < paired_constant < 4
            comparison_pfaffian = polynomial_at(family["sources"][0], comparison)
            assert comparison_pfaffian > 0
            coefficients = []
            for insertion, polynomial in enumerate(family["sources"]):
                degree = insertion.bit_count()
                shifted = polynomial_taylor(polynomial, mass)
                coefficients.append(shifted)
                COUNTS["source_labels_across_families_and_centers"] += 1
                if degree % 2:
                    assert all(value == 0 for value in shifted)
                    COUNTS["odd_source_zero_coefficients"] += 7
                    continue
                pairs = degree // 2
                row_product = F(1)
                for index in range(12):
                    if insertion & (1 << index):
                        row_product /= family["kinetic"][index] + comparison
                assert shifted[0]**2 <= (
                    comparison_pfaffian**2 * paired_ratio**(2 * pairs)
                    * row_product
                )
                COUNTS["pointwise_paired_source_bounds"] += 1
                assert abs(shifted[0]) <= comparison_pfaffian * paired_constant**pairs
                assert abs(shifted[0]) <= comparison_pfaffian * 2**degree
                COUNTS["canonical_radius_two_bounds"] += 2
                for order, value in enumerate(shifted):
                    assert abs(value) <= (
                        comparison_pfaffian * comb(6, order)
                        * paired_constant**(pairs + order)
                    )
                    COUNTS["complete_mass_coefficient_bounds"] += 1
                    if order > 6 - pairs:
                        assert value == 0
                        COUNTS["beyond_source_saturation_zero_coefficients"] += 1
                    record("mass", family["name"], mass, insertion, order, value)
            physical_vacuum = coefficients[0][0]
            if family["name"] == "signed_kernel":
                assert (physical_vacuum > 0) - (physical_vacuum < 0) == (
                    (mass > 0) - (mass < 0)
                )
            else:
                assert physical_vacuum > 0
            results.append({
                "family": family["name"],
                "mass": str(mass),
                "auxiliary_comparison_mass": str(comparison),
                "vacuum_pfaffian": str(physical_vacuum),
                "comparison_pfaffian": str(comparison_pfaffian),
                "saturated_coefficient": str(coefficients[-1][0]),
            })
    return families, centers, results


def normalized_coefficients(families, mass, row_factors):
    """Complete signed two-fiber integral, retaining every source label."""
    weights = (F(1, 4), F(3, 4))
    vacuum = [
        polynomial_taylor(family["sources"][0], mass) for family in families
    ]
    partition = tuple(
        sum((weight * item[order] for weight, item in zip(weights, vacuum)), F(0))
        for order in range(7)
    )
    assert partition[0] > 0
    values, derivatives = [], []
    for insertion in range(1 << 12):
        coefficients = [
            polynomial_taylor(family["sources"][insertion], mass)
            for family in families
        ]
        numerator = tuple(
            sum(
                (weight * row_factor * item[order]
                 for weight, row_factor, item in zip(weights, row_factors, coefficients)),
                F(0),
            ) for order in range(2)
        )
        values.append(numerator[0] / partition[0])
        derivatives.append(
            (numerator[1] * partition[0] - numerator[0] * partition[1])
            / partition[0]**2
        )
    return partition, values, derivatives


def signed_curvature_and_contact_checks(families, centers):
    paired_constant = F(511, 128)
    weights = (F(1, 4), F(3, 4))
    summaries = []
    for mass in centers:
        comparison = abs(mass) + F(9, 16)
        comparison_pfaffians = [
            polynomial_at(family["sources"][0], comparison) for family in families
        ]
        comparison_partition = sum(
            weight * value for weight, value in zip(weights, comparison_pfaffians)
        )
        partition, source_values, source_derivatives = normalized_coefficients(
            families, mass, (F(1), F(1))
        )
        ratio = comparison_partition / partition[0]
        for order, value in enumerate(partition):
            assert abs(value) <= partition[0] * F(comb(6, order)) / (1 + mass)**order
            COUNTS["partition_mass_coefficients"] += 1
        assert 0 <= partition[1] / partition[0] <= 6 / (1 + mass)
        assert (1 + F(1, 48))**6 < F(8, 7)
        derivative_constant = 6 * (paired_constant + 1 / (1 + mass))
        for coupling in (F(1, 8), F(1, 16)):
            # Each is an exact compact quaternion leaf. Repeating its four
            # leaves gives the clover magnitude 4t/(1+t^2).
            leaf_parameters = (coupling / 4, coupling / 2)
            curvatures = []
            for parameter in leaf_parameters:
                scalar = (1 - parameter**2) / (1 + parameter**2)
                vector = 2 * parameter / (1 + parameter**2)
                assert scalar**2 + vector**2 == 1
                clover = 2 * vector
                assert clover**2 <= 8 * (1 - scalar)
                assert clover <= 2 * coupling
                curvatures.append(clover)
            for left, right in ((curvatures, curvatures), (curvatures, curvatures[::-1])):
                second_moment = sum(
                    weight * value * abs(first * second)
                    for weight, value, first, second
                    in zip(weights, comparison_pfaffians, left, right)
                ) / comparison_partition
                assert second_moment <= 4 * coupling**2
                COUNTS["curvature_second_moment_bounds"] += 1
                # The spectator has both signs and depends on the complete
                # auxiliary gauge fiber; it is not factorized in the integral.
                row_factors = tuple(
                    spectator * first * second
                    for spectator, first, second in zip((1, -1), left, right)
                )
                _, values, derivatives = normalized_coefficients(
                    families, mass, row_factors
                )
                for insertion in range(1 << 12):
                    degree = insertion.bit_count()
                    bound = ratio * 4 * coupling**2 * 2**degree
                    assert abs(values[insertion]) <= bound
                    assert abs(derivatives[insertion]) <= bound * derivative_constant
                    COUNTS["signed_integrated_value_bounds"] += 1
                    COUNTS["signed_integrated_derivative_bounds"] += 1
                    record("curvature", mass, coupling, insertion,
                           values[insertion], derivatives[insertion])

            # Complete twelve-tag source polynomial, including saturation.
            # exp(sum eta_i lambda_i) contributes the exact ordering sign below.
            generating = [
                value * (-1)**(mask.bit_count() * (mask.bit_count() - 1) // 2)
                for mask, value in enumerate(source_values)
            ]
            generating_derivative = [
                value * (-1)**(mask.bit_count() * (mask.bit_count() - 1) // 2)
                for mask, value in enumerate(source_derivatives)
            ]
            assert generating[0] == 1 and generating_derivative[0] == 0
            source_radius = 1 / coupling
            complete_norm = sum(
                abs(value) * source_radius**mask.bit_count()
                for mask, value in enumerate(generating)
            )
            complete_derivative_norm = sum(
                abs(value) * source_radius**mask.bit_count()
                for mask, value in enumerate(generating_derivative)
            )
            for coefficient in (F(1, 100), coupling**2 / 100):
                # The first contact has no g^2. The second has a fixed norm
                # budget 1/100 at radius 1/g and therefore retains g^2.
                contact_norm = abs(coefficient) * source_radius**2
                product_values = list(generating)
                product_derivatives = list(generating_derivative)
                for mask in range(1 << 12):
                    if mask & 3:
                        continue
                    sign = wedge_sign(3, mask)
                    product_values[mask | 3] += coefficient * sign * generating[mask]
                    product_derivatives[mask | 3] += (
                        coefficient * sign * generating_derivative[mask]
                    )
                value_difference_norm = F(0)
                derivative_difference_norm = F(0)
                for mask in range(1 << 12):
                    value_difference = product_values[mask] - generating[mask]
                    derivative_difference = (
                        product_derivatives[mask] - generating_derivative[mask]
                    )
                    expected = (
                        coefficient * generating[mask ^ 3] if mask & 3 == 3 else F(0)
                    )
                    expected_derivative = (
                        coefficient * generating_derivative[mask ^ 3]
                        if mask & 3 == 3 else F(0)
                    )
                    assert value_difference == expected
                    assert derivative_difference == expected_derivative
                    value_difference_norm += (
                        abs(value_difference) * source_radius**mask.bit_count()
                    )
                    derivative_difference_norm += (
                        abs(derivative_difference) * source_radius**mask.bit_count()
                    )
                    COUNTS["full_external_contact_coefficients"] += 1
                    COUNTS["full_external_contact_derivative_coefficients"] += 1
                    record("contact", mass, coupling, coefficient, mask,
                           value_difference, derivative_difference)
                assert value_difference_norm <= contact_norm * complete_norm
                assert (
                    derivative_difference_norm
                    <= contact_norm * complete_derivative_norm
                )
                assert product_values[0] == generating[0]
                assert product_values[3] - generating[3] == coefficient
                assert product_derivatives[3] - generating_derivative[3] == 0
                assert product_values[-1] - generating[-1] == coefficient * generating[-4]
            summaries.append({
                "mass": str(mass),
                "coupling": str(coupling),
                "signed_partition": str(partition[0]),
                "positive_comparison_partition": str(comparison_partition),
                "actual_auxiliary_partition_ratio": str(ratio),
                "all_external_source_coefficients": len(generating),
                "complete_external_primal_factor_is_retained": True,
            })
    return summaries


def main():
    fourier, small_periods = exact_fourier_checks()
    print("Exact complete Fourier sums passed for N=3,4,5,6,7,8,12.", flush=True)
    families, centers, majorana = full_majorana_checks()
    print("All 12-generator source coefficients and mass marks passed.", flush=True)
    signed_controls = signed_curvature_and_contact_checks(families, centers)
    certificate = {
        "task": "stage41-physical-20261125",
        "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, sources agent",
        "canonical_input": "2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb",
        "proof_sha256": sha256(PROOF.read_bytes()).hexdigest(),
        "verifier_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_digest_sha256": SOURCE_DIGEST.hexdigest(),
        "arithmetic": "fractions.Fraction; full rational number fields; no floating point",
        "counts": COUNTS,
        "fourier_results": fourier,
        "small_period_shell_bounds": small_periods,
        "majorana_results": majorana,
        "signed_curvature_and_contact_results": signed_controls,
        "scope": [
            "Every scalar Fourier mode at all seven stated periods is counted.",
            "Every source label of each 12-generator auxiliary family is retained.",
            "The affine skew families have nonzero pairing and noncommuting kinetic and hopping parts.",
            "The signed family includes a negative vacuum, an exact kernel, and full saturation.",
            "Every mass coefficient through order six is checked; all higher unnormalized orders vanish by exact degree.",
            "The signed two-fiber controls retain a joint signed spectator and coincident or distinct clover factors.",
            "Every coefficient of the complete twelve-tag contact product and its mass derivative is checked.",
            "The auxiliary fibers are not asserted to be a Wilson gauge ensemble.",
            "The full compact Wilson theorem is proved analytically in the companion document.",
            "No physical-resolution primal source norm, actual repeated-output membership, critical mass or Ward determinant lower bound is certified.",
            "No milestone point is awarded.",
        ],
        "result": "passed",
    }
    CERTIFICATE.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "result": certificate["result"],
        "counts": COUNTS,
        "source_digest_sha256": certificate["source_digest_sha256"],
        "certificate": CERTIFICATE.name,
    }, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
